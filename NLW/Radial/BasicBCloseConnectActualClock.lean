module

public import NLW.Radial.BasicBCloseConnectClock
public import NLW.Radial.JoinedPhysicalInverse
public import NLW.Radial.JoinedPhysicalComparisons
public import NLW.Radial.Interior

import NLW.Radial.Bounds
import NLW.Radial.Field
import NLW.Radial.JetBox
import NLW.Radial.CutScale
import NLW.Radial.BallRadialCutoff
import NLW.Radial.JoinedPhysicalBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The normalized clock of the actual radial solution

Section 3.2, (2.5) and Section 5.2, Proposition 5.4. For the regular solution of the radial equation
and the rounded parameter, the normalized clock, the regular amplitude remainder and the localized
weight satisfy every pointwise hypothesis of the joined energy estimate. The constants are fixed
before `ε`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

/-- Section 3.2: the properties of the regular solution `v` of the radial equation, as provided by
`exists_regular_radial_slope`. -/
structure IsActualRadialSlope (α : ℝ) (v : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ v
  odd : Function.Odd v
  equation : ∀ t : ℝ, 0 < t →
    DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
      ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
        2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)
  compare : ∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t

namespace IsActualRadialSlope

variable {α : ℝ} {v : ℝ → ℝ}

/-- The slope lies strictly between zero and `1 - α`. -/
theorem bounds (h : IsActualRadialSlope α v) (y : ℝ) (hy : 0 < y) : 0 < v y ∧ v y < 1 - α :=
  ⟨(h.equation y hy).2.1, (h.equation y hy).2.2.1⟩

/-- The radial equation in terms of the principal coefficient. -/
theorem ode (h : IsActualRadialSlope α v) (y : ℝ) (hy : 0 < y) :
    radialA α (v y) * deriv v y = 2 * (1 - α) - 2 * v y * Real.coth y := by
  rw [Real.coth_eq_cosh_div_sinh]
  exact (h.equation y hy).2.2.2.2

/-- The slope increases on the positive half-line. -/
theorem monotoneOn (h : IsActualRadialSlope α v) : MonotoneOn v (Ici 0) := by
  refine (strictMonoOn_of_deriv_pos (convex_Ici 0) h.smooth.continuous.continuousOn ?_).monotoneOn
  intro s hs
  rw [interior_Ici] at hs
  exact (h.equation s hs).2.2.2.1

/-- The principal coefficient decreases on the positive half-line. -/
theorem antitoneOn (h : IsActualRadialSlope α v) (hα : 0 < α) :
    AntitoneOn (fun y => radialA α (v y)) (Ici 0) := by
  intro x hx y hy hxy
  have hv₀ : 0 ≤ v x := by
    rw [← h.odd.map_zero]
    exact h.monotoneOn (mem_Ici.mpr le_rfl) hx hx
  have hy₁ : v y < 1 := by
    rcases (mem_Ici.mp hy).eq_or_lt with he | he
    · rw [← he, h.odd.map_zero]
      exact one_pos
    · exact (h.bounds y he).2.trans (sub_lt_self _ hα)
  exact radial_coefficient_antitone hα.le hv₀ (h.monotoneOn hx hy hxy) hy₁

end IsActualRadialSlope

/-- Section 5.2, Proposition 5.4: the pointwise data of the normalized clock `ξ`, the regular
amplitude remainder `q` and the length `rc` of the ball interval that enter the joined estimate,
with constants `a₀` and `Cρ`. -/
structure IsActualRadialClock (ε ℓ α a₀ Cρ : ℝ) (v ξ q : ℝ → ℝ) (rc : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ξ
  zero : ξ 0 = 0
  seam : ξ rc = radialXi α (ε ^ 2 * ℓ) (radialCut ε)
  time_pos : 0 < rc
  strictMono : StrictMono ξ
  hasDerivAt : ∀ r, HasDerivAt ξ (radialA α (v (ξ r))) r
  coefficient : ∀ y, 0 < 1 - v y ^ 2 ∧ 0 < radialA α (v y) ∧ radialA α (v y) ≤ 1
  remainder_smooth : ContDiff ℝ ∞ q
  remainder_eq : ∀ r, 0 < r → q r = (1 - radialA α (v (ξ r))) * Real.coth (ξ r) +
    radialA α (v (ξ r)) - radialConjugationB α
  remainder_integral : ∀ r ∈ Ioc 0 rc, |∫ x in r..rc, q x| ≤ 1
  tail : ε ^ 3 * ξ rc + ε ^ 5 * rc ≤ 1
  two_le_seam : 2 ≤ ξ rc
  unit_radius_pos : 0 < radialXi α (ε ^ 2 * ℓ) 1
  deriv_coefficient : ∀ r, 0 < r → deriv (fun s => radialA α (v (ξ s))) r ≤ 0 ∧
    |deriv (fun s => radialA α (v (ξ s))) r| ≤ 2
  center : ∀ r, 0 < r → ξ r ≤ 1 / 2 → 1 / 2 ≤ radialA α (v (ξ r))
  lower : ∀ r ∈ Ioc 0 rc, a₀ * ε ^ 2 ≤ radialA α (v (ξ r))
  rate_antitone : Antitone (joinedClockRate ε (radialConjugationB α) ξ
    (fun s => radialA α (v (ξ s))))
  strip : ∀ r ∈ Ioc 0 rc, -2 * Real.log ε⁻¹ ^ 2 ≤ r - rc →
    1 ≤ ξ r ∧ ξ rc - ξ r ≤ 1 ∧
    -3 ≤ deriv (fun s => radialA α (v (ξ s))) r / radialA α (v (ξ r)) -
      2 * radialA α (v (ξ r)) * (Real.cosh (ξ r) / Real.sinh (ξ r)) ∧
    2 * radialA α (v (ξ r)) * (Real.cosh (ξ r) / Real.sinh (ξ r)) ≤ 3
  weight : ∀ r ∈ Ioc 0 rc,
    let W := radialOuterRadius ε ℓ α ^ 2 * radialWeight (ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2) rc
      (fun _ => 0) (joinedClockRate ε (radialConjugationB α) ξ
        (fun s => radialA α (v (ξ s)))) r * joinedRegularAmplitude rc ξ q r ^ 2 /
          Real.sinh (ξ r) ^ 2
    1 ≤ Cρ / ε ^ (1 / 64 : ℝ) * W ∧ W ≤ Cρ * ε ^ (1 / 64 : ℝ)

private theorem eventually_log_strip_small {ℓ : ℝ} :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 24 * (ε ^ 2 * ℓ * radialCut ε) * (2 * Real.log ε⁻¹ ^ 2) < 1 := by
  have h₁ := tendsto_log_mul_rpow_nhdsGT_zero (show (0 : ℝ) < 1 / 2 by norm_num)
  have h₂ : Tendsto (fun ε : ℝ => 48 * ℓ * ((ε * radialCut ε) *
      (Real.log ε * ε ^ (1 / 2 : ℝ)) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using
      ((tendsto_mul_radialCut_zero.mul (h₁.pow 2)).const_mul (48 * ℓ))
  filter_upwards [self_mem_nhdsWithin, h₂.eventually (gt_mem_nhds one_pos)] with ε hε h
  have hε : 0 < ε := hε
  have hsq : (ε ^ (1 / 2 : ℝ)) ^ 2 = ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    norm_num
  calc
    _ = 48 * ℓ * ((ε * radialCut ε) * (Real.log ε * ε ^ (1 / 2 : ℝ)) ^ 2) := by
      rw [mul_pow, hsq, Real.log_inv]
      ring
    _ < 1 := h

private theorem radialXi_exp_two_mul {α L K : ℝ} (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) :
    radialXi α L (Real.exp 2 * K) = radialXi α L K - 1 := by
  have hcoord : radialKappa α L (radialXi α L K - 1) = Real.exp 2 * K := by
    calc
      _ = Real.exp 2 * radialKappa α L (radialXi α L K) := by
        rw [radialKappa, radialKappa, show -2 * (radialXi α L K - 1) =
          2 + -2 * radialXi α L K by ring, Real.exp_add, mul_div_assoc]
      _ = _ := by rw [radialKappa_radialXi hα hL hK]
  rw [← hcoord, radialXi_radialKappa hα hL]

/-- Section 3.2, (2.5) and Section 5.2, Proposition 5.4. There is an absolute constant `Cρ` such
that for all small `ε`, every rounded parameter `α` and the regular radial solution, the normalized
clock has all pointwise bounds used in the joined estimate, with `a₀ = e⁻² ℓ`. -/
theorem exists_eventually_isActualRadialClock :
    ∃ Cρ : ℝ, 0 < Cρ ∧ ∀ {ℓ : ℝ}, 0 < ℓ → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α →
      α ≤ ε ^ 5 / 100 → |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      ∀ v : ℝ → ℝ, IsActualRadialSlope α v →
        ∃ (ξ q : ℝ → ℝ) (rc : ℝ),
          IsActualRadialClock ε ℓ α (Real.exp (-2) * ℓ) Cρ v ξ q rc := by
  obtain ⟨Cρ, hCρ, hdensity⟩ := joinedActual_ball_density_comparison 1
  refine ⟨Cρ, hCρ, ?_⟩
  intro ℓ hℓ
  have ha₀ : 0 < Real.exp (-2) * ℓ := by positivity
  have hsq : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
    tendsto_radialCut_atTop.eventually_ge_atTop 1,
    eventually_radial_principal hℓ (zero_lt_one' ℝ),
    eventually_radial_interior_coefficient hℓ,
    (tendsto_sq_mul_radialCut_zero ℓ).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 96 by norm_num)),
    eventually_log_strip_small (ℓ := ℓ),
    hsq.eventually (gt_mem_nhds (show 0 < Real.exp (-2) * ℓ / 4 by positivity))]
    with ε hε hε₂ hK hprincipal hinterior hLK hstripsmall hεa
  intro α hα hαsmall hround v hv
  have hε : 0 < ε := hε
  have hε₁ : ε ≤ 1 := hε₂.2.le.trans (by norm_num)
  have hεsq : ε ^ 2 ≤ 1 / 4 := by nlinarith only [hε, hε₂.2]
  have hε5 : ε ^ 5 ≤ 1 := pow_le_one₀ hε.le hε₁
  have hα₁ : α ≤ 1 / 100 := by linarith only [hαsmall, hε5]
  have hα₄ : α ≤ 1 / 4 := by linarith only [hα₁]
  have hαhalf : α < 1 / 2 := by linarith only [hα₁]
  have hαone : α < 1 := by linarith only [hα₁]
  let L := ε ^ 2 * ℓ
  let K := radialCut ε
  let R := radialXi α L K
  let Ar := fun y => radialA α (v y)
  have hL : 0 < L := mul_pos (pow_pos hε _) hℓ
  have hKpos : 0 < K := radialCut_pos hε
  have hlog := abs_log_rounded_radial_scale_sub_inv_le hα hαhalf hL hround
  have hLKpos : 0 < L * K := mul_pos hL hKpos
  have hLle : L ≤ L * K := le_mul_of_one_le_right hL.le hK
  have hLK' : L * K < 1 / 96 := hLK
  have hcoef := physical_clock_coefficient_bounds hα hαone hv.odd hv.bounds
  have hAc : ContDiff ℝ ∞ Ar :=
    (contDiff_const.sub (contDiff_const.mul (hv.smooth.pow 2))).div
      (contDiff_const.sub (hv.smooth.pow 2)) fun y => (hcoef y).1.ne'
  obtain ⟨ξ, hleft, -, hξ₀, hmono, -, hclock⟩ :=
    exists_normalized_physical_clock hAc.continuous (fun y => (hcoef y).2.1)
      (fun y => (hcoef y).2.2)
  let rc := ∫ u in (0 : ℝ)..R, (Ar u)⁻¹
  have hseam : ξ rc = R := hleft R
  have hξs : ContDiff ℝ ∞ ξ :=
    contDiff_clock_of_equation hv.smooth (fun y => (hcoef y).1.ne') hclock
  -- the radius of the interface
  have hexpR : Real.exp (-2 * R) = α * L * K := by
    rw [← mul_radial_kappa_eq_exp hα.ne' hL.ne', radialKappa_radialXi hα hL hKpos]
  have hRtwo : 2 ≤ R := by
    have h : Real.exp (-2 * R) ≤ Real.exp (-4) := by
      rw [hexpR, Real.exp_neg, le_inv_comm₀ (by positivity) (Real.exp_pos _)]
      have h4 : Real.exp 4 ≤ 64 := by
        calc
          Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
          _ ≤ 8 * 8 := mul_le_mul exp_two_le_eight exp_two_le_eight (Real.exp_nonneg _)
            (by norm_num)
          _ = 64 := by norm_num
      refine h4.trans ?_
      rw [le_inv_comm₀ (by norm_num) (by positivity), mul_assoc]
      calc
        α * (L * K) ≤ 1 / 100 * (1 / 96) :=
          mul_le_mul hα₁ hLK'.le hLKpos.le (by norm_num)
        _ ≤ _ := by norm_num
    have := Real.exp_le_exp.mp h
    linarith only [this]
  have hRpos : 0 < R := by linarith only [hRtwo]
  have hRupper : R ≤ 1 / ε := by
    have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
    have hEq := Real.log_exp (-2 * R)
    rw [hexpR, Real.log_mul (mul_pos hα hL).ne' hKpos.ne'] at hEq
    have hU := (abs_le.mp hlog).2
    rw [Real.log_div one_ne_zero (mul_pos hα hL).ne', Real.log_one, zero_sub] at hU
    have hInv : 1 ≤ 1 / ε := (le_div_iff₀ hε).mpr (by simpa only [one_mul] using hε₁)
    linarith only [hEq, hlogK, hU, hαhalf, hInv]
  have hrc : 0 < rc := hmono.lt_iff_lt.mp (by rw [hξ₀, hseam]; exact hRpos)
  have hξpos (r : ℝ) (hr : 0 < r) : 0 < ξ r := by
    rw [← hξ₀]
    exact hmono hr
  have hξle (r : ℝ) (hr : r ≤ rc) : ξ r ≤ R := hseam ▸ hmono.monotone hr
  -- the lower bound of the coefficient
  have hlow (r : ℝ) (hr : r ∈ Ioc 0 rc) : Real.exp (-2) * ℓ * ε ^ 2 ≤ Ar (ξ r) := by
    have h := (hinterior α hα hαhalf hround hlog v hv.odd.map_zero hv.smooth hv.equation
      hv.compare).2 (ξ r) ⟨(hξpos r hr.1).le, (hξle r hr.2).trans (le_add_of_nonneg_right
        zero_le_one)⟩
    refine le_trans ?_ h
    calc
      Real.exp (-2) * ℓ * ε ^ 2 = Real.exp (-2) * L * 1 := by dsimp only [L]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hK (by positivity)
  have htime : Real.exp (-2) * ℓ * ε ^ 2 * rc ≤ R := by
    have h := mul_clock_time_le (α := α) (v := v) hrc.le hξ₀ hclock
      (fun r hr => hlow r ⟨hr.1, hr.2.le⟩)
    rwa [hseam] at h
  have hrc3 : Real.exp (-2) * ℓ * (ε ^ 3 * rc) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (htime.trans hRupper) hε.le
    rw [mul_one_div_cancel hε.ne'] at h
    calc
      _ = ε * (Real.exp (-2) * ℓ * ε ^ 2 * rc) := by ring
      _ ≤ 1 := h
  have hrc5 : ε ^ 5 * rc ≤ 1 / 4 := by
    have h₀ : 0 ≤ ε ^ 3 * rc := by positivity
    have h := mul_le_mul_of_nonneg_right hεa.le h₀
    calc
      ε ^ 5 * rc = ε ^ 2 * (ε ^ 3 * rc) := by ring
      _ ≤ _ := h
      _ = (Real.exp (-2) * ℓ * (ε ^ 3 * rc)) / 4 := by ring
      _ ≤ 1 / 4 := by linarith only [hrc3]
  have htail : ε ^ 3 * ξ rc + ε ^ 5 * rc ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hRupper (pow_nonneg hε.le 3)
    have he : ε ^ 3 * (1 / ε) = ε ^ 2 := by field_simp
    rw [he] at h
    rw [hseam]
    linarith only [h, hεsq, hrc5]
  -- the regular remainder
  obtain ⟨q₀, hq₀, hq₀eq⟩ := exists_smooth_radialConjugationRemainder (α := α)
    hv.smooth hv.odd fun y => (hcoef y).1.ne'
  let q := q₀ ∘ ξ
  have hq (r : ℝ) (hr : 0 < r) : q r = (1 - radialA α (v (ξ r))) * Real.coth (ξ r) +
      radialA α (v (ξ r)) - radialConjugationB α := hq₀eq _ (hξpos r hr).ne'
  have hqint (r : ℝ) (hr : r ∈ Ioc 0 rc) : |∫ x in r..rc, q x| ≤ 1 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := r) (b := rc)
      (C := 3 * α) (f := q) (fun x hx => by
        rw [uIoc_of_le hr.2] at hx
        have hx₀ := hr.1.trans hx.1
        have hy := hξpos x hx₀
        have hm := conjugationRemainder_mem_Icc hα hα₄ hy (hv.bounds _ hy)
          (hv.equation _ hy).2.2.2.1 (hv.ode _ hy)
        rw [← hq x hx₀] at hm
        rw [Real.norm_of_nonneg hm.1]
        exact hm.2)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.2)] at h
    refine h.trans ?_
    calc
      3 * α * (rc - r) ≤ 3 * α * rc :=
        mul_le_mul_of_nonneg_left (by linarith only [hr.1]) (by positivity)
      _ ≤ 3 * (ε ^ 5 / 100) * rc := by gcongr
      _ = 3 / 100 * (ε ^ 5 * rc) := by ring
      _ ≤ 1 := by linarith only [hrc5]
  -- derivative along the clock
  have hder (r : ℝ) (hr : 0 < r) := deriv_radialA_slope_mem_Icc hv.smooth hα hαone
    (hξpos r hr) (hv.bounds _ (hξpos r hr)) (hv.equation _ (hξpos r hr)).2.2.2.1
    (hv.ode _ (hξpos r hr))
  have hderclock (r : ℝ) := deriv_radialA_clock hv.smooth (fun y => (hcoef y).1.ne') hclock r
  -- the coefficient on the last unit of radius
  have hedge (y : ℝ) (hy : ξ rc - 1 ≤ y) (_ : y ≤ ξ rc) :
      radialA α (v y) ≤ 24 * (L * K) := by
    rw [hseam] at hy
    have hκpos : 0 < Real.exp 2 * K := mul_pos (Real.exp_pos _) hKpos
    have hκ₁ : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have hκmem : Real.exp 2 * K ∈ Icc (1 : ℝ) (8 * radialCut ε) :=
      ⟨one_le_mul_of_one_le_of_one_le hκ₁ hK,
        mul_le_mul_of_nonneg_right exp_two_le_eight hKpos.le⟩
    have hp := hprincipal α hα hαhalf hround hlog v hv.equation hv.compare _ hκmem
    dsimp only at hp
    rw [radialXi_exp_two_mul hα hL hKpos] at hp
    have hR₁ : 0 < R - 1 := hp.1
    have hS := hp.2.2.2.1
    have hP := hp.2.2.2.2.2.2.2
    have hk' : radialKappa α L (R - 1) = Real.exp 2 * K := by
      change radialKappa α L (radialXi α L K - 1) = _
      rw [← radialXi_exp_two_mul hα hL hKpos, radialKappa_radialXi hα hL hκpos]
    have hvm := hv.bounds (R - 1) hR₁
    have hkR : α * (Real.exp 2 * K) * radialRatio α L v (R - 1) = 1 - v (R - 1) := by
      change α * (Real.exp 2 * K) *
        ((1 - v (R - 1)) / (α * radialKappa α L (R - 1))) = _
      rw [hk', mul_div_cancel₀ _ (mul_pos hα hκpos).ne']
    rw [radialP_eq_mul_coefficient hα hκpos hS
      (hkR.symm ▸ sub_lt_self 1 hvm.1) (by rw [hkR, sub_sub_cancel])] at hP
    have hA₁ : radialA α (v (R - 1)) ≤ 3 * L * (Real.exp 2 * K) := by
      refine le_of_mul_le_mul_left ?_ hκpos
      calc
        _ ≤ 3 * L * (Real.exp 2 * K) ^ 2 := hP
        _ = _ := by ring
    refine (hv.antitoneOn hα (mem_Ici.mpr hR₁.le) (mem_Ici.mpr (hR₁.le.trans hy)) hy).trans
      (hA₁.trans ?_)
    calc
      3 * L * (Real.exp 2 * K) = 3 * (L * K) * Real.exp 2 := by ring
      _ ≤ 3 * (L * K) * 8 := mul_le_mul_of_nonneg_left exp_two_le_eight (by positivity)
      _ = _ := by ring
  have hstrip (r : ℝ) (hr : r ∈ Ioc 0 rc) (hr' : -2 * Real.log ε⁻¹ ^ 2 ≤ r - rc) :
      ξ rc - ξ r ≤ 1 :=
    clock_strip_le_one hmono hclock hedge (by positivity) hstripsmall hr.2
      (by linarith only [hr'])
  -- the weight
  have hAle (r : ℝ) : radialA α (v (ξ r)) ∈ Icc (0 : ℝ) 1 :=
    ⟨(hcoef (ξ r)).2.1.le, (hcoef (ξ r)).2.2⟩
  have hAclock : ContDiff ℝ ∞ (fun s => radialA α (v (ξ s))) := hAc.comp hξs
  have hcenter (r : ℝ) (hr : 0 < r) (hr' : ξ r ≤ 1 / 2) : 1 / 2 ≤ radialA α (v (ξ r)) :=
    half_le_radialA_of_le_half hα hα₄ (hξpos r hr) hr' (hv.bounds _ (hξpos r hr))
      (hv.equation _ (hξpos r hr)).2.2.2.1 (hv.ode _ (hξpos r hr))
  have hcenter' (r : ℝ) (hr : r ∈ Icc 0 rc) (hr' : ξ r ≤ 1 / 2) :
      1 / 2 ≤ radialA α (v (ξ r)) := by
    rcases hr.1.eq_or_lt with he | he
    · rw [← he, hξ₀, hv.odd.map_zero, radialA]
      norm_num
    · exact hcenter r he hr'
  let e : UnitSphere := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hαL : α * (ε ^ 2 * ℓ) ≤ 1 / 2 := by
    calc
      α * L ≤ 1 / 100 * (1 / 96) := mul_le_mul hα₁ (hLle.trans hLK'.le) hL.le (by norm_num)
      _ ≤ _ := by norm_num
  have hweight := hdensity (ξ := ξ) (ψ := fun _ => 0) (q := q) (N := 0) e ⟨hε, hε₁⟩ hℓ hα hα₄
    hαL hseam (by rw [hseam]; linarith only [hRtwo]) htail hmono.monotone hξ₀
    (fun r hr => hξpos r hr.1) (fun _ => le_rfl) v hAclock.continuous hclock (fun r _ => hAle r)
    hcenter' (fun r hr => hq r hr.1) hqint
  refine ⟨ξ, q, rc, ⟨hξs, hξ₀, hseam, hrc, hmono, hclock, hcoef, hq₀.comp hξs, hq, hqint, htail,
    hseam ▸ hRtwo, ?_, ?_, hcenter, hlow, ?_, ?_, ?_⟩⟩
  · exact (hprincipal α hα hαhalf hround hlog v hv.equation hv.compare 1
      ⟨le_rfl, by linarith only [hK]⟩).1
  · intro r hr
    have hA := hAle r
    rw [hderclock r]
    have hd := hder r hr
    have h₁ := mul_nonneg (sub_nonneg.mpr hd.2) hA.1
    have h₂ : -2 ≤ deriv (fun y => radialA α (v y)) (ξ r) * radialA α (v (ξ r)) := by
      nlinarith only [hd.1, hA.1, hA.2, mul_nonneg (by linarith only [hd.1] :
        0 ≤ deriv (fun y => radialA α (v y)) (ξ r) + 2) hA.1]
    have h₃ : deriv (fun y => radialA α (v y)) (ξ r) * radialA α (v (ξ r)) ≤ 0 := by
      linarith only [h₁]
    exact ⟨h₃, abs_le.mpr ⟨h₂, h₃.trans (by norm_num)⟩⟩
  · let A' := fun r : ℝ => radialA α (v (ξ (max 0 r)))
    have hmax (r : ℝ) : 0 ≤ ξ (max 0 r) :=
      hξ₀.symm.le.trans (hmono.monotone (le_max_left 0 r))
    have hA' : Antitone A' := fun r s hrs => hv.antitoneOn hα
      (mem_Ici.mpr (hmax r)) (mem_Ici.mpr (hmax s))
      (hmono.monotone (max_le_max le_rfl hrs))
    have heq : joinedClockRate ε (radialConjugationB α) ξ (fun s => radialA α (v (ξ s))) =
        joinedClockRate ε (radialConjugationB α) ξ A' := by
      funext r
      rcases le_total 0 r with hr | hr
      · simp only [joinedClockRate, A', max_eq_right hr]
      · have h : ξ r ≤ 1 / 4 := (hmono.monotone hr).trans (by rw [hξ₀]; norm_num)
        rw [joinedClockRate_of_le h, joinedClockRate_of_le h]
    rw [heq]
    exact antitone_physical_joinedClockRate ⟨hε.le, hε₂.2.le⟩ ⟨hα.le, hαsmall⟩ hmono.monotone
      hA' (fun r => (hAle _).2)
  · intro r hr hr'
    have hs := hstrip r hr hr'
    have hone : 1 ≤ ξ r := by
      rw [hseam] at hs
      linarith only [hs, hRtwo]
    have hA := hedge (ξ r) (by linarith only [hs]) (hmono.monotone hr.2)
    have hApos := (hcoef (ξ r)).2.1
    have hk := cosh_div_sinh_le_two hone
    have hk₁ := (radial_cosh_div_sinh_mem_Icc (hξpos r hr.1) le_rfl).1
    have hprod : 2 * radialA α (v (ξ r)) * (Real.cosh (ξ r) / Real.sinh (ξ r)) ≤ 1 := by
      calc
        _ ≤ 2 * radialA α (v (ξ r)) * 2 := mul_le_mul_of_nonneg_left hk (by positivity)
        _ ≤ 1 := by linarith only [hA, hLK']
    refine ⟨hone, hs, ?_, by linarith only [hprod]⟩
    rw [hderclock r, mul_div_cancel_right₀ _ hApos.ne']
    linarith only [hprod, (hder r hr.1).1]
  · intro r hr W
    have h := hweight r hr e
    have hd : joinedRegularAmplitude rc ξ q r = radialConjugationAmplitude α rc ξ r :=
      joinedRegularAmplitude_eq_radialConjugationAmplitude hr.2
        (fun u hu => hξpos u (hr.1.trans_le hu.1)) hAclock.continuous.continuousOn
        (fun u _ => hclock u) (fun u hu => hq u (hr.1.trans_le hu.1))
    simp only [localizedBallWeight, radialWeight, radialWeightRho, radialWeightCutoff,
      zero_mul, mul_zero, add_zero, inv_one, mul_one] at h
    simp only [W, hd, radialWeight, radialWeightRho, add_zero, inv_one, mul_one]
    exact h

end NLW
