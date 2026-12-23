module

public import NLW.Radial.PhysicalJoinedCore

import NLW.Radial.Principal
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Physical overlap of the ball and shell coordinates -/

public section

open Filter Function Set
open scoped ContDiff Topology

namespace NLW

section Geometry

variable {ε ℓ α a R : ℝ} {v : ℝ → ℝ}

local notation "L" => (ε ^ 2 * ℓ)
local notation "K" => radialCut ε
local notation "κ" => radialKappa α L
local notation "χ" => (fun y => (κ y - 1) / ε)
local notation "c" => radialOuterCoefficients ε ℓ α v
local notation "A" => (fun y => radialA α (v y))

/-- A positive physical collar lies inside the unmodified part of the extended shell. -/
theorem exists_physical_joined_collar
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α)
    (hK : 1 / 2 < K) (hR : R = radialXi α L K) (ha : a < (c).xc) :
    χ R = (c).xc ∧ HasDerivAt χ (-2 * K / ε) R ∧ StrictAnti χ ∧
      ∃ δ > 0, MapsTo χ (Icc R (R + δ)) (Icc a (c).xc) ∧
        ∀ y ∈ Icc R (R + δ), 1 / 2 < κ y := by
  have hL : 0 < L := mul_pos (pow_pos hε _) hℓ
  have hκ : κ R = K := by
    rw [hR, radialKappa_radialXi hα hL (lt_trans (by norm_num) hK)]
  have hχ : χ R = (c).xc := by
    change (κ R - 1) / ε = (K - 1) / ε
    rw [hκ]
  have hder y := hasDerivAt_shell_abscissa α L ε y
  have hanti : StrictAnti χ := by
    intro x y hxy
    exact div_lt_div_of_pos_right (sub_lt_sub_right
      (div_lt_div_of_pos_right (Real.exp_lt_exp.mpr (by linarith only [hxy])) (mul_pos hα hL))
      1) hε
  have hderR := hder R
  rw [hκ] at hderR
  refine ⟨hχ, hderR, hanti, ?_⟩
  have ha' : ∀ᶠ y in 𝓝 R, a < χ y :=
    (hder R).continuousAt (Ioi_mem_nhds (show a < χ R by rw [hχ]; exact ha))
  have hk' : ∀ᶠ y in 𝓝 R, 1 / 2 < κ y :=
    (hasDerivAt_radial_kappa α L R).continuousAt (Ioi_mem_nhds (hκ.symm ▸ hK))
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (nhdsWithin_le_nhds (ha'.and hk'))
  refine ⟨b - R, sub_pos.mpr hb, ?_⟩
  rw [add_sub_cancel]
  exact ⟨fun _ hy => ⟨(hsub hy).1.le, (hanti.antitone hy.1).trans_eq hχ⟩,
    fun _ hy => (hsub hy).2⟩

/-- Throughout the physical collar the shell principal coefficient is the ball
coefficient times the scaled radius. -/
theorem physical_joined_collar_principal
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    {y : ℝ} (hy : 0 < y) (hξ₁ : 0 < radialXi α L 1)
    (hv : 0 < v y) (hv₁ : v y < 1 - α) (hk : 1 / 2 ≤ κ y) :
    (c).P (χ y) = κ y * A y ∧ 0 < (c).P (χ y) := by
  obtain ⟨_, hp, hpos, _, _⟩ :=
    radial_outer_physical_coefficients (ξ := id) (r := y)
      hε hℓ hα hα₁ hy hξ₁ hv hv₁ hk
  exact ⟨hp, hpos⟩

/-- The principal coefficient and the signed clock Jacobian at the actual seam. -/
theorem physical_joined_seam_coefficients {ξ : ℝ → ℝ} {rc : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hK : 1 / 2 ≤ K) (hR : R = radialXi α L K) (hRpos : 0 < R)
    (hξ₁ : 0 < radialXi α L 1) (hv : 0 < v R) (hv₁ : v R < 1 - α)
    (hbase : ξ rc = R) (hclock : HasDerivAt ξ (A R) rc) :
    (c).P (c).xc = K * A R ∧ 0 < (c).P (c).xc ∧
      HasDerivAt (radialOuterCoordinate ε α L ξ) (-(2 * (c).P (c).xc / ε)) rc := by
  have hκ : κ R = K := by
    rw [hR, radialKappa_radialXi hα (mul_pos (pow_pos hε _) hℓ)
      ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hK)]
  have hχ : χ R = (c).xc := by
    change (κ R - 1) / ε = (K - 1) / ε
    rw [hκ]
  obtain ⟨hp, hP⟩ := physical_joined_collar_principal hε hℓ hα hα₁ hRpos hξ₁
    hv hv₁ (hκ.symm ▸ hK)
  rw [hχ, hκ] at hp
  rw [hχ] at hP
  refine ⟨hp, hP, ?_⟩
  have hd := @hasDerivAt_radialOuterCoordinate ε α L rc (A R) ξ hclock
  rw [hbase, hκ] at hd
  rw [hp]
  exact hd

end Geometry

/-- A local inverse of the radial clock supplies the actual normalized
amplitude and phase slopes in the spatial chart. -/
theorem exists_physical_joined_seam_clock
    {α rc T : ℝ} {v ξ : ℝ → ℝ}
    (hv : Continuous v) (hξ : ContDiff ℝ 1 ξ) (hc : rc ∈ Ioo 0 T)
    (hpos : MapsTo ξ (Ioo 0 T) (Ioi 0))
    (hclock : HasDerivAt ξ (radialA α (v (ξ rc))) rc)
    (hA : radialA α (v (ξ rc)) ≠ 0) :
    let R := ξ rc
    let A := radialA α (v R)
    ∃ r : ℝ → ℝ, r R = rc ∧ HasDerivAt r A⁻¹ R ∧
      (∀ᶠ y in 𝓝 R, ξ (r y) = y ∧ r y ∈ Ioo 0 T) ∧
      let d := radialConjugationAmplitude α rc ξ ∘ r
      let H := radialConjugationShift α rc (v ∘ ξ) ∘ r
      d R = 1 ∧ H R = 0 ∧
      HasDerivAt d (radialConjugationLogRate α R / A) R ∧
      HasDerivAt H (radialConjugationShiftRate α (v R) / A) R := by
  intro R A
  have hs : HasStrictDerivAt ξ A rc :=
    hξ.contDiffAt.hasStrictDerivAt hclock one_ne_zero
  let r := hs.localInverse ξ A rc hA
  have hr : HasDerivAt r A⁻¹ R := hs.to_localInverse hA |>.hasDerivAt
  have hleft := hs.eventually_left_inverse hA
  have hr₀ : r R = rc := hleft.self_of_nhds
  refine ⟨r, hr₀, hr, (hs.eventually_right_inverse hA).and ?_, ?_⟩
  · exact hr.continuousAt (isOpen_Ioo.mem_nhds (hr₀.symm ▸ hc))
  dsimp only [Function.comp_apply]
  refine ⟨by rw [hr₀, radialConjugationAmplitude_base],
    by rw [hr₀, radialConjugationShift_base], ?_, ?_⟩
  · have hd := hasDerivAt_radialConjugationAmplitude (α := α)
      hξ.continuous.continuousOn hpos hc hc
    rw [radialConjugationAmplitude_base, one_mul] at hd
    have hd' : HasDerivAt (radialConjugationAmplitude α rc ξ) (radialConjugationLogRate α R) (r R) := by rw [hr₀]; exact hd
    simpa only [div_eq_mul_inv] using hd'.comp R hr
  · have hH := hasDerivAt_radialConjugationShift (α := α)
      (hv.comp hξ.continuous).continuousOn hc hc
    have hH' : HasDerivAt (radialConjugationShift α rc (v ∘ ξ)) (radialConjugationShiftRate α (v R)) (r R) := by rw [hr₀]; exact hH
    simpa only [div_eq_mul_inv] using hH'.comp R hr

/-- The normalized radial clock is the global inverse of the integral of
the reciprocal radial coefficient. -/
theorem exists_normalized_physical_clock {A : ℝ → ℝ}
    (hA : Continuous A) (hpos : ∀ y, 0 < A y) (hle : ∀ y, A y ≤ 1) :
    let r := fun y => ∫ u in (0 : ℝ)..y, (A u)⁻¹
    ∃ ξ : ℝ → ℝ, LeftInverse ξ r ∧ RightInverse ξ r ∧ ξ 0 = 0 ∧
      StrictMono ξ ∧ ContDiff ℝ 1 ξ ∧ ∀ t, HasDerivAt ξ (A (ξ t)) t := by
  intro r
  have hi : Continuous (fun y => (A y)⁻¹) := hA.inv₀ fun y => (hpos y).ne'
  have hd (y : ℝ) : HasDerivAt r (A y)⁻¹ y :=
    intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable _ _)
      hi.aestronglyMeasurable.stronglyMeasurableAtFilter hi.continuousAt
  have hr₀ : r 0 = 0 := intervalIntegral.integral_same
  have hmono : StrictMono r := strictMono_of_hasDerivAt_pos hd
    (fun y => inv_pos.mpr (hpos y))
  have hg' (y : ℝ) : HasDerivAt (fun z => r z - z) ((A y)⁻¹ - 1) y :=
    (hd y).sub (hasDerivAt_id y)
  have hg : Monotone (fun y => r y - y) :=
    monotone_of_deriv_nonneg (fun y => (hg' y).differentiableAt) fun y => by
      rw [(hg' y).deriv]
      exact sub_nonneg.mpr (one_le_inv₀ (hpos y) |>.mpr (hle y))
  have hc : ContDiff ℝ 1 r := contDiff_one_iff_deriv.mpr
    ⟨fun y => (hd y).differentiableAt, by simpa only [funext fun y => (hd y).deriv] using hi⟩
  have hsurj : Surjective r := by
    intro y
    have hmin := hg (min_le_left 0 y : min 0 y ≤ 0)
    have hmax := hg (le_max_left 0 y : 0 ≤ max 0 y)
    simp only [hr₀, sub_zero] at hmin hmax
    exact (hc.continuous.continuousOn (s := univ)).surjOn_Icc (mem_univ (min 0 y))
      (mem_univ (max 0 y)) (show y ∈ Icc (r (min 0 y)) (r (max 0 y)) from
        ⟨(sub_nonpos.mp hmin).trans (min_le_right _ _),
          (le_max_right _ _).trans (sub_nonneg.mp hmax)⟩) |>.imp fun _ h => h.2
  let ξ := invFun r
  have hl : LeftInverse ξ r := leftInverse_invFun hmono.injective
  have hr : RightInverse ξ r := rightInverse_invFun hsurj
  have hξ₀ : ξ 0 = 0 := by simpa only [hr₀] using hl 0
  have hξmono : StrictMono ξ := fun x y hxy => hmono.lt_iff_lt.mp (by rw [hr, hr]; exact hxy)
  have hξd (t : ℝ) : HasDerivAt ξ (A (ξ t)) t := by
    have hs := hc.contDiffAt.hasStrictDerivAt (hd (ξ t)) one_ne_zero
    have hinv := hs.to_local_left_inverse (inv_ne_zero (hpos (ξ t)).ne')
      (g := ξ) (Eventually.of_forall hl)
    simpa only [hr t, inv_inv] using hinv.hasDerivAt
  have hξc : Continuous ξ := continuous_iff_continuousAt.mpr fun t => (hξd t).continuousAt
  refine ⟨ξ, hl, hr, hξ₀, hξmono, contDiff_one_iff_deriv.mpr ⟨fun t =>
    (hξd t).differentiableAt, ?_⟩, hξd⟩
  rw [show deriv ξ = fun t => A (ξ t) from funext fun t => (hξd t).deriv]
  exact hA.comp hξc

/-- Odd physical slopes keep both clock denominators positive at every radius. -/
theorem physical_clock_coefficient_bounds {α : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (ho : Function.Odd v)
    (hv : ∀ y, 0 < y → 0 < v y ∧ v y < 1 - α) (y : ℝ) :
    0 < 1 - v y ^ 2 ∧ 0 < radialA α (v y) ∧ radialA α (v y) ≤ 1 := by
  have h (t : ℝ) (ht : 0 ≤ t) :
      0 < 1 - v t ^ 2 ∧ 0 < radialA α (v t) ∧ radialA α (v t) ≤ 1 := by
    rcases ht.eq_or_lt with he | he
    · rw [← he, ho.map_zero, radialA]
      norm_num
    · obtain ⟨hv₀, hv₁⟩ := hv t he
      exact ⟨sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr (by
          rw [abs_of_pos hv₀]
          linarith only [hα, hv₁])),
        radial_coefficient_bounds hα hα₁ hv₀.le hv₁.le⟩
  by_cases hy : 0 ≤ y
  · exact h y hy
  · have h' := h (-y) (neg_nonneg.mpr (le_of_not_ge hy))
    simpa only [ho y, radialA, neg_sq] using h'

section SmallScale

/-- Actual radial and shell data at the cutoff `κ = ε^(-1/32)`, which is `κ₊` in the paper,
including a closed collar of positive length and the globally normalized clock. -/
structure PhysicalJoinedCollarData (ε ℓ α : ℝ) (v : ℝ → ℝ) where
  radius_pos : 0 < radialXi α (ε ^ 2 * ℓ) (radialCut ε)
  unit_radius_pos : 0 < radialXi α (ε ^ 2 * ℓ) 1
  cut_ge_one : 1 ≤ radialCut ε
  shell_lt : (-3 * radialCut ε / ε) < (radialOuterCoefficients ε ℓ α v).xc
  slope_smooth : ContDiff ℝ ∞ v
  slope_odd : Function.Odd v
  slope_bounds : ∀ y, 0 < y → 0 < v y ∧ v y < 1 - α
  slope_equation : ∀ y, 0 < y →
    radialA α (v y) * deriv v y = 2 * (1 - α) - 2 * v y * Real.coth y
  shell_coefficients : ∀ x ∈ Icc (-3 * radialCut ε / ε) (radialOuterCoefficients ε ℓ α v).xc,
    ContDiffAt ℝ ∞ (radialOuterCoefficients ε ℓ α v).P x ∧
    ContDiffAt ℝ ∞ (radialOuterCoefficients ε ℓ α v).b x ∧
    ContDiffAt ℝ ∞ (radialOuterCoefficients ε ℓ α v).q x ∧
      0 < (radialOuterCoefficients ε ℓ α v).P x ∧ 0 ≤ (radialOuterCoefficients ε ℓ α v).b x
  width : ℝ
  width_pos : 0 < width
  mapsTo_shell : MapsTo (fun y => (radialKappa α (ε ^ 2 * ℓ) y - 1) / ε)
    (Icc (radialXi α (ε ^ 2 * ℓ) (radialCut ε)) (radialXi α (ε ^ 2 * ℓ) (radialCut ε) + width))
    (Icc (-3 * radialCut ε / ε) (radialOuterCoefficients ε ℓ α v).xc)
  physical : ∀ y ∈ Icc (radialXi α (ε ^ 2 * ℓ) (radialCut ε))
    (radialXi α (ε ^ 2 * ℓ) (radialCut ε) + width), 1 / 2 < radialKappa α (ε ^ 2 * ℓ) y
  clock : ℝ → ℝ
  clock_left_inv : LeftInverse clock (fun y => ∫ u in (0 : ℝ)..y, (radialA α (v u))⁻¹)
  clock_right_inv : RightInverse clock (fun y => ∫ u in (0 : ℝ)..y, (radialA α (v u))⁻¹)
  clock_zero : clock 0 = 0
  clock_strictMono : StrictMono clock
  clock_smooth : ContDiff ℝ 1 clock
  clock_deriv : ∀ t, HasDerivAt clock (radialA α (v (clock t))) t

/-- On the rounded odd-exponent branch, the actual reference slope, clock,
extended coefficients and a positive physical collar exist simultaneously. -/
theorem eventually_exists_physical_joined_collar_data {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ p : ℕ, Odd p ∧ 5 < p ∧
      |(p : ℝ) - (1 + 2 * (ε ^ 2 * ℓ) * Real.exp (1 / ε))| ≤ 1 ∧
      let α : ℝ := 2 / ((p : ℝ) - 1)
      0 < α ∧ α < 1 / 2 ∧ ∃ v, Nonempty (PhysicalJoinedCollarData ε ℓ α v) := by
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    eventually_exists_regular_radial_principal hℓ (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_radialOuterCoefficients hℓ] with ε hε he houter
  obtain ⟨p, hodd, hp, hroundP, hα, hαhalf, hround, _, _, hlog, v, g,
    hv, hvo, _, _, _, hb, _, _, _, _, hprincipal⟩ := he
  let α : ℝ := 2 / ((p : ℝ) - 1)
  have hε' : 0 < ε := hε
  have hα₁ : α < 1 := hαhalf.trans (by norm_num)
  have hvp (y : ℝ) (hy : 0 < y) : 0 < v y ∧ v y < 1 - α := ⟨(hb y hy).1, (hb y hy).2.1⟩
  have hode (y : ℝ) (hy : 0 < y) :
      radialA α (v y) * deriv v y = 2 * (1 - α) - 2 * v y * Real.coth y := by
    rw [Real.coth_eq_cosh_div_sinh]
    exact (hb y hy).2.2.1
  have houter' := houter α hα hαhalf hround hlog v hv (fun y hy =>
    ⟨(hv.differentiable (by simp)).differentiableAt, (hb y hy).1,
      (hb y hy).2.1, (hb y hy).2.2.2.1, (hb y hy).2.2.1⟩)
    (fun y hy => (hb y hy).2.2.2.2.2)
  obtain ⟨_, _, _, hK, _, _, _, _, _, _, _, _, hcoeff, _⟩ := houter'
  have hK' : 1 ≤ radialCut ε := hK
  have ha : (-3 * radialCut ε / ε) < (radialOuterCoefficients ε ℓ α v).xc := by
    change -3 * (radialCut ε) / ε < ((radialCut ε) - 1) / ε
    apply div_lt_div_of_pos_right _ hε'
    linarith only [hK']
  have hR : 0 < radialXi α (ε ^ 2 * ℓ) (radialCut ε) := (hprincipal (radialCut ε)
    ⟨(by norm_num : (1 / 2 : ℝ) ≤ 1).trans hK', by linarith only [hK']⟩).1
  have hR₁ : 0 < radialXi α (ε ^ 2 * ℓ) 1 := (hprincipal 1
    ⟨by norm_num, by linarith only [hK']⟩).1
  obtain ⟨_, _, _, δ, hδ, hmap, hphys⟩ := exists_physical_joined_collar hε' hℓ hα
    ((by norm_num : (1 / 2 : ℝ) < 1).trans_le hK') rfl ha
  have hAb := physical_clock_coefficient_bounds hα hα₁ hvo hvp
  have hAc : Continuous (fun y => radialA α (v y)) :=
    (continuous_const.sub (continuous_const.mul (hv.continuous.pow 2))).div
      (continuous_const.sub (hv.continuous.pow 2)) (fun y => (hAb y).1.ne')
  obtain ⟨ξ, hl, hr, h0, hm, hs, hd⟩ :=
    exists_normalized_physical_clock hAc (fun y => (hAb y).2.1) (fun y => (hAb y).2.2)
  refine ⟨p, hodd, hp, hroundP, hα, hαhalf, v,
    ⟨⟨hR, hR₁, hK', ha, hv, hvo, hvp, hode, ?_, δ, hδ, hmap, hphys,
      ξ, hl, hr, h0, hm, hs, hd⟩⟩⟩
  intro x hx
  obtain ⟨hP, hb, hq, hPl, _, _, hbl, _⟩ := hcoeff x hx
  exact ⟨hP, hb, hq, lt_of_lt_of_le
    (mul_pos (lt_min (by norm_num) (div_pos hℓ (by norm_num))) (pow_pos hε' _)) hPl,
    (by norm_num : (0 : ℝ) ≤ 9 / 10).trans hbl⟩

end SmallScale

/-- Conjugating a Cartesian Fourier–harmonic mode on a spherical ray gives
the shell pair with the slow frequency and the inverse physical time shift. -/
theorem IsSolidHarmonic.acousticShellPair_conjugated_ball
    {l : ℕ} {Y : Space → ℝ} (hY : IsSolidHarmonic l Y) (ν ε : ℝ)
    (d H : ℝ → ℝ) (u : ℝ → ℂ) (t : ℝ) {y : ℝ} (hy : 0 ≤ y) (w : UnitSphere) :
    acousticShellPair (ε * ν) Y
        (fun z => ballToShellModeFactor ν d H z * ((z : ℂ) ^ l * u z)) t y w =
      d y * acousticModePair ν Y u (ε * t - H y) (y • (w : Space)) := by
  have htime : acousticTimeCharacter (ε * ν) t = acousticTimeCharacter ν (ε * t) := by
    simp only [acousticTimeCharacter, Complex.ofReal_mul]
    congr 1
    ring
  rw [acousticShellPair, htime, ballToShellMode_pair, acousticModePair, hY.homogeneous,
    norm_smul, Real.norm_of_nonneg hy, mem_sphere_zero_iff_norm.mp w.property, mul_one]
  rw [show acousticTimeCharacter ν (ε * t - H y) * ((y : ℂ) ^ l * u y) =
      ((y ^ l : ℝ) : ℂ) * (acousticTimeCharacter ν (ε * t - H y) * u y) by push_cast; ring]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- A shell solution restricted to a terminal subinterval obeys the same
flux system with any pointwise equal source on that interval. -/
theorem IsComplexShellMode.restrict_source
    {a b xc : ℝ} {P : ℝ → ℝ} {D : ℂ} {V g g' F J : ℝ → ℂ}
    (h : IsComplexShellMode a xc P D V g F J) (hab : a ≤ b)
    (hg : EqOn g g' (Icc b xc)) : IsComplexShellMode b xc P D V g' F J := by
  have hs : Icc b xc ⊆ Icc a xc := Icc_subset_Icc_left hab
  refine ⟨fun x hx => (h.hasDerivWithinAt_position x (hs hx)).mono hs, ?_⟩
  intro x hx
  rw [← hg hx]
  exact (h.hasDerivWithinAt_flux x (hs hx)).mono hs

/-- A positive physical collar can be shortened so both separated source
factors vanish there. The conclusion also holds for any smooth factors
with the same vanishing neighborhoods. -/
theorem exists_closed_collar_eqOn_source
    {R δ ε ν : ℝ} {χ κ d H : ℝ → ℝ} {h g : ℝ → ℂ}
    (hδ : 0 < δ) (hh : ∀ᶠ y in 𝓝 R, h y = 0)
    (hg : ∀ᶠ y in 𝓝 R, g (χ y) = 0) :
    ∃ η ∈ Ioc 0 δ, EqOn (g ∘ χ) (ballToShellModeSource ε ν κ d H h) (Icc R (R + η)) := by
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (nhdsWithin_le_nhds (hh.and hg))
  let η := min δ (b - R)
  have hη : 0 < η := lt_min hδ (sub_pos.mpr hb)
  refine ⟨η, ⟨hη, min_le_left _ _⟩, ?_⟩
  intro y hy
  have hy' : y ∈ Icc R b := ⟨hy.1, hy.2.trans (by
    have h := min_le_right δ (b - R)
    linarith only [h])⟩
  obtain ⟨hh', hg'⟩ := hsub hy'
  simp only [Function.comp_apply, hg', ballToShellModeSource, hh', mul_zero]

/-- The physical collar determines a common solution from its seam value and
flux. The compatible shell source is identified on the entire shell image
of the collar, and uniqueness identifies both amplitudes and their radial jets. -/
theorem IsComplexShellMode.eqOn_closed_physical_collar
    {a xc R δ : ℝ} {χ P : ℝ → ℝ} {D : ℂ} {V g g' F J G Q : ℝ → ℂ}
    (hδ : 0 < δ) (hχ : ContinuousOn χ (Icc R (R + δ))) (hxc : χ R = xc)
    (hmap : MapsTo χ (Icc R (R + δ)) (Icc (χ (R + δ)) xc))
    (ha : a ≤ χ (R + δ))
    (hf : IsComplexShellMode a xc P D V g F J)
    (hG : IsComplexShellMode (χ (R + δ)) xc P D V g' G Q)
    (hP : ContinuousOn P (Icc (χ (R + δ)) xc))
    (hP₀ : ∀ x ∈ Icc (χ (R + δ)) xc, P x ≠ 0)
    (hV : ContinuousOn V (Icc (χ (R + δ)) xc))
    (hg : EqOn (g ∘ χ) (g' ∘ χ) (Icc R (R + δ)))
    (hF : F xc = G xc) (hJ : J xc = Q xc) :
    EqOn (F ∘ χ) (G ∘ χ) (Icc R (R + δ)) ∧
    EqOn (J ∘ χ) (Q ∘ χ) (Icc R (R + δ)) ∧
    ∀ x ∈ Icc (χ (R + δ)) xc,
      HasDerivWithinAt F (Q x / (P x : ℂ)) (Icc (χ (R + δ)) xc) x ∧
      HasDerivWithinAt J (g' x - D * (Q x / (P x : ℂ)) + V x * G x)
        (Icc (χ (R + δ)) xc) x := by
  have hR : R ≤ R + δ := le_add_of_nonneg_right hδ.le
  have hb : χ (R + δ) ≤ xc := (hmap (right_mem_Icc.mpr hR)).2
  have hs : EqOn g g' (Icc (χ (R + δ)) xc) := by
    intro x hx
    rw [← hxc] at hx
    obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc' hR hχ hx
    exact hg hy
  have hh := hf.restrict_source ha hs
  obtain ⟨hFG, hJQ⟩ := IsComplexShellMode.eqOn hb hh hG hP hP₀ hV hF hJ
  refine ⟨fun _ hy => hFG (hmap hy), fun _ hy => hJQ (hmap hy), ?_⟩
  intro x hx
  rw [← hFG hx, ← hJQ hx]
  exact ⟨hh.hasDerivWithinAt_position x hx, hh.hasDerivWithinAt_flux x hx⟩

section ActualMode

variable {ε ℓ α : ℝ} {v : ℝ → ℝ}

local notation "K" => radialCut ε
local notation "R" => radialXi α (ε ^ 2 * ℓ) (radialCut ε)
local notation "a" => (-3 * radialCut ε / ε)
local notation "c" => radialOuterCoefficients ε ℓ α v
local notation "A" => (fun y => radialA α (v y))
local notation "χ" => (fun y => (radialKappa α (ε ^ 2 * ℓ) y - 1) / ε)
local notation "r" => (fun y => ∫ u in (0 : ℝ)..y, (A u)⁻¹)

/-- The constructed clock and collar give the principal coefficient and signed
radial Jacobian at the physical seam without a matching hypothesis. -/
theorem PhysicalJoinedCollarData.seam_coefficients
    (data : PhysicalJoinedCollarData ε ℓ α v)
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1) :
    (c).P (c).xc = K * A R ∧ 0 < (c).P (c).xc ∧
    HasDerivAt (radialOuterCoordinate ε α (ε ^ 2 * ℓ) data.clock)
      (-(2 * (c).P (c).xc / ε)) (r R) := by
  obtain ⟨hv, hv₁⟩ := data.slope_bounds _ data.radius_pos
  have hbase := data.clock_left_inv R
  have hd := data.clock_deriv (r R)
  change HasDerivAt data.clock (A (data.clock (r R))) (r R) at hd
  rw [hbase] at hd
  exact physical_joined_seam_coefficients hε hℓ hα hα₁
    ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans data.cut_ge_one)
    rfl data.radius_pos data.unit_radius_pos hv hv₁ hbase hd

/-- At the physical seam the transported shell flux is the conjugated ball
clock derivative. The slow-time trace is the physical trace times `ε`. -/
theorem PhysicalJoinedCollarData.mode_clock_traces
    (data : PhysicalJoinedCollarData ε ℓ α v)
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    {m : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}
    (sol : PhysicalJoinedDirichletMode ε α a R K (radialOuterRadius ε ℓ α) v c m Ω l Y h g) :
    let ν := matchedBallFrequency m Ω ε
    let U := ballToShellModeSlope l ν R (radialConjugationLogRate α R / A R)
      (radialConjugationShiftRate α (v R) / A R) (sol.ballAmplitude R) (sol.ballSlope R)
    sol.shellAmplitude (c).xc = (R : ℂ) ^ l * sol.ballAmplitude R ∧
      ((-2 / ε : ℝ) : ℂ) * sol.shellFlux (c).xc = (A R : ℂ) * U ∧
      Complex.I * ((ε * ν : ℝ) : ℂ) * sol.shellAmplitude (c).xc =
        (ε : ℂ) * (Complex.I * (ν : ℂ) * ((R : ℂ) ^ l * sol.ballAmplitude R)) := by
  intro ν U
  obtain ⟨hp, _, _⟩ := data.seam_coefficients hε hℓ hα hα₁
  refine ⟨sol.matched.value_match, ?_, ?_⟩
  · rw [sol.matched.flux_match, hp]
    push_cast
    have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    have hKc : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (zero_lt_one.trans_le data.cut_ge_one).ne'
    change (-2 / (ε : ℂ)) * ((K : ℂ) * (A R : ℂ) * ((ε : ℂ) / (-2 * (K : ℂ))) * U) =
      (A R : ℂ) * U
    field_simp [hεc, hKc]
  · rw [sol.matched.value_match, Complex.ofReal_mul]
    ring

/-- At the seam the angular trace is the same real function of direction.
Its gradient in the unit sphere frame is the shell frame gradient times
the shell reference radius. -/
theorem PhysicalJoinedCollarData.mode_angular_trace
    (data : PhysicalJoinedCollarData ε ℓ α v) (hε : 0 < ε)
    {m : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}
    (sol : PhysicalJoinedDirichletMode ε α a R K (radialOuterRadius ε ℓ α) v c m Ω l Y h g)
    (θ : OuterTorus) (y : UnitSphere) :
    let Rstar := radialOuterRadius ε ℓ α
    let Fb := fun z : Space => matchedTorusPair m θ (Y z) ((R : ℂ) ^ l * sol.ballAmplitude R)
    let Fx := fun z : Space => matchedTorusPair m θ (Y z) (sol.shellAmplitude (c).xc)
    Fb = Fx ∧ outerRotationGradient 1 Fb y = Rstar • outerRotationGradient Rstar Fx y := by
  intro Rstar Fb Fx
  have hF : Fb = Fx := funext fun z =>
    congrArg (matchedTorusPair m θ (Y z)) sol.matched.value_match.symm
  refine ⟨hF, ?_⟩
  have hR : Rstar ≠ 0 :=
    (div_pos (Real.sinh_pos_iff.mpr data.unit_radius_pos) hε).ne'
  rw [hF]
  apply PiLp.ext
  intro ij
  simp only [outerRotationGradient, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul,
    scaledAngularWord, inv_one, one_mul]
  field_simp [hR]

/-- A regular Dirichlet mode for actual small-scale data glues on a genuine
physical collar. For the separated forcing generators, the two vanishing
conditions follow from their compact radial support. -/
theorem PhysicalJoinedCollarData.exists_dirichlet_mode
    (data : PhysicalJoinedCollarData ε ℓ α v)
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (m : ℤ × ℤ) (Ω : ℝ × ℝ) {l : ℕ} {Y : Space → ℝ} (hY : IsSolidHarmonic l Y)
    {h g : ℝ → ℂ} (hh : ContDiffOn ℝ ∞ h (Icc (-R) R)) (he : Function.Even h)
    (hg : ContDiffOn ℝ ∞ g (Icc a (c).xc))
    (hh₀ : ∀ᶠ y in 𝓝 R, h y = 0) (hg₀ : ∀ᶠ y in 𝓝 R, g (χ y) = 0) :
    let ν := matchedBallFrequency m Ω ε
    let d := radialConjugationAmplitude α (r R) data.clock ∘ r
    let H := radialConjugationShift α (r R) (v ∘ data.clock) ∘ r
    ∃ δ ∈ Ioc 0 data.width,
      (∀ y ∈ Icc R (R + δ), 1 / 2 < radialKappa α (ε ^ 2 * ℓ) y) ∧
      MapsTo χ (Icc R (R + δ)) (Icc a (c).xc) ∧
      EqOn (g ∘ χ) (ballToShellModeSource ε ν (radialKappa α (ε ^ 2 * ℓ)) d H
        (fun y => (A y : ℂ) * (y : ℂ) ^ l * h y)) (Icc R (R + δ)) ∧
      ∃ sol : PhysicalJoinedDirichletMode ε α a R K (radialOuterRadius ε ℓ α) v c m Ω l Y h g,
        ∀ θ : OuterTorus, ∀ w : UnitSphere,
          let left := fun y => d y * matchedTorusPair m
            (θ + outerPhaseShift (ballPhysicalTorusVelocity Ω ε) (-H y)) (Y w)
              ((y : ℂ) ^ l * sol.ballAmplitude y)
          matchedTorusPair m θ (Y w) (sol.shellAmplitude (χ R)) = left R ∧
          HasDerivWithinAt
            (fun y => if y ≤ R then left y else matchedTorusPair m θ (Y w) (sol.shellAmplitude (χ y)))
            (matchedTorusPair m θ (Y w) (ballToShellModeSlope l ν R
              (radialConjugationLogRate α R / A R) (radialConjugationShiftRate α (v R) / A R)
                (sol.ballAmplitude R) (sol.ballSlope R)))
            (Icc (-R) R ∪ Icc R (R + δ)) R := by
  intro ν d H
  let ξ := data.clock
  let rc := r R
  have hbase : ξ rc = R := data.clock_left_inv R
  have hr₀ : 0 < rc := data.clock_strictMono.lt_iff_lt.mp (by
    change ξ 0 < ξ rc
    rw [show ξ 0 = 0 from data.clock_zero, hbase]
    exact data.radius_pos)
  have hc : rc ∈ Ioo 0 (rc + 1) := ⟨hr₀, lt_add_one _⟩
  have hpos : MapsTo ξ (Ioo 0 (rc + 1)) (Ioi 0) := fun t ht =>
    (show ξ 0 = 0 from data.clock_zero) ▸ data.clock_strictMono ht.1
  have hξL : MapsTo ξ (Icc 0 rc) (Ioo (-(R + 1)) (R + 1)) := by
    intro t ht
    have h₁ := data.clock_strictMono.monotone ht.1
    have h₂ := data.clock_strictMono.monotone ht.2
    change ξ 0 ≤ ξ t at h₁
    change ξ t ≤ ξ rc at h₂
    rw [show ξ 0 = 0 from data.clock_zero] at h₁
    rw [hbase] at h₂
    exact ⟨by linarith only [h₁, data.radius_pos], lt_of_le_of_lt h₂ (lt_add_one _)⟩
  have hAb := physical_clock_coefficient_bounds hα hα₁ data.slope_odd data.slope_bounds
  have hAc : Continuous A :=
    (continuous_const.sub (continuous_const.mul (data.slope_smooth.continuous.pow 2))).div
      (continuous_const.sub (data.slope_smooth.continuous.pow 2)) (fun y => (hAb y).1.ne')
  have hi : Continuous (fun y => (A y)⁻¹) := hAc.inv₀ fun y => (hAb y).2.1.ne'
  have hr : HasDerivAt r (A R)⁻¹ R :=
    intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable _ _)
      hi.aestronglyMeasurable.stronglyMeasurableAtFilter hi.continuousAt
  have hd₀ : d R = 1 := radialConjugationAmplitude_base α rc ξ
  have hH₀ : H R = 0 := radialConjugationShift_base α rc (v ∘ ξ)
  have hd := hasDerivAt_radialConjugationAmplitude (α := α)
    data.clock_smooth.continuous.continuousOn hpos hc hc
  have hH := hasDerivAt_radialConjugationShift (α := α)
    (data.slope_smooth.continuous.comp data.clock_smooth.continuous).continuousOn hc hc
  rw [radialConjugationAmplitude_base, one_mul, show data.clock rc = R from hbase] at hd
  have hdR : HasDerivAt d (radialConjugationLogRate α R / A R) R := by
    simpa only [div_eq_mul_inv] using hd.comp R hr
  have hHR : HasDerivAt H (radialConjugationShiftRate α (v R) / A R) R := by
    simpa only [div_eq_mul_inv, Function.comp_apply, show data.clock rc = R from hbase] using hH.comp R hr
  obtain ⟨δ, hδ, hsource⟩ := @exists_closed_collar_eqOn_source
    R data.width ε ν χ (radialKappa α (ε ^ 2 * ℓ)) d H
    (fun y => (A y : ℂ) * (y : ℂ) ^ l * h y) g
    data.width_pos (hh₀.mono fun y hy => by rw [hy, mul_zero]) hg₀
  have hsub : Icc R (R + δ) ⊆ Icc R (R + data.width) :=
    Icc_subset_Icc_right (add_le_add le_rfl hδ.2)
  have hmap : MapsTo χ (Icc R (R + δ)) (Icc a (c).xc) := fun _ hy =>
    data.mapsTo_shell (hsub hy)
  have hscale : α * (ε ^ 2 * ℓ) * K < 1 := by
    have hk := radialKappa_radialXi hα (mul_pos (pow_pos hε 2) hℓ)
      (zero_lt_one.trans_le data.cut_ge_one)
    simpa only [hk] using mul_radial_kappa_lt_one hα (mul_pos (pow_pos hε 2) hℓ) data.radius_pos
  obtain ⟨sol, hseam⟩ := exists_physical_joined_dirichlet_mode
    (ξ := ξ) (rc := rc) (d := d) (H := H) (outer := Icc R (R + δ)) m Ω hY
    hε hℓ hα hα₁ hscale ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans data.cut_ge_one)
    data.unit_radius_pos hbase hc (by linarith only [data.radius_pos])
    data.slope_smooth data.slope_odd data.slope_bounds data.clock_smooth data.clock_zero
    hpos hξL (fun y _ => (hAb y).1.ne') (fun y _ => (hAb y).2.1.ne')
    (fun t _ => (hAb (ξ t)).1.ne') (fun t _ => data.clock_deriv t)
    (fun t ht => data.slope_equation (ξ t) (hpos ht))
    data.shell_lt data.shell_coefficients
    (by simpa only [hbase] using hh) he hg (by simpa only [hbase] using hd₀)
    (by simpa only [hbase] using hH₀)
    (by simpa only [hbase] using hdR.hasDerivWithinAt (s := Icc (-R) R))
    (by simpa only [hbase] using hHR.hasDerivWithinAt (s := Icc (-R) R))
    (fun y hy => by
      change ξ rc ≤ y
      rw [hbase]
      exact hy.1) hmap hmap hsource
  have heq (θ : OuterTorus) (w : UnitSphere) (y : ℝ) (z : ℂ) :=
    matchedTorusPair_ballToShell m Ω hε.ne' θ (Y w) d H y z
  revert sol hseam
  rw [hbase]
  intro sol hseam
  refine ⟨δ, hδ, fun y hy => data.physical y (hsub hy), hmap, hsource, sol, ?_⟩
  intro θ w
  obtain ⟨hval, hder⟩ := hseam θ w
  refine ⟨hval.trans (heq θ w R _), ?_⟩
  have hconj (y : ℝ) :
      (if y ≤ R then d y * matchedTorusPair m
        (θ + outerPhaseShift (ballPhysicalTorusVelocity Ω ε) (-H y)) (Y w)
          ((y : ℂ) ^ l * sol.ballAmplitude y)
        else matchedTorusPair m θ (Y w) (sol.shellAmplitude (χ y))) =
      matchedTorusPair m θ (Y w) (if y ≤ R then
        ballToShellModeFactor ν d H y * ((y : ℂ) ^ l * sol.ballAmplitude y)
        else sol.shellAmplitude (χ y)) := by
    by_cases hy : y ≤ R
    · simpa only [hy, ite_true] using (heq θ w y ((y : ℂ) ^ l * sol.ballAmplitude y)).symm
    · simp only [hy, ite_false]
  exact hder.congr (fun y _ => hconj y) (hconj R)

/-- On a positive collar, the homogeneous Cauchy continuation from the
conjugated ball traces agrees with the Dirichlet solution and its flux. -/
theorem PhysicalJoinedCollarData.exists_overlap_continuation
    (data : PhysicalJoinedCollarData ε ℓ α v)
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α)
    {m : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}
    (sol : PhysicalJoinedDirichletMode ε α a R K (radialOuterRadius ε ℓ α) v c m Ω l Y h g)
    {δ : ℝ} (hδ : δ ∈ Ioc 0 data.width)
    (hg : ∀ y ∈ Icc R (R + δ), g (χ y) = 0) :
    let ν := matchedBallFrequency m Ω ε
    let D := shellFourierDrift ε ν (c).k (c).B
    let V := shellFourierPotential l (radialOuterRadius ε ℓ α) (c).b (c).q
    let x₀ := χ (R + δ)
    ∃ W Q, IsMatchedShellMode l ν R (radialConjugationLogRate α R / A R)
        (radialConjugationShiftRate α (v R) / A R) ε K x₀ (c).xc (c).P D V
        0 sol.ballAmplitude sol.ballSlope W Q ∧
      EqOn (sol.shellAmplitude ∘ χ) (W ∘ χ) (Icc R (R + δ)) ∧
      EqOn (sol.shellFlux ∘ χ) (Q ∘ χ) (Icc R (R + δ)) ∧
      ∀ x ∈ Icc x₀ (c).xc,
        HasDerivWithinAt sol.shellAmplitude (Q x / ((c).P x : ℂ)) (Icc x₀ (c).xc) x ∧
        HasDerivWithinAt sol.shellFlux (-D * (Q x / ((c).P x : ℂ)) + V x * W x)
          (Icc x₀ (c).xc) x := by
  intro ν D V x₀
  have hK : 1 / 2 < K := (by norm_num : (1 / 2 : ℝ) < 1).trans_le data.cut_ge_one
  obtain ⟨hxc, _, hanti, _⟩ := exists_physical_joined_collar hε hℓ hα hK rfl data.shell_lt
  have hδ' : R ≤ R + δ := le_add_of_nonneg_right hδ.1.le
  have hsub : Icc R (R + δ) ⊆ Icc R (R + data.width) :=
    Icc_subset_Icc_right (add_le_add le_rfl hδ.2)
  have hx₀ : x₀ ∈ Icc a (c).xc := data.mapsTo_shell (hsub ⟨hδ', le_rfl⟩)
  have hmap : MapsTo χ (Icc R (R + δ)) (Icc x₀ (c).xc) := fun y hy =>
    ⟨hanti.antitone hy.2, (data.mapsTo_shell (hsub hy)).2⟩
  have hχ : ContinuousOn χ (Icc R (R + δ)) := fun y _ =>
    (hasDerivAt_shell_abscissa α (ε ^ 2 * ℓ) ε y).continuousAt.continuousWithinAt
  have hc (x : ℝ) (hx : x ∈ Icc x₀ (c).xc) :=
    data.shell_coefficients x ⟨hx₀.1.trans hx.1, hx.2⟩
  have hP : ContinuousOn (c).P (Icc x₀ (c).xc) := fun x hx =>
    (hc x hx).1.continuousAt.continuousWithinAt
  have hP₀ (x : ℝ) (hx : x ∈ Icc x₀ (c).xc) : (c).P x ≠ 0 := (hc x hx).2.2.2.1.ne'
  have hbc : ContinuousOn (c).b (Icc x₀ (c).xc) := fun x hx =>
    (hc x hx).2.1.continuousAt.continuousWithinAt
  have hqc : ContinuousOn (c).q (Icc x₀ (c).xc) := fun x hx =>
    (hc x hx).2.2.1.continuousAt.continuousWithinAt
  have hV : ContinuousOn V (Icc x₀ (c).xc) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((((hbc.mul continuousOn_const).mul continuousOn_const).div_const _).add hqc)
  obtain ⟨W, Q, hw⟩ := exists_matchedShellMode (l := l) (ν := ν) (ε := ε) hx₀.2
    hP hP₀ hV (g := 0) continuousOn_const sol.ballAmplitude sol.ballSlope
  have heq := IsComplexShellMode.eqOn_closed_physical_collar hδ.1 hχ hxc hmap hx₀.1
    sol.matched.shell hw.shell hP hP₀ hV (fun y hy => hg y hy)
    (sol.matched.value_match.trans hw.value_match.symm)
    (sol.matched.flux_match.trans hw.flux_match.symm)
  refine ⟨W, Q, hw, heq.1, heq.2.1, fun x hx => ⟨(heq.2.2 x hx).1, ?_⟩⟩
  simpa only [Pi.zero_apply, zero_sub, neg_mul] using (heq.2.2 x hx).2

end ActualMode

/-- Pulling a shell mode back across the physical collar gives the normalized
ball system. The signed flux rescaling supplies the clock velocity, and the
angular and zeroth-order terms use the physical coefficient identities. -/
theorem IsComplexShellMode.physical_collar_clock_equations
    {ε ℓ α a ν t : ℝ} {l : ℕ} {v ξ : ℝ → ℝ} {g F J : ℝ → ℂ} {S : Set ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hξ : 0 < ξ t) (hξ₁ : 0 < radialXi α (ε ^ 2 * ℓ) 1)
    (hv : 0 < v (ξ t)) (hv₁ : v (ξ t) < 1 - α)
    (hphysical : 1 / 2 ≤ radialKappa α (ε ^ 2 * ℓ) (ξ t))
    (hclock : HasDerivAt ξ (radialA α (v (ξ t))) t) (ht : t ∈ S) :
    let c := radialOuterCoefficients ε ℓ α v
    let X := radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ
    let b := localizedBallCoefficients α ξ (fun u => radialA α (v (ξ u)))
    let W := F ∘ X
    let Q := fun s => ((-2 / ε : ℝ) : ℂ) * J (X s)
    MapsTo X S (Icc a c.xc) →
    IsComplexShellMode a c.xc c.P (shellFourierDrift ε ν c.k c.B)
      (shellFourierPotential l (radialOuterRadius ε ℓ α) c.b c.q) g F J →
    HasDerivWithinAt W (Q t) S t ∧
    HasDerivWithinAt Q
      (((4 * c.P (X t) / ε ^ 2 : ℝ) : ℂ) * g (X t) -
        (2 * (b.B : ℂ) - 2 * (b.s : ℂ) * Complex.I * (ν : ℂ)) * Q t +
        (((l : ℝ) * (l + 1) * b.C t + b.Q t : ℝ) : ℂ) * W t) S t := by
  intro c X b W Q hmap hs
  obtain ⟨_, hp, hP, _, _⟩ :=
    radial_outer_physical_coefficients hε hℓ hα hα₁ hξ hξ₁ hv hv₁ hphysical
  change c.P (X t) = radialKappa α (ε ^ 2 * ℓ) (ξ t) * radialA α (v (ξ t)) at hp
  change 0 < c.P (X t) at hP
  have hX : HasDerivWithinAt X (-(2 * c.P (X t) / ε)) S t := by
    rw [hp]
    exact (hasDerivAt_radialOuterCoordinate hclock).hasDerivWithinAt
  have hPc : (c.P (X t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP.ne'
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  refine ⟨((hs.hasDerivWithinAt_position _ (hmap ht)).scomp t hX hmap).congr_deriv ?_, ?_⟩
  · simp only [Q, Complex.real_smul]
    push_cast
    field_simp [hPc, hεc]
  have hV := outerFourierPotential_eq_scaled_ball l hε hℓ hα hα₁ hξ hξ₁ hv hv₁ hphysical
  change outerFourierPotential l (radialOuterRadius ε ℓ α) c (X t) =
    ε ^ 2 / (4 * c.P (X t)) * ((l : ℝ) * (l + 1) * b.C t + b.Q t) at hV
  have hD : c.k = b.s ∧ c.B = b.B := ⟨rfl, rfl⟩
  refine (((hs.hasDerivWithinAt_flux _ (hmap ht)).scomp t hX hmap).const_mul
    ((-2 / ε : ℝ) : ℂ)).congr_deriv ?_
  rw [shellFourierPotential_radialOuterCoefficients, hV, shellFourierDrift, hD.1, hD.2]
  simp only [Q, W, Function.comp_apply, Complex.real_smul]
  push_cast
  field_simp [hPc, hεc]
  ring

end NLW
