module

public import NLW.Radial.JoinedLinearBallActual

import NLW.Radial.Bounds
import NLW.Radial.Field
import NLW.Radial.JetBox
import NLW.Radial.CutScale
import NLW.Radial.Principal
import NLW.Radial.ScaleLimit
import NLW.Radial.BallRadialCutoff
import NLW.Radial.BasicBCloseConnectClock
import NLW.Radial.JoinedPhysicalBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The strip of the radial test on the ball

(5.17) (the cutoff of the multiplier `a₁`, which is `φ₁` in the paper). The radial test on the ball
is supported in the clock strip `r - r_c > -2 (log ε⁻¹)²`. On this strip the hyperbolic radius
differs from the radius of the interface by at most `1/100`, for all small `ε`, because the
coefficient `A_b` is at most `24 ε² ℓ K` on the last unit of radius. -/

public section

open Filter Set Topology
open scoped ContDiff

namespace NLW

private theorem eventually_strip_small (ℓ : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 24 * (ε ^ 2 * ℓ * radialCut ε) * (2 * Real.log ε⁻¹ ^ 2) < 1 / 100 := by
  have h₁ := tendsto_log_mul_rpow_nhdsGT_zero (show (0 : ℝ) < 1 / 2 by norm_num)
  have h₂ : Tendsto (fun ε : ℝ => 48 * ℓ * ((ε * radialCut ε) *
      (Real.log ε * ε ^ (1 / 2 : ℝ)) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using
      ((tendsto_mul_radialCut_zero.mul (h₁.pow 2)).const_mul (48 * ℓ))
  filter_upwards [self_mem_nhdsWithin, h₂.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num))]
    with ε hε h
  have hε : 0 < ε := hε
  have hsq : (ε ^ (1 / 2 : ℝ)) ^ 2 = ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    norm_num
  calc
    _ = 48 * ℓ * ((ε * radialCut ε) * (Real.log ε * ε ^ (1 / 2 : ℝ)) ^ 2) := by
      rw [mul_pow, hsq, Real.log_inv]
      ring
    _ < _ := h

private theorem radialXi_unit {α L K : ℝ} (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) :
    radialXi α L (Real.exp 2 * K) = radialXi α L K - 1 := by
  have hcoord : radialKappa α L (radialXi α L K - 1) = Real.exp 2 * K := by
    calc
      _ = Real.exp 2 * radialKappa α L (radialXi α L K) := by
        rw [radialKappa, radialKappa, show -2 * (radialXi α L K - 1) =
          2 + -2 * radialXi α L K by ring, Real.exp_add, mul_div_assoc]
      _ = _ := by rw [radialKappa_radialXi hα hL hK]
  rw [← hcoord, radialXi_radialKappa hα hL]

namespace JoinedParams

/-- The coefficient on the last unit of radius of the ball. -/
private theorem eventually_coefficient_le {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α ≤ q.ε ^ 5 / 100 →
      |1 / q.α - q.ε ^ 2 * q.ℓ * Real.exp (1 / q.ε)| ≤ 1 / 2 →
      ∀ y : ℝ, radialXi q.α (q.ε ^ 2 * q.ℓ) (radialCut q.ε) - 1 ≤ y →
        radialA q.α (q.v y) ≤ 24 * (q.ε ^ 2 * q.ℓ * radialCut q.ε) := by
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
    tendsto_radialCut_atTop.eventually_ge_atTop 1, eventually_radial_principal hℓ (zero_lt_one' ℝ)]
    with ε hε hε₂ hK hprincipal
  intro q hqε hqℓ hαsmall hround y hy
  subst hqε hqℓ
  have hε : 0 < q.ε := hε
  have hε₁ : q.ε ≤ 1 := hε₂.2.le.trans (by norm_num)
  have hα := q.alpha_pos
  have hε5 : q.ε ^ 5 ≤ 1 := pow_le_one₀ hε.le hε₁
  have hαhalf : q.α < 1 / 2 := by linarith only [hαsmall, hε5]
  have hv := q.slope
  set L := q.ε ^ 2 * q.ℓ with hLdef
  set K := radialCut q.ε with hKdef
  have hL : 0 < L := mul_pos (pow_pos hε _) hℓ
  have hKpos : 0 < K := radialCut_pos hε
  have hlog := abs_log_rounded_radial_scale_sub_inv_le hα hαhalf hL hround
  have hκpos : 0 < Real.exp 2 * K := mul_pos (Real.exp_pos _) hKpos
  have hκmem : Real.exp 2 * K ∈ Icc (1 : ℝ) (8 * radialCut q.ε) :=
    ⟨one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) hK,
      mul_le_mul_of_nonneg_right exp_two_le_eight hKpos.le⟩
  have hp := hprincipal q.α hα hαhalf hround hlog q.v hv.equation hv.compare _ hκmem
  dsimp only at hp
  rw [radialXi_unit hα hL hKpos] at hp
  set R := radialXi q.α L K
  have hR₁ : 0 < R - 1 := hp.1
  have hS := hp.2.2.2.1
  have hP := hp.2.2.2.2.2.2.2
  have hk' : radialKappa q.α L (R - 1) = Real.exp 2 * K := by
    rw [← radialXi_unit hα hL hKpos, radialKappa_radialXi hα hL hκpos]
  have hvm := hv.bounds (R - 1) hR₁
  have hkR : q.α * (Real.exp 2 * K) * radialRatio q.α L q.v (R - 1) = 1 - q.v (R - 1) := by
    change q.α * (Real.exp 2 * K) *
      ((1 - q.v (R - 1)) / (q.α * radialKappa q.α L (R - 1))) = _
    rw [hk', mul_div_cancel₀ _ (mul_pos hα hκpos).ne']
  rw [radialP_eq_mul_coefficient hα hκpos hS
    (hkR.symm ▸ sub_lt_self 1 hvm.1) (by rw [hkR, sub_sub_cancel])] at hP
  have hA₁ : radialA q.α (q.v (R - 1)) ≤ 3 * L * (Real.exp 2 * K) := by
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

/-- (5.17) (the cutoff of the multiplier `a₁`, which is `φ₁` in the paper). For all small `ε`,
depending on the scale `ℓ` only, and every actual radial clock, the hyperbolic radius on the strip
`r - r_c ≥ -2 (log ε⁻¹)²` is at least the radius of the interface minus `1/100`. The assumptions on
the parameters are the scale `ℓ`, `α ≤ ε⁵ / 100` and `|1/α - ε² ℓ e^{1/ε}| ≤ 1/2`. -/
theorem eventually_smallBall_strip_le {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α ≤ q.ε ^ 5 / 100 →
      |1 / q.α - q.ε ^ 2 * q.ℓ * Real.exp (1 / q.ε)| ≤ 1 / 2 →
      ∀ {a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ}, IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc →
        ∀ r ∈ Ioc 0 rc, -2 * Real.log q.ε⁻¹ ^ 2 ≤ r - rc → ξ rc - ξ r ≤ 1 / 100 := by
  filter_upwards [eventually_coefficient_le hℓ, eventually_strip_small ℓ] with ε hcoef hsmall
  intro q hqε hqℓ hα hround a₀ Cρ rc ξ ϱ H r hr hr'
  have hA := hcoef q hqε hqℓ hα hround
  rw [← H.seam] at hA
  have h₁ := (H.strip r hr hr').2.1
  have hc : Continuous ξ := H.smooth.continuous
  have hbound := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc r rc)
    (f := ξ) (C := 24 * (q.ε ^ 2 * q.ℓ * radialCut q.ε)) hc.continuousOn
    (fun t _ => (H.hasDerivAt t).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      rw [(H.hasDerivAt t).deriv]
      exact hA _ (by linarith only [h₁, H.strictMono.monotone ht.1.le]))
    r (left_mem_Icc.2 hr.2) rc (right_mem_Icc.2 hr.2) hr.2
  have hpos : 0 ≤ 24 * (q.ε ^ 2 * q.ℓ * radialCut q.ε) := by
    have := radialCut_pos q.eps_pos
    have := q.ell_pos
    positivity
  refine hbound.trans ((mul_le_mul_of_nonneg_left (show rc - r ≤ 2 * Real.log q.ε⁻¹ ^ 2 by
    linarith only [hr']) hpos).trans ?_)
  rw [hqε, hqℓ]
  exact hsmall.le

end JoinedParams

end NLW
