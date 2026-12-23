module

public import NLW.Radial.PrincipalSmallBallCommutator

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The symmetry of the average over hyperbolic balls

Lemma B.1(iv) (the averages on the ball). The average over hyperbolic balls is symmetric for the
hyperbolic volume. Its commutator with a multiplier which is Lipschitz relative to a weight gains
the width of the average. -/

public section

open MeasureTheory Metric Set
open scoped ContDiff

namespace NLW

theorem integrable_smallBoostKernel {τ : ℝ} (hτ : τ ≠ 0) (x : Space) {P : Space → ℝ}
    (hP : Continuous P) : Integrable (fun y => smallBoostKernel τ x y * P y) hyperbolicChartVolume := by
  have hK : Continuous fun y => smallBoostKernel τ x y :=
    Continuous.comp (g := fun p : Space × Space => smallBoostKernel τ p.1 p.2)
      (f := fun y => (x, y)) (contDiff_smallBoostKernel τ).continuous (by fun_prop)
  refine (hK.mul hP).integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (isCompact_hyperbolicChartClosedBall x |τ|) fun y hy => ?_)
  change hyperbolicChartDist y x ≤ |τ|
  rw [hyperbolicChartDist_comm]
  exact dist_le_of_smallBoostKernel_ne_zero hτ fun h => hy (by
    change smallBoostKernel τ x y * P y = 0
    rw [h, zero_mul])

/-- For `τ ≠ 0` the average is symmetric for the hyperbolic volume on continuous functions, one of
them of compact support. -/
theorem integral_mul_smallBoostMean {τ : ℝ} (hτ : τ ≠ 0) {u φ : Space → ℝ} (hu : Continuous u)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∫ x, u x * smallBoostMean τ φ x ∂hyperbolicChartVolume =
      ∫ y, φ y * smallBoostMean τ u y ∂hyperbolicChartVolume := by
  have hF : Continuous fun p : Space × Space => φ p.1 * (smallBoostKernel τ p.1 p.2 * u p.2) :=
    (hφ.comp continuous_fst).mul ((contDiff_smallBoostKernel τ).continuous.mul (hu.comp continuous_snd))
  have hi : Integrable (fun p : Space × Space => φ p.1 * (smallBoostKernel τ p.1 p.2 * u p.2))
      (hyperbolicChartVolume.prod hyperbolicChartVolume) := by
    refine hF.integrable_of_hasCompactSupport (hasCompactSupport_of_dist hc (r := |τ|)
      (fun p hp => ?_) fun p hp => ?_)
    · rw [image_eq_zero_of_notMem_tsupport hp, zero_mul]
    · refine dist_le_of_smallBoostKernel_ne_zero hτ fun h => hp ?_
      rw [h, zero_mul, mul_zero]
  have hs := integral_integral_swap (f := fun y x => φ y * (smallBoostKernel τ y x * u x)) hi
  refine Eq.trans ?_ (hs.symm.trans ?_)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [smallBoostMean_eq hτ, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
      dsimp only
      rw [smallBoostKernel_comm τ x y]
      ring)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [smallBoostMean_eq hτ, ← integral_const_mul]

theorem smallBoostMean_nonneg (τ : ℝ) {P : Space → ℝ} (hP : ∀ x, 0 ≤ P x) (x : Space) :
    0 ≤ smallBoostMean τ P x := integral_nonneg fun _ => hP _

variable {ρ W : Space → ℝ} {M : ℝ}

private theorem boost_le {τ : ℝ} (hτ : τ ≠ 0) {x y : Space} (h : smallBoostKernel τ x y ≠ 0) :
    ‖joinedHyperboloidBoost x y‖ ≤ |τ| :=
  (not_le.1 fun h₂ => h (smallBoostKernel_eq_zero hτ h₂)).le

/-- The commutator of the average with `W` gains the width. -/
private theorem abs_commutator_le (hW : SmallBallTest ρ W M) (hM : 0 ≤ M) (hρ : ∀ x, 0 ≤ ρ x)
    {τ : ℝ} (hτ : τ ≠ 0) (hτ₁ : |τ| ≤ 1) {P : Space → ℝ} (hP : Continuous P) (x : Space) :
    |smallBoostMean τ (fun y => W y * P y) x - W x * smallBoostMean τ P x| ≤
      M * |τ| * (ρ x * smallBoostMean τ (fun y => |P y|) x) := by
  have hi₁ : Integrable (fun y => smallBoostKernel τ x y * (W y * P y)) hyperbolicChartVolume :=
    integrable_smallBoostKernel hτ x (hW.continuous.mul hP)
  rw [smallBoostMean_eq hτ, smallBoostMean_eq hτ, smallBoostMean_eq hτ, ← mul_assoc,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_sub hi₁ ((integrable_smallBoostKernel hτ x hP).const_mul _)]
  change ‖(∫ _, _ ∂hyperbolicChartVolume : ℝ)‖ ≤ _
  refine norm_integral_le_of_norm_le ((integrable_smallBoostKernel hτ x hP.abs).const_mul _)
    (Filter.Eventually.of_forall fun y => ?_)
  have hK := smallBoostKernel_nonneg τ x y
  have h₁ : smallBoostKernel τ x y * (W y * P y) - W x * (smallBoostKernel τ x y * P y) =
      smallBoostKernel τ x y * (W y - W x) * P y := by ring
  rw [h₁, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hK]
  by_cases h : smallBoostKernel τ x y = 0
  · rw [h]
    simp
  · have hd := boost_le hτ h
    have hl : |W y - W x| ≤ M * |τ| * ρ x := (hW.lipschitz x y (hd.trans hτ₁)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hM) (hρ x))
    calc
      _ ≤ smallBoostKernel τ x y * (M * |τ| * ρ x) * |P y| := by gcongr
      _ = _ := by ring

/-- Lemma B.1(iv): the average of a continuous function `φ` of compact support is moved to the
continuous factor `P` through the multiplier `W`, which is bounded and Lipschitz relative to the
continuous weight `ρ ≥ 0`. The error gains the width, for `0 < |τ| ≤ 1`. -/
theorem abs_zero_commutator_le (hW : SmallBallTest ρ W M) (hM : 0 ≤ M) (hρc : Continuous ρ)
    (hρ : ∀ x, 0 ≤ ρ x) {τ : ℝ} (hτ : τ ≠ 0) (hτ₁ : |τ| ≤ 1) {P φ : Space → ℝ} (hP : Continuous P)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    |(∫ x, W x * P x * smallBoostMean τ φ x ∂hyperbolicChartVolume) -
        ∫ x, φ x * (W x * smallBoostMean τ P x) ∂hyperbolicChartVolume| ≤
      M * |τ| * ∫ x, |φ x| * (ρ x * smallBoostMean τ (fun y => |P y|) x) ∂hyperbolicChartVolume := by
  have hWP : Continuous fun y => W y * P y := hW.continuous.mul hP
  have hi₁ : Integrable (fun x => φ x * smallBoostMean τ (fun y => W y * P y) x)
      hyperbolicChartVolume :=
    (hφ.mul (continuous_smallBoostMean τ hWP)).integrable_of_hasCompactSupport hc.mul_right
  have hi₂ : Integrable (fun x => φ x * (W x * smallBoostMean τ P x)) hyperbolicChartVolume :=
    (hφ.mul (hW.continuous.mul (continuous_smallBoostMean τ hP))).integrable_of_hasCompactSupport
      hc.mul_right
  have hcabs : HasCompactSupport fun x => |φ x| := hc.comp_left abs_zero
  have hi₃ : Integrable (fun x => |φ x| * (ρ x * smallBoostMean τ (fun y => |P y|) x))
      hyperbolicChartVolume := (hφ.abs.mul (hρc.mul (continuous_smallBoostMean τ
        hP.abs))).integrable_of_hasCompactSupport hcabs.mul_right
  rw [integral_mul_smallBoostMean hτ hWP hφ hc, ← integral_sub hi₁ hi₂, ← integral_const_mul]
  change ‖(∫ _, _ ∂hyperbolicChartVolume : ℝ)‖ ≤ _
  refine norm_integral_le_of_norm_le (hi₃.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
  rw [← mul_sub, Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_left (abs_commutator_le hW hM hρ hτ hτ₁ hP x)
    (abs_nonneg _)).trans_eq (by ring)

/-- The pairing of `W P` with the average of a continuous function `φ` of compact support, for
`0 < |τ| ≤ 1`, a continuous `P` and a multiplier `W` relative to the continuous weight `ρ ≥ 0`. -/
theorem abs_integral_mul_smallBoostMean_le (hW : SmallBallTest ρ W M) (hM : 0 ≤ M)
    (hρc : Continuous ρ) (hρ : ∀ x, 0 ≤ ρ x) {τ : ℝ} (hτ : τ ≠ 0) (hτ₁ : |τ| ≤ 1) {P φ : Space → ℝ}
    (hP : Continuous P) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    |∫ x, W x * P x * smallBoostMean τ φ x ∂hyperbolicChartVolume| ≤
      2 * M * ∫ x, |φ x| * (ρ x * smallBoostMean τ (fun y => |P y|) x) ∂hyperbolicChartVolume := by
  have hWP : Continuous fun y => W y * P y := hW.continuous.mul hP
  have hcabs : HasCompactSupport fun x => |φ x| := hc.comp_left abs_zero
  have hi₃ : Integrable (fun x => |φ x| * (ρ x * smallBoostMean τ (fun y => |P y|) x))
      hyperbolicChartVolume := (hφ.abs.mul (hρc.mul (continuous_smallBoostMean τ
        hP.abs))).integrable_of_hasCompactSupport hcabs.mul_right
  have hpoint (x : Space) : |smallBoostMean τ P x| ≤ smallBoostMean τ (fun y => |P y|) x :=
    norm_integral_le_integral_norm (fun w : closedBall (0 : Space) 1 =>
      P (joinedHyperboloidBoost (τ • (w : Space)) (-x)))
  rw [integral_mul_smallBoostMean hτ hWP hφ hc, ← integral_const_mul]
  change ‖(∫ _, _ ∂hyperbolicChartVolume : ℝ)‖ ≤ _
  refine norm_integral_le_of_norm_le (hi₃.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hB := smallBoostMean_nonneg τ (fun y => abs_nonneg (P y)) x
  have h₁ := abs_commutator_le hW hM hρ hτ hτ₁ hP x
  have h₂ : |W x * smallBoostMean τ P x| ≤ M * (ρ x * smallBoostMean τ (fun y => |P y|) x) := by
    rw [abs_mul, ← mul_assoc]
    exact mul_le_mul (hW.bound x) (hpoint x) (abs_nonneg _) (mul_nonneg hM (hρ x))
  have h₃ : M * |τ| * (ρ x * smallBoostMean τ (fun y => |P y|) x) ≤
      M * (ρ x * smallBoostMean τ (fun y => |P y|) x) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM hτ₁) (mul_nonneg (hρ x) hB)
  have h₄ := abs_sub_abs_le_abs_sub (smallBoostMean τ (fun y => W y * P y) x)
    (W x * smallBoostMean τ P x)
  exact (mul_le_mul_of_nonneg_left (show |smallBoostMean τ (fun y => W y * P y) x| ≤
    2 * M * (ρ x * smallBoostMean τ (fun y => |P y|) x) by linarith) (abs_nonneg _)).trans_eq (by ring)

end NLW
