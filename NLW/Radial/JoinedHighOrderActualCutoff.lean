module

public import NLW.Radial.JoinedHighOrderActualJets
public import NLW.Radial.CutScale
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The actual cutoff of the commuted fields

Section 5.5. The cutoff `θ` is one for `-K ≤ κ ≤ 0.65 K`, is supported in `-2 K ≤ κ ≤ 0.8 K`, takes
values in `[0, 1]` and has derivatives of order `j` in `x` bounded by `C_j (ε / K)^j`.
-/

public section

open scoped ContDiff

namespace NLW

/-- The profile of the cutoff in the variable `κ / K`. -/
@[expose] noncomputable def joinedThetaProfile (t : ℝ) : ℝ :=
  Real.smoothTransition (1 * t + 2) * Real.smoothTransition (-(20 / 3) * t + 16 / 3)

/-- The cutoff `θ` in the variable `x`. -/
@[expose] noncomputable def joinedOuterTheta (ε x : ℝ) : ℝ :=
  joinedThetaProfile (ε / radialCut ε * x + 1 / radialCut ε)

theorem contDiff_joinedThetaProfile : ContDiff ℝ ∞ joinedThetaProfile :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const))

theorem contDiff_joinedOuterTheta (ε : ℝ) : ContDiff ℝ ∞ (joinedOuterTheta ε) :=
  contDiff_joinedThetaProfile.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

theorem joinedOuterTheta_nonneg (ε x : ℝ) : 0 ≤ joinedOuterTheta ε x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem joinedOuterTheta_le_one (ε x : ℝ) : joinedOuterTheta ε x ≤ 1 :=
  (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)

private theorem theta_arg {ε : ℝ} (x : ℝ) :
    ε / radialCut ε * x + 1 / radialCut ε = (1 + ε * x) / radialCut ε := by
  ring

/-- The cutoff is one for `-K ≤ κ ≤ 0.65 K`. -/
theorem joinedOuterTheta_eq_one {ε x : ℝ} (hK : 0 < radialCut ε)
    (h₁ : -radialCut ε ≤ 1 + ε * x) (h₂ : 1 + ε * x ≤ 13 / 20 * radialCut ε) :
    joinedOuterTheta ε x = 1 := by
  have h₃ : -1 ≤ (1 + ε * x) / radialCut ε := (le_div_iff₀ hK).2 (by linarith)
  have h₄ : (1 + ε * x) / radialCut ε ≤ 13 / 20 := (div_le_iff₀ hK).2 h₂
  rw [joinedOuterTheta, theta_arg, joinedThetaProfile,
    Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- The cutoff vanishes for `κ ≤ -2 K` and for `κ ≥ 0.8 K`. -/
theorem joinedOuterTheta_eq_zero {ε x : ℝ} (hK : 0 < radialCut ε)
    (h : 1 + ε * x ≤ -2 * radialCut ε ∨ 4 / 5 * radialCut ε ≤ 1 + ε * x) :
    joinedOuterTheta ε x = 0 := by
  rw [joinedOuterTheta, theta_arg, joinedThetaProfile]
  rcases h with h | h
  · have h₃ : (1 + ε * x) / radialCut ε ≤ -2 := (div_le_iff₀ hK).2 h
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · have h₃ : 4 / 5 ≤ (1 + ε * x) / radialCut ε := (le_div_iff₀ hK).2 h
    rw [Real.smoothTransition.zero_of_nonpos (x := -(20 / 3) * _ + 16 / 3) (by linarith), mul_zero]

/-- The derivatives of order `j` of the cutoff are at most `C_j (ε / K)^j`. -/
theorem exists_iteratedDeriv_joinedOuterTheta_le (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ ε : ℝ, 0 ≤ ε → 0 < radialCut ε → ∀ x, ∀ i ≤ m,
      |iteratedDeriv i (joinedOuterTheta ε) x| ≤ D * (ε / radialCut ε) ^ i := by
  obtain ⟨D, hD₁, hD⟩ := exists_smoothTransition_affine_jetLe m
  refine ⟨2 ^ m * ((7 ^ m * D) * (7 ^ m * D)), ?_, fun ε hε hK x i hi => ?_⟩
  · have h₂ : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have h₇ : (1 : ℝ) ≤ 7 ^ m * D := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hD₁
    exact one_le_mul_of_one_le_of_one_le h₂ (one_le_mul_of_one_le_of_one_le h₇ h₇)
  have h := (hD 1 2 (ε / radialCut ε * x + 1 / radialCut ε) 7 (by norm_num) (by norm_num)).mul
    (hD (-(20 / 3)) (16 / 3) (ε / radialCut ε * x + 1 / radialCut ε) 7 (by
      rw [abs_neg, abs_of_pos (by norm_num)]
      norm_num) (by norm_num))
  have h₁ : iteratedDeriv i (joinedOuterTheta ε) x = (ε / radialCut ε) ^ i *
      iteratedDeriv i joinedThetaProfile (ε / radialCut ε * x + 1 / radialCut ε) :=
    iteratedDeriv_comp_affine contDiff_joinedThetaProfile _ _ x i
  rw [h₁, abs_mul, abs_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right (h.le i hi) (by positivity)

end NLW
