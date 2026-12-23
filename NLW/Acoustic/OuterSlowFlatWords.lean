module

public import NLW.Acoustic.OuterSlowFlatMatrix
public import NLW.Acoustic.BaseFamilyOuterPrefixSource
import all NLW.Acoustic.FiniteClock
import all NLW.Acoustic.BaseFamilyOuterPrefixScaling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Words of the matrices over a flat graph

(6.9) (Section 6.3) on the slow disks. The matrices over a flat graph are affine in the two numbers
`A` and `c`. This file defines the coefficients of `A` and `c` and bounds them. So a nonempty word
of a matrix is the word of `A` or of `c` times a fixed matrix, as used in `OuterSlowCoefEntry`. The
matrices multiplying `A` in the fluxes have size `ε³`, and the unbounded constant entries, `ε⁻¹` in
the clock flux, `-(2 ε)⁻¹` in the rotation fluxes and `(2 ε)⁻¹` in the equation of the potential,
are not differentiated.
-/

public section

open Matrix Set
open scoped BigOperators

namespace NLW

local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "L'" => ShiftedAcousticTangentialLetter

/-- The coefficient of `A` in the time matrix. -/
@[expose] def outerSlowMassSlope (ε : ℝ) : Mat := Matrix.diagonal ![0, 1, -ε ^ 4, 0, 0, 0]

/-- The coefficient of `A` in the clock flux. -/
@[expose] noncomputable def outerSlowFluxSlope (ε : ℝ) : Fin 4 → Mat :=
  ![!![0, 0, 0, 0, 0, 0;
       0, -(ε ^ 3 / 2), ε ^ 5 / 2, 0, 0, 0;
       0, ε ^ 5 / 2, -(ε ^ 7 / 2), 0, 0, 0;
       0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0], 0, 0, 0]

/-- The coefficient of `c` in the reaction. -/
@[expose] def outerSlowReactionSlope (ε : ℝ) : Mat :=
  !![0, 0, 0, 0, 0, 0;
     0, -1, ε ^ 2, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0]

theorem outerSlowMassMatrix_eq (ε A : ℝ) :
    outerSlowMassMatrix ε A = outerSlowMassMatrix ε 0 + A • outerSlowMassSlope ε := by
  funext i j
  change outerSlowMassMatrix ε A i j =
    outerSlowMassMatrix ε 0 i j + A * outerSlowMassSlope ε i j
  fin_cases i <;> fin_cases j <;>
    simp [outerSlowMassMatrix, outerSlowMassSlope, Matrix.diagonal]
  ring

theorem outerSlowFluxMatrix_eq (ε A : ℝ) (k : Fin 4) :
    outerSlowFluxMatrix ε A k = outerSlowFluxMatrix ε 0 k + A • outerSlowFluxSlope ε k := by
  funext i j
  change outerSlowFluxMatrix ε A k i j =
    outerSlowFluxMatrix ε 0 k i j + A * outerSlowFluxSlope ε k i j
  fin_cases k
  · fin_cases i <;> fin_cases j <;> simp [outerSlowFluxMatrix, outerSlowFluxSlope] <;> ring
  all_goals simp [outerSlowFluxMatrix, outerSlowFluxSlope]

theorem outerSlowReactionMatrix_eq (ε c : ℝ) :
    outerSlowReactionMatrix ε c = outerSlowReactionMatrix ε 0 + c • outerSlowReactionSlope ε := by
  funext i j
  change outerSlowReactionMatrix ε c i j =
    outerSlowReactionMatrix ε 0 i j + c * outerSlowReactionSlope ε i j
  fin_cases i <;> fin_cases j <;> simp [outerSlowReactionMatrix, outerSlowReactionSlope]

private theorem norm_mat_le {R : Mat} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i j, |R i j| ≤ C) : ‖R‖ ≤ C :=
  (pi_norm_le_iff_of_nonneg hC).mpr fun i => (pi_norm_le_iff_of_nonneg hC).mpr fun j => h i j

private theorem pow_abs_le {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) {m n : ℕ} (h : m ≤ n) :
    |ε ^ n| ≤ ε ^ m := by
  rw [abs_of_nonneg (pow_nonneg hε n)]
  exact pow_le_pow_of_le_one hε hε₁ h

theorem norm_outerSlowMassSlope_le {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    ‖outerSlowMassSlope ε‖ ≤ 1 := by
  have h : |ε ^ 4| ≤ 1 := by simpa using pow_abs_le hε hε₁ (Nat.zero_le 4)
  refine norm_mat_le zero_le_one fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [outerSlowMassSlope, Matrix.diagonal]
  simpa using h

theorem norm_outerSlowFluxSlope_le {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (k : Fin 4) :
    ‖outerSlowFluxSlope ε k‖ ≤ ε ^ 3 := by
  have h₀ : 0 ≤ ε ^ 3 := pow_nonneg hε 3
  have h₃ : |ε ^ 3 / 2| ≤ ε ^ 3 := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [h₀]
  have h₅ : |ε ^ 5 / 2| ≤ ε ^ 3 := by
    have := pow_le_pow_of_le_one hε hε₁ (show 3 ≤ 5 by norm_num)
    rw [abs_of_nonneg (by positivity)]
    linarith only [h₀, this]
  have h₇ : |ε ^ 7 / 2| ≤ ε ^ 3 := by
    have := pow_le_pow_of_le_one hε hε₁ (show 3 ≤ 7 by norm_num)
    rw [abs_of_nonneg (by positivity)]
    linarith only [h₀, this]
  refine norm_mat_le h₀ fun i j => ?_
  fin_cases k
  · fin_cases i <;> fin_cases j <;> simp only [outerSlowFluxSlope] <;>
      first
        | exact (abs_zero (α := ℝ)).le.trans h₀
        | exact h₅
        | exact (abs_neg _).le.trans h₃
        | exact (abs_neg _).le.trans h₇
  all_goals exact (abs_zero (α := ℝ)).le.trans h₀

theorem norm_outerSlowReactionSlope_le {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (θ : ℝ) :
    ‖outgoingScaleMat θ (outerSlowReactionSlope ε)‖ ≤ 1 := by
  have h : |ε ^ 2| ≤ 1 := by simpa using pow_abs_le hε hε₁ (Nat.zero_le 2)
  refine norm_mat_le zero_le_one fun i j => ?_
  rw [outgoingScaleMat_apply]
  fin_cases i <;> fin_cases j <;> simp [outerSlowReactionSlope, outgoingPotentialWeight]
  simpa using h

theorem norm_outerSlowReactionMatrix_zero_le {ε θ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hθ : 0 < θ)
    (hθε : θ ≤ ε) : ‖outgoingScaleMat θ (outerSlowReactionMatrix ε 0)‖ ≤ 1 := by
  have h₁ : θ * (2 * ε)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith only [hθε, hε]
  have h₂ : θ * (ε / 2) ≤ 1 := by
    have : θ * (ε / 2) ≤ 1 * 1 := mul_le_mul (hθε.trans hε₁) (by linarith only [hε, hε₁])
      (by positivity) zero_le_one
    linarith only [this]
  refine norm_mat_le zero_le_one fun i j => ?_
  rw [outgoingScaleMat_apply]
  fin_cases i <;> fin_cases j <;> simp [outerSlowReactionMatrix, outgoingPotentialWeight]
  · rw [abs_of_pos hθ, abs_of_pos hε]
    simpa [mul_inv] using h₁
  · rw [abs_of_pos hθ, neg_div, abs_neg, abs_of_pos (half_pos hε)]
    exact h₂

end NLW
