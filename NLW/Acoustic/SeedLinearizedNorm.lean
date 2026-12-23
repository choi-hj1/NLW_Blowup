module

public import NLW.Acoustic.SeedTrialOpFamily
import NLW.Acoustic.SeedTrialOpAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The operator norm of the change of a small operator

Sections 5.1 and 6.5. At fixed parameters the norm of the difference of two small operators, from
the fields of order `32` to the sources of order zero, is bounded by the supremum of the
coefficients of the difference.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The difference of two small operators in the operator norm, at fixed parameters, for the weight of any
center. The constant depends on the parameters. -/
theorem exists_seedLinearized_norm_sub_le {q : JoinedParams} {M : ℕ} {Ω₀ : ℝ}
    (hq : JoinedLinearOrderSmall M Ω₀ q) (i₀ : Option UnitSphere) : ∃ L : ℝ, 0 ≤ L ∧
      ∀ (E D : JoinedSmallOperator) {Λ : ℝ}, 0 ≤ Λ → SeedTrialOpActs q (E + (-1 : ℝ) • D) →
        SeedTrialOpCoeffSup q 0 (E + (-1 : ℝ) • D) Λ → ‖q.smallField E i₀ - q.smallField D i₀‖ ≤ L * Λ := by
  obtain ⟨c, hc⟩ := exists_sourceNorm_action_le 0
  obtain ⟨C, hC, hf⟩ := exists_fieldNorm_lower_le q (show 0 + 2 ≤ 32 by norm_num) i₀
  have h0 : 0 ≤ q.ε⁻¹ := inv_nonneg.2 q.eps_pos.le
  refine ⟨q.ε⁻¹ ^ c * C, by positivity, fun E D Λ hΛ hacts hsup => ?_⟩
  have hsub : q.smallField E i₀ - q.smallField D i₀ = q.smallField (E + (-1 : ℝ) • D) i₀ := by
    rw [q.smallField_add_smul]
    exact (sub_eq_add_neg _ _).trans (congrArg (q.smallField E i₀ + ·) (neg_one_smul ℝ _).symm)
  rw [hsub]
  refine (JoinedParams.norm_closedOperator_le (C := q.ε⁻¹ ^ c * Λ * C) (by positivity) fun u => ?_).trans_eq
    (by ring)
  refine (q.norm_le_slotNorm _).trans ((hc hq hacts hΛ hsup i₀ i₀ i₀ u).trans ?_)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf i₀ u) hΛ) (pow_nonneg h0 c)).trans_eq (by ring)

end NLW
