module

public import NLW.Statement
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Angular bounds for the light-ray null estimate

The angular deficit controls the component of a unit ray direction along any tangent
vector at the radial direction. A weighted square bounds the resulting square-root error.
-/

public section

namespace NLW

open scoped InnerProductSpace

/-- For unit directions, the squared chord length is twice the angular deficit. -/
theorem norm_sub_sq_eq_two_mul_angular_deficit {e ω : Space} (he : ‖e‖ = 1) (hω : ‖ω‖ = 1) :
    ‖e - ω‖ ^ 2 = 2 * (1 - ⟪e, ω⟫_ℝ) := by
  rw [norm_sub_sq_real, he, hω]
  ring

/-- The ray direction pairs with a tangent vector by at most the chord length times
the tangent vector's norm. -/
theorem abs_inner_le_sqrt_two_mul_angular_deficit {e ω X : Space}
    (he : ‖e‖ = 1) (hω : ‖ω‖ = 1) (hX : ⟪ω, X⟫_ℝ = 0) :
    |⟪e, X⟫_ℝ| ≤ Real.sqrt (2 * (1 - ⟪e, ω⟫_ℝ)) * ‖X‖ := by
  have hinner : ⟪e - ω, X⟫_ℝ = ⟪e, X⟫_ℝ := by
    rw [inner_sub_left, hX, sub_zero]
  rw [← hinner, ← norm_sub_sq_eq_two_mul_angular_deficit he hω,
    Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm (e - ω) X

/-- A square-root error is bounded by a weighted linear term and a quadratic remainder. -/
theorem mul_sqrt_le_weighted_add_sq {B z ε L : ℝ}
    (hz : 0 ≤ z) (hε : 0 < ε) (hL : 0 < L) :
    B * Real.sqrt z ≤ ε * z / L + L * B ^ 2 / (4 * ε) := by
  have hnonneg : 0 ≤ ε / L * (Real.sqrt z - L * B / (2 * ε)) ^ 2 :=
    mul_nonneg (div_nonneg hε.le hL.le) (sq_nonneg _)
  have hidentity :
      ε / L * (Real.sqrt z - L * B / (2 * ε)) ^ 2 =
        ε / L * (Real.sqrt z) ^ 2 + L * B ^ 2 / (4 * ε) - B * Real.sqrt z := by
    field_simp [hε.ne', hL.ne']
    ring
  rw [hidentity, Real.sq_sqrt hz, div_mul_eq_mul_div] at hnonneg
  exact sub_nonneg.mp hnonneg

end NLW

end
