module

public import NLW.Radial.PrincipalSmallBallCoefficient

import NLW.Radial.SmallProductBallWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The averaged small operator against a Lipschitz multiplier on the ball

Proposition 5.7, step 4 of the proof, in the ball. For a small operator with the bound `η` in the
uniformly local norms of order `m ≥ 6`, the pairing of `W (D_a f - f)` (`D_a` is the derivative in
the slow time) with the averaged operator on the ball applied to `f` is bounded by a numerical
constant times a polynomial in `ε⁻¹` and `|Ω|`, times `M`, times `η`, times the weighted integral of
`f² + (D_a f)² + Σ (E_i f)²` over the region `ξ ≤ ξ(x_c)`. The weight `W` depends only on the point
of the hyperbolic space, is bounded by `M ρ`, and is Lipschitz with the constant `M ρ` over
hyperbolic distance at most one. The widths `0 < |τ| ≤ 1/100` do not depend on the operator. This is
under the hypotheses of `JoinedParams.exists_abs_smallBallPair_averagedBall_le`; in particular `f`
is smooth and periodic and `E.Small` is assumed. -/

public section

open Finset MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

/-- Proposition 5.7, step 4 of the proof, in the ball, for a general Lipschitz weight and the widths
`0 < |τ| ≤ 1/100`. The constant is numerical and the bound is linear in the bound `η` of the small
operator. -/
theorem exists_abs_smallBallPair_averagedBall_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : JoinedParams)
    (i : Option UnitSphere) {m : ℕ}, 6 ≤ m → ∀ {η : ℝ}, 0 ≤ η → ∀ {E : JoinedSmallOperator},
    E.Small q m η → ∀ {W : Space → ℝ} {M : ℝ}, SmallBallTest (q.ballWeight i) W M → 0 ≤ M →
    ∀ {f : Ball}, f ∈ smallBallPeriodic → ∀ {τ : ℝ}, τ ≠ 0 → |τ| ≤ 1 / 100 →
      |smallBallPair W (q.ballField none f - f) (q.averagedBall E τ f)| ≤
        C * M * q.smallTimeFactor ^ 2 * q.ε⁻¹ ^ 2 * η *
          ∫ y, q.ballEnergyDensity f y ∂q.ballMeasure i := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_abs_smallBallPair_operator_le
  obtain ⟨C₂, hC₂, h₂⟩ := exists_smallBallCoefficientBound
  obtain ⟨C₃, hC₃, h₃⟩ := exists_smallCellSq_component_average_le
  have hV₀ : 0 ≤ ballWeightFactor := zero_le_one.trans one_le_ballWeightFactor
  refine ⟨C₁ * ballWeightFactor ^ 3 * C₂ * (C₃ + 2), by positivity,
    fun q i {m} hm {η} hη {E} hE {W M} hW hM {f} hf {τ} hτ hτ₁ => ?_⟩
  set N := ∫ y, q.ballEnergyDensity f y ∂q.ballMeasure i with hNdef
  have hN : 0 ≤ N := integral_nonneg fun y => sum_nonneg fun _ _ => sq_nonneg _
  have hi : 1 ≤ q.ε⁻¹ := (one_le_inv₀ q.eps_pos).2 q.eps_lt_one.le
  have hi₂ : 1 ≤ q.ε⁻¹ ^ 2 := one_le_pow₀ hi
  have hR := q.radialXi_add_lt_xiCut
  set X := (C₃ + 2) * q.ε⁻¹ ^ 2 * N with hX
  have hX₀ : 0 ≤ X := by positivity
  have h := h₁ q hW hM (q.smallBallWeight_ballWeight i) (h₂ q hm hη hE) hX₀ hf hτ hτ₁
    (fun a => (h₃ q i hf hτ₁ (by linarith) a).trans (ENNReal.ofReal_le_ofReal (by
      rw [hX]
      gcongr
      linarith)))
    ((q.smallCellSq_multiplier_le i f (by linarith)).trans (ENNReal.ofReal_le_ofReal (by
      rw [hX, mul_assoc]
      refine mul_le_mul (by linarith) (le_mul_of_one_le_left hN hi₂) hN (by linarith))))
  rw [averagedBall_eq, smallBallCut_eq_operator]
  refine h.trans_eq ?_
  rw [hX]
  ring

end JoinedParams

end NLW
