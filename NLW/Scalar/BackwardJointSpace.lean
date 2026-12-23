module

public import NLW.Scalar.BackwardCoordinates

import NLW.Scalar.BackwardCompletion

/-! # Completion in the joint backward weighted L² space

The source uses the total weight at loss one. The output is a pair of total
encodings at losses zero and one, for the solution and its time derivative.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NLW

variable {μ : Measure (ℝ × Space)} {U : ℤ → ℝ → ℝ}
variable (hU : ∀ p ∈ backwardWavePairs, Measurable (U p.2))
variable (hpos : ∀ᵐ z ∂μ, ∀ p ∈ backwardWavePairs, 0 < U p.2 z.1)

/-- The sum of the four joint output norms controls the sum of the two total
encoding norms, and is bounded above by four times that sum. -/
theorem backward_joint_norm_bounds (y : Lp ℂ 2 μ × Lp ℂ 2 μ) :
    ‖y.1‖ + ‖y.2‖ ≤ ∑ p : ↥backwardWavePairs,
      (‖backwardCoordinate hU hpos (loss := 0) p y.1‖ +
        ‖backwardCoordinate hU hpos (loss := 1) p y.2‖) ∧
    (∑ p : ↥backwardWavePairs,
      (‖backwardCoordinate hU hpos (loss := 0) p y.1‖ +
        ‖backwardCoordinate hU hpos (loss := 1) p y.2‖)) ≤ 4 * (‖y.1‖ + ‖y.2‖) := by
  have hz := norm_backwardCoordinate_sum_bounds hU hpos (loss := 0) y.1
  have hd := norm_backwardCoordinate_sum_bounds hU hpos (loss := 1) y.2
  rw [Finset.sum_add_distrib, mul_add]
  exact ⟨add_le_add hz.1 hd.1, add_le_add hz.2 hd.2⟩

/-- A real-linear backward solver on a dense submodule of the total source
encoding extends uniquely to the two total output encodings. The four
weighted estimates keep their original constants, and every closed relation
on the encoded source and output persists. The sum of the four constants
bounds the operator norm for the usual product norm. -/
theorem existsUnique_backward_joint_extension
    {D : Submodule ℝ (Lp ℂ 2 μ)} (hD : Dense (D : Set (Lp ℂ 2 μ)))
    (f : D →ₗ[ℝ] (Lp ℂ 2 μ × Lp ℂ 2 μ)) (C : ↥backwardWavePairs → ℝ)
    (hC : ∀ p, 0 ≤ C p)
    (hbound : ∀ (p : ↥backwardWavePairs) (x : D),
      ‖backwardCoordinate hU hpos (loss := 0) p (f x).1‖ +
        ‖backwardCoordinate hU hpos (loss := 1) p (f x).2‖ ≤
      C p * ‖backwardCoordinate hU hpos (loss := 1) p (x : Lp ℂ 2 μ)‖) :
    ∃! G : Lp ℂ 2 μ →L[ℝ] (Lp ℂ 2 μ × Lp ℂ 2 μ),
      (∀ x : D, G x = f x) ∧
      (∀ (p : ↥backwardWavePairs) (x : Lp ℂ 2 μ),
        ‖backwardCoordinate hU hpos (loss := 0) p (G x).1‖ +
          ‖backwardCoordinate hU hpos (loss := 1) p (G x).2‖ ≤
        C p * ‖backwardCoordinate hU hpos (loss := 1) p x‖) ∧
      (∀ R : Set (Lp ℂ 2 μ × (Lp ℂ 2 μ × Lp ℂ 2 μ)), IsClosed R →
        (∀ x : D, ((x : Lp ℂ 2 μ), f x) ∈ R) → ∀ x, (x, G x) ∈ R) ∧
      ‖G‖ ≤ ∑ p, C p := by
  have hnorm (y : Lp ℂ 2 μ × Lp ℂ 2 μ) :
      ‖y‖ ≤ ∑ p : ↥backwardWavePairs,
        (‖backwardCoordinate hU hpos (loss := 0) p y.1‖ +
          ‖backwardCoordinate hU hpos (loss := 1) p y.2‖) := by
    refine le_trans ?_ (backward_joint_norm_bounds hU hpos y).1
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))
  obtain ⟨G, ⟨hG, hest, hclosed⟩, hunique⟩ :=
    existsUnique_backward_wave_extension hD f
      (backwardCoordinate hU hpos (loss := 1))
      (fun p ↦ (backwardCoordinate hU hpos (loss := 0) p).comp
        (ContinuousLinearMap.fst ℝ (Lp ℂ 2 μ) (Lp ℂ 2 μ)))
      (fun p ↦ (backwardCoordinate hU hpos (loss := 1) p).comp
        (ContinuousLinearMap.snd ℝ (Lp ℂ 2 μ) (Lp ℂ 2 μ)))
      C hC zero_le_one (fun y ↦ by rw [one_mul]; exact hnorm y) hbound
  refine ⟨G, ⟨hG, hest, hclosed, ?_⟩, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun p _ ↦ hC p)
    intro x
    calc
      ‖G x‖ ≤ ∑ p : ↥backwardWavePairs,
          (‖backwardCoordinate hU hpos (loss := 0) p (G x).1‖ +
            ‖backwardCoordinate hU hpos (loss := 1) p (G x).2‖) := hnorm (G x)
      _ ≤ ∑ p, C p * ‖x‖ := by
        apply Finset.sum_le_sum
        intro p _
        refine (hest p x).trans (mul_le_mul_of_nonneg_left ?_ (hC p))
        exact ((backwardCoordinate hU hpos (loss := 1) p).le_opNorm x).trans
          (mul_le_of_le_one_left (norm_nonneg x) (norm_backwardCoordinate_le_one hU hpos p))
      _ = (∑ p, C p) * ‖x‖ := (Finset.sum_mul ..).symm
  · rintro G' ⟨hG', hest', hclosed', _⟩
    exact hunique G' ⟨hG', hest', hclosed'⟩

end NLW
