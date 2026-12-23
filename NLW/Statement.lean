module

public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! Smooth forward solutions and finite-time blowup for the defocusing scalar wave equation. -/

@[expose] public section

namespace NLW

open scoped ContDiff

/-- Three-dimensional real Euclidean space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A smooth solution of the real defocusing wave equation with the given Cauchy data
on the forward time interval `[0, T)`. -/
def IsForwardSolution (p : ℕ) (u₀ u₁ : Space → ℝ) (T : ℝ)
    (u : ℝ → Space → ℝ) : Prop :=
  let times := Set.Ico 0 T
  let ut := fun (t : ℝ) (x : Space) => derivWithin (fun s => u s x) times t
  0 < T ∧ ContDiffOn ℝ ∞ (fun z : ℝ × Space => u z.1 z.2) (times ×ˢ Set.univ) ∧
    (∀ x, u 0 x = u₀ x ∧ ut 0 x = u₁ x) ∧
    ∀ t ∈ times, ∀ x,
      derivWithin (fun s => ut s x) times t - Laplacian.laplacian (u t) x + u t x ^ p = 0

end NLW

end
