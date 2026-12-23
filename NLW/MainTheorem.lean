module

public import NLW.Statement
import NLW.Acoustic.FinalComposeTheorem

/-! # The main theorem

This file states Theorem 1 of the paper. The definition of a solution is `IsForwardSolution` in
`NLW.Statement`. The proof is in `NLW.Acoustic.FinalComposeTheorem`.
-/

public section

open scoped ContDiff

namespace NLW

/-- **Finite-time blowup for the defocusing wave equation.** For every sufficiently large odd `p`
there are smooth compactly supported initial data `u₀, u₁` on `ℝ³`, a time `T > 0` and a smooth
real-valued solution `u` of `∂ₜ² u - Δ u + u ^ p = 0` on `[0, T) × ℝ³` with `u = u₀` and `∂ₜ u = u₁`
at `t = 0`, such that `u` does not extend to a smooth solution on a longer time interval and `|u|`
takes arbitrarily large values at times `t < T` arbitrarily close to `T`. The data, the time `T` and
the solution depend on `p`. -/
theorem finite_time_blowup :
    -- For every sufficiently large odd power `p`
    ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → Odd p →
      -- there are initial data `u₀, u₁`, a time `T` and a function `u (t, x)` such that:
      ∃ (u₀ u₁ : Space → ℝ) (T : ℝ) (u : ℝ → Space → ℝ),
        -- the data are smooth and compactly supported;
        ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
        ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
        -- `u` is a smooth solution on `[0, T)` with these data;
        0 < T ∧ IsForwardSolution p u₀ u₁ T u ∧
        -- `u` does not extend to a smooth solution `v` on a longer interval `[0, S)`;
        (¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
          T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
          ∀ t ∈ Set.Ico 0 T, ∀ x, v t x = u t x) ∧
        -- `|u|` is unbounded near the time `T`.
        (∀ M δ : ℝ, 0 < δ →
          ∃ t ∈ Set.Ico 0 T, T - δ < t ∧ ∃ x, M < |u t x|) :=
  exists_finite_time_blowup_of_large_odd

end NLW
