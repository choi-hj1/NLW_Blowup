module

public import NLW.Acoustic.OddExponentParameter
public import NLW.Radial.JoinedLinearDefsScale

/-! # The a priori estimate of the joined linear equation, as a statement

Proposition 5.3, (5.12). This file states the a priori estimate on smooth joined fields for the
regularized operator, uniformly for the coefficients `s P₁` and `s E` with `0 ≤ s ≤ 1`, for all
small widths `τ ≥ 0`, for every weight and for the orders zero and `32 ≤ j ≤ m`. The exponents are
chosen before the angular construction, and the width after all the other parameters. The statement
is proved under one hypothesis in `NLW.Radial.JoinedLinearMainApriori` and
`NLW.Radial.JoinedLinearMainBasic`.
-/

public section

open Filter Set
open scoped Topology

namespace NLW

local notation "Smooth" => joinedSmoothAlgebra (ℝ × ((ℝ × ℝ) × Space))

namespace JoinedParams

/-- The estimate (5.12) on the smooth joined fields at fixed parameters, with the loss `ε ^ (-c)`,
uniformly for the coefficients `s P₁`, `s E`, `0 ≤ s ≤ 1`, and the widths `0 ≤ τ ≤ τ₀`.
-/
@[expose] def SmoothEstimate (q : JoinedParams) (P₁ : Smooth) (E : JoinedSmallOperator) (m c : ℕ)
    (τ₀ : ℝ) : Prop :=
  ∀ τ ∈ Icc (0 : ℝ) τ₀, ∀ s ∈ Icc (0 : ℝ) 1, ∀ i₀ i : Option UnitSphere, ∀ j : ℕ, (j = 0 ∨ 32 ≤ j) →
    j ≤ m → ∀ z : q.fieldSpace, q.fieldNorm i (q.fieldJet j i₀ z) ≤
      q.ε⁻¹ ^ c * q.sourceNorm i (q.sourceJet j i₀ (q.smoothOperator (s • P₁) (s • E) τ 0 z))

end JoinedParams

/-- Proposition 5.3, the a priori part on smooth joined fields: with exponents `c, B` and thresholds
for `N₀` and `N` which depend only on `m` and `cW`, the estimate `SmoothEstimate` holds for all
small `ε`, every rounded odd exponent, every large coefficient of the wave class and every small
operator of size `ε ^ B`, with a positive range of widths which may depend on all these data. -/
@[expose] def JoinedLinearApriori (m : ℕ) (cW : ℝ) : Prop :=
  ∃ c B N₀min Nmin : ℕ, ∀ N₀ ≥ N₀min, ∀ N ≥ Nmin, ∀ w : JoinedWaveClass N, ∀ ℓ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ →
        ∀ P₁ : Smooth, q.IsWave m cW w P₁ → ∀ E : JoinedSmallOperator, E.Small q m (ε ^ B) →
          ∃ τ₀ : ℝ, 0 < τ₀ ∧ q.SmoothEstimate P₁ E m c τ₀

end NLW
