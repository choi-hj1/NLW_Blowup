module

public import NLW.Radial.JoinedLinearBasicOrder
public import NLW.Radial.JoinedLinearMainExists
import NLW.Radial.PrincipalSmallBallFinal

/-! # The basic estimate and the inverse without open analytic hypotheses

Proposition 5.7, (5.40), and Proposition 5.3. The bound `JoinedParams.basicBallPart` of the part of
the small operator averaged on the ball is inserted in the basic estimate and in the theorem on the
inverse of the joined operator. The hypotheses which remain are the conditions of the statement of
the proposition: `IsWave` on the large coefficient and `Small` on the small operator. That the
actual coefficients satisfy them is not asserted here.
-/

public section

open Filter Set
open scoped Topology

namespace NLW

local notation "Smooth" => joinedSmoothAlgebra (ℝ × (ℝ × ℝ) × Space)

open JoinedParams in
/-- Proposition 5.7, (5.40), in the order of the parameters of Proposition 5.3: the statement of
`exists_eventually_joined_basicEstimate` without the hypothesis on the averaged part. For every
order `m ≥ 32` and all small `ε` the clock of the ball exists, its bulk controls `ε ^ 49` times the
energy on the ball. For `P₁` of the wave class, `E` small of size `ε ^ B`, small widths `τ`, `|r| ≤
1` and `j₀ ≤ m`, `ε 𝔅(z) ≤ C₀ ‖h_x‖ + ε ^ (-c₀) ‖h_b‖`, where `(h_b, h_x)` is the regularized
operator applied to the smooth joined field `z` (`𝔅` is `𝓔` in the paper). -/
theorem exists_eventually_joinedLinear_basicEstimate {m : ℕ} (hm : 32 ≤ m) {cW : ℝ} (hcW : 0 ≤ cW) :
    ∃ c₀ B N₀min Nmin : ℕ, ∀ N₀ : ℕ, N₀min ≤ N₀ → ∀ N : ℕ,
      Nmin ≤ N → ∀ w : JoinedWaveClass N, ∃ C₀ ≥ (0 : ℝ), ∀ ℓ : ℝ, 0 < ℓ → ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 → ∀ q : JoinedParams, q.ε = ε →
        q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ →
      ∃ (a₀ Cρ rc : ℝ) (ξ ϱ : ℝ → ℝ) (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc),
        (∀ i : Option UnitSphere, ∀ z ∈ q.fieldSpace, q.ε ^ 49 *
          (∫ y, q.ballEnergyDensity z.1 y ∂q.ballMeasure i) ≤ ballBulk H i z.1) ∧
        ∀ P₁ : Smooth, q.IsWave m cW w P₁ → ∀ E : JoinedSmallOperator, E.Small q m (q.ε ^ B) →
        ∃ τ₀ > (0 : ℝ), ∀ τ ∈ Icc 0 τ₀, ∀ r : ℝ, |r| ≤ 1 → ∀ i : Option UnitSphere, ∀ j₀ ≤ m,
        ∀ z ∈ q.fieldSpace, q.ε * basicEnergy H i z ≤
          C₀ * joinedWeightedSeminorm (q.outerMeasure_memLp i)
            (q.smoothOperator (r • P₁) E τ j₀ z).2 +
          q.ε⁻¹ ^ c₀ * joinedWeightedSeminorm (q.ballMeasure_memLp i)
            (q.smoothOperator (r • P₁) E τ j₀ z).1 :=
  exists_eventually_joined_basicEstimate basicBallPart hm hcW

open JoinedParams in
/-- Proposition 5.7, (5.40), the hypothesis `JoinedLinearOrderBasic` of the estimates of order `m ≥
32`: the statement of `exists_eventually_joinedLinearOrderBasic` without the hypothesis on the
averaged part. -/
theorem exists_eventually_joinedLinear_orderBasic {m : ℕ} (hm : 32 ≤ m) {cW : ℝ} (hcW : 0 ≤ cW) :
    ∃ c₀ B N₀min Nmin : ℕ, ∀ N₀ : ℕ, N₀min ≤ N₀ → ∀ N : ℕ,
      Nmin ≤ N → ∀ w : JoinedWaveClass N, ∃ C₀ ≥ (0 : ℝ), ∀ ℓ : ℝ, 0 < ℓ → ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 → ∀ q : JoinedParams, q.ε = ε →
        q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ → ∀ P₁ : Smooth, q.IsWave m cW w P₁ →
        ∀ E : JoinedSmallOperator, E.Small q m (q.ε ^ B) → ∃ τ₀ > (0 : ℝ), ∀ τ ∈ Icc 0 τ₀,
        ∀ r : ℝ, |r| ≤ 1 → ∀ i : Option UnitSphere,
          JoinedLinearOrderBasic q (r • P₁) E τ m 49 i C₀ (q.ε⁻¹ ^ c₀) :=
  exists_eventually_joinedLinearOrderBasic basicBallPart hm hcW

/-- Proposition 5.3. For `m ≥ 32` and the numerical constant `cW` of the wave class there are
exponents `c` and `B` and thresholds for `N₀` and `N`, depending only on `m` and `cW`, such that for
all small `ε`, every rounded odd exponent, every large coefficient `P₁` of the wave class and every
small operator `E` of size `ε ^ B`, the joined operator has bounded inverses on the sources of order
zero and of order `32 ≤ j ≤ m`, with the loss `ε ^ (-c)` for every weight. -/
theorem exists_joinedLinear_inverse (m : ℕ) (hm : 32 ≤ m) {cW : ℝ} (hcW : 0 ≤ cW) :
    ∃ c B N₀min Nmin : ℕ, ∀ N₀ ≥ N₀min, ∀ N ≥ Nmin, ∀ w : JoinedWaveClass N, ∀ ℓ : ℝ, 0 < ℓ →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
        ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ →
          ∀ P₁ : Smooth, q.IsWave m cW w P₁ → ∀ E : JoinedSmallOperator, E.Small q m (ε ^ B) →
            ∀ i₀ : Option UnitSphere, Nonempty (JoinedLinear q P₁ E m c i₀) :=
  exists_joinedLinear JoinedParams.basicBallPart m hm hcW

/-- Proposition 5.3, for small operators which are limits in norm, at fixed parameters, of small
operators with smooth coefficients of size `ε ^ B`. -/
theorem exists_joinedLinear_inverseAt (m : ℕ) (hm : 32 ≤ m) {cW : ℝ} (hcW : 0 ≤ cW) :
    ∃ c B N₀min Nmin : ℕ, ∀ N₀ ≥ N₀min, ∀ N ≥ Nmin, ∀ w : JoinedWaveClass N, ∀ ℓ : ℝ, 0 < ℓ →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
        ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ →
          ∀ P₁ : Smooth, q.IsWave m cW w P₁ → ∀ E : ℕ → JoinedSmallOperator,
            (∀ n, (E n).Small q m (ε ^ B)) → ∀ (i₀ : Option UnitSphere)
              (A : q.Field 32 i₀ →L[ℝ] q.SourceSlots 0 i₀),
              Tendsto (fun n => q.smallField (E n) i₀) atTop (𝓝 A) →
                Nonempty (JoinedLinearAt q P₁ m c i₀ A) :=
  exists_joinedLinearAt JoinedParams.basicBallPart m hm hcW

end NLW
