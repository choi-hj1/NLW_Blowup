module

public import NLW.Radial.JoinedLinearMainAt
public import NLW.Radial.JoinedLinearMainBasic
import Mathlib.Tactic.Linarith

/-! # The solver of the joined linear operator

Proposition 5.3: assembly. The basic estimate, the a priori estimate on smooth joined fields and the
solution at fixed parameters give a bounded solver of the joined operator with a small operator, for
all small `ε` and with a loss which is a fixed power of `ε`. The equation is asserted for sources of
the orders `32 ≤ j ≤ m`; on order zero the solver is the bounded extension by density. For limits of
small operators with smooth coefficients the equation of the limit is asserted among the slots of
order zero for these higher order sources. The operator is the partitioned operator `q.operator`;
for `κ ≥ K` it is given by the first formula in (5.8) if the two formulas of `E` agree on the
overlap (`JoinedSmallOperator.LineTransition q`; theorem `lineOperator_ball` in
`NLW.Acoustic.JoinedLinearLineOperator`). One bound is a hypothesis: `JoinedParams.BasicBallPart`,
the pairing with the part of the small operator averaged on the ball. -/

public section

open Filter Set
open scoped Topology

namespace NLW

local notation "Outer" => ℝ × ((ℝ × ℝ) × Space)
local notation "Smooth" => joinedSmoothAlgebra Outer

/-- The estimate gives the inverse at fixed parameters. -/
private theorem nonempty_joinedLinear {m c N : ℕ} (hm : 32 ≤ m) {q : JoinedParams} {cW η τ₀ : ℝ}
    {w : JoinedWaveClass N} {P₁ : Smooth} {E : JoinedSmallOperator} (hP : q.IsWave m cW w P₁)
    (hE : E.Small q m η) (hτ₀ : 0 < τ₀) (h : q.SmoothEstimate P₁ E m c τ₀)
    (i₀ : Option UnitSphere) : Nonempty (JoinedLinear q P₁ E m c i₀) := by
  have hsupp : JoinedRadialSupport (Icc (-(1 / 2) / q.ε) ((q.K / 2 - 1) / q.ε)) P₁ :=
    hP.large.support
  refine h.nonempty_joinedLinear hm hτ₀ hP.periodic (fun y hy => hsupp y fun hmem => ?_)
    hE.outer_periodic hE.ball_periodic hE.support i₀
  have h₁ := (div_le_iff₀ q.eps_pos).1 hmem.1
  have h₂ := (le_div_iff₀ q.eps_pos).1 hmem.2
  rcases hy with hy | hy <;> linarith only [h₁, h₂, hy, mul_comm y.1 q.ε]

/-- Proposition 5.3, under the hypothesis `BasicBallPart cb` of
`NLW.Radial.JoinedLinearBasicEstimate` on the part of the small operator averaged on the ball (step
4 of the proof of Proposition 5.7), which is not proved here. For `m ≥ 32` and the numerical
constant `cW` of the wave class there are exponents `c` and `B` and thresholds for `N₀` and `N`,
depending only on `m`, `cW` and `cb`, such that for all small `ε`, every rounded odd exponent, every
large coefficient `P₁` of the wave class and every small operator `E` of size `ε ^ B`, the
partitioned operator has a bounded solver `JoinedLinear` with the loss `ε ^ (-c)` for every weight.
Its equation is asserted at the orders `32 ≤ j ≤ m`; on the sources of order zero it is the bounded
extension by density. That the actual coefficients satisfy `IsWave` and `Small` is not asserted. -/
theorem exists_joinedLinear {cb : ℕ} (hball : JoinedParams.BasicBallPart cb) (m : ℕ) (hm : 32 ≤ m)
    {cW : ℝ} (hcW : 0 ≤ cW) :
    ∃ c B N₀min Nmin : ℕ, ∀ N₀ ≥ N₀min, ∀ N ≥ Nmin, ∀ w : JoinedWaveClass N, ∀ ℓ : ℝ, 0 < ℓ →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
        ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ →
          ∀ P₁ : Smooth, q.IsWave m cW w P₁ → ∀ E : JoinedSmallOperator, E.Small q m (ε ^ B) →
            ∀ i₀ : Option UnitSphere, Nonempty (JoinedLinear q P₁ E m c i₀) := by
  obtain ⟨c, B, N₀min, Nmin, h⟩ := (JoinedLinearBasicUniform.of_basicBallPart hball hm hcW).apriori
  refine ⟨c, B, N₀min, Nmin, fun N₀ hN₀ N hN w ℓ hℓ => ?_⟩
  filter_upwards [h N₀ hN₀ N hN w ℓ hℓ] with ε hε p hp hpr q h₁ h₂ h₃ h₄ P₁ hP E hE i₀
  obtain ⟨τ₀, hτ₀, hest⟩ := hε p hp hpr q h₁ h₂ h₃ h₄ P₁ hP E hE
  exact nonempty_joinedLinear hm hP hE hτ₀ hest i₀

/-- Proposition 5.3, for small operators which are limits of small operators with smooth
coefficients. The constants and the hypothesis are those of `exists_joinedLinear`. The operators `E
n` are of size `ε ^ B` for every `n`, and their small parts converge in norm to `A`, from the fields
of order `32` to the slots of order zero of the sources, at fixed parameters. The equation of the
solver for `A` is asserted among the slots of order zero for sources of the orders `32 ≤ j ≤ m`. -/
theorem exists_joinedLinearAt {cb : ℕ} (hball : JoinedParams.BasicBallPart cb) (m : ℕ)
    (hm : 32 ≤ m) {cW : ℝ} (hcW : 0 ≤ cW) :
    ∃ c B N₀min Nmin : ℕ, ∀ N₀ ≥ N₀min, ∀ N ≥ Nmin, ∀ w : JoinedWaveClass N, ∀ ℓ : ℝ, 0 < ℓ →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
        ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ →
          ∀ P₁ : Smooth, q.IsWave m cW w P₁ → ∀ E : ℕ → JoinedSmallOperator,
            (∀ n, (E n).Small q m (ε ^ B)) → ∀ (i₀ : Option UnitSphere)
              (A : q.Field 32 i₀ →L[ℝ] q.SourceSlots 0 i₀),
              Tendsto (fun n => q.smallField (E n) i₀) atTop (𝓝 A) →
                Nonempty (JoinedLinearAt q P₁ m c i₀ A) := by
  obtain ⟨c, B, N₀min, Nmin, h⟩ := exists_joinedLinear hball m hm hcW
  refine ⟨c, B, N₀min, Nmin, fun N₀ hN₀ N hN w ℓ hℓ => ?_⟩
  filter_upwards [h N₀ hN₀ N hN w ℓ hℓ] with ε hε p hp hpr q h₁ h₂ h₃ h₄ P₁ hP E hE i₀ A hA
  exact nonempty_joinedLinearAt_of_tendsto hm hA
    (Eventually.of_forall fun n => hε p hp hpr q h₁ h₂ h₃ h₄ P₁ hP (E n) (hE n) i₀)

end NLW
