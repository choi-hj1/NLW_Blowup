module

public import NLW.Acoustic.OddExponentParameter
public import NLW.Radial.JoinedLinearDefsWave

/-! # The joined linear problem with derivatives in the time direction only

Proposition 5.3(ii), (5.13). The estimate on the time line is derived here from an estimate on the
torus for coefficients whose derivatives transverse to the direction `Ω` of the time are not small.
In the norms of this estimate the only derivatives are the derivative `∂_τ = ε⁻¹ Ω · ∂_Θ` in the
slow time and the frame `E_i` on the ball, and `∂_x` (`∂_z` in the paper), `∂_Ω = Ω · ∂_Θ` and the
three scaled rotations on the outer interval. The weight is one.

This file contains definitions only: the directional jets, the Hilbert spaces of fields and
sources, the directional smallness of a second order operator, the structure
`DirectionalJoinedLinear` of a solution operator with its estimate and its equation, and the
statement `DirectionalJoinedLinearStatement` of its existence. No existence is proved or
asserted.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The words of length at most `k` in the directional letters on the ball: `none` is `∂_τ` and
`some i` is the frame field `E_i`. -/
abbrev LineBallWord (k : ℕ) : Type := JoinedLinearWord (Option (Fin 3)) k

/-- The words of length at most `k` in the directional letters on the outer interval: `none` is
`∂_x`, `some none` is `∂_Ω` and `some (some i)` is a scaled rotation. -/
abbrev LineOuterWord (k : ℕ) : Type := JoinedLinearWord (Option (Option (Fin 3))) k

namespace JoinedParams

variable (q : JoinedParams)

/-- The `L²` slots of the directional derivatives of order at most `k`, with weight one. -/
abbrev LineSlots (k : ℕ) : Type :=
  JoinedLinearSlots (LineBallWord k) (LineOuterWord k) (q.ballMeasure none) (q.outerMeasure none)

/-- The directional derivatives of order at most `k` of a pair of smooth functions. -/
@[expose] noncomputable def lineJet (k : ℕ) : Ball × Smooth →ₗ[ℝ] q.LineSlots k :=
  joinedLinearJet (q.ballMeasure_memLp none) (q.outerMeasure_memLp none)
    (fun w => w.map q.ballField) (fun w => w.map q.outerField)

/-- The directional derivatives of order at most `k` of a smooth joined field. -/
@[expose] noncomputable def lineFieldJet (k : ℕ) : q.fieldSpace →ₗ[ℝ] q.LineSlots k :=
  q.lineJet k ∘ₗ q.fieldSpace.subtype

/-- The directional derivatives of order at most `k` of a smooth joined source. -/
@[expose] noncomputable def lineSourceJet (k : ℕ) : q.sourceSpace →ₗ[ℝ] q.LineSlots k :=
  q.lineJet k ∘ₗ q.sourceSpace.subtype

/-- The Hilbert space of joined fields with `k` directional derivatives: the closure of the
jets of the smooth joined fields. The condition at `x₋` is part of the smooth fields. -/
noncomputable abbrev LineField (k : ℕ) : Submodule ℝ (q.LineSlots k) :=
  joinedHigherSource (V := q.fieldSpace) (q.lineFieldJet k)

/-- The Hilbert space of joined sources with `k` directional derivatives. -/
noncomputable abbrev LineSource (k : ℕ) : Submodule ℝ (q.LineSlots k) :=
  joinedHigherSource (V := q.sourceSpace) (q.lineSourceJet k)

/-- The part of order zero of a family of directional derivatives. -/
@[expose] noncomputable def lineLower (k : ℕ) : q.LineSlots k →L[ℝ] q.LineSlots 0 :=
  joinedLinearRestrict (fun w => w.lift (Nat.zero_le k)) (fun w => w.lift (Nat.zero_le k))

theorem lineLower_jet (k : ℕ) (z : Ball × Smooth) :
    q.lineLower k (q.lineJet k z) = q.lineJet 0 z :=
  joinedLinearRestrict_jet _ _ _ _ _ _ _

/-- The closure in `L²` of the graph of the operator `L + ∂_x P₁ ∂_x + E` on smooth joined
fields: the pairs of the jet of order `k` of a smooth field `z` and of the slots of order zero
of the operator applied to `z`, and their limits. -/
@[expose] noncomputable def lineGraph (P₁ : Smooth) (E : JoinedSmallOperator) (k : ℕ) :
    Set (q.LineSlots k × q.LineSlots 0) :=
  closure (range fun z : q.fieldSpace =>
    (q.lineFieldJet k z, q.lineJet 0 (q.smoothOperator P₁ E 0 0 z)))

end JoinedParams

namespace JoinedSmallOperator

/-- The sum of two operators. -/
@[expose] noncomputable def lineAdd (E E' : JoinedSmallOperator) : JoinedSmallOperator where
  outer₂ k n := E.outer₂ k n + E'.outer₂ k n
  outer₁ k := E.outer₁ k + E'.outer₁ k
  outer₀ := E.outer₀ + E'.outer₀
  ball₂ k n := E.ball₂ k n + E'.ball₂ k n
  ball₁ k := E.ball₁ k + E'.ball₁ k
  ball₀ := E.ball₀ + E'.ball₀

/-- (5.13) in Proposition 5.3(ii): the hypotheses on a small operator for the directional estimate.
The coefficients are smooth, periodic, symmetric in the second order part, vanish for `κ < 1/4` and
respect the change of representation, as in `JoinedSmallOperator.Small`. Their derivatives of order
at most `m` along `∂_τ` and the frame on the ball, and along `∂_x`, `∂_Ω` and the scaled rotations
on the outer interval at points of the unit sphere, are at most `η` in supremum. Nothing is assumed
on the size of the derivatives transverse to `Ω`. -/
structure LineSmall (E : JoinedSmallOperator) (q : JoinedParams) (m : ℕ) (η : ℝ) : Prop where
  outer_symm : ∀ k n, E.outer₂ k n = E.outer₂ n k
  ball_symm : ∀ k n, E.ball₂ k n = E.ball₂ n k
  outer_periodic : E.OuterForall (· ∈ smallPeriodic)
  ball_periodic : E.BallForall (· ∈ joinedLinearBallPeriodic)
  /-- The coefficients vanish for `κ < 1/4`. -/
  support : E.OuterForall fun e => ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0
  /-- The operator respects the change of representation near the interface. -/
  transition : ∀ (f : Ball) (z : Outer), z.1 ∈ q.innerOverlap → ‖z.2.2‖ = 1 →
    (q.smallOuter E (q.transition f) : Outer → ℝ) z =
      (q.sourceTransition (q.smallBall E f) : Outer → ℝ) z
  outer_bound : E.OuterForall fun e => ∀ (w : LineOuterWord m) (z : Outer), ‖z.2.2‖ = 1 →
    |(w.map q.outerField e : Outer → ℝ) z| ≤ η
  ball_bound : E.BallForall fun e => ∀ (w : LineBallWord m) (y : Cell),
    |(w.map q.ballField e : Cell → ℝ) y| ≤ η

end JoinedSmallOperator

/-- Proposition 5.3(ii), (5.13), for fixed parameters and smooth coefficients, in the two
representations of Section 5.1 and with weight one: a bounded linear map which to a joined source
with `m` directional derivatives assigns a joined field with `m + 1` directional derivatives, of
norm at most `C` times that of the source, and which solves the equation `L u + ∂_x (P₁ ∂_x u) + E u
= h`. The equation is expressed by the closure of the graph of the operator on smooth joined fields.
The structure is data; no existence is asserted here. -/
structure DirectionalJoinedLinear (q : JoinedParams) (P₁ : Smooth) (E : JoinedSmallOperator)
    (m : ℕ) (C : ℝ) where
  /-- The solution operator. -/
  solve : q.LineSource m →L[ℝ] q.LineField (m + 1)
  solve_le : ∀ h : q.LineSource m, ‖solve h‖ ≤ C * ‖h‖
  solve_eq : ∀ h : q.LineSource m,
    ((solve h : q.LineSlots (m + 1)), q.lineLower m h) ∈ q.lineGraph P₁ E (m + 1)

/-- Proposition 5.3(ii): the statement that the directional solution operators of order `m` exist,
with the order of the parameters of Proposition 5.3: the number `N` of directions is large depending
on `m` and `cW`; then the constants of the waves, `ℓ`, small `ε`, the rounded odd exponent `p`, the
phase `P₁` and the small operator `E`. The coefficients of `E` are bounded by `ε ^ B` in supremum
through `m + 4` directional derivatives, and the loss is `ε ^ (-c)`. `Nmin`, `c` and `B` depend on
`m` and on the numerical constant `cW`, which is fixed before `N`. The weight exponent `N₀` of the
parameters does not occur in the norms, which have weight one. This is a definition of a
proposition, to be used as a hypothesis; it is not proved here. -/
@[expose] def DirectionalJoinedLinearStatement (m : ℕ) (cW : ℝ) : Prop :=
  ∃ c B Nmin : ℕ, ∀ N ≥ Nmin, ∀ w : JoinedWaveClass N, ∀ ℓ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) →
        ∀ P₁ : Smooth, q.IsWave (m + 4) cW w P₁ →
          ∀ E : JoinedSmallOperator, E.LineSmall q (m + 4) (ε ^ B) →
            Nonempty (DirectionalJoinedLinear q P₁ E m (ε⁻¹ ^ c))

end NLW
