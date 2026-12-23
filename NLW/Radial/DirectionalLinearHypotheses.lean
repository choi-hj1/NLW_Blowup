module

public import NLW.Radial.DirectionalLinearOperator
public import NLW.Radial.JoinedLinearOrderProblem

/-! # The basic estimate and the small perturbation with the directional averages

Sections 5.4 and 5.5, two statements for Proposition 5.3(ii). The first is the basic estimate (5.40)
with weight one for the regularized operator with the directional averages. The second collects the
bounds of the small perturbation of a pair of functions which are used in the estimate of order `m`
in the directional norms: its ordered derivatives, its commutators with the commuted fields of
(5.42), where the words are taken in `∂_Ω` and the scaled rotations, and its words in `Ω · ∂_Θ` and
the frame on the ball. Nothing is proved here about their validity.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- Section 5.4, (5.40): the basic estimate with weight one for the regularized operator with the
directional averages of width `τ` and the terms `j₀ ≤ m`, on the smooth joined fields, for the
energy `orderEnergy 49`. -/
@[expose] def DirectionalLinearBasic (q : JoinedParams) (P₁ : Smooth) (E : JoinedSmallOperator)
    (τ : ℝ) (m : ℕ) (C₀ Cb : ℝ) : Prop :=
  ∀ j₀ ≤ m, ∀ z ∈ q.fieldSpace, q.ε * q.orderEnergy 49 none z ≤
    C₀ * q.orderOuter none (q.directionalOperator P₁ E τ j₀ z).2 +
      Cb * q.orderBall none (q.directionalOperator P₁ E τ j₀ z).1

namespace JoinedParams

variable (q : JoinedParams)

/-- The letters `∂_Ω = Ω · ∂_Θ` and the scaled rotations on the outer interval. -/
@[expose] noncomputable def lineLetter : Unit ⊕ Fin 3 → Derivation ℝ Smooth Smooth :=
  Sum.elim (fun _ => q.outerField (some none)) fun r => q.outerField (some (some r))

/-- The letters `Ω · ∂_Θ` and the scaled rotations on the ball. -/
@[expose] noncomputable def lineBallLetter : Unit ⊕ Fin 3 → Derivation ℝ Ball Ball :=
  smallBallLetter (fun _ : Unit => q.Ω) q.S

/-- The ordered derivative `∂_x^n Y^b u` in the letters `∂_Ω` and the scaled rotations. -/
@[expose] noncomputable def lineOrdered (n : ℕ) (b : List (Unit ⊕ Fin 3)) (u : Smooth) : Smooth :=
  derivationPower joinedSmoothRadial n (derivationWord q.lineLetter b u)

/-- The commuted pair of (5.42) in the letters `∂_Ω` and the scaled rotations: `(Y^b f, Y^b F)` for
`l = 0` and `(0, θ^l ∂_x^l Y^b F)` for `l > 0`. -/
@[expose] noncomputable def linePair (z : Ball × Smooth) (l : ℕ) (b : List (Unit ⊕ Fin 3)) :
    Ball × Smooth :=
  (if l = 0 then derivationWord q.lineBallLetter b z.1 else 0,
    joinedSmoothRadialFunction (joinedOuterTheta q.ε) (contDiff_joinedOuterTheta q.ε) ^ l *
      q.lineOrdered l b z.2)

/-- The small perturbation of the outer equation with the directional averages. -/
@[expose] noncomputable def lineOuterPerturbation (E : JoinedSmallOperator) (τ : ℝ)
    (z : Ball × Smooth) : Smooth :=
  q.sourceTransition (q.directionalBallPart E τ z.1) + q.directionalOuterPart E τ z.2

/-- The small perturbation of the equation on the ball with the directional averages. -/
@[expose] noncomputable def lineBallPerturbation (E : JoinedSmallOperator) (τ : ℝ)
    (z : Ball × Smooth) : Ball :=
  q.directionalBallPart E τ z.1 + q.sourceToBall (q.directionalOuterPart E τ z.2)

end JoinedParams

/-- Section 5.5, the product estimate (5.43) with directional derivatives: the small perturbation of
a pair `z` at order `m`, with weight one, costs at most `R`. The fields are the ordered outer
derivatives of order at most `m - 1`, the commutators with the commuted fields of total order at
most `m` on the outer interval and on the ball, and the words of length at most `m - 1` in `Ω · ∂_Θ`
and the frame on `{κ ≥ K}`. No derivative transverse to `Ω` occurs. -/
structure DirectionalLinearPerturbation (q : JoinedParams) (E : JoinedSmallOperator) (τ : ℝ) (m : ℕ)
    (z : Ball × Smooth) (R : ℝ) : Prop where
  outer : ∀ (n : ℕ) (b : List (Unit ⊕ Fin 3)), n + b.length + 1 ≤ m →
    q.orderOuter none (q.lineOrdered n b (q.lineOuterPerturbation E τ z)) ≤ R
  outer_comm : ∀ (l : ℕ) (b : List (Unit ⊕ Fin 3)), l + b.length ≤ m →
    q.orderOuter none (joinedSmoothRadialFunction (joinedOuterTheta q.ε)
      (contDiff_joinedOuterTheta q.ε) ^ l * q.lineOrdered l b (q.lineOuterPerturbation E τ z) -
        q.lineOuterPerturbation E τ (q.linePair z l b)) ≤ R
  ball : ballFrameIntegral ballTorusMeasure (q.ballWeight none) q.xiCut (fun _ : Unit => q.Ω) (m - 1)
    (q.lineBallPerturbation E τ z) ≤ ENNReal.ofReal (R ^ 2)
  ball_comm : ∀ (l : ℕ) (b : List (Unit ⊕ Fin 3)), l + b.length ≤ m →
    q.orderBall none ((if l = 0 then derivationWord q.lineBallLetter b
      (q.lineBallPerturbation E τ z) else 0) -
        q.lineBallPerturbation E τ (q.linePair z l b)) ≤ R

end NLW
