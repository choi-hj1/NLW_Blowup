module

public import NLW.Radial.JoinedLinearDefsOuterField

import all NLW.Radial.SmallProductRotation

/-! # The regularized joined operator with averages in the direction of time only

Section 5.4, the averages. On the torus the average is taken along `Ω` alone, with the width `τ`, as
in the paper. It is combined with the averages in `x` and over small rotations, and on the ball with
the average over small hyperbolic balls. No average transverse to `Ω` is needed, since
`DirectionalLinearSolve` solves the equation without a compactness argument. This covers
coefficients whose derivatives transverse to `Ω` are not small.

This file defines the averages `directionalOuterAverage` and `directionalBallAverage`, the calculus
of the outer equation and the regularized operator with these averages. The outer average commutes
with `∂_x`, the torus derivatives and the scaled rotations. For `τ = 0` they are the identity, and
the operator is `L + ∂_x P₁ ∂_x + j₀ (∂_x P₁) ∂_x` plus the small operator, as in (5.8) with the
additional term of (5.39).
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

section Average

/-- The direction `Ω` of the time in the variables of the ball. -/
@[expose] def directionalBallUnit (Ω : ℝ × ℝ) : Cell := (Ω, 0)

/-- The direction `Ω` of the time in the outer variables. -/
@[expose] def directionalOuterUnit (Ω : ℝ × ℝ) : Outer := (0, Ω, 0)

/-- The tangential part of the directional average on the outer interval: the average over small
rotations followed by the average of width `τ` along `Ω`. -/
@[expose] noncomputable def directionalTangentialAverage (S : ℝ) (Ω : ℝ × ℝ) (τ : ℝ) :
    Smooth →ₗ[ℝ] Smooth :=
  joinedSmoothAverage (directionalOuterUnit Ω) τ ∘ₗ joinedLinearRotationAverage S τ

/-- The directional average on the outer interval: in `x`, along `Ω` and over small rotations. -/
@[expose] noncomputable def directionalOuterAverage (S : ℝ) (Ω : ℝ × ℝ) (τ : ℝ) :
    Smooth →ₗ[ℝ] Smooth :=
  smallOuterAverage (directionalTangentialAverage S Ω τ) τ

/-- The directional average on the ball: along `Ω` and over the hyperbolic ball of radius
`arsinh |τ|` with a radial density. -/
@[expose] noncomputable def directionalBallAverage (Ω : ℝ × ℝ) (τ : ℝ) : Ball →ₗ[ℝ] Ball :=
  joinedSmoothAverage (directionalBallUnit Ω) τ ∘ₗ joinedLinearBoostAverage τ

theorem directionalOuterAverage_zero (S : ℝ) (Ω : ℝ × ℝ) :
    directionalOuterAverage S Ω 0 = LinearMap.id :=
  LinearMap.ext fun f => by
    change joinedSmoothAverage _ 0 (joinedSmoothAverage _ 0 (joinedLinearRotationAverage S 0 f)) = f
    rw [joinedLinearRotationAverage_zero, joinedSmoothAverage_zero, joinedSmoothAverage_zero]

theorem directionalBallAverage_zero (Ω : ℝ × ℝ) : directionalBallAverage Ω 0 = LinearMap.id :=
  LinearMap.ext fun f => by
    change joinedSmoothAverage _ 0 (joinedLinearBoostAverage 0 f) = f
    rw [joinedLinearBoostAverage_zero, joinedSmoothAverage_zero]

variable {S : ℝ} (hS : 0 < S) (Ω : ℝ × ℝ) (τ : ℝ)

include hS

/-- The directional average commutes with `∂_x`. -/
theorem directionalOuterAverage_radial (f : Smooth) :
    joinedSmoothRadial (directionalOuterAverage S Ω τ f) =
      directionalOuterAverage S Ω τ (joinedSmoothRadial f) := by
  have h : joinedSmoothRadial (joinedLinearRotationAverage S τ f) =
      joinedLinearRotationAverage S τ (joinedSmoothRadial f) :=
    average_fixed (smallRotationFamily_joinedLinearWidth hS τ).continuous f _
      fun M => outerRotation_fixed M rfl
  change joinedSmoothRadial (joinedSmoothAverage _ τ (joinedSmoothAverage _ τ
    (joinedLinearRotationAverage S τ f))) = _
  rw [joinedSmoothRadial, joinedAffineDerivation_average _ rfl,
    joinedAffineDerivation_average _ rfl]
  exact congrArg _ (congrArg _ h)

/-- The directional average commutes with the torus derivatives and the scaled rotations. -/
theorem directionalOuterAverage_letter (j : Fin 2 ⊕ Fin 3) (f : Smooth) :
    joinedSmoothLetter S j (directionalOuterAverage S Ω τ f) =
      directionalOuterAverage S Ω τ (joinedSmoothLetter S j f) := by
  have hR := smallRotationFamily_joinedLinearWidth hS τ
  change joinedSmoothLetter S j (joinedSmoothAverage _ τ (joinedSmoothAverage _ τ
    (joinedLinearRotationAverage S τ f))) = _
  cases j with
  | inl i =>
    have h : joinedSmoothLetter S (Sum.inl i) (joinedLinearRotationAverage S τ f) =
        joinedLinearRotationAverage S τ (joinedSmoothLetter S (Sum.inl i) f) :=
      average_fixed hR.continuous f _ fun M => outerRotation_fixed M rfl
    rw [joinedSmoothLetter, joinedAffineDerivation_average _ rfl,
      joinedAffineDerivation_average _ rfl]
    exact congrArg _ (congrArg _ h)
  | inr k =>
    have h : joinedSmoothLetter S (Sum.inr k) (joinedLinearRotationAverage S τ f) =
        joinedLinearRotationAverage S τ (joinedSmoothLetter S (Sum.inr k) f) :=
      average_rotation hR f k
    rw [joinedSmoothLetter, joinedAffineDerivation_average _ (joinedOuterRotation_eq_zero S k rfl),
      joinedAffineDerivation_average _ (joinedOuterRotation_eq_zero S k rfl)]
    exact congrArg _ (congrArg _ h)

end Average

namespace JoinedParams

variable (q : JoinedParams)

/-- The calculus of the outer equation with the directional average. The letters are the two torus
derivatives and the scaled rotations, as in (5.42). -/
@[expose] noncomputable def directionalCalculus (P₁ : Smooth) (τ : ℝ) :
    JoinedOuterCalculus (Fin 2 ⊕ Fin 3) Smooth :=
  joinedSmoothCalculus q.S q.Ω (Real.sqrt (1 + 2 * q.α)) (q.ε * radialConjugationB q.α)
    q.contDiff_outerP q.contDiff_outerB q.contDiff_outerQ (contDiff_joinedOuterTheta q.ε) P₁
    (directionalOuterAverage q.S q.Ω τ) (directionalOuterAverage_radial q.S_pos q.Ω τ)
    (directionalOuterAverage_letter q.S_pos q.Ω τ)

/-- The part of the small operator near and below the interface with the directional average. -/
@[expose] noncomputable def directionalOuterPart (E : JoinedSmallOperator) (τ : ℝ) :
    Smooth →ₗ[ℝ] Smooth :=
  directionalOuterAverage q.S q.Ω τ ∘ₗ LinearMap.mulLeft ℝ q.innerCutoff ∘ₗ q.smallOuter E ∘ₗ
    directionalOuterAverage q.S q.Ω τ

/-- The part of the small operator inside the ball with the directional average. -/
@[expose] noncomputable def directionalBallPart (E : JoinedSmallOperator) (τ : ℝ) :
    Ball →ₗ[ℝ] Ball :=
  directionalBallAverage q.Ω τ ∘ₗ LinearMap.mulLeft ℝ q.ballOuterCutoff ∘ₗ q.smallBall E ∘ₗ
    directionalBallAverage q.Ω τ

/-- Section 5.4, (5.37) and (5.39): the regularized joined operator with the directional averages,
on pairs of smooth functions. -/
@[expose] noncomputable def directionalOperator (P₁ : Smooth) (E : JoinedSmallOperator) (τ : ℝ)
    (j₀ : ℕ) : Ball × Smooth →ₗ[ℝ] Ball × Smooth :=
  LinearMap.prod
    ((q.ballOperator + q.directionalBallPart E τ) ∘ₗ LinearMap.fst ℝ Ball Smooth +
      q.sourceToBall ∘ₗ q.directionalOuterPart E τ ∘ₗ LinearMap.snd ℝ Ball Smooth)
    (((q.directionalCalculus P₁ τ).linearOperator j₀ + q.directionalOuterPart E τ) ∘ₗ
        LinearMap.snd ℝ Ball Smooth +
      q.sourceTransition ∘ₗ q.directionalBallPart E τ ∘ₗ LinearMap.fst ℝ Ball Smooth)

theorem directionalOperator_fst (P₁ : Smooth) (E : JoinedSmallOperator) (τ : ℝ) (j₀ : ℕ)
    (z : Ball × Smooth) : (q.directionalOperator P₁ E τ j₀ z).1 = q.ballOperator z.1 +
      q.directionalBallPart E τ z.1 + q.sourceToBall (q.directionalOuterPart E τ z.2) := rfl

theorem directionalOperator_snd (P₁ : Smooth) (E : JoinedSmallOperator) (τ : ℝ) (j₀ : ℕ)
    (z : Ball × Smooth) : (q.directionalOperator P₁ E τ j₀ z).2 = (q.directionalCalculus P₁ τ).L z.2 +
      (q.directionalCalculus P₁ τ).T j₀ z.2 + q.directionalOuterPart E τ z.2 +
        q.sourceTransition (q.directionalBallPart E τ z.1) := rfl

/-- The large term with the directional average, written out. -/
theorem directionalCalculus_T (P₁ : Smooth) (τ : ℝ) (j₀ : ℕ) (F : Smooth) :
    (q.directionalCalculus P₁ τ).T j₀ F =
      joinedSmoothRadial (directionalOuterAverage q.S q.Ω τ
        (P₁ * directionalOuterAverage q.S q.Ω τ (joinedSmoothRadial F))) +
      j₀ • directionalOuterAverage q.S q.Ω τ
        (joinedSmoothRadial P₁ * directionalOuterAverage q.S q.Ω τ (joinedSmoothRadial F)) := rfl

/-- Section 5.1, (5.3): the unperturbed operator in the fields `∂_x, D₀` (`D₀` is `∂_Ω` in the
paper) and the rotations. -/
theorem directionalCalculus_L_eq (P₁ : Smooth) (τ : ℝ) (F : Smooth) :
    (q.directionalCalculus P₁ τ).L F =
    joinedSmoothRadial (joinedSmoothRadialFunction _ q.contDiff_outerP * q.outerField none F) +
      Real.sqrt (1 + 2 * q.α) • q.outerField (some none) (q.outerField none F) -
      (q.ε * radialConjugationB q.α) • q.outerField none F +
      (1 / 4 : ℝ) • (joinedSmoothRadialFunction _ q.contDiff_outerB *
        ∑ i, q.outerField (some (some i)) (q.outerField (some (some i)) F)) -
      joinedSmoothRadialFunction _ q.contDiff_outerQ * F := by
  have h (u : Smooth) : (q.directionalCalculus P₁ τ).D₀ u = q.outerField (some none) u := by
    rw [JoinedOuterCalculus.D₀_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
    change (q.Ω.1 • joinedSmoothLetter q.S (Sum.inl 0) u + q.Ω.2 • joinedSmoothLetter q.S (Sum.inl 1) u) +
      ∑ i : Fin 3, (0 : ℝ) • joinedSmoothLetter q.S (Sum.inr i) u = _
    simp only [zero_smul, Finset.sum_const_zero, add_zero]
    rfl
  have h' (u : Smooth) : (q.directionalCalculus P₁ τ).lap u =
      ∑ i, q.outerField (some (some i)) (q.outerField (some (some i)) u) := by
    rw [JoinedOuterCalculus.lap_apply, Fintype.sum_sum_type]
    change ∑ i : Fin 2, (0 : ℝ) • joinedSmoothLetter q.S (Sum.inl i) (joinedSmoothLetter q.S (Sum.inl i) u) +
      ∑ i : Fin 3, (1 : ℝ) • joinedSmoothLetter q.S (Sum.inr i) (joinedSmoothLetter q.S (Sum.inr i) u) = _
    simp only [zero_smul, Finset.sum_const_zero, zero_add, one_smul]
    rfl
  rw [JoinedOuterCalculus.L, h, h']
  rfl

/-- The unperturbed outer operator does not depend on the average. -/
theorem directionalCalculus_L (P₁ : Smooth) (τ : ℝ) (P₁' : Smooth) (τ' : ℝ) (F : Smooth) :
    (q.directionalCalculus P₁ τ).L F = (q.calculus P₁' τ').L F := by
  rw [directionalCalculus_L_eq, outerOperator_eq]

theorem directionalOuterPart_zero (E : JoinedSmallOperator) :
    q.directionalOuterPart E 0 = q.averagedOuter E 0 := by
  rw [directionalOuterPart, averagedOuter, directionalOuterAverage_zero, joinedLinearOuterAverage_zero]

theorem directionalBallPart_zero (E : JoinedSmallOperator) :
    q.directionalBallPart E 0 = q.averagedBall E 0 := by
  rw [directionalBallPart, averagedBall, directionalBallAverage_zero, joinedLinearBallAverage_zero]

/-- For `τ = 0` the large term is the one without averages. -/
theorem directionalCalculus_T_zero (P₁ : Smooth) (j₀ : ℕ) (F : Smooth) :
    (q.directionalCalculus P₁ 0).T j₀ F = (q.calculus P₁ 0).T j₀ F := by
  have h : (q.calculus P₁ 0).T j₀ F = joinedSmoothRadial (joinedLinearOuterAverage q.S 0
        (P₁ * joinedLinearOuterAverage q.S 0 (joinedSmoothRadial F))) +
      j₀ • joinedLinearOuterAverage q.S 0
        (joinedSmoothRadial P₁ * joinedLinearOuterAverage q.S 0 (joinedSmoothRadial F)) := rfl
  rw [h, directionalCalculus_T, directionalOuterAverage_zero, joinedLinearOuterAverage_zero]

/-- For `τ = 0` the operator with the directional averages is the operator (5.8) without averages,
with the additional term of (5.39) for `j₀`. -/
theorem directionalOperator_zero (P₁ : Smooth) (E : JoinedSmallOperator) (j₀ : ℕ) :
    q.directionalOperator P₁ E 0 j₀ = q.smoothOperator P₁ E 0 j₀ :=
  LinearMap.ext fun z => Prod.ext
    (by rw [directionalOperator_fst, smoothOperator_fst, directionalBallPart_zero,
      directionalOuterPart_zero])
    (by rw [directionalOperator_snd, smoothOperator_snd, directionalBallPart_zero,
      directionalOuterPart_zero, directionalCalculus_T_zero, q.directionalCalculus_L P₁ 0 P₁ 0])

end JoinedParams

end NLW
