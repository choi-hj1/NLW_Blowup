module

public import NLW.Acoustic.JoinedLinearLineOperator
import NLW.Radial.JoinedLinearDefsBallField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The coefficients of the joined operator in the directional fields

Section 5.1, (5.1), (5.3) and (5.8): the operators contain only the derivatives `∂_τ` and the frame
`E_i` on the ball, and only `∂_x`, `D₀` (`∂_Ω` in the paper) and the scaled rotations on the outer
interval. The file writes `L_b + E` and `L_x + ∂_x P₁ ∂_x + E` with explicit coefficients in these
fields.
-/

public section

open Finset
open scoped ContDiff

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedSmallOperator

/-- The coefficients of a small operator on the ball. -/
@[expose] def lineBall (E : JoinedSmallOperator) : LineCoefficients (Option (Fin 3)) Ball :=
  ⟨E.ball₂, E.ball₁, E.ball₀⟩

/-- The coefficients of a small operator on the outer interval. -/
@[expose] def lineOuter (E : JoinedSmallOperator) :
    LineCoefficients (Option (Option (Fin 3))) Smooth :=
  ⟨E.outer₂, E.outer₁, E.outer₀⟩

theorem lineBall_apply (E : JoinedSmallOperator) (q : JoinedParams) (f : Ball) :
    E.lineBall.apply q.ballField f = q.smallBall E f := by
  simp only [JoinedParams.smallBall, LinearMap.add_apply, LinearMap.sum_apply]
  rfl

theorem lineOuter_apply (E : JoinedSmallOperator) (q : JoinedParams) (F : Smooth) :
    E.lineOuter.apply q.outerField F = q.smallOuter E F := by
  simp only [JoinedParams.smallOuter, LinearMap.add_apply, LinearMap.sum_apply]
  rfl

end JoinedSmallOperator

/-- The coefficients of a first order operator without a term of order zero. -/
@[expose] def LineCoefficients.ofField {I A : Type*} [Zero A] (a : I → A) : LineCoefficients I A :=
  ⟨fun _ _ => 0, a, 0⟩

theorem LineCoefficients.ofField_apply {I A : Type*} [Fintype I] [CommRing A] [Algebra ℝ A]
    (a : I → A) (X : I → Derivation ℝ A A) (f : A) :
    (LineCoefficients.ofField a).apply X f = ∑ i, a i * X i f := by
  simp only [apply, ofField, zero_mul, sum_const_zero, zero_add, add_zero]

namespace JoinedParams

variable (q : JoinedParams)

section OuterInterval

/-- The coefficients of `L_x + ∂_x P₁ ∂_x`. -/
@[expose] noncomputable def lineOuterBase (P₁ : Smooth) :
    LineCoefficients (Option (Option (Fin 3))) Smooth where
  two
    | none, none => (q.calculus P₁ 0).P + P₁
    | some none, none => algebraMap ℝ Smooth (q.calculus P₁ 0).k
    | some (some i), some (some j) => if i = j then (1 / 4 : ℝ) • (q.calculus P₁ 0).b else 0
    | _, _ => 0
  one
    | none => joinedSmoothRadial (q.calculus P₁ 0).P + joinedSmoothRadial P₁ -
        algebraMap ℝ Smooth (q.calculus P₁ 0).e
    | some _ => 0
  zero := -(q.calculus P₁ 0).q

theorem lineOuterBase_apply (P₁ F : Smooth) : (q.lineOuterBase P₁).apply q.outerField F =
    (q.calculus P₁ 0).L F + joinedSmoothRadial (P₁ * joinedSmoothRadial F) := by
  have hlap : (q.calculus P₁ 0).lap F = ∑ i : Fin 3, joinedSmoothLetter q.S (Sum.inr i)
      (joinedSmoothLetter q.S (Sum.inr i) F) := by
    rw [JoinedOuterCalculus.lap_apply, Fintype.sum_sum_type]
    have h₁ : ∑ i : Fin 2, (q.calculus P₁ 0).rot (Sum.inl i) • (q.calculus P₁ 0).Y (Sum.inl i)
        ((q.calculus P₁ 0).Y (Sum.inl i) F) = 0 := sum_eq_zero fun i _ => zero_smul ℝ _
    rw [h₁, zero_add]
    exact sum_congr rfl fun i _ => one_smul ℝ _
  have hD : (q.calculus P₁ 0).D₀ ((q.calculus P₁ 0).dx F) =
      q.outerField (some none) (joinedSmoothRadial F) :=
    congrArg (fun T : Smooth →ₗ[ℝ] Smooth => T (joinedSmoothRadial F))
      (q.calculus_frame P₁ 0 (some none))
  have h₂ : ∑ i, ∑ j, (q.lineOuterBase P₁).two i j * q.outerField i (q.outerField j F) =
      ((q.calculus P₁ 0).P + P₁) * joinedSmoothRadial (joinedSmoothRadial F) +
        (q.calculus P₁ 0).k • q.outerField (some none) (joinedSmoothRadial F) +
          (1 / 4 : ℝ) • ((q.calculus P₁ 0).b * ∑ i : Fin 3, joinedSmoothLetter q.S (Sum.inr i)
            (joinedSmoothLetter q.S (Sum.inr i) F)) := by
    simp only [Fintype.sum_option, lineOuterBase, zero_mul, sum_const_zero, add_zero, zero_add,
      ite_mul, sum_ite_eq, mem_univ, ite_true]
    rw [add_assoc, mul_sum, smul_sum]
    refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) ?_ (sum_congr rfl fun i _ => ?_))
    · rw [Algebra.smul_def]
      rfl
    · exact smul_mul_assoc _ _ _
  have h₃ : ∑ i, (q.lineOuterBase P₁).one i * q.outerField i F =
      (joinedSmoothRadial (q.calculus P₁ 0).P + joinedSmoothRadial P₁ -
        algebraMap ℝ Smooth (q.calculus P₁ 0).e) * joinedSmoothRadial F := by
    simp only [Fintype.sum_option, lineOuterBase, zero_mul, sum_const_zero, add_zero]
    rfl
  rw [LineCoefficients.apply, h₂, h₃, JoinedOuterCalculus.L, hlap, hD]
  change _ + _ + -(q.calculus P₁ 0).q * F = joinedSmoothRadial ((q.calculus P₁ 0).P *
    joinedSmoothRadial F) + _ - (q.calculus P₁ 0).e • joinedSmoothRadial F + _ - _ + _
  simp only [Derivation.leibniz, smul_eq_mul, Algebra.smul_def]
  ring

/-- The coefficients of the operator `L_x + ∂_x P₁ ∂_x + E` on the outer interval. -/
@[expose] noncomputable def lineOuterCoefficients (P₁ : Smooth) (E : JoinedSmallOperator) :
    LineCoefficients (Option (Option (Fin 3))) Smooth :=
  (q.lineOuterBase P₁).add E.lineOuter

theorem lineOuterCoefficients_apply (P₁ : Smooth) (E : JoinedSmallOperator) (F : Smooth) :
    (q.lineOuterCoefficients P₁ E).apply q.outerField F =
      (q.calculus P₁ 0).L F + joinedSmoothRadial (P₁ * joinedSmoothRadial F) +
        q.smallOuter E F := by
  rw [lineOuterCoefficients, LineCoefficients.add_apply, lineOuterBase_apply, E.lineOuter_apply]

end OuterInterval

section BallRegion

/-- The field `∂_τ` in the frame of the ball. -/
@[expose] noncomputable def lineTimeRow : Option (Fin 3) → Ball
  | none => 1
  | some _ => 0

/-- The field `Y · ∂_Y` in the frame of the ball. -/
@[expose] noncomputable def lineEulerRow : Option (Fin 3) → Ball
  | none => 0
  | some j => joinedLinearEulerCoefficient j

/-- A constant field in the frame of the ball. -/
@[expose] noncomputable def lineConstantRow (i : Fin 3) : Option (Fin 3) → Ball
  | none => 0
  | some j => (if i = j then 1 else 0) - joinedLinearFrameCoefficient i *
      joinedLinearEulerCoefficient j

/-- The velocity field `v ∂_ξ` in the frame of the ball. -/
@[expose] noncomputable def lineVelocityRow (j : Option (Fin 3)) : Ball :=
  ballRadialFunction (ballVelocityFactor q.v) (contDiff_ballVelocityFactor q.isBallProfile.smooth)
    (even_ballVelocityFactor q.isBallProfile.odd) * lineEulerRow j

theorem lineTimeRow_apply (f : Ball) :
    ∑ j, lineTimeRow j * q.ballField j f = ballTimeField q.ε q.Ω f := by
  simp only [Fintype.sum_option, lineTimeRow, one_mul, zero_mul, sum_const_zero, add_zero]
  rfl

theorem lineEulerRow_apply (f : Ball) :
    ∑ j, lineEulerRow j * q.ballField j f = ballEulerField f := by
  rw [ballEulerField_eq_frame]
  simp only [Fintype.sum_option, lineEulerRow, zero_mul, zero_add]
  rfl

theorem lineConstantRow_apply (i : Fin 3) (f : Ball) :
    ∑ j, lineConstantRow i j * q.ballField j f = ballConstantField (ballFrame i) f := by
  rw [ballConstantField_eq_frame, ballEulerField_eq_frame]
  simp only [Fintype.sum_option, lineConstantRow, zero_mul, zero_add, sub_mul, sum_sub_distrib,
    ite_mul, one_mul, sum_ite_eq, mem_univ, ite_true, mul_sum, mul_assoc]
  rfl

theorem lineVelocityRow_apply (f : Ball) :
    ∑ j, q.lineVelocityRow j * q.ballField j f = ballVelocityMap q.isBallProfile f := by
  simp only [lineVelocityRow, mul_assoc, ← mul_sum, lineEulerRow_apply]
  rfl

/-- The coefficients of the operator `L_b` in the frame of the ball. -/
@[expose] noncomputable def lineBallBase : LineCoefficients (Option (Fin 3)) Ball :=
  let X := q.ballField
  let V := q.lineVelocityRow
  let k : Ball := algebraMap ℝ Ball (1 + 2 * q.α)
  ((((((LineCoefficients.comp X (lineConstantRow 0) (lineConstantRow 0)).add
    (LineCoefficients.comp X (lineConstantRow 1) (lineConstantRow 1))).add
    (LineCoefficients.comp X (lineConstantRow 2) (lineConstantRow 2))).add
    (LineCoefficients.comp X lineEulerRow lineEulerRow)).add
    ((LineCoefficients.ofField lineEulerRow).scale (algebraMap ℝ Ball 2))).add
    ((LineCoefficients.comp X V V).scale (-ballRadialFunction (ballRatio q.α q.v)
      (contDiff_ballRatio q.isBallProfile.smooth q.isBallProfile.one_sub_ne)
        (even_ballRatio q.isBallProfile.odd)))).add
    (((LineCoefficients.ofField V).scale (-ballRadialFunction (ballRatioSlope q.α q.v)
      (contDiff_ballRatioSlope q.isBallProfile.smooth q.isBallProfile.one_sub_ne)
        (even_ballRatioSlope q.isBallProfile.odd))).add
    (((LineCoefficients.comp X V lineTimeRow).scale (-(algebraMap ℝ Ball 2 * k))).add
    ((LineCoefficients.comp X lineTimeRow lineTimeRow).scale (-(k * ballRadialFunction
      (fun s => 1 - q.v s ^ 2) (contDiff_const.sub (q.isBallProfile.smooth.pow 2))
        (fun s => by simp only [q.isBallProfile.odd s, neg_sq]))))))

theorem lineBallBase_apply (f : Ball) : q.lineBallBase.apply q.ballField f = q.ballOperator f := by
  have h := ballActualOperator_apply q.isBallProfile q.α q.ε q.Ω f
  change _ = ballActualOperator q.isBallProfile q.α q.ε q.Ω f
  rw [h, ballFlatLaplacian_apply]
  simp only [lineBallBase, LineCoefficients.add_apply, LineCoefficients.scale_apply,
    LineCoefficients.comp_apply, LineCoefficients.ofField_apply, lineConstantRow_apply,
    lineEulerRow_apply, lineVelocityRow_apply, lineTimeRow_apply, Fin.sum_univ_three,
    Algebra.smul_def, map_mul]
  ring

/-- The coefficients of the operator `L_b + E` on the ball. -/
@[expose] noncomputable def lineBallCoefficients (E : JoinedSmallOperator) :
    LineCoefficients (Option (Fin 3)) Ball :=
  q.lineBallBase.add E.lineBall

theorem lineBallCoefficients_apply (E : JoinedSmallOperator) (f : Ball) :
    (q.lineBallCoefficients E).apply q.ballField f = q.ballOperator f + q.smallBall E f := by
  rw [lineBallCoefficients, LineCoefficients.add_apply, lineBallBase_apply, E.lineBall_apply]

end BallRegion

end JoinedParams

end NLW
