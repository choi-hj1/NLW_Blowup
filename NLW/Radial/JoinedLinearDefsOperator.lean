module

public import NLW.Radial.JoinedLinearDefsAverage
public import NLW.Radial.JoinedLinearDefsSpace

/-! # The regularized joined operator

Section 5.4, (5.37). For a large coefficient `P₁` on the outer interval and a small second-order
operator `E` with representations on both sides, the regularized operator is

* on the outer interval `L_x F + ∂_x Π_τ P₁ Π_τ F_x + j₀ Π_τ (∂_x P₁) Π_τ F_x` plus the small terms,
* on the ball `L_b f` plus the small terms.

The small operator is split by a partition of unity in `κ`. The part supported in `κ < 1.3 K` is
averaged in the outer representation, also across the interface, and the part supported in
`κ > 1.1 K` is averaged on the ball. Each part enters the equation of the other representation
through the change of representation of the sources.

This file does not prove that the two parts combine when `τ = 0` and `j₀ = 0`. That is proved in
`NLW.Acoustic.JoinedLinearLineOperator`, on smooth joined fields. `JoinedParams.lineOperator_outer`:
for `x ≤ x_c` and `|y| = 1` the outer component is `L_x F + ∂_x (P₁ ∂_x F) + E F`.
`JoinedParams.lineOperator_ball`: for `κ ≥ K` the ball component is `L_b f + E f`, assuming that
`E` respects the change of representation near the interface (the field `transition` of
`JoinedSmallOperator.Small`).
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- A differential operator of order at most two with smooth coefficients, written on the outer
interval in the fields `∂_x, D₀` (`D₀` is `∂_Ω` in the paper) and the scaled rotations and on the
ball in the fields `D_a` (the derivative in the slow time) and the orthonormal frame `E_i`. -/
structure JoinedSmallOperator where
  /-- The coefficients of the second-order terms on the outer interval. -/
  outer₂ : Option (Option (Fin 3)) → Option (Option (Fin 3)) → Smooth
  /-- The coefficients of the first-order terms on the outer interval. -/
  outer₁ : Option (Option (Fin 3)) → Smooth
  /-- The coefficient of order zero on the outer interval. -/
  outer₀ : Smooth
  /-- The coefficients of the second-order terms on the ball. -/
  ball₂ : Option (Fin 3) → Option (Fin 3) → Ball
  /-- The coefficients of the first-order terms on the ball. -/
  ball₁ : Option (Fin 3) → Ball
  /-- The coefficient of order zero on the ball. -/
  ball₀ : Ball

namespace JoinedOuterCalculus

variable {J A : Type*} [Fintype J] [CommRing A] [Algebra ℝ A]

/-- The operator `L_x + T_{j₀}` of a calculus as a linear map. -/
@[expose] noncomputable def linearOperator (d : JoinedOuterCalculus J A) (j₀ : ℕ) : A →ₗ[ℝ] A :=
  d.dx.toLinearMap ∘ₗ LinearMap.mulLeft ℝ d.P ∘ₗ d.dx.toLinearMap +
    d.k • (d.D₀ ∘ₗ d.dx.toLinearMap) - d.e • d.dx.toLinearMap +
      (1 / 4 : ℝ) • (LinearMap.mulLeft ℝ d.b ∘ₗ d.lap) - LinearMap.mulLeft ℝ d.q +
    (d.dx.toLinearMap ∘ₗ d.av ∘ₗ LinearMap.mulLeft ℝ d.P₁ ∘ₗ d.av ∘ₗ d.dx.toLinearMap +
      j₀ • (d.av ∘ₗ LinearMap.mulLeft ℝ (d.dx d.P₁) ∘ₗ d.av ∘ₗ d.dx.toLinearMap))

theorem linearOperator_apply (d : JoinedOuterCalculus J A) (j₀ : ℕ) (F : A) :
    d.linearOperator j₀ F = d.L F + d.T j₀ F := rfl

end JoinedOuterCalculus

namespace JoinedParams

variable (q : JoinedParams)

/-- The calculus of the outer equation with the averages `Π_τ` in all variables. -/
@[expose] noncomputable def calculus (P₁ : Smooth) (τ : ℝ) :
    JoinedOuterCalculus (Fin 2 ⊕ Fin 3) Smooth :=
  joinedSmoothCalculus q.S q.Ω (Real.sqrt (1 + 2 * q.α)) (q.ε * radialConjugationB q.α)
    q.contDiff_outerP q.contDiff_outerB q.contDiff_outerQ (contDiff_joinedOuterTheta q.ε) P₁
    (joinedLinearOuterAverage q.S τ) (joinedLinearOuterAverage_radial q.S_pos τ)
    (joinedLinearOuterAverage_letter q.S_pos τ)

theorem calculus_frame (P₁ : Smooth) (τ : ℝ) (k : Option (Option (Fin 3))) :
    (q.calculus P₁ τ).frame k = (q.outerField k).toLinearMap := by
  match k with
  | none => rfl
  | some none =>
    refine LinearMap.ext fun F => ?_
    change (q.calculus P₁ τ).D₀ F = q.Ω.1 • joinedSmoothLetter q.S (Sum.inl 0) F +
      q.Ω.2 • joinedSmoothLetter q.S (Sum.inl 1) F
    rw [JoinedOuterCalculus.D₀_apply]
    simp [calculus, joinedSmoothCalculus, Fintype.sum_sum_type, Fin.sum_univ_two]
  | some (some i) => rfl

/-- The part of the partition of unity on the outer interval supported in `κ < 1.3 K`. -/
@[expose] noncomputable def innerCutoff : Smooth :=
  joinedSmoothRadialFunction (fun x => joinedShellErrorCutoff q.K (1 + q.ε * x))
    ((contDiff_joinedShellErrorCutoff q.K).comp (contDiff_const.add (contDiff_const.mul contDiff_id)))

/-- The part of the partition of unity on the ball supported in `κ > 1.1 K`. -/
@[expose] noncomputable def ballOuterCutoff : Ball :=
  q.ballCutoff (fun κ => 1 - joinedShellErrorCutoff q.K κ)
    (contDiff_const.sub (contDiff_joinedShellErrorCutoff q.K)) 1 fun κ hκ => by
      rw [joinedShellErrorCutoff_eq_zero q.K_pos (by linarith [q.K_pos]), sub_zero]

/-- The small operator on the outer interval. -/
@[expose] noncomputable def smallOuter (E : JoinedSmallOperator) : Smooth →ₗ[ℝ] Smooth :=
  ∑ k, ∑ n, LinearMap.mulLeft ℝ (E.outer₂ k n) ∘ₗ (q.outerField k).toLinearMap ∘ₗ
      (q.outerField n).toLinearMap +
    ∑ k, LinearMap.mulLeft ℝ (E.outer₁ k) ∘ₗ (q.outerField k).toLinearMap +
      LinearMap.mulLeft ℝ E.outer₀

theorem smallOuter_eq (E : JoinedSmallOperator) (P₁ : Smooth) (τ : ℝ) :
    q.smallOuter E = (q.calculus P₁ τ).smallOperator E.outer₂ E.outer₁ E.outer₀ := by
  simp only [smallOuter, JoinedOuterCalculus.smallOperator, calculus_frame]

/-- The small operator on the ball. -/
@[expose] noncomputable def smallBall (E : JoinedSmallOperator) : Ball →ₗ[ℝ] Ball :=
  ∑ k, ∑ n, LinearMap.mulLeft ℝ (E.ball₂ k n) ∘ₗ (q.ballField k).toLinearMap ∘ₗ
      (q.ballField n).toLinearMap +
    ∑ k, LinearMap.mulLeft ℝ (E.ball₁ k) ∘ₗ (q.ballField k).toLinearMap +
      LinearMap.mulLeft ℝ E.ball₀

/-- The averaged part of the small operator near and below the interface. -/
@[expose] noncomputable def averagedOuter (E : JoinedSmallOperator) (τ : ℝ) : Smooth →ₗ[ℝ] Smooth :=
  joinedLinearOuterAverage q.S τ ∘ₗ LinearMap.mulLeft ℝ q.innerCutoff ∘ₗ q.smallOuter E ∘ₗ
    joinedLinearOuterAverage q.S τ

/-- The averaged part of the small operator inside the ball. -/
@[expose] noncomputable def averagedBall (E : JoinedSmallOperator) (τ : ℝ) : Ball →ₗ[ℝ] Ball :=
  joinedLinearBallAverage τ ∘ₗ LinearMap.mulLeft ℝ q.ballOuterCutoff ∘ₗ q.smallBall E ∘ₗ
    joinedLinearBallAverage τ

/-- Section 5.4, (5.37) and (5.39): the regularized joined operator on pairs of smooth functions. -/
@[expose] noncomputable def smoothOperator (P₁ : Smooth) (E : JoinedSmallOperator) (τ : ℝ)
    (j₀ : ℕ) : Ball × Smooth →ₗ[ℝ] Ball × Smooth :=
  LinearMap.prod
    ((q.ballOperator + q.averagedBall E τ) ∘ₗ LinearMap.fst ℝ Ball Smooth +
      q.sourceToBall ∘ₗ q.averagedOuter E τ ∘ₗ LinearMap.snd ℝ Ball Smooth)
    (((q.calculus P₁ τ).linearOperator j₀ + q.averagedOuter E τ) ∘ₗ LinearMap.snd ℝ Ball Smooth +
      q.sourceTransition ∘ₗ q.averagedBall E τ ∘ₗ LinearMap.fst ℝ Ball Smooth)

theorem smoothOperator_fst (P₁ : Smooth) (E : JoinedSmallOperator) (τ : ℝ) (j₀ : ℕ)
    (z : Ball × Smooth) : (q.smoothOperator P₁ E τ j₀ z).1 = q.ballOperator z.1 +
      q.averagedBall E τ z.1 + q.sourceToBall (q.averagedOuter E τ z.2) := rfl

theorem smoothOperator_snd (P₁ : Smooth) (E : JoinedSmallOperator) (τ : ℝ) (j₀ : ℕ)
    (z : Ball × Smooth) : (q.smoothOperator P₁ E τ j₀ z).2 = (q.calculus P₁ τ).L z.2 +
      (q.calculus P₁ τ).T j₀ z.2 + q.averagedOuter E τ z.2 +
        q.sourceTransition (q.averagedBall E τ z.1) := rfl

/-- The jet of order `j - 1` of the operator applied to a smooth joined field. -/
@[expose] noncomputable def operatorJet (P₁ : Smooth) (E : JoinedSmallOperator) (j : ℕ)
    (i₀ : Option UnitSphere) : q.fieldSpace →ₗ[ℝ] q.SourceSlots (j - 1) i₀ :=
  q.sourceJet (j - 1) i₀ ∘ₗ q.smoothOperator P₁ E 0 0 ∘ₗ q.fieldSpace.subtype

/-- The operator on the fields of order `j`, with values in the slots of order `j - 1`. It is the
extension of `smoothOperator P₁ E 0 0` from the smooth jets, and is meaningful only under the bound
`‖jet (smoothOperator z)‖ ≤ C ‖jet z‖`, which gives the formula `operator_fieldJet_of_bound`. For
`1 ≤ j` the bound is proved in `NLW.Radial.JoinedLinearDefsBound`. For `j = 0` no bound is
claimed. -/
@[expose] noncomputable def operator (P₁ : Smooth) (E : JoinedSmallOperator) (j : ℕ)
    (i₀ : Option UnitSphere) : q.Field j i₀ →L[ℝ] q.SourceSlots (j - 1) i₀ :=
  joinedLinearExtend (V := q.fieldSpace) (q.fieldJet j i₀) (q.operatorJet P₁ E j i₀)

/-- A convenience form of `joinedLinearExtend_jet` for this operator: assuming the bound `h` on smooth
joined fields, the operator is given on their jets by `smoothOperator P₁ E 0 0`. The bound is a
hypothesis here; `NLW.Radial.JoinedLinearDefsBound` proves it for `1 ≤ j`. -/
theorem operator_fieldJet_of_bound {P₁ : Smooth} {E : JoinedSmallOperator} {j : ℕ}
    {i₀ : Option UnitSphere} {C : ℝ}
    (h : ∀ z : q.fieldSpace, ‖q.operatorJet P₁ E j i₀ z‖ ≤ C * ‖q.fieldJet j i₀ z‖)
    (z : q.fieldSpace) :
    q.operator P₁ E j i₀ (joinedHigherSourceOf (V := q.fieldSpace) (q.fieldJet j i₀) z) =
      q.sourceJet (j - 1) i₀ (q.smoothOperator P₁ E 0 0 z) :=
  joinedLinearExtend_jet (V := q.fieldSpace) h z

end JoinedParams

end NLW
