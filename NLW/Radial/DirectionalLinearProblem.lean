module

public import NLW.Radial.DirectionalLinearCalculus
public import NLW.Radial.DirectionalLinearHypotheses
public import NLW.Radial.DirectionalLinearNarrowProblem
public import NLW.Radial.JoinedLinearOrderCommuted

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The commuted joined problem with the directional averages

Proposition 5.3(ii). The regularized joined operator with the directional averages is written as a
commuted problem on the functions of period one in the torus variables, with the letters `D₀ = Ω ·
∂_Θ` and the scaled rotations. Its commuted pairs are smooth joined fields if the given pair is one.
The energy `orderEnergy 49` with weight one has the properties `EnergyControl` of the estimate of
order `m`, and `DirectionalLinearBasic` implies the basic estimate of the problem.
-/

public section

open Finset MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- The additive group of the periodic functions on the ball, as a shortcut. -/
noncomputable instance DirectionalLinearProblem.instAddCommGroupBall :
    AddCommGroup joinedLinearBallPeriodic := Ring.toAddCommGroup

namespace JoinedParams

variable (q : JoinedParams)

section Periodic

theorem directionalOuterPart_periodic {E : JoinedSmallOperator} (hE : E.OuterForall (· ∈ smallPeriodic))
    (τ : ℝ) {F : Smooth} (hF : F ∈ smallPeriodic) : q.directionalOuterPart E τ F ∈ smallPeriodic :=
  directionalOuterAverage_periodic q.S q.Ω τ (mul_mem (radialFunction_mem_smallPeriodic _)
    (q.smallOuter_periodic hE (directionalOuterAverage_periodic q.S q.Ω τ hF)))

theorem directionalBallPart_periodic {E : JoinedSmallOperator}
    (hE' : E.BallForall (· ∈ joinedLinearBallPeriodic)) (τ : ℝ) {f : Ball}
    (hf : f ∈ joinedLinearBallPeriodic) : q.directionalBallPart E τ f ∈ joinedLinearBallPeriodic :=
  directionalBallAverage_periodic q.Ω τ (mul_mem (q.ballCutoff_periodic _ _)
    (q.smallBall_periodic hE' (directionalBallAverage_periodic q.Ω τ hf)))

end Periodic

variable (hq : JoinedLinearOrderRange q) {P₁ : Smooth} (hP₁ : P₁ ∈ smallPeriodic)
  (τ : ℝ) {E : JoinedSmallOperator} (hE : E.OuterForall (· ∈ smallPeriodic))
  (hE' : E.BallForall (· ∈ joinedLinearBallPeriodic))

/-- The regularized joined operator with the directional averages on the periodic pairs, with the
letters of Section 5.5 on the torus. -/
@[expose] noncomputable def directionalProblem :
    JoinedCommutedProblem Letters smallPeriodic joinedLinearBallPeriodic :=
  (q.orderProblem hq hP₁ 0 hE hE').withAverage (q.directionalPeriodicAverage τ)
    (fun a => Subtype.ext (directionalOuterAverage_radial q.S_pos q.Ω τ (a : Smooth)))
    (fun j a => Subtype.ext (directionalOuterAverage_letter q.S_pos q.Ω τ j (a : Smooth)))
    (LinearMap.coprod
      (subalgebraMap (q.sourceTransition ∘ₗ q.directionalBallPart E τ) fun _ h =>
        q.sourceTransition_periodic (q.directionalBallPart_periodic hE' τ h))
      (subalgebraMap (q.directionalOuterPart E τ) fun _ h => q.directionalOuterPart_periodic hE τ h))
    (LinearMap.coprod
      (subalgebraMap (q.directionalBallPart E τ) fun _ h => q.directionalBallPart_periodic hE' τ h)
      (subalgebraMap (q.sourceToBall ∘ₗ q.directionalOuterPart E τ) fun _ h =>
        q.sourceToBall_periodic (q.directionalOuterPart_periodic hE τ h)))

theorem isTorusTime_directionalProblem :
    (q.directionalProblem hq hP₁ τ hE hE').toJoinedOuterCalculus.IsTorusTime :=
  isTorusTime_directionalPeriodicCalculus hq hP₁ τ

/-- The regularized joined operator with the directional averages on the periodic pairs, with the
letters `D₀` and the scaled rotations. -/
@[expose] noncomputable def lineProblem :
    JoinedCommutedProblem (Unit ⊕ Fin 3) smallPeriodic joinedLinearBallPeriodic :=
  (q.directionalProblem hq hP₁ τ hE hE').directional (q.isTorusTime_directionalProblem hq hP₁ τ hE hE')

/-- The smooth joined fields as a subspace of the pairs of periodic functions. -/
@[expose] noncomputable def lineAdmissible : Submodule ℝ (joinedLinearBallPeriodic × smallPeriodic) :=
  q.fieldSpace.comap ((joinedLinearBallPeriodic.val.toLinearMap).prodMap smallPeriodic.val.toLinearMap)

theorem mem_lineAdmissible {z : joinedLinearBallPeriodic × smallPeriodic} :
    z ∈ q.lineAdmissible ↔ ((z.1 : Ball), (z.2 : Smooth)) ∈ q.fieldSpace := Iff.rfl

/-- The operator of the commuted problem is the regularized operator with the directional averages. -/
theorem lineProblem_apply (j₀ : ℕ) (z : joinedLinearBallPeriodic × smallPeriodic) :
    (((q.lineProblem hq hP₁ τ hE hE').L z.2 + (q.lineProblem hq hP₁ τ hE hE').T j₀ z.2 +
        (q.lineProblem hq hP₁ τ hE hE').Ex z : smallPeriodic) : Smooth) =
      (q.directionalOperator P₁ E τ j₀ ((z.1 : Ball), (z.2 : Smooth))).2 ∧
    (((q.lineProblem hq hP₁ τ hE hE').Lb z.1 +
        (q.lineProblem hq hP₁ τ hE hE').Eb z : joinedLinearBallPeriodic) : Ball) =
      (q.directionalOperator P₁ E τ j₀ ((z.1 : Ball), (z.2 : Smooth))).1 := by
  constructor
  · have h₁ : (q.lineProblem hq hP₁ τ hE hE').L z.2 =
        (q.directionalPeriodicCalculus hq hP₁ τ).L z.2 :=
      JoinedOuterCalculus.directional_L (q.isTorusTime_directionalProblem hq hP₁ τ hE hE') z.2
    have h₂ : (q.lineProblem hq hP₁ τ hE hE').T j₀ z.2 =
        (q.directionalPeriodicCalculus hq hP₁ τ).T j₀ z.2 :=
      JoinedOuterCalculus.directional_T (q.isTorusTime_directionalProblem hq hP₁ τ hE hE') j₀ z.2
    rw [h₁, h₂]
    change ((((q.directionalPeriodicCalculus hq hP₁ τ).L z.2 : smallPeriodic) : Smooth) +
      (((q.directionalPeriodicCalculus hq hP₁ τ).T j₀ z.2 : smallPeriodic) : Smooth)) +
        (q.sourceTransition (q.directionalBallPart E τ z.1) + q.directionalOuterPart E τ z.2) = _
    rw [coe_directionalPeriodicCalculus_L, coe_directionalPeriodicCalculus_T, directionalOperator_snd,
      add_assoc _ (q.directionalOuterPart E τ _), add_comm (q.directionalOuterPart E τ _)]
  · change q.ballOperator (z.1 : Ball) + (q.directionalBallPart E τ z.1 +
      q.sourceToBall (q.directionalOuterPart E τ z.2)) = _
    rw [directionalOperator_fst, add_assoc]

/-- The commuted pairs for the letters `D₀` and the rotations are smooth joined fields if the given pair
is one. -/
theorem lineAdmissible_pair {z : joinedLinearBallPeriodic × smallPeriodic} (hz : z ∈ q.lineAdmissible)
    (l : ℕ) (b : List (Unit ⊕ Fin 3)) :
    (q.lineProblem hq hP₁ τ hE hE').pair z l b ∈ q.lineAdmissible :=
  JoinedCommutedProblem.directional_pair_mem (q.isTorusTime_directionalProblem hq hP₁ τ hE hE') z l b
    q.lineAdmissible fun b' _ => by
      have h : (q.directionalProblem hq hP₁ τ hE hE').pair z l b' =
          (q.orderProblem hq hP₁ 0 hE hE').pair z l b' := JoinedCommutedProblem.withAverage_pair z l b'
      rw [h]
      exact q.orderAdmissible_pair hq hP₁ 0 hE hE' hz l b'

/-- The condition `EnergyControl` of the estimate of order `m` for the energy `orderEnergy 49` with
weight one and the smooth joined fields, with the letters `D₀` and the rotations. -/
theorem lineProblem_energy {a : ℕ} (ha : 3 ≤ a) :
    (q.lineProblem hq hP₁ τ hE hE').EnergyControl (q.orderNormOuter none) (q.orderEnergyPair 49 none)
      (q.lineAdmissible : Set (joinedLinearBallPeriodic × smallPeriodic))
        (q.ε ^ (-(3 / 128) : ℝ)) (q.ε⁻¹ ^ a) := by
  have h₀ : (q.orderProblem hq hP₁ 0 hE hE').EnergyControl (q.orderNormOuter none)
      (q.orderEnergyPair 49 none) (q.lineAdmissible : Set (joinedLinearBallPeriodic × smallPeriodic))
        (q.ε ^ (-(3 / 128) : ℝ)) (q.ε⁻¹ ^ a) := orderEnergy_control hq hP₁ 0 hE hE' 49 none ha
  have h₁ : (q.directionalProblem hq hP₁ τ hE hE').EnergyControl (q.orderNormOuter none)
      (q.orderEnergyPair 49 none) (q.lineAdmissible : Set (joinedLinearBallPeriodic × smallPeriodic))
        (q.ε ^ (-(3 / 128) : ℝ)) (q.ε⁻¹ ^ a) := h₀.withAverage
  exact h₁.directional (q.isTorusTime_directionalProblem hq hP₁ τ hE hE')

/-- For a smooth joined field the norm of `D₀ F` is at most `ε ^ (-a)`, `a ≥ 3`, times the energy. -/
theorem lineProblem_time {a : ℕ} (ha : 3 ≤ a) : ∀ z ∈ (q.lineAdmissible : Set
    (joinedLinearBallPeriodic × smallPeriodic)), q.orderNormOuter none
      ((q.lineProblem hq hP₁ τ hE hE').D₀ z.2) ≤ q.ε⁻¹ ^ a * q.orderEnergyPair 49 none z := fun z hz => by
  have h₁ : (q.lineProblem hq hP₁ τ hE hE').D₀ z.2 = (q.orderCalculus hq hP₁ 0).D₀ z.2 :=
    (JoinedOuterCalculus.directional_D₀ (q.isTorusTime_directionalProblem hq hP₁ τ hE hE') z.2).trans
      (JoinedOuterCalculus.withAverage_D₀ _ _ z.2)
  rw [h₁]
  exact orderEnergy_time hq hP₁ 0 49 none ha z hz

/-- The basic estimate `DirectionalLinearBasic` implies the basic estimate of the commuted
problem. -/
theorem lineProblem_basic {m : ℕ} {C₀ Cb : ℝ} (h : DirectionalLinearBasic q P₁ E τ m C₀ Cb) :
    (q.lineProblem hq hP₁ τ hE hE').BasicEstimate (q.orderNormOuter none) (q.orderNormBall none)
      (q.orderEnergyPair 49 none) (q.lineAdmissible : Set (joinedLinearBallPeriodic × smallPeriodic))
        m q.ε C₀ Cb := fun j hj z hz => by
  obtain ⟨h₁, h₂⟩ := q.lineProblem_apply hq hP₁ τ hE hE' j z
  have h₃ := h j hj ((z.1 : Ball), (z.2 : Smooth)) hz
  rw [← h₁, ← h₂] at h₃
  exact h₃

end JoinedParams

end NLW
