module

public import NLW.Radial.JoinedLinearDefsBound
public import NLW.Radial.JoinedLinearDefsWave
import all NLW.Radial.JoinedLinearBallActual
import all NLW.Radial.JoinedLinearBallPairing
import all NLW.Radial.SmallProductRotation

/-! # Periodicity in the torus variables

Sections 5.1 and 5.4. The operators on the ball and on the outer interval, the source changes of
representation (`sourceTransition`, `sourceToBall`) and the averages map functions of period one in
the two torus variables to such functions, when the coefficients are periodic.
-/

public section

open Filter Finset MeasureTheory
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

section Average

variable {τ : ℝ}

theorem joinedLinearBallAverage_periodic {f : Ball} (hf : f ∈ joinedLinearBallPeriodic) :
    joinedLinearBallAverage τ f ∈ joinedLinearBallPeriodic := by
  have h₁ {u : Ball} (hu : u ∈ joinedLinearBallPeriodic) (e : Cell) :
      joinedSmoothAverage e τ u ∈ joinedLinearBallPeriodic := fun i y => by
    rw [joinedSmoothAverage_apply, joinedSmoothAverage_apply]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    change (u : Cell → ℝ) (y + joinedLinearTorusUnit i + _) = (u : Cell → ℝ) (y + _)
    rw [add_right_comm]
    exact hu i _
  have h₂ : joinedLinearBoostAverage τ f ∈ joinedLinearBallPeriodic := fun i y => by
    rw [joinedLinearBoostAverage_apply, joinedLinearBoostAverage_apply]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    refine Eq.trans (congrArg (f : Cell → ℝ) ?_)
      (hf i (y.1, joinedHyperboloidBoost (τ • (w : Space)) (-y.2)))
    refine Prod.ext rfl ?_
    change joinedHyperboloidBoost _ (-(y.2 + 0)) = joinedHyperboloidBoost _ (-y.2) + 0
    rw [add_zero, add_zero]
  exact h₁ (h₁ h₂ _) _

theorem joinedLinearRotationAverage_periodic (S : ℝ) {f : Smooth} (hf : f ∈ smallPeriodic) :
    joinedLinearRotationAverage S τ f ∈ smallPeriodic := fun i z => by
  rw [joinedLinearRotationAverage, smallRotationAverage_apply, smallRotationAverage_apply]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  change (f : Outer → ℝ) (smallOuterRotation _ (z + smallTorusUnit i)) = _
  rw [map_add, outerRotation_fixed (v := smallTorusUnit i) _ rfl]
  exact hf i _

theorem joinedLinearOuterAverage_periodic (S : ℝ) {f : Smooth} (hf : f ∈ smallPeriodic) :
    joinedLinearOuterAverage S τ f ∈ smallPeriodic :=
  average_mem_smallPeriodic _ _ (average_mem_smallPeriodic _ _ (average_mem_smallPeriodic _ _
    (joinedLinearRotationAverage_periodic S hf)))

end Average

namespace JoinedParams

variable (q : JoinedParams)

theorem ballOperator_mem_periodic {f : Ball} (hf : f ∈ joinedLinearBallPeriodic) :
    q.ballOperator f ∈ joinedLinearBallPeriodic := ballOperator_periodic q hf

theorem outerField_periodic (k : Option (Option (Fin 3))) {F : Smooth} (hF : F ∈ smallPeriodic) :
    q.outerField k F ∈ smallPeriodic := by
  match k with
  | none => exact radial_mem_smallPeriodic hF
  | some none =>
    exact add_mem (smallPeriodic.smul_mem (letter_mem_smallPeriodic q.S (Sum.inl 0) hF) _)
      (smallPeriodic.smul_mem (letter_mem_smallPeriodic q.S (Sum.inl 1) hF) _)
  | some (some i) => exact letter_mem_smallPeriodic q.S (Sum.inr i) hF

theorem outerOperator_periodic (P₁ : Smooth) (τ : ℝ) {F : Smooth} (hF : F ∈ smallPeriodic) :
    (q.calculus P₁ τ).L F ∈ smallPeriodic := by
  have h (k) {F : Smooth} (hF : F ∈ smallPeriodic) := q.outerField_periodic k hF
  have hr {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) := radialFunction_mem_smallPeriodic hg
  rw [outerOperator_eq]
  exact sub_mem (add_mem (sub_mem (add_mem (radial_mem_smallPeriodic (mul_mem (hr _) (h none hF)))
    (smallPeriodic.smul_mem (h (some none) (h none hF)) _)) (smallPeriodic.smul_mem (h none hF) _))
      (smallPeriodic.smul_mem (mul_mem (hr _) (sum_mem fun i _ =>
        h (some (some i)) (h (some (some i)) hF))) _)) (mul_mem (hr _) hF)

theorem large_periodic {P₁ : Smooth} (hP : P₁ ∈ smallPeriodic) (τ : ℝ) (j₀ : ℕ) {F : Smooth}
    (hF : F ∈ smallPeriodic) : (q.calculus P₁ τ).T j₀ F ∈ smallPeriodic := by
  have hav {u : Smooth} (hu : u ∈ smallPeriodic) : (q.calculus P₁ τ).av u ∈ smallPeriodic :=
    joinedLinearOuterAverage_periodic q.S hu
  have hd := hav (radial_mem_smallPeriodic hF)
  exact add_mem (radial_mem_smallPeriodic (hav (mul_mem hP hd)))
    (nsmul_mem (hav (mul_mem (radial_mem_smallPeriodic hP) hd)) j₀)

theorem smallOuter_periodic {E : JoinedSmallOperator} (hE : E.OuterForall (· ∈ smallPeriodic))
    {F : Smooth} (hF : F ∈ smallPeriodic) : q.smallOuter E F ∈ smallPeriodic := by
  have h (k) {F : Smooth} (hF : F ∈ smallPeriodic) := q.outerField_periodic k hF
  rw [smallOuter_apply]
  exact add_mem (add_mem (sum_mem fun k _ => sum_mem fun n _ => mul_mem (hE.1 k n) (h k (h n hF)))
    (sum_mem fun k _ => mul_mem (hE.2.1 k) (h k hF))) (mul_mem hE.2.2 hF)

theorem averagedOuter_periodic {E : JoinedSmallOperator} (hE : E.OuterForall (· ∈ smallPeriodic))
    (τ : ℝ) {F : Smooth} (hF : F ∈ smallPeriodic) : q.averagedOuter E τ F ∈ smallPeriodic :=
  joinedLinearOuterAverage_periodic q.S (mul_mem (radialFunction_mem_smallPeriodic _)
    (q.smallOuter_periodic hE (joinedLinearOuterAverage_periodic q.S hF)))

theorem ballCutoff_periodic {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {c : ℝ}
    (hc : ∀ κ, 2 * q.K ≤ κ → χ κ = c) : q.ballCutoff χ hχ c hc ∈ joinedLinearBallPeriodic :=
  fun i y => by
    change χ (q.ballKappa (y.2 + 0)) = χ (q.ballKappa y.2)
    rw [add_zero]

theorem smallBall_apply (E : JoinedSmallOperator) (f : Ball) : q.smallBall E f =
    ∑ k, ∑ n, E.ball₂ k n * q.ballField k (q.ballField n f) + ∑ k, E.ball₁ k * q.ballField k f +
      E.ball₀ * f := by
  simp only [smallBall, LinearMap.add_apply, LinearMap.sum_apply]
  rfl

theorem smallBall_periodic {E : JoinedSmallOperator}
    (hE : E.BallForall (· ∈ joinedLinearBallPeriodic)) {f : Ball}
    (hf : f ∈ joinedLinearBallPeriodic) : q.smallBall E f ∈ joinedLinearBallPeriodic := by
  have h (k) {f : Ball} (hf : f ∈ joinedLinearBallPeriodic) :
      q.ballField k f ∈ joinedLinearBallPeriodic := q.ballComponent_mem_periodic (some k) hf
  rw [smallBall_apply]
  exact add_mem (add_mem (sum_mem fun k _ => sum_mem fun n _ => mul_mem (hE.1 k n) (h k (h n hf)))
    (sum_mem fun k _ => mul_mem (hE.2.1 k) (h k hf))) (mul_mem hE.2.2 hf)

theorem averagedBall_periodic {E : JoinedSmallOperator}
    (hE : E.BallForall (· ∈ joinedLinearBallPeriodic)) (τ : ℝ) {f : Ball}
    (hf : f ∈ joinedLinearBallPeriodic) : q.averagedBall E τ f ∈ joinedLinearBallPeriodic :=
  joinedLinearBallAverage_periodic (mul_mem (q.ballCutoff_periodic _ _)
    (q.smallBall_periodic hE (joinedLinearBallAverage_periodic hf)))

theorem sourceTransition_periodic {f : Ball} (hf : f ∈ joinedLinearBallPeriodic) :
    q.sourceTransition f ∈ smallPeriodic := fun i z => by
  change q.sourceFactor (z.1 + 0) * (f : Cell → ℝ) (z.2.1 + _ + q.phase (z.1 + 0) • q.Ω,
    q.radius (z.1 + 0) • (z.2.2 + 0)) = q.sourceFactor z.1 * (f : Cell → ℝ)
      (z.2.1 + q.phase z.1 • q.Ω, q.radius z.1 • z.2.2)
  rw [add_zero, add_zero, add_right_comm]
  refine congrArg (q.sourceFactor z.1 * ·) (Eq.trans (congrArg (f : Cell → ℝ) ?_)
    (hf i (z.2.1 + q.phase z.1 • q.Ω, q.radius z.1 • z.2.2)))
  exact Prod.ext rfl (add_zero _).symm

theorem sourceToBall_periodic {g : Smooth} (hg : g ∈ smallPeriodic) :
    q.sourceToBall g ∈ joinedLinearBallPeriodic := fun i y => by
  have h : q.ballPoint (y + joinedLinearTorusUnit i) = q.ballPoint y + smallTorusUnit i := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change q.ballOuter (y.2 + 0) = q.ballOuter y.2 + 0
      rw [add_zero, add_zero]
    · change y.1 + _ - q.phase (q.ballOuter (y.2 + 0)) • q.Ω = y.1 - q.phase (q.ballOuter y.2) • q.Ω + _
      rw [add_zero]
      exact add_sub_right_comm _ _ _
    · change ‖y.2 + 0‖⁻¹ • (y.2 + 0) = ‖y.2‖⁻¹ • y.2 + 0
      rw [add_zero, add_zero]
  rw [sourceToBall_apply, sourceToBall_apply, h, hg i]
  change joinedLinearBand _ _ (q.ballKappa (y.2 + 0) / q.K) *
    (q.sourceFactor (q.ballOuter (y.2 + 0)))⁻¹ * _ = _
  rw [add_zero]

end JoinedParams

end NLW
