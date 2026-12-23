module

public import NLW.Radial.JoinedLinearBallActual
public import NLW.Radial.JoinedLinearBridgeConjugation

import all NLW.Radial.BasicBCloseConnectBall
import all NLW.Radial.JoinedLinearBallActual
import Mathlib.Tactic.Ring

/-! # The ball pairing as a load, and its bound by the operator on the ball

Section 5.2, (5.14), (5.17) and Section 5.4, (5.40), the ball term. By (5.14) the pairing of the
conjugated ball operator with the ball multiplier is the pairing of the ball multiplier with the
physical source `L_b f`. With the bound of the ball load it is at most `ε ^ (-28)` times the norm of
`L_b f` with the weight `ρ` times the square root of `ε⁻¹` times the ball bulk, for every weight.
The pairing with a source is additive in the source, so the bound applies to the full source of the
perturbed equation after the perturbation is moved to the other side.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Z" => OuterTorus × UnitSphere

namespace JoinedParams

private theorem radialFunction_mem_periodic (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    (he : Function.Even a) : ballRadialFunction a ha he ∈ joinedLinearBallPeriodic := fun i y => by
  change a (acousticChartRadius 0 (y.2 + 0)) = a (acousticChartRadius 0 y.2)
  rw [add_zero]

/-- The operator `L_b` maps periodic functions on the ball to periodic functions. -/
private theorem ballOperator_periodic (q : JoinedParams) {f : Ball}
    (hf : f ∈ joinedLinearBallPeriodic) : q.ballOperator f ∈ joinedLinearBallPeriodic := by
  have hE {u : Ball} (hu : u ∈ joinedLinearBallPeriodic) :
      ballEulerField u ∈ joinedLinearBallPeriodic := affine_mem_ballPeriodic hu _ fun _ => rfl
  have hT {u : Ball} (hu : u ∈ joinedLinearBallPeriodic) :
      ballTimeField q.ε q.Ω u ∈ joinedLinearBallPeriodic :=
    affine_mem_ballPeriodic hu _ fun _ => rfl
  have hV {u : Ball} (hu : u ∈ joinedLinearBallPeriodic) :
      ballVelocityMap q.isBallProfile u ∈ joinedLinearBallPeriodic :=
    mul_mem (radialFunction_mem_periodic _ _ _) (hE hu)
  have hL : ballFlatLaplacian f ∈ joinedLinearBallPeriodic := by
    rw [ballFlatLaplacian_apply]
    exact sum_mem fun i _ => affine_mem_ballPeriodic
      (affine_mem_ballPeriodic hf _ fun _ => rfl) _ fun _ => rfl
  rw [ballOperator, ballActualOperator_apply]
  exact sub_mem (sub_mem (sub_mem (sub_mem (add_mem (add_mem hL (hE (hE hf)))
    (joinedLinearBallPeriodic.smul_mem (hE hf) _))
      (mul_mem (radialFunction_mem_periodic _ _ _) (hV (hV hf))))
        (mul_mem (radialFunction_mem_periodic _ _ _) (hV hf)))
          (joinedLinearBallPeriodic.smul_mem (hV (hT hf)) _))
            (joinedLinearBallPeriodic.smul_mem
              (mul_mem (radialFunction_mem_periodic _ _ _) (hT (hT hf))) _)

variable {q : JoinedParams} {a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ}
  (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)

/-- Section 5.2, (5.14), (5.17): the ball pairing of the conjugated field of `f` is the pairing of
the ball multiplier with the physical source `L_b f`. -/
theorem ballPairing_eq_ballLoad (ha₀ : 0 < a₀) (i : Option UnitSphere) {f : Ball}
    (hf : f ∈ joinedLinearBallPeriodic) :
    ballPairing H i f = ballLoad H i f (q.ballOperator f : Cell → ℝ) := by
  obtain ⟨L, hψ⟩ := isControlledBallCutoff_joinedBallCutoff
  have hint := (isJoinedLinearBallIntegrable (ℓ := q.ℓ) (N := q.N₀) q.eps_pos
    (Real.log_pos ((one_lt_inv₀ q.eps_pos).2 q.eps_lt_one)) ha₀ q.slope H hψ.toIsBallAngularCutoff i
      (isSmoothBallField H hf)).pairing
  have hi : Integrable (fun z : ℝ × Z => (actualBallCoefficients q.α q.v ξ).multiplierPairing
      (ballFields H f z.2) (ballMultipliers H i z.2.2) z.1 0) (q.ballClockMeasure rc) := by
    rw [ballClockMeasure, Measure.prod_smul_right]
    exact hint.smul_measure_nnreal
  rw [ballPairing, intervalIntegral.integral_of_le H.time_pos.le]
  refine (integral_prod _ hi).symm.trans (integral_congr_ae ((joined_ae_radius _).mono
    fun z hz => ?_))
  change (actualBallCoefficients q.α q.v ξ).multiplierPairing (ballFields H f z.2)
    (ballMultipliers H i z.2.2) z.1 0 = _
  rw [BallCoefficients.multiplierPairing_eq_ballMultiplier, operator_ballFields H hf hz.1,
    ballLoadDensity]
  change _ * (_ * _ * (q.ballOperator f : Cell → ℝ) (q.ballClockPoint rc ξ z)) = _
  ring

/-- The pairing of the ball multiplier with a source is additive in the source. -/
theorem ballLoad_add (i : Option UnitSphere) (f : Ball) {h₁ h₂ : Cell → ℝ}
    (hi₁ : Integrable (ballLoadDensity H i f h₁) (q.ballClockMeasure rc))
    (hi₂ : Integrable (ballLoadDensity H i f h₂) (q.ballClockMeasure rc)) :
    ballLoad H i f (h₁ + h₂) = ballLoad H i f h₁ + ballLoad H i f h₂ := by
  rw [ballLoad, ballLoad, ballLoad, ← integral_add hi₁ hi₂]
  exact integral_congr_ae (ae_of_all _ fun z => mul_add _ _ _)

/-- Section 5.4, (5.40), the ball term without perturbation. For all small `ε`, all parameters with
the scale `ℓ` and the rounded exponent, every localization exponent `N₀ ≥ 5`, every weight and every
periodic smooth `f` on the ball, the ball pairing is at most `ε ^ (-28)` times the norm of `L_b f`
with the weight `ρ` times the square root of `ε⁻¹` times the ball bulk. -/
theorem eventually_abs_ballPairing_le {ℓ a₀ Cρ : ℝ} (hℓ : 0 < ℓ) (ha₀ : 0 < a₀) (hCρ : 0 < Cρ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α ≤ q.ε ^ 5 / 100 →
      |1 / q.α - q.ε ^ 2 * q.ℓ * Real.exp (1 / q.ε)| ≤ 1 / 2 → 5 ≤ q.N₀ →
      ∀ {rc : ℝ} {ξ ϱ : ℝ → ℝ} (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)
        (i : Option UnitSphere), ∀ f ∈ joinedLinearBallPeriodic,
        |ballPairing H i f| ≤ q.ε⁻¹ ^ 28 *
          √(∫ y, (q.ballOperator f : Cell → ℝ) y ^ 2 ∂q.ballMeasure i) *
            √(q.ε⁻¹ * ballBulk H i f) := by
  filter_upwards [eventually_joinedLinear_ball_terms hℓ ha₀ hCρ] with ε hterms
  intro q hqε hqℓ hα hround hN rc ξ ϱ H i f hf
  rw [ballPairing_eq_ballLoad H ha₀ i hf]
  have hc := (joinedSmoothAlgebra_contDiff (q.ballOperator f)).continuous
  exact ((hterms q hqε hqℓ hα hround hN H i f hf).2.2 hc.measurable
    (joinedLinearBallPeriodic_eq_of_mk_eq (ballOperator_periodic q hf))
      ((memLp_two_iff_integrable_sq hc.aestronglyMeasurable).1
        (q.ballMeasure_memLp i (q.ballOperator f)))).2

end JoinedParams

end NLW
