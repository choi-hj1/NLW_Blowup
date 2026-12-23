module

public import NLW.Radial.JoinedLinearBallPairing
public import NLW.Radial.JoinedLinearDefsSpace
public import NLW.Radial.JoinedLinearDefsWave

import NLW.Radial.JoinedLinearBridgeEnergy
import NLW.Radial.JoinedLinearDefsPeriodic
import NLW.Radial.JoinedLinearDefsPerturbBall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The ball pairing without average

Proposition 5.7, step 4 of the proof, in the ball. Take a smooth joined field. Assume that the
coefficients of `E` on the ball are periodic, and that the ball load of the field is integrable
against every smooth periodic source and bounded by `L` times the weighted `L²` norm of the source.
Then a bound for the pairings with the averaged small operator, for all widths `0 < |τ| ≤ 1/100`,
holds also at `τ = 0`. This is under the hypotheses of
`JoinedParams.abs_ballLoad_averagedBall_zero_le`; in particular `IsActualRadialClock`, the actual
radial clock, is assumed. -/

public section

open MeasureTheory Set
open scoped ContDiff

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

variable {q : JoinedParams} {a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ}
  (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)

/-- Proposition 5.7, step 4 of the proof, in the ball, for `τ = 0`. Let the ball pairing of the
field on the ball with every smooth periodic source be integrable and bounded by `L` times the
weighted `L²` norm of the source. If the pairings with the averaged small operator are bounded by
`A` for all widths `0 < |τ| ≤ 1/100`, then the pairing with the small operator without averages is
bounded by `A`. -/
theorem abs_ballLoad_averagedBall_zero_le (i : Option UnitSphere) {E : JoinedSmallOperator}
    (hE : E.BallForall (· ∈ joinedLinearBallPeriodic)) {z : Ball × Smooth} (hz : z ∈ q.fieldSpace)
    {L A : ℝ} (hL : 0 ≤ L) (hload : ∀ h ∈ joinedLinearBallPeriodic,
      Integrable (ballLoadDensity H i z.1 (h : Cell → ℝ)) (q.ballClockMeasure rc) ∧
        |ballLoad H i z.1 (h : Cell → ℝ)| ≤ L * √(∫ y, (h : Cell → ℝ) y ^ 2 ∂q.ballMeasure i))
    (hA : ∀ τ : ℝ, τ ≠ 0 → |τ| ≤ 1 / 100 →
      |ballLoad H i z.1 (q.averagedBall E τ z.1 : Cell → ℝ)| ≤ A) :
    |ballLoad H i z.1 (q.averagedBall E 0 z.1 : Cell → ℝ)| ≤ A := by
  obtain ⟨C, hC, hsub⟩ := q.exists_averagedBall_sub_le E none
  set X := ‖q.fieldJet 13 none ⟨z, hz⟩‖ with hX
  have hX₀ : 0 ≤ X := norm_nonneg _
  set V := √((q.ballMeasure i).real univ) with hV
  have hV₀ : 0 ≤ V := Real.sqrt_nonneg _
  have hae : ∀ᵐ y ∂q.ballMeasure i, y ∈ q.ballSet :=
    (withDensity_absolutelyContinuous _ _).ae_le q.ballBaseMeasure_ae_mem
  have hstep (τ : ℝ) (hτ : 0 < τ) (hτ₁ : τ ≤ 1 / 100) :
      |ballLoad H i z.1 (q.averagedBall E 0 z.1 : Cell → ℝ)| ≤ A + L * (C * X * V) * τ := by
    have hτ₂ : |τ| ≤ 1 / 100 := by rwa [abs_of_pos hτ]
    set g₀ := q.averagedBall E 0 z.1
    set g := q.averagedBall E τ z.1
    have hp₀ : g₀ ∈ joinedLinearBallPeriodic := q.averagedBall_periodic hE 0 hz.1
    have hp : g ∈ joinedLinearBallPeriodic := q.averagedBall_periodic hE τ hz.1
    have hpd : g₀ - g ∈ joinedLinearBallPeriodic := sub_mem hp₀ hp
    have hd := hload (g₀ - g) hpd
    have hadd : ballLoad H i z.1 (g₀ : Cell → ℝ) =
        ballLoad H i z.1 (g : Cell → ℝ) + ballLoad H i z.1 ((g₀ - g : Ball) : Cell → ℝ) := by
      rw [← ballLoad_add H i z.1 (hload g hp).1 hd.1]
      congr 1
      funext y
      change (g₀ : Cell → ℝ) y = (g : Cell → ℝ) y + ((g₀ : Cell → ℝ) y - (g : Cell → ℝ) y)
      ring
    have hnorm : √(∫ y, ((g₀ - g : Ball) : Cell → ℝ) y ^ 2 ∂q.ballMeasure i) ≤ C * τ * X * V := by
      have h₁ : ∫ y, ((g₀ - g : Ball) : Cell → ℝ) y ^ 2 ∂q.ballMeasure i ≤
          ∫ _, (C * τ * X) ^ 2 ∂q.ballMeasure i := by
        refine integral_mono_ae (integrable_joinedSmooth_sq (q.ballMeasure_memLp i) _)
          (integrable_const _) (hae.mono fun y hy => ?_)
        have h₂ : |((g₀ - g : Ball) : Cell → ℝ) y| ≤ C * τ * X := by
          have h₃ := hsub ⟨z, hz⟩ τ hτ₂ y hy
          rw [abs_of_pos hτ, abs_sub_comm] at h₃
          exact h₃
        exact sq_le_sq' (by linarith [(abs_le.1 h₂).1]) (abs_le.1 h₂).2
      rw [integral_const, smul_eq_mul] at h₁
      refine (Real.sqrt_le_sqrt h₁).trans_eq ?_
      rw [Real.sqrt_mul measureReal_nonneg, Real.sqrt_sq (by positivity), mul_comm]
    rw [hadd]
    refine (abs_add_le _ _).trans (add_le_add (hA τ hτ.ne' hτ₂) ?_)
    refine (hd.2.trans (mul_le_mul_of_nonneg_left hnorm hL)).trans_eq ?_
    ring
  set D := L * (C * X * V) with hD
  have hD₀ : 0 ≤ D := by positivity
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hτ : 0 < min (1 / 100) (δ / (D + 1)) := by positivity
  refine (hstep _ hτ (min_le_left _ _)).trans (add_le_add_right ?_ _)
  calc
    D * min (1 / 100) (δ / (D + 1)) ≤ (D + 1) * (δ / (D + 1)) :=
      mul_le_mul (by linarith) (min_le_right _ _) hτ.le (by positivity)
    _ = δ := mul_div_cancel₀ _ (by positivity)

end JoinedParams

end NLW
