module

public import NLW.Radial.DirectionalLinearProblem
public import NLW.Radial.JoinedLinearDefsLanding

import NLW.Radial.JoinedLinearDefsBound
import NLW.Radial.JoinedLinearDefsConjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The regularized operator with the directional averages maps fields to sources

Proposition 5.3(ii). For a periodic large coefficient supported in `1/2 ≤ κ ≤ K/2`, a periodic small
operator and a width `|τ| ≤ 1` the regularized operator with the directional averages maps the
smooth joined fields to the smooth joined sources. The small perturbations of the two equations
represent each other on the unit sphere for `0.9 K < κ < 1.5 K`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

variable (q : JoinedParams)

/-- The small perturbations of the two equations represent each other near the interface. -/
theorem lineBallPerturbation_transition (E : JoinedSmallOperator) (τ : ℝ) (z : Ball × Smooth) :
    ∀ w ∈ joinedLinearOrderLocus q.overlap, (q.lineOuterPerturbation E τ z : Outer → ℝ) w =
      (q.sourceTransition (q.lineBallPerturbation E τ z) : Outer → ℝ) w := by
  intro w hw
  have h := q.sourceTransition_sourceToBall (q.directionalOuterPart E τ z.2) hw.1 hw.2
  rw [lineBallPerturbation, map_add]
  change _ + _ = _ + (q.sourceTransition (q.sourceToBall (q.directionalOuterPart E τ z.2)) :
    Outer → ℝ) w
  rw [h]

variable {q}

/-- The large term with the directional averages vanishes on the overlap `0.9 K < κ < 1.5 K`,
for `P₁` supported in `1/2 ≤ κ ≤ K/2` and `|τ| ≤ 1`. -/
theorem directionalCalculus_T_eq_zero (hq : JoinedLinearOrderRange q) {P₁ : Smooth}
    (hP : JoinedRadialSupport (Icc (-(1 / 2) / q.ε) ((q.K / 2 - 1) / q.ε)) P₁) {τ : ℝ} (hτ : |τ| ≤ 1)
    (j₀ : ℕ) (F : Smooth) {w : Outer} (hw : w.1 ∈ q.overlap) :
    ((q.directionalCalculus P₁ τ).T j₀ F : Outer → ℝ) w = 0 := by
  have hT := hq.directionalAverage none τ
  set I := Icc (-(1 / 2) / q.ε - 1) ((q.K / 2 - 1) / q.ε + 1) with hI
  have hout : w.1 ∉ I := fun h => by
    have h₁ := (q.mem_overlap.1 hw).1
    have h₂ : q.ε * ((q.K / 2 - 1) / q.ε) = q.K / 2 - 1 := mul_div_cancel₀ _ q.eps_pos.ne'
    have h₃ := mul_le_mul_of_nonneg_left h.2 q.eps_pos.le
    rw [mul_add, h₂] at h₃
    linarith only [h₁, h₃, hq.four_le_K, hq.eps_le]
  have h₁ (c : Smooth) (hc : JoinedRadialSupport (Icc (-(1 / 2) / q.ε) ((q.K / 2 - 1) / q.ε)) c)
      (v : Smooth) : JoinedRadialSupport I (directionalOuterAverage q.S q.Ω τ (c * v)) :=
    smallOuterAverage_support hT hτ (joinedLinearOrder_support_mul hc v)
  have h₂ := ((h₁ P₁ hP (directionalOuterAverage q.S q.Ω τ (joinedSmoothRadial F))).radial
    isClosed_Icc) w hout
  have h₃ := h₁ _ (hP.radial isClosed_Icc) (directionalOuterAverage q.S q.Ω τ (joinedSmoothRadial F))
    w hout
  rw [directionalCalculus_T, ← nsmul_eq_smul]
  change (_ : ℝ) + (_ : ℝ) = 0
  rw [h₂, zero_add]
  change ((j₀ • directionalOuterAverage q.S q.Ω τ (joinedSmoothRadial P₁ *
    directionalOuterAverage q.S q.Ω τ (joinedSmoothRadial F)) : Smooth) : Outer → ℝ) w = 0
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  change (j₀ : ℝ) * _ = 0
  rw [h₃, mul_zero]

/-- Proposition 5.3(ii): the regularized operator with the directional averages maps the smooth
joined fields to the smooth joined sources, for a large coefficient of period one supported in `1/2
≤ κ ≤ K/2`, a small operator with periodic coefficients and a width `|τ| ≤ 1`. The parameters
satisfy `JoinedLinearOrderRange`. -/
theorem directionalOperator_mem_sourceSpace (hq : JoinedLinearOrderRange q) {P₁ : Smooth}
    (hP₁ : P₁ ∈ smallPeriodic)
    (hP : JoinedRadialSupport (Icc (-(1 / 2) / q.ε) ((q.K / 2 - 1) / q.ε)) P₁)
    {E : JoinedSmallOperator} (hE : E.OuterForall (· ∈ smallPeriodic))
    (hE' : E.BallForall (· ∈ joinedLinearBallPeriodic)) {τ : ℝ} (hτ : |τ| ≤ 1) (j₀ : ℕ) (z : q.fieldSpace) :
    q.directionalOperator P₁ E τ j₀ z ∈ q.sourceSpace := by
  obtain ⟨⟨f, F⟩, hf, hF, hz⟩ := z
  change f ∈ joinedLinearBallPeriodic at hf
  change F ∈ smallPeriodic at hF
  refine ⟨?_, ?_, fun w hw hy => ?_⟩
  · exact add_mem (add_mem (q.ballOperator_mem_periodic hf) (q.directionalBallPart_periodic hE' τ hf))
      (q.sourceToBall_periodic (q.directionalOuterPart_periodic hE τ hF))
  · have h₁ := ((q.directionalPeriodicCalculus hq hP₁ τ).L ⟨F, hF⟩).2
    have h₂ := ((q.directionalPeriodicCalculus hq hP₁ τ).T j₀ ⟨F, hF⟩).2
    rw [coe_directionalPeriodicCalculus_L] at h₁
    rw [coe_directionalPeriodicCalculus_T] at h₂
    exact add_mem (add_mem (add_mem h₁ h₂) (q.directionalOuterPart_periodic hE τ hF))
      (q.sourceTransition_periodic (q.directionalBallPart_periodic hE' τ hf))
  · have h₁ : ((q.directionalCalculus P₁ τ).L F : Outer → ℝ) w =
        (q.sourceTransition (q.ballOperator f) : Outer → ℝ) w := by
      rw [q.directionalCalculus_L P₁ τ P₁ 0, ← q.outer_transition P₁ 0 f
        (q.overlap_subset_clampInterval hw) hy]
      exact q.outerOperator_congr P₁ 0 (q.fieldSpace_eventuallyEq ⟨(f, F), hf, hF, hz⟩ hw)
    have h₂ := directionalCalculus_T_eq_zero hq hP hτ j₀ F hw
    have h₃ := q.sourceTransition_sourceToBall (q.directionalOuterPart E τ F) hw hy
    rw [directionalOperator_fst, directionalOperator_snd, map_add, map_add]
    change ((q.directionalCalculus P₁ τ).L F : Outer → ℝ) w +
      ((q.directionalCalculus P₁ τ).T j₀ F : Outer → ℝ) w + (q.directionalOuterPart E τ F : Outer → ℝ) w +
        (q.sourceTransition (q.directionalBallPart E τ f) : Outer → ℝ) w =
      (q.sourceTransition (q.ballOperator f) : Outer → ℝ) w +
        (q.sourceTransition (q.directionalBallPart E τ f) : Outer → ℝ) w +
          (q.sourceTransition (q.sourceToBall (q.directionalOuterPart E τ F)) : Outer → ℝ) w
    rw [h₁, h₂, h₃, add_zero, add_right_comm]

end JoinedParams

end NLW
