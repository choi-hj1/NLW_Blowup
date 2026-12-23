module

public import NLW.Radial.JoinedLinearDefsPeriodic
import NLW.Radial.JoinedLinearDefsConjugate
import Mathlib.Tactic.Linarith

/-! # The operator maps joined fields to joined sources

Section 5.4, (5.37). Assume that the coefficients of the large and of the small perturbation are
periodic in the torus variables and that `P₁` is supported in `κ ≤ K/2`. For widths `τ` with `ε |τ|
≤ 2 K / 5` the regularized operator maps the smooth joined fields to the smooth joined sources: near
the interface and on the unit sphere the outer component is `d_b ε² / (4 κ)` times the ball
component at the corresponding point. Under the same assumptions on the coefficients, for `1 ≤ j`
the operator `JoinedParams.operator`, which is taken at `τ = 0` and `j₀ = 0`, maps the fields of
order `j` to the sources of order `j - 1`. No bounded extension of the regularized operator with `τ
≠ 0` is treated here.
-/

public section

open Filter Finset MeasureTheory
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The outer average at a point vanishes if the function vanishes at all points with radial
coordinate within the width. -/
theorem joinedLinearOuterAverage_eq_zero {S τ x : ℝ} {u : Smooth}
    (h : ∀ t : ℝ, |t| ≤ |τ| → ∀ y : Cell, (u : Outer → ℝ) (x + t, y) = 0) (y : Cell) :
    (joinedLinearOuterAverage S τ u : Outer → ℝ) (x, y) = 0 := by
  have hr (x : ℝ) (hu : ∀ y : Cell, (u : Outer → ℝ) (x, y) = 0) (y : Cell) :
      (joinedLinearRotationAverage S τ u : Outer → ℝ) (x, y) = 0 := by
    rw [joinedLinearRotationAverage, smallRotationAverage_apply]
    refine (integral_congr_ae (Eventually.of_forall fun w => ?_)).trans (integral_zero' _ _)
    rw [smallOuterRotation_apply]
    exact hu _
  have ht {f : Smooth} (i : Fin 2) (x : ℝ) (hf : ∀ y : Cell, (f : Outer → ℝ) (x, y) = 0) (y : Cell) :
      (joinedSmoothAverage (smallTorusUnit i) τ f : Outer → ℝ) (x, y) = 0 := by
    rw [joinedSmoothAverage_apply]
    refine (integral_congr_ae (Eventually.of_forall fun k => ?_)).trans (integral_zero' _ _)
    change (f : Outer → ℝ) (x + _ • (0 : ℝ), _) = 0
    rw [smul_zero, add_zero]
    exact hf _
  change (joinedSmoothAverage joinedRadialUnit τ (joinedLinearTangentialAverage S τ u) :
    Outer → ℝ) (x, y) = 0
  rw [joinedSmoothAverage_apply]
  refine (integral_congr_ae (Eventually.of_forall fun k => ?_)).trans (integral_zero' _ _)
  have h₁ : ((x, y) : Outer) + (τ * (k : ℝ)) • joinedRadialUnit = (x + τ * (k : ℝ), y) := by
    refine Prod.ext ?_ ?_
    · change x + τ * (k : ℝ) * 1 = _
      rw [mul_one]
    · change y + (τ * (k : ℝ)) • (0 : Cell) = y
      rw [smul_zero, add_zero]
  rw [h₁]
  refine ht 0 _ (ht 1 _ (hr _ (h _ ?_))) y
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 k.2)

namespace JoinedParams

variable (q : JoinedParams)

/-- For small widths the large perturbation vanishes near the interface. -/
theorem large_eventually_zero {P₁ : Smooth}
    (hP : ∀ w : Outer, 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0) {τ : ℝ}
    (hτ : q.ε * |τ| ≤ 2 / 5 * q.K) (j₀ : ℕ) (F : Smooth) {w : Outer} (hw : w.1 ∈ q.overlap) :
    (((q.calculus P₁ τ).T j₀ F : Smooth) : Outer → ℝ) w = 0 := by
  have hP' (v : Outer) (hv : 1 / 2 * q.K < 1 + q.ε * v.1) : (P₁ : Outer → ℝ) =ᶠ[𝓝 v]
      ((0 : Smooth) : Outer → ℝ) := by
    have hc : Continuous fun v : Outer => 1 + q.ε * v.1 :=
      continuous_const.add (continuous_const.mul continuous_fst)
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hv)] with v hv
    exact hP v hv
  have hd (v : Outer) (hv : 1 / 2 * q.K < 1 + q.ε * v.1) :
      (joinedSmoothRadial P₁ : Outer → ℝ) v = 0 := by
    have h := (joinedLinearDerivation_congr joinedSmoothRadial (hP' v hv)).self_of_nhds
    rwa [map_zero] at h
  have key {u : Smooth} (hu : ∀ v : Outer, 1 / 2 * q.K < 1 + q.ε * v.1 → (u : Outer → ℝ) v = 0)
      (v : Outer) (hv : v.1 ∈ q.overlap) :
      (joinedLinearOuterAverage q.S τ u : Outer → ℝ) v = 0 := by
    refine joinedLinearOuterAverage_eq_zero (x := v.1) (fun t ht y => hu _ ?_) v.2
    have h₁ := (q.mem_overlap.1 hv).1
    have h₂ : q.ε * |t| ≤ 2 / 5 * q.K := (mul_le_mul_of_nonneg_left ht q.eps_pos.le).trans hτ
    have h₃ := mul_le_mul_of_nonneg_left (neg_abs_le t) q.eps_pos.le
    change 1 / 2 * q.K < 1 + q.ε * (v.1 + t)
    rw [mul_add]
    linarith
  let D := joinedLinearOuterAverage q.S τ (joinedSmoothRadial F)
  have h₁ : (joinedLinearOuterAverage q.S τ (P₁ * D) : Outer → ℝ) =ᶠ[𝓝 w]
      ((0 : Smooth) : Outer → ℝ) :=
    (continuousAt_fst.eventually (q.isOpen_overlap.mem_nhds hw)).mono fun v hv =>
      key (fun v hv => by
        change (P₁ : Outer → ℝ) v * _ = 0
        rw [hP v hv, zero_mul]) v hv
  have h₂ := (joinedLinearDerivation_congr joinedSmoothRadial h₁).self_of_nhds
  rw [map_zero] at h₂
  have h₃ : (joinedLinearOuterAverage q.S τ (joinedSmoothRadial P₁ * D) : Outer → ℝ) w = 0 :=
    key (fun v hv => by
      change (joinedSmoothRadial P₁ : Outer → ℝ) v * _ = 0
      rw [hd v hv, zero_mul]) w hw
  have h₄ : (((q.calculus P₁ τ).T j₀ F : Smooth) : Outer → ℝ) w =
      (joinedSmoothRadial (joinedLinearOuterAverage q.S τ (P₁ * D)) : Outer → ℝ) w +
        j₀ * (joinedLinearOuterAverage q.S τ (joinedSmoothRadial P₁ * D) : Outer → ℝ) w := by
    rw [← nsmul_eq_mul]
    rfl
  rw [h₄, h₂, h₃, mul_zero]
  exact add_zero _

/-- Section 5.4, (5.37): the regularized operator maps the smooth joined fields to the smooth joined
sources, assuming periodic coefficients, `P₁ = 0` for `κ > K/2`, and `ε |τ| ≤ 2 K / 5`. -/
theorem smoothOperator_mem_sourceSpace {P₁ : Smooth} (hP : P₁ ∈ smallPeriodic)
    (hP' : ∀ w : Outer, 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0)
    {E : JoinedSmallOperator} (hE : E.OuterForall (· ∈ smallPeriodic))
    (hE' : E.BallForall (· ∈ joinedLinearBallPeriodic)) {τ : ℝ} (hτ : q.ε * |τ| ≤ 2 / 5 * q.K)
    (j₀ : ℕ) (z : q.fieldSpace) : q.smoothOperator P₁ E τ j₀ z ∈ q.sourceSpace := by
  obtain ⟨⟨f, F⟩, hf, hF, hz⟩ := z
  change f ∈ joinedLinearBallPeriodic at hf
  change F ∈ smallPeriodic at hF
  refine ⟨?_, ?_, fun w hw hy => ?_⟩
  · exact add_mem (add_mem (q.ballOperator_mem_periodic hf) (q.averagedBall_periodic hE' τ hf))
      (q.sourceToBall_periodic (q.averagedOuter_periodic hE τ hF))
  · exact add_mem (add_mem (add_mem (q.outerOperator_periodic P₁ τ hF)
      (q.large_periodic hP τ j₀ hF)) (q.averagedOuter_periodic hE τ hF))
        (q.sourceTransition_periodic (q.averagedBall_periodic hE' τ hf))
  · have h₁ : (((q.calculus P₁ τ).L F : Smooth) : Outer → ℝ) w =
        (q.sourceTransition (q.ballOperator f) : Outer → ℝ) w := by
      rw [← q.outer_transition P₁ τ f (q.overlap_subset_clampInterval hw) hy]
      have h : (F : Outer → ℝ) =ᶠ[𝓝 w] (q.transition f : Outer → ℝ) :=
        q.fieldSpace_eventuallyEq ⟨(f, F), hf, hF, hz⟩ hw
      exact q.outerOperator_congr P₁ τ h
    have h₂ := q.large_eventually_zero hP' hτ j₀ F hw
    have h₃ := q.sourceTransition_sourceToBall (q.averagedOuter E τ F) hw hy
    rw [smoothOperator_fst, smoothOperator_snd, map_add, map_add]
    change (((q.calculus P₁ τ).L F : Smooth) : Outer → ℝ) w +
      (((q.calculus P₁ τ).T j₀ F : Smooth) : Outer → ℝ) w + (q.averagedOuter E τ F : Outer → ℝ) w +
        (q.sourceTransition (q.averagedBall E τ f) : Outer → ℝ) w =
      (q.sourceTransition (q.ballOperator f) : Outer → ℝ) w +
        (q.sourceTransition (q.averagedBall E τ f) : Outer → ℝ) w +
          (q.sourceTransition (q.sourceToBall (q.averagedOuter E τ F)) : Outer → ℝ) w
    rw [h₁, h₂, h₃, add_zero, add_right_comm]

/-- A bounded map which sends the smooth jets into a closure of smooth jets has values in it. -/
private theorem map_mem_of_jet {V W V' W' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
    [Module ℝ V'] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
    {jet : V →ₗ[ℝ] W} {jet' : V' →ₗ[ℝ] W'} (T : joinedHigherSource jet →L[ℝ] W')
    (h : ∀ v, T (joinedHigherSourceOf jet v) ∈ joinedHigherSource jet') (u : joinedHigherSource jet) :
    T u ∈ joinedHigherSource jet' :=
  (denseRange_joinedHigherSourceOf jet).induction_on (p := fun u => T u ∈ joinedHigherSource jet') u
    ((LinearMap.range jet').isClosed_topologicalClosure.preimage T.continuous) h

/-- Section 5.1, (5.8): for `1 ≤ j` the operator at `τ = 0`, `j₀ = 0` maps the fields of order `j`
to the sources of order `j - 1`, assuming periodic coefficients and `P₁ = 0` for `κ > K/2`. -/
theorem operator_mem_source {P₁ : Smooth} (hP : P₁ ∈ smallPeriodic)
    (hP' : ∀ w : Outer, 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0)
    {E : JoinedSmallOperator} (hE : E.OuterForall (· ∈ smallPeriodic))
    (hE' : E.BallForall (· ∈ joinedLinearBallPeriodic)) {j : ℕ} (hj : 1 ≤ j)
    (i₀ : Option UnitSphere) (u : q.Field j i₀) : q.operator P₁ E j i₀ u ∈ q.Source (j - 1) i₀ := by
  refine map_mem_of_jet (V := q.fieldSpace) (V' := q.sourceSpace) (q.operator P₁ E j i₀)
    (fun z => ?_) u
  rw [q.operator_fieldJet P₁ E hj i₀ z]
  exact (joinedHigherSourceOf (V := q.sourceSpace) (q.smoothSourceJet (j - 1) i₀)
    ⟨_, q.smoothOperator_mem_sourceSpace hP hP' hE hE' (τ := 0) (by
      rw [abs_zero, mul_zero]
      linarith [q.K_pos]) 0 z⟩).2

end JoinedParams

end NLW
