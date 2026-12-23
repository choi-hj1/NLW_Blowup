module

public import NLW.Acoustic.JoinedLinearShiftedSolve
public import NLW.Radial.JoinedLinearMainAt
import all NLW.Acoustic.JoinedLinearShiftedSolve
import NLW.Radial.JoinedLinearDefsBound
import NLW.Radial.JoinedLinearDefsInjective
import NLW.Radial.JoinedLinearMainLimit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Linarith

/-! # The limit of joined operators read in the ball coordinates

Section 5 and Theorem 3(i). Let the small parts of joined operators with smooth periodic
coefficients converge in norm to `A`, and let the large coefficient `P₁` be periodic and vanish for
`κ > K / 2`. Then the operator with the small part `A` maps the fields of order `32` to the sources
of order zero. If moreover, for a smooth joined field, the functions of the operators of the
sequence converge at each point of a cylinder, then on this cylinder this pointwise limit is almost
everywhere the function of the operator with the small part `A`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Slow" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Slow
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Slow

namespace JoinedParams

variable (q : JoinedParams) {P₁ : Smooth} (hP : P₁ ∈ smallPeriodic)
  (hP' : ∀ w : Outer, 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0)
  {E : ℕ → JoinedSmallOperator} (hE : ∀ k, (E k).OuterForall (· ∈ smallPeriodic))
  (hE' : ∀ k, (E k).BallForall (· ∈ joinedLinearBallPeriodic))
  {A : q.Field 32 none →L[ℝ] q.SourceSlots 0 none}
  (hA : Tendsto (fun k => q.smallField (E k) none) atTop (𝓝 A))

include hP hP' hE hE' in
/-- For smooth coefficients the operator among the slots of order zero is the operator with values
in the sources of order zero. -/
private theorem fieldOperator_eq_low (k : ℕ) (u : q.Field 32 none) :
    q.fieldOperator P₁ none (q.smallField (E k) none) u =
      (q.lowOperator hP hP' (hE k) (hE' k) u : q.SourceSlots 0 none) :=
  congrArg (fun B : q.Field 32 none →L[ℝ] q.SourceSlots 0 none => B u)
    (q.fieldOperator_smallField P₁ (E k) none)

include hA in
private theorem tendsto_fieldOperator (u : q.Field 32 none) :
    Tendsto (fun k => q.fieldOperator P₁ none (q.smallField (E k) none) u) atTop
      (𝓝 (q.fieldOperator P₁ none A u)) :=
  ((ContinuousLinearMap.apply ℝ (q.SourceSlots 0 none) u).continuous.tendsto _).comp
    (tendsto_const_nhds.add hA)

include hP hP' hE hE' hA in
/-- The operator with the limit `A` as small part has values in the sources of order zero. -/
theorem fieldOperator_mem_source (u : q.Field 32 none) :
    q.fieldOperator P₁ none A u ∈ q.Source 0 none := by
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
    (q.tendsto_fieldOperator (P₁ := P₁) hA u) (Eventually.of_forall fun k => ?_)
  rw [q.fieldOperator_eq_low hP hP' hE hE' k u]
  exact (q.lowOperator hP hP' (hE k) (hE' k) u).2

/-- The operator with the limit `A` as small part, with values in the sources of order zero. -/
noncomputable def limitOperator : q.Field 32 none →L[ℝ] q.Source 0 none :=
  (q.fieldOperator P₁ none A).codRestrict (q.Source 0 none)
    (q.fieldOperator_mem_source hP hP' hE hE' hA)

theorem coe_limitOperator (u : q.Field 32 none) :
    (q.limitOperator hP hP' hE hE' hA u : q.SourceSlots 0 none) = q.fieldOperator P₁ none A u := by
  rfl

theorem tendsto_lowOperator (u : q.Field 32 none) :
    Tendsto (fun k => q.lowOperator hP hP' (hE k) (hE' k) u) atTop
      (𝓝 (q.limitOperator hP hP' hE hE' hA u)) := by
  rw [tendsto_subtype_rng]
  refine (q.tendsto_fieldOperator (P₁ := P₁) hA u).congr fun k => ?_
  exact q.fieldOperator_eq_low hP hP' hE hE' k u

/-- The inverse of order `32` for the small part `A` solves the equation with values in the sources
of order zero. -/
theorem limitOperator_solve {M c : ℕ} (T : JoinedLinearAt q P₁ M c none A) (h : q.Source 32 none) :
    q.limitOperator hP hP' hE hE' hA (T.solve 32 h) = q.lowerSource (Nat.zero_le 32) none h := by
  have hrefl : q.lowerField le_rfl none (T.solve 32 h) = T.solve 32 h :=
    q.lowerField_injective (le_refl 32) none (lowerField_lowerField le_rfl le_rfl _)
  refine Subtype.ext ((q.coe_limitOperator hP hP' hE hE' hA _).trans ?_)
  have h₁ := T.solve_eq 32 le_rfl T.le_order h
  rwa [hrefl] at h₁

/-- If the functions of the operators of the sequence, applied to a smooth joined field, converge
at the points of the cylinder of radius `ρ`, then the limit is almost everywhere there the function
of the operator with the small part `A`. -/
theorem sourceRead_limitOperator {ρ R : ℝ} (hρ : ρ ≤ R) (z : q.fieldSpace) {F : Slow → ℝ}
    (hF : ∀ y : Slow, ‖y.2‖ < ρ → Tendsto (fun k => q.readSource
      (q.smoothOperator P₁ (E k) 0 0 z) y) atTop (𝓝 (F y))) :
    ∀ᵐ y ∂(volume : Measure Slow).restrict (univ ×ˢ Metric.ball (0 : Space) ρ),
      F y = q.sourceRead R (q.limitOperator hP hP' hE hE' hA
        (joinedHigherSourceOf (V := q.fieldSpace) (q.fieldJet 32 none) z))
          (periodicEnergyCover y) := by
  let u : q.Field 32 none := joinedHigherSourceOf (V := q.fieldSpace) (q.fieldJet 32 none) z
  let w (k : ℕ) : q.sourceSpace := ⟨q.smoothOperator P₁ (E k) 0 0 z,
    q.smoothOperator_mem_sourceSpace hP hP' (hE k) (hE' k) q.eps_mul_abs_zero_le 0 z⟩
  have hlim : Tendsto (fun k => q.sourceReadSmooth R (w k)) atTop
      (𝓝 (q.sourceRead R (q.limitOperator hP hP' hE hE' hA u))) := by
    refine (((q.sourceRead R).continuous.tendsto _).comp
      (q.tendsto_lowOperator hP hP' hE hE' hA u)).congr fun k => ?_
    change q.sourceRead R (q.lowOperator hP hP' (hE k) (hE' k) u) = _
    rw [q.lowOperator_jet hP hP' (hE k) (hE' k) z, q.sourceRead_jet]
  obtain ⟨n, hn, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have h₁ : ∀ᵐ x ∂periodicEnergyMeasure R, ∀ y : Slow, periodicEnergyCover y = x → ‖y.2‖ < ρ →
      F y = q.sourceRead R (q.limitOperator hP hP' hE hE' hA u) x := by
    filter_upwards [hae, ae_all_iff.2 fun k => q.sourceReadSmooth_cover R (w k)]
      with x hx hcov y hy hyρ
    refine tendsto_nhds_unique ((hF y hyρ).comp hn.tendsto_atTop) (hx.congr fun i => ?_)
    exact hcov (n i) y hy
  have h₂ := ae_restrict_of_ae_restrict_of_subset
    (prod_mono subset_rfl (Metric.ball_subset_ball hρ)) (ae_cylinder_of_ae_periodicEnergyMeasure h₁)
  filter_upwards [h₂, ae_restrict_mem (MeasurableSet.univ.prod measurableSet_ball)] with y hy hy'
  exact hy y rfl (mem_ball_zero_iff.1 hy'.2)

end JoinedParams

end NLW
