module

public import NLW.Acoustic.JoinedLinearShiftedReadback
public import NLW.Acoustic.JoinedLinearShiftedTransfer
public import NLW.Acoustic.JoinedLinearShiftedMultiplier
public import NLW.Acoustic.JoinedLinearShiftedWeak
import NLW.Radial.JoinedLinearDefsSolve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The local weak equation of the readback of a joined solution

Section 6.5, Theorem 3(i). Let `S_j` be inverses of a joined operator on the sources of order `j =
0, 32`, compatible with lowering the order, and assume that on the cylinder of radius `ρ` the
shifted operator of a smooth joined field is, up to a scalar prefactor, the function of the joined
operator of the field. Then the source on the periodic cell, multiplied by the prefactor and
transferred to a joined source, solved at order zero and read back, satisfies the weak shifted
equation for the tests supported in the cylinder. The equation is first proved for smooth fields,
then for the fields of order `32`, and then for all sources in `L²` by density. The theorem also
assumes `α ≠ 0`, regularity, periodicity and non-degeneracy of the graph, a coefficient array equal
on the cylinder to the one of the graph, and a prefactor without zeros on the cylinder. -/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Index" => Option (Fin 3)

/-- The shifted operator at a point depends only on the germ of the field. -/
theorem shiftedInteriorChartOperator_congr {α δ γ : ℝ} {rate : ℝ × ℝ}
    {e : OrthonormalBasis (Fin 3) ℝ Space} {g : ℝ × ℝ → ℝ × Space → ℝ} {u u' : Cell → ℝ} {z : Cell}
    (h : u =ᶠ[𝓝 z] u') : shiftedInteriorChartOperator α δ γ rate e g u z =
      shiftedInteriorChartOperator α δ γ rate e g u' z := by
  have h₁ := h.fderiv (𝕜 := ℝ)
  simp only [shiftedInteriorChartOperator, shiftedInteriorChartLower, h.eq_of_nhds, h₁.eq_of_nhds,
    h₁.fderiv_eq]

namespace JoinedParams

variable (q : JoinedParams) {ρ R C : ℝ} (hρ : 0 ≤ ρ) (hR : ρ < R)
  (e : OrthonormalBasis (Fin 3) ℝ Space)

/-- The local solver: multiplication by the prefactor, transfer to a joined source of order zero,
the joined inverse, and the readback with the cutoff. -/
noncomputable def localSolver (S₀ : q.Source 0 none →L[ℝ] q.Field 0 none) {m : Cell → ℝ}
    (hm : Measurable m) (hC : ∀ y ∈ closedCell R, |m y| ≤ C) :
    Lp ℝ 2 (periodicEnergyMeasure R) →L[ℝ] periodicDirichletEnergy (q.energyDirection e) R :=
  q.readback hρ hR e ∘L S₀ ∘L q.transfer R ∘L cellMultiplier hm hC

theorem localSolver_apply (S₀ : q.Source 0 none →L[ℝ] q.Field 0 none) {m : Cell → ℝ}
    (hm : Measurable m) (hC : ∀ y ∈ closedCell R, |m y| ≤ C)
    (s : Lp ℝ 2 (periodicEnergyMeasure R)) :
    q.localSolver hρ hR e S₀ hm hC s =
      q.readback hρ hR e (S₀ (q.transfer R (cellMultiplier hm hC s))) := by
  rfl

/-- The reciprocal of the prefactor on the ball of radius `r`, and zero outside. -/
private noncomputable def reciprocal (θ : Cell → ℝ) (r : ℝ) : Cell → ℝ :=
  (cellBall r).indicator fun y => (θ y)⁻¹

private theorem exists_reciprocal_bound {θ : Cell → ℝ} (hθ : Continuous θ)
    (hθ0 : ∀ y : Cell, ‖y.2‖ < ρ → θ y ≠ 0) {r : ℝ} (hr : r < ρ) (R : ℝ) :
    ∃ C : ℝ, ∀ y ∈ closedCell R, |reciprocal θ r y| ≤ C := by
  have hc : ContinuousOn (fun y => (θ y)⁻¹) (closedCell r) := fun y hy =>
    (hθ.continuousAt.inv₀ (hθ0 y ((mem_closedBall_zero_iff.1 hy.2).trans_lt hr))).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_closedCell r).exists_bound_of_continuousOn hc
  refine ⟨|C|, fun y hy => ?_⟩
  by_cases h : y ∈ cellBall r
  · rw [reciprocal, indicator_of_mem h]
    exact (hC y ⟨hy.1, mem_closedBall_zero_iff.2 h⟩).trans (le_abs_self C)
  · rw [reciprocal, indicator_of_notMem h, abs_zero]
    exact abs_nonneg _

private theorem descent_periodic {m : Cell → ℝ} (h₀ : Periodic m ((1, 0), 0))
    (h₁ : Periodic m ((0, 1), 0)) (y : Cell) :
    shiftedClosePeriodicDescent m (periodicEnergyCover y) = m y :=
  shiftedClosePeriodicDescent_cover h₀ h₁ y

private theorem reciprocal_periodic {θ : Cell → ℝ} {c : ℝ × ℝ} (h : Periodic θ (c, 0)) (r : ℝ) :
    Periodic (reciprocal θ r) (c, 0) := fun y => by
  have hy : (y + (c, (0 : Space))).2 = y.2 := add_zero _
  by_cases hr : y ∈ cellBall r
  · have hr' : y + (c, 0) ∈ cellBall r := by
      change ‖(y + (c, (0 : Space))).2‖ ≤ r
      rw [hy]
      exact hr
    rw [reciprocal, indicator_of_mem hr, indicator_of_mem hr', h y]
  · have hr' : y + (c, 0) ∉ cellBall r := fun h' => hr (by
      change ‖(y + (c, (0 : Space))).2‖ ≤ r at h'
      rwa [hy] at h')
    rw [reciprocal, indicator_of_notMem hr, indicator_of_notMem hr']

section Equation

variable {α δ γ : ℝ} {g : Cell → ℝ}

/-- Section 6.5, Theorem 3(i): the weak shifted equation of the local solver for tests supported in
the cylinder of radius `ρ`. The hypotheses `hS`, `hlow` are the equation and the compatibility of
the joined inverse at the orders `32` and `0`; `hop` says that on the cylinder the shifted operator
of the function of a smooth joined field, times the prefactor `θ`, is the function of the joined
operator `T` of the field. The solver multiplies the sources by a continuous function `m` equal to
`θ` on the cylinder. Further hypotheses are `α ≠ 0`, the regularity, periodicity and non-degeneracy
of the graph `g`, the identity `hA` for the coefficient array on the cylinder, and the periodicity
and non-vanishing conditions on `θ` and `m`. -/
theorem localSolver_weak (hα : α ≠ 0) (hg : ContDiff ℝ 2 g) (hg₀ : Periodic g ((1, 0), 0))
    (hg₁ : Periodic g ((0, 1), 0))
    (hM : ContDiff ℝ 1 fun z => seedTensor α (shiftedInteriorChartGraphFirst e
      (fun η => graphTrialBallSlowSlice (q.ε⁻¹ • q.Ω) η g) z))
    (hW : ∀ z, seedSpacelike (shiftedInteriorChartGraphFirst e
      (fun η => graphTrialBallSlowSlice (q.ε⁻¹ • q.Ω) η g) z) ≠ 0)
    (hw : ∀ z, seedSlope (shiftedInteriorChartGraphFirst e
      (fun η => graphTrialBallSlowSlice (q.ε⁻¹ • q.Ω) η g) z) ≠ 0)
    (A : PeriodicEnergyCoefficients Index R)
    (hA : ∀ i j, (fun z => A i j (periodicEnergyCover z)) =ᵐ[(volume : Measure Cell).restrict
      (univ ×ˢ Metric.ball (0 : Space) ρ)] shiftedActualCoefficient α δ γ e (q.ε⁻¹ • q.Ω) g i j)
    (S₀ : q.Source 0 none →L[ℝ] q.Field 0 none) (S : q.Source 32 none →L[ℝ] q.Field 32 none)
    (T : q.Field 32 none →L[ℝ] q.Source 0 none)
    (hS : ∀ h, T (S h) = q.lowerSource (Nat.zero_le 32) none h)
    (hlow : ∀ h, q.lowerField (Nat.zero_le 32) none (S h) =
      S₀ (q.lowerSource (Nat.zero_le 32) none h))
    {θ m : Cell → ℝ} (hθ : Continuous θ) (hθ₀ : Periodic θ ((1, 0), 0))
    (hθ₁ : Periodic θ ((0, 1), 0)) (hθ0 : ∀ y : Cell, ‖y.2‖ < ρ → θ y ≠ 0)
    (hop : ∀ z : q.fieldSpace, ∀ᵐ y ∂(volume : Measure Cell).restrict
      (univ ×ˢ Metric.ball (0 : Space) ρ), θ y * shiftedInteriorChartOperator α δ γ (q.ε⁻¹ • q.Ω) e
        (fun η => graphTrialBallSlowSlice (q.ε⁻¹ • q.Ω) η g) (q.readBall z.1 : Cell → ℝ) y =
          q.sourceRead R (T (joinedHigherSourceOf (V := q.fieldSpace) (q.fieldJet 32 none) z))
            (periodicEnergyCover y))
    (hm : Measurable m) (hC : ∀ y ∈ closedCell R, |m y| ≤ C) (hm₀ : Periodic m ((1, 0), 0))
    (hm₁ : Periodic m ((0, 1), 0)) (hmθ : ∀ y : Cell, ‖y.2‖ < ρ → m y = θ y)
    (s : Lp ℝ 2 (periodicEnergyMeasure R)) {v : periodicDirichletCore R}
    (hv : v ∈ periodicLocalTests ρ R) :
    periodicEnergyForm (q.energyDirection e) R A (q.localSolver hρ hR e S₀ hm hC s)
      (periodicDirichletCoreInclusion (q.energyDirection e) R v) =
        periodicEnergySourceTest (q.energyDirection e) R s
          (periodicDirichletCoreInclusion (q.energyDirection e) R v) := by
  obtain ⟨t, htρ, ht⟩ := hv
  obtain ⟨r, htr, hrρ⟩ := exists_between htρ
  let V := periodicDirichletCoreInclusion (q.energyDirection e) R v
  obtain ⟨K, hK⟩ := exists_reciprocal_bound hθ hθ0 hrρ R
  have hκ : Measurable (reciprocal θ r) :=
    hθ.measurable.inv.indicator (measurableSet_cellBall r)
  let κ := cellMultiplier hκ hK
  have hκ₀ := reciprocal_periodic hθ₀ r
  have hκ₁ := reciprocal_periodic hθ₁ r
  -- the equation for the fields of order `32`
  have hfield (u : q.Field 32 none) : periodicEnergyForm (q.energyDirection e) R A
      (q.readback hρ hR e (q.lowerField (Nat.zero_le 32) none u)) V =
        periodicEnergySourceTest (q.energyDirection e) R (κ (q.sourceRead R (T u))) V := by
    have hflip (f : Lp ℝ 2 (periodicEnergyMeasure R)) :
        periodicEnergySourceTest (q.energyDirection e) R f V =
          inner ℝ f (V.val none) := sourceTest_eq_inner _ _ _ _
    refine (denseRange_joinedHigherSourceOf (V := q.fieldSpace) (q.fieldJet 32 none)).induction_on
      (p := fun u => periodicEnergyForm (q.energyDirection e) R A
        (q.readback hρ hR e (q.lowerField (Nat.zero_le 32) none u)) V =
          periodicEnergySourceTest (q.energyDirection e) R (κ (q.sourceRead R (T u))) V) u ?_
      fun z => ?_
    · refine isClosed_eq ?_ ?_
      · exact (((periodicEnergyForm (q.energyDirection e) R A).comp ((q.readback hρ hR e).comp
          (q.lowerField (Nat.zero_le 32) none))).continuous).clm_apply continuous_const
      · simp only [hflip]
        exact Continuous.inner ((κ.comp ((q.sourceRead R).comp T)).continuous) continuous_const
    · have hlowz : q.lowerField (Nat.zero_le 32) none
          (joinedHigherSourceOf (V := q.fieldSpace) (q.fieldJet 32 none) z) =
            joinedHigherSourceOf (V := q.fieldSpace) (q.fieldJet 0 none) z :=
        Subtype.ext (q.lowerFieldSlots_jet (Nat.zero_le 32) none z)
      rw [hlowz, q.readback_jet hρ hR e z, q.readbackSmooth_apply hρ hR e z]
      have hsub : (univ : Set (ℝ × ℝ)) ×ˢ Metric.ball (0 : Space) r ⊆
          univ ×ˢ Metric.ball (0 : Space) ρ := prod_mono subset_rfl (Metric.ball_subset_ball hrρ.le)
      have hsubR : (univ : Set (ℝ × ℝ)) ×ˢ Metric.ball (0 : Space) r ⊆
          univ ×ˢ Metric.ball (0 : Space) R :=
        prod_mono subset_rfl (Metric.ball_subset_ball (hrρ.trans hR).le)
      refine periodicEnergyForm_core_eq_sourceTest (ρ := r) hα hg hg₀ hg₁ hM hW hw A
        (fun i j => ae_restrict_of_ae_restrict_of_subset hsub (hA i j)) _ _ ?_ ⟨t, htr, ht⟩
      have hopen : MeasurableSet ((univ : Set (ℝ × ℝ)) ×ˢ Metric.ball (0 : Space) r) :=
        MeasurableSet.univ.prod measurableSet_ball
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hop z),
        ae_restrict_of_ae_restrict_of_subset hsubR (ae_eq_cylinder_of_ae_eq_periodicEnergyMeasure
          (cellMultiplier_ae hκ hK (q.sourceRead R (T (joinedHigherSourceOf (V := q.fieldSpace)
            (q.fieldJet 32 none) z))))), ae_restrict_mem hopen] with y h₁ h₂ h₃
      have hy : ‖y.2‖ < r := mem_ball_zero_iff.1 h₃.2
      have h₄ : reciprocal θ r y = (θ y)⁻¹ := indicator_of_mem (show y ∈ cellBall r from hy.le) _
      refine h₂.trans ?_
      rw [descent_periodic hκ₀ hκ₁, h₄, ← h₁, inv_mul_cancel_left₀ (hθ0 y (hy.trans hrρ))]
      refine shiftedInteriorChartOperator_congr ?_
      filter_upwards [(continuous_snd.norm).continuousAt.eventually
        (gt_mem_nhds (hy.trans hrρ))] with y' hy'
      rw [comp_apply, cellCoreEquiv_cover, q.coe_readCore hρ hR z]
      change _ = (cellCutoff ρ R : Cell → ℝ) y' * _
      rw [cellCutoff_eq_one hρ hR (le_of_lt hy'), one_mul]
  -- the equation for all sources of order zero
  have hsource (h : q.Source 0 none) : periodicEnergyForm (q.energyDirection e) R A
      (q.readback hρ hR e (S₀ h)) V =
        periodicEnergySourceTest (q.energyDirection e) R (κ (q.sourceRead R h)) V := by
    refine (q.denseRange_lowerSource (Nat.zero_le 32) none).induction_on
      (p := fun h => periodicEnergyForm (q.energyDirection e) R A (q.readback hρ hR e (S₀ h)) V =
        periodicEnergySourceTest (q.energyDirection e) R (κ (q.sourceRead R h)) V) h ?_ fun h => ?_
    · refine isClosed_eq ?_ ?_
      · exact (((periodicEnergyForm (q.energyDirection e) R A).comp ((q.readback hρ hR e).comp
          S₀)).continuous).clm_apply continuous_const
      · have hflip (f : Lp ℝ 2 (periodicEnergyMeasure R)) :
            periodicEnergySourceTest (q.energyDirection e) R f V =
              inner ℝ f (V.val none) := sourceTest_eq_inner _ _ _ _
        simp only [hflip]
        exact Continuous.inner ((κ.comp (q.sourceRead R)).continuous) continuous_const
    · rw [← hlow, hfield, hS]
  rw [q.localSolver_apply hρ hR e, hsource, q.sourceRead_transfer]
  -- the prefactors cancel on the support of the test
  rw [sourceTest_eq_inner, sourceTest_eq_inner, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  have hV : (V.val none : OuterTorus × Space → ℝ) =ᵐ[periodicEnergyMeasure R] v.val :=
    coreInclusion_none _ v
  filter_upwards [cellMultiplier_ae hκ hK (cellMultiplier hm hC s), cellMultiplier_ae hm hC s, hV]
    with z h₁ h₂ h₃
  change inner ℝ (κ (cellMultiplier hm hC s) z) ((V.val none) z) = inner ℝ (s z) ((V.val none) z)
  rw [h₃]
  rcases lt_or_ge ‖z.2‖ t with hz | hz
  · obtain ⟨y, rfl⟩ : ∃ y : Cell, periodicEnergyCover y = z :=
      ⟨((shiftedCloseCircleRep z.1.1, shiftedCloseCircleRep z.1.2), z.2),
        Prod.ext (Prod.ext (coe_shiftedCloseCircleRep _) (coe_shiftedCloseCircleRep _)) rfl⟩
    have hy : ‖y.2‖ < t := hz
    have h₄ : reciprocal θ r y = (θ y)⁻¹ :=
      indicator_of_mem (show y ∈ cellBall r from (hy.trans htr).le) _
    refine congrArg (inner ℝ · _) (h₁.trans ?_)
    rw [h₂, descent_periodic hκ₀ hκ₁, descent_periodic hm₀ hm₁, h₄, hmθ y (hy.trans htρ),
      inv_mul_cancel_left₀ (hθ0 y (hy.trans htρ))]
  · rw [ht z hz, inner_zero_right, inner_zero_right]

end Equation

end JoinedParams

end NLW
