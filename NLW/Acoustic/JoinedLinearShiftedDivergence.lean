module

public import NLW.Acoustic.JoinedLinearShiftedCell
public import NLW.Acoustic.ShiftedCloseTransfer
import all NLW.Acoustic.ShiftedPeriodicEnergySpace
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The integral of a derivative over the period cell

Section 6.5, Theorem 3(i). The integral over a period cell times the space of a constant coefficient
derivative of a periodic function of class `C¹` with bounded support in the space variable vanishes,
since the integral is invariant under translations. -/

public section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Domain" => OuterTorus × Space

theorem isFiniteMeasure_cellBall (R : ℝ) :
    IsFiniteMeasure (joinedCellVolume.restrict (cellBall R)) := by
  have h := (measurePreserving_cellCover R).measure_preimage
    (MeasurableSet.univ.nullMeasurableSet)
  rw [preimage_univ] at h
  exact ⟨h ▸ measure_lt_top _ _⟩

/-- Almost every point for the cell measure has its angles in the unit square. -/
theorem ae_cellVolume_angles :
    ∀ᵐ y ∂joinedCellVolume, y.1 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  refine Measure.quasiMeasurePreserving_fst.ae ?_
  rw [smallTorusMeasure, Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)

private theorem measurePreserving_cover : MeasurePreserving periodicEnergyCover joinedCellVolume
    (outerTorusMeasure.prod (volume : Measure Space)) := by
  have h : MeasurePreserving (fun t : ℝ => (t : UnitAddCircle)) (volume.restrict (Icc (0 : ℝ) 1))
      (volume : Measure UnitAddCircle) := by
    have h := AddCircle.measurePreserving_mk (T := (1 : ℝ)) 0
    rwa [zero_add, ← Measure.restrict_congr_set Ioc_ae_eq_Icc.symm] at h
  exact (h.prod h).prod (MeasurePreserving.id _)

/-- The integral of a continuous periodic function over the period cell times the space is invariant
under translations. -/
theorem integral_cellVolume_add {H : Cell → ℝ} (hH : Continuous H) (h₀ : Periodic H ((1, 0), 0))
    (h₁ : Periodic H ((0, 1), 0)) (v : Cell) :
    ∫ y, H (y + v) ∂joinedCellVolume = ∫ y, H y ∂joinedCellVolume := by
  let H' := shiftedClosePeriodicDescent H
  have hm : Measurable H' := measurable_shiftedClosePeriodicDescent hH.measurable
  let c := periodicEnergyCover v
  have hT : MeasurePreserving (fun z : Domain => z + c)
      (outerTorusMeasure.prod (volume : Measure Space)) (outerTorusMeasure.prod volume) :=
    ((measurePreserving_add_right (volume : Measure UnitAddCircle) c.1.1).prod
      (measurePreserving_add_right (volume : Measure UnitAddCircle) c.1.2)).prod
        (measurePreserving_add_right (volume : Measure Space) c.2)
  have h (G : Domain → ℝ) (hG : Measurable G) : ∫ y, G (periodicEnergyCover y) ∂joinedCellVolume =
      ∫ z, G z ∂outerTorusMeasure.prod (volume : Measure Space) := by
    rw [← measurePreserving_cover.map_eq]
    exact (integral_map measurePreserving_cover.measurable.aemeasurable
      hG.aestronglyMeasurable).symm
  have h₂ : ∫ y, H (y + v) ∂joinedCellVolume =
      ∫ y, H' (periodicEnergyCover y + c) ∂joinedCellVolume :=
    integral_congr_ae (Eventually.of_forall fun y => by
      change H (y + v) = H' (periodicEnergyCover y + periodicEnergyCover v)
      rw [← periodicEnergyCover_add]
      exact (shiftedClosePeriodicDescent_cover h₀ h₁ _).symm)
  have h₃ : ∫ y, H y ∂joinedCellVolume = ∫ y, H' (periodicEnergyCover y) ∂joinedCellVolume :=
    integral_congr_ae (Eventually.of_forall fun y =>
      (shiftedClosePeriodicDescent_cover h₀ h₁ y).symm)
  rw [h₂, h₃, h (fun z => H' (z + c)) (hm.comp hT.measurable), h H' hm]
  conv_rhs => rw [← hT.map_eq]
  exact (integral_map hT.measurable.aemeasurable hm.aestronglyMeasurable).symm

/-- A continuous function which vanishes for large `|Y|` is integrable over the period cell. -/
theorem integrable_cellVolume {H : Cell → ℝ} (hH : Continuous H) {s : ℝ}
    (hs : ∀ y : Cell, s ≤ ‖y.2‖ → H y = 0) : Integrable H joinedCellVolume := by
  have hfin := isFiniteMeasure_cellBall s
  have hbox : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ closedBall (0 : Space) s) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hbox.exists_bound_of_continuousOn hH.continuousOn
  have h : IntegrableOn H (cellBall s) joinedCellVolume := by
    refine Integrable.of_bound hH.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_of_ae ae_cellVolume_angles,
      ae_restrict_mem (measurableSet_cellBall s)]
      with y hy hy'
    exact hC y ⟨hy, mem_closedBall_zero_iff.2 hy'⟩
  refine (integrableOn_iff_integrable_of_support_subset fun y hy => ?_).1 h
  exact (not_le.1 fun h => hy (hs y h)).le

/-- The integral over the period cell times the space of a constant coefficient derivative of a
periodic function of class `C¹` which vanishes for large `|Y|` is zero. -/
theorem integral_cellVolume_fderiv {H : Cell → ℝ} (hH : ContDiff ℝ 1 H)
    (h₀ : Periodic H ((1, 0), 0)) (h₁ : Periodic H ((0, 1), 0)) {s : ℝ}
    (hs : ∀ y : Cell, s ≤ ‖y.2‖ → H y = 0) (v : Cell) :
    ∫ y, fderiv ℝ H y v ∂joinedCellVolume = 0 := by
  have hc : Continuous fun y => fderiv ℝ H y v :=
    (hH.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let r := |s| + ‖v‖
  have hzero (y : Cell) (hy : |s| < ‖y.2‖) : fderiv ℝ H y v = 0 := by
    have h : H =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(continuous_snd.norm).continuousAt.eventually (lt_mem_nhds hy)] with z hz
      exact hs z ((le_abs_self s).trans hz.le)
    rw [h.fderiv_eq, fderiv_const_apply, _root_.zero_apply]
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Cell)
    (1 + |s| + 2 * ‖v‖)).exists_bound_of_continuousOn hc.continuousOn
  have hfin := isFiniteMeasure_cellBall r
  let F' : ℝ → Cell → ℝ := fun t y => fderiv ℝ H (y + t • v) v
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := joinedCellVolume)
    (F := fun (t : ℝ) (y : Cell) => H (y + t • v)) (F' := F') (x₀ := 0) (s := ball 0 1)
    (bound := (cellBall r).indicator fun _ => |C|) (ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun t => (hH.continuous.comp
      (continuous_id.add continuous_const)).aestronglyMeasurable)
    (by simpa only [zero_smul, add_zero] using integrable_cellVolume hH.continuous hs)
    (by simpa only [F', zero_smul, add_zero] using hc.aestronglyMeasurable) ?_ ?_ ?_).2
  · have hconst : (fun t : ℝ => ∫ y, H (y + t • v) ∂joinedCellVolume) = fun _ =>
        ∫ y, H y ∂joinedCellVolume :=
      funext fun t => integral_cellVolume_add hH.continuous h₀ h₁ (t • v)
    rw [hconst] at hder
    have h := hder.unique (hasDerivAt_const (0 : ℝ) _)
    simpa only [F', zero_smul, add_zero] using h
  · filter_upwards [ae_cellVolume_angles] with y hy t ht
    have ht' : |t| < 1 := by simpa using ht
    have htv : ‖t • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) ht'.le
    have h₂ : ‖y.2‖ ≤ ‖(y + t • v).2‖ + ‖v‖ := by
      have h := norm_sub_le (y + t • v).2 (t • v).2
      rw [Prod.snd_add, add_sub_cancel_right] at h
      exact h.trans (add_le_add_right ((norm_snd_le (t • v)).trans htv) _)
    by_cases hr : y ∈ cellBall r
    · rw [indicator_of_mem hr]
      refine (hC _ (mem_closedBall_zero_iff.2 ?_)).trans (le_abs_self C)
      have h₃ : ‖y‖ ≤ 1 + r := by
        refine max_le (max_le ?_ ?_) ?_
        · rw [Real.norm_eq_abs, abs_of_nonneg hy.1.1]
          exact hy.1.2.trans (le_add_of_nonneg_right (by positivity))
        · rw [Real.norm_eq_abs, abs_of_nonneg hy.2.1]
          exact hy.2.2.trans (le_add_of_nonneg_right (by positivity))
        · exact (show ‖y.2‖ ≤ r from hr).trans (le_add_of_nonneg_left zero_le_one)
      refine (norm_add_le _ _).trans ((add_le_add h₃ htv).trans (le_of_eq ?_))
      change 1 + (|s| + ‖v‖) + ‖v‖ = _
      ring
    · rw [indicator_of_notMem hr]
      have h₃ : r < ‖y.2‖ := not_le.1 hr
      change ‖fderiv ℝ H (y + t • v) v‖ ≤ 0
      rw [hzero _ (by change |s| + ‖v‖ < _ at h₃; linarith), norm_zero]
  · exact (integrable_indicator_iff (measurableSet_cellBall r)).2 (integrable_const _)
  · refine Eventually.of_forall fun y t _ => ?_
    have h₂ : HasDerivAt (fun t : ℝ => y + t • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add y
    exact ((hH.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t h₂

end NLW
