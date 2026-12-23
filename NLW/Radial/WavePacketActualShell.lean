module

public import NLW.Radial.WavePacketActualSphere
public import NLW.Radial.JoinedNativeBasic

import all NLW.Radial.JoinedShellWaveGain
import NLW.Angular.FrameSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Shell fields in the density charts

Lemma 5.5, step 4 of the proof. The chart map at `p` restricts a field on the sphere times the line
to the part of the sphere over the disk of radius `6d` and multiplies it by the square root of the
area density. Quadratic forms are preserved.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal SchwartzMap Topology

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Shell[" J "]" => Lp ℂ 2 (Measure.prod (physicalSphereArea J) (volume : Measure ℝ))

/-- The part of the unit sphere over the disk of radius `r` in the chart at `p` on the
sphere of radius `R`. -/
@[expose] def wavePacketRegion (p : UnitSphere) (R r : ℝ) : Set UnitSphere :=
  {w | 0 < sphereFrame p (w : Space) 2 ∧
    ‖(!₂[(frameProjection p (R • (w : Space))).1, (frameProjection p (R • (w : Space))).2] :
      EuclideanSpace ℝ (Fin 2))‖ < r}

/-- The chart coordinates `(x, z₁, z₂)` of a point of the sphere times the line. -/
@[expose] noncomputable def wavePacketCoordinates (p : UnitSphere) (R : ℝ) (z : UnitSphere × ℝ) :
    Space :=
  !₂[z.2, (frameProjection p (R • (z.1 : Space))).1, (frameProjection p (R • (z.1 : Space))).2]

/-- The point of the sphere times the line with chart coordinates `v`. -/
@[expose] noncomputable def wavePacketPoint (p : UnitSphere) (R : ℝ) (v : Space) : UnitSphere × ℝ :=
  (frameChartDirection p R (v 1, v 2), v 0)

variable {p : UnitSphere} {R r : ℝ}

theorem isOpen_wavePacketRegion (p : UnitSphere) (R r : ℝ) : IsOpen (wavePacketRegion p R r) := by
  have h₀ : Continuous fun w : UnitSphere => sphereFrame p (w : Space) :=
    (sphereFrame p).continuous.comp continuous_subtypeVal
  have h₁ : Continuous fun w : UnitSphere => frameProjection p (R • (w : Space)) :=
    (contDiff_frameProjection (n := 0) p).continuous.comp (continuous_subtypeVal.const_smul R)
  have h₂ : Continuous fun z : ℝ × ℝ => (!₂[z.1, z.2] : EuclideanSpace ℝ (Fin 2)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i
      exacts [continuous_fst, continuous_snd])
  exact ((isOpen_lt continuous_const ((EuclideanSpace.proj (2 : Fin 3) :
    Space →L[ℝ] ℝ).continuous.comp h₀)).inter (isOpen_lt (h₂.comp h₁).norm continuous_const))

private theorem frameProjection_direction (hR : 0 < R) {v : Space}
    (hv : ‖wavePacketAngular v‖ < R) :
    frameProjection p (R • (frameChartDirection p R (v 1, v 2) : Space)) = (v 1, v 2) := by
  rw [smul_frameChartDirection hR p (mem_frameChartDisk_iff.2 hv), frameProjection_frameChart]

theorem frameChartDirection_mem_region (hR : 0 < R) {v : Space} (hv : ‖wavePacketAngular v‖ < R) :
    frameChartDirection p R (v 1, v 2) ∈ wavePacketRegion p R r ↔ ‖wavePacketAngular v‖ < r := by
  change _ ∧ _ ↔ _
  rw [frameProjection_direction hR hv, wavePacketAngular_eq]
  exact and_iff_right (frameChartDirection_mem_hemisphere hR p (mem_frameChartDisk_iff.2 hv))

theorem wavePacketCoordinates_point (hR : 0 < R) {v : Space} (hv : ‖wavePacketAngular v‖ < R) :
    wavePacketCoordinates p R (wavePacketPoint p R v) = v := by
  rw [wavePacketCoordinates, wavePacketPoint, frameProjection_direction hR hv]
  ext i
  fin_cases i <;> rfl

theorem sqrt_frameChartAreaDensity {v : Space} (hv : ‖wavePacketAngular v‖ < R) :
    Real.sqrt (frameChartAreaDensity R (v 1, v 2) : ℝ) = wavePacketHalfDensity R v := by
  have hR : 0 < R := (norm_nonneg _).trans_lt hv
  have hD : (frameChartAreaDensity R (v 1, v 2) : ℝ) =
      projectionChartDensity R (wavePacketAngular v) := by
    rw [coe_frameChartAreaDensity hR, projection_chart_density_eq hR hv, projectionChartHeight,
      wavePacketAngular_eq, frameChart_pair_norm_sq (v 1, v 2)]
  have h₀ : 0 ≤ projectionChartDensity R (wavePacketAngular v) := hD ▸ NNReal.coe_nonneg _
  rw [wavePacketHalfDensity, chart_inv_half_density_eq hv, hD, Real.rpow_neg h₀, inv_inv,
    Real.sqrt_eq_rpow]

/-- The indicator of the region over the disk of radius `r`, constant along the line. -/
@[expose] noncomputable def wavePacketIndicator (p : UnitSphere) (R r : ℝ) : UnitSphere × ℝ → ℝ :=
  (wavePacketRegion p R r ×ˢ (univ : Set ℝ)).indicator fun _ => 1

theorem measurable_wavePacketIndicator (p : UnitSphere) (R r : ℝ) :
    Measurable (wavePacketIndicator p R r) :=
  measurable_const.indicator ((isOpen_wavePacketRegion p R r).measurableSet.prod MeasurableSet.univ)

theorem abs_wavePacketIndicator_le (p : UnitSphere) (R r : ℝ) (z : UnitSphere × ℝ) :
    |wavePacketIndicator p R r z| ≤ 1 :=
  abs_indicator_le_one (fun _ => abs_one.le) z

/-- The density chart of the region over the disk of radius `r`. -/
@[expose] noncomputable def wavePacketChart (hR : 0 < R) (p : UnitSphere) (r : ℝ) :
    Shell[R] →L[ℂ] L² :=
  l2ChartMap (l2ShellWaveChart hR p) (wavePacketIndicator p R r)
    (measurable_wavePacketIndicator p R r) (abs_wavePacketIndicator_le p R r)

/-- The chart representative of a shell field. -/
theorem wavePacketChart_ae (hR : 0 < R) (hr : r ≤ R) (u : Shell[R]) {f : UnitSphere × ℝ → ℂ}
    (hf : u =ᵐ[(physicalSphereArea R).prod (volume : Measure ℝ)] f) :
    ∀ᵐ v : Space, wavePacketChart hR p r u v =
      if ‖wavePacketAngular v‖ < r then (wavePacketHalfDensity R v : ℂ) * f (wavePacketPoint p R v)
      else 0 := by
  filter_upwards [l2ShellWaveChart_cutoff_rep hR p (wavePacketIndicator p R r)
    (measurable_wavePacketIndicator p R r) (abs_wavePacketIndicator_le p R r) u hf] with v hv
  refine hv.trans ?_
  by_cases hvR : ‖wavePacketAngular v‖ < R
  · rw [indicator_of_mem (show (((v 1, v 2) : ℝ × ℝ), v 0) ∈ frameChartDisk R ×ˢ (univ : Set ℝ) from
      ⟨mem_frameChartDisk_iff.2 hvR, mem_univ _⟩), sqrt_frameChartAreaDensity hvR]
    split_ifs with h
    · rw [wavePacketIndicator, indicator_of_mem (show (frameChartDirection p R (v 1, v 2), v 0) ∈
        wavePacketRegion p R r ×ˢ (univ : Set ℝ) from
          ⟨(frameChartDirection_mem_region hR hvR).2 h, mem_univ _⟩), Complex.ofReal_one, one_mul]
      rfl
    · rw [wavePacketIndicator, indicator_of_notMem (show (frameChartDirection p R (v 1, v 2), v 0) ∉
        wavePacketRegion p R r ×ˢ (univ : Set ℝ) from
          fun hm => h ((frameChartDirection_mem_region hR hvR).1 hm.1)), Complex.ofReal_zero,
        zero_mul, mul_zero]
  · rw [indicator_of_notMem (show (((v 1, v 2) : ℝ × ℝ), v 0) ∉ frameChartDisk R ×ˢ (univ : Set ℝ)
      from fun hm => hvR (mem_frameChartDisk_iff.1 hm.1)),
      ite_eq_right (not_lt.2 (hr.trans (not_lt.1 hvR)))]

/-- Quadratic forms with a multiplier are preserved by the chart. -/
theorem integral_wavePacketChart (hR : 0 < R) (hr : r ≤ R) (u : Shell[R])
    {m : UnitSphere × ℝ → ℝ} (hm : Measurable m) :
    ∫ v, m (wavePacketPoint p R v) * ‖wavePacketChart hR p r u v‖ ^ 2 =
      ∫ z in wavePacketRegion p R r ×ˢ (univ : Set ℝ), m z * ‖u z‖ ^ 2
        ∂(physicalSphereArea R).prod (volume : Measure ℝ) := by
  let μ := (physicalSphereArea R).prod (volume : Measure ℝ)
  let ν := (volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)
  let A : Set (UnitSphere × ℝ) := wavePacketRegion p R r ×ˢ univ
  let H : Set (UnitSphere × ℝ) := frameChartUnitHemisphere p ×ˢ univ
  let D : Set ((ℝ × ℝ) × ℝ) := frameChartDisk R ×ˢ univ
  let T : (ℝ × ℝ) × ℝ → UnitSphere × ℝ := Prod.map (frameChartDirection p R) id
  let G : UnitSphere × ℝ → ℝ := A.indicator fun z => m z * ‖u z‖ ^ 2
  let δ : (ℝ × ℝ) × ℝ → ℝ≥0 := fun z => frameChartAreaDensity R z.1
  have hA : MeasurableSet A :=
    (isOpen_wavePacketRegion p R r).measurableSet.prod MeasurableSet.univ
  have hH : MeasurableSet H := (measurableSet_frameChartUnitHemisphere p).prod MeasurableSet.univ
  have hD : MeasurableSet D := (measurableSet_frameChartDisk R).prod MeasurableSet.univ
  have hT : Measurable T := (measurable_frameChartDirection p R).prodMap measurable_id
  have hδ : Measurable δ := (measurable_frameChartAreaDensity R).comp measurable_fst
  have hG : Measurable G := (hm.mul
    ((Lp.stronglyMeasurable u).measurable.norm.pow_const 2)).indicator hA
  have hAH : A ⊆ H := fun z hz => ⟨hz.1.1, mem_univ _⟩
  have hmap : Measure.map T ((ν.restrict D).withDensity fun z => (δ z : ℝ≥0∞)) = μ.restrict H :=
    map_physicalFrameChart_prod (volume : Measure ℝ) hR p
  have hcoord := measurePreserving_shellWaveCoordinates
  symm
  calc
    ∫ z in A, m z * ‖u z‖ ^ 2 ∂μ = ∫ z in H, G z ∂μ := by
      rw [setIntegral_indicator hA, inter_eq_self_of_subset_right hAH]
    _ = ∫ z in D, (δ z : ℝ) * G (T z) ∂ν := by
      rw [← hmap, integral_map hT.aemeasurable hG.aestronglyMeasurable,
        integral_withDensity_eq_integral_smul hδ]
      rfl
    _ = ∫ z, D.indicator (fun z => (δ z : ℝ) * G (T z)) z ∂ν := (integral_indicator hD).symm
    _ = ∫ v : Space, D.indicator (fun z => (δ z : ℝ) * G (T z)) ((v 1, v 2), v 0) := by
      rw [show ν = Measure.map (fun v : Space => (((v 1, v 2) : ℝ × ℝ), v 0)) volume from
        hcoord.map_eq.symm, integral_map hcoord.measurable.aemeasurable]
      exact (((hδ.coe_nnreal_real).mul (hG.comp hT)).indicator hD).aestronglyMeasurable
    _ = _ := by
      refine integral_congr_ae ?_
      filter_upwards [wavePacketChart_ae hR hr (p := p) u (EventuallyEq.refl _ _)] with v hv
      rw [hv]
      by_cases hvR : ‖wavePacketAngular v‖ < R
      · rw [indicator_of_mem (show (((v 1, v 2) : ℝ × ℝ), v 0) ∈ D from
          ⟨mem_frameChartDisk_iff.2 hvR, mem_univ _⟩)]
        change (δ ((v 1, v 2), v 0) : ℝ) * G (wavePacketPoint p R v) = _
        split_ifs with h
        · rw [show G (wavePacketPoint p R v) = _ from indicator_of_mem
            (show wavePacketPoint p R v ∈ A from
              ⟨(frameChartDirection_mem_region hR hvR).2 h, mem_univ _⟩) _, norm_mul,
            Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, ← sqrt_frameChartAreaDensity hvR,
            Real.sq_sqrt (NNReal.coe_nonneg _)]
          exact mul_left_comm _ _ _
        · rw [show G (wavePacketPoint p R v) = _ from indicator_of_notMem
            (show wavePacketPoint p R v ∉ A from
              fun hm => h ((frameChartDirection_mem_region hR hvR).1 hm.1)) _, norm_zero]
          ring
      · rw [indicator_of_notMem (show (((v 1, v 2) : ℝ × ℝ), v 0) ∉ D from
          fun hm => hvR (mem_frameChartDisk_iff.1 hm.1)),
          ite_eq_right (not_lt.2 (hr.trans (not_lt.1 hvR))), norm_zero]
        ring

/-- Charts over disjoint regions have square sum at most one. -/
theorem sum_norm_sq_wavePacketChart_le {ι : Type*} (I : Finset ι) (hR : 0 < R) (y : ι → UnitSphere)
    (hdisj : (I : Set ι).PairwiseDisjoint fun i => wavePacketRegion (y i) R r) (u : Shell[R]) :
    ∑ i ∈ I, ‖wavePacketChart hR (y i) r u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  have h := sum_norm_sq_l2ShellWaveChart_le I hR y (fun i => wavePacketIndicator (y i) R r)
    (fun i => measurable_wavePacketIndicator _ _ _) (fun i => abs_wavePacketIndicator_le _ _ _)
    (k := 1) (Eventually.of_forall fun z => ?_) u
  · rwa [one_mul] at h
  · by_cases hz : ∃ i ∈ I, z.1 ∈ wavePacketRegion (y i) R r
    · obtain ⟨i, hi, hzi⟩ := hz
      rw [Finset.sum_eq_single_of_mem i hi]
      · exact (sq_le_one_iff_abs_le_one _).2 (abs_wavePacketIndicator_le _ _ _ z)
      · intro j hj hji
        rw [wavePacketIndicator, indicator_of_notMem, zero_pow two_ne_zero]
        exact fun hzj => (Set.disjoint_left.1 (hdisj hj hi hji)) hzj.1 hzi
    · refine (Finset.sum_eq_zero fun i hi => ?_).trans_le zero_le_one
      rw [wavePacketIndicator, indicator_of_notMem, zero_pow two_ne_zero]
      exact fun hzi => hz ⟨i, hi, hzi.1⟩

end NLW
