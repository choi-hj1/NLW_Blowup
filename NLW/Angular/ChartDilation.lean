module

public import NLW.Angular.FrameChart
public import NLW.Angular.SphereExtension
public import NLW.Angular.ChartTransfer

import NLW.Angular.ConeSurface
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Physical area and weighted pullback in spherical projection coordinates -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace NLW

/-- Physical surface area on the unit-direction representation of the radius-`J` sphere. -/
@[expose] noncomputable def physicalSphereArea (J : ℝ) : Measure UnitSphere :=
  ENNReal.ofReal (4 * Real.pi * J ^ 2) • sphereProb

/-- The open hemisphere centered at `p`, on the unit-direction representation. -/
@[expose] def frameChartUnitHemisphere (p : UnitSphere) : Set UnitSphere :=
  {w | 0 < sphereFrame p (w : Space) 2}

/-- The direction of the physical lift in the frame centered at `p`. -/
@[expose] noncomputable def frameChartDirection (p : UnitSphere) (J : ℝ) :
    ℝ × ℝ → UnitSphere :=
  sphereNormalize ∘ frameChart p J

/-- The radius divided by the height in projection coordinates, as a nonnegative weight. -/
@[expose] noncomputable def frameChartAreaDensity (J : ℝ) (y : ℝ × ℝ) : ℝ≥0 :=
  Real.toNNReal (J / Real.sqrt (J ^ 2 - (y.1 ^ 2 + y.2 ^ 2)))

/-- The real value of the density for a positive radius. -/
theorem coe_frameChartAreaDensity {J : ℝ} (hJ : 0 < J) (y : ℝ × ℝ) :
    (frameChartAreaDensity J y : ℝ) = J / Real.sqrt (J ^ 2 - (y.1 ^ 2 + y.2 ^ 2)) := by
  rw [frameChartAreaDensity, Real.coe_toNNReal',
    max_eq_left (div_nonneg hJ.le (Real.sqrt_nonneg _))]

/-- The open hemisphere in the unit-direction representation is measurable. -/
theorem measurableSet_frameChartUnitHemisphere (p : UnitSphere) :
    MeasurableSet (frameChartUnitHemisphere p) :=
  measurableSet_lt measurable_const
    (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp
      ((sphereFrame p).continuous.comp continuous_subtypeVal)).measurable)

private theorem continuous_pair_sq : Continuous (fun y : ℝ × ℝ => y.1 ^ 2 + y.2 ^ 2) :=
  (continuous_fst.pow 2).add (continuous_snd.pow 2)

/-- The open projection disk in planar pair coordinates is measurable. -/
theorem measurableSet_frameChartDisk (J : ℝ) : MeasurableSet (frameChartDisk J) := by
  have heq : (fun y : ℝ × ℝ => ‖(!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2))‖) =
      fun y => Real.sqrt (y.1 ^ 2 + y.2 ^ 2) := by
    funext y
    rw [← frameChart_pair_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  change MeasurableSet {y | (fun z : ℝ × ℝ =>
    ‖(!₂[z.1, z.2] : EuclideanSpace ℝ (Fin 2))‖) y < J}
  rw [heq]
  exact measurableSet_lt (Real.continuous_sqrt.comp continuous_pair_sq).measurable
    measurable_const

/-- The density is measurable on the plane. -/
theorem measurable_frameChartAreaDensity (J : ℝ) : Measurable (frameChartAreaDensity J) :=
  (continuous_const.measurable.div
    (Real.continuous_sqrt.comp (continuous_const.sub continuous_pair_sq)).measurable).real_toNNReal

private theorem continuous_frameChart (p : UnitSphere) (J : ℝ) :
    Continuous (frameChart p J) := by
  let toSpace := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have hgraph : Continuous (fun y : ℝ × ℝ =>
      !₂[y.1, y.2, Real.sqrt (J ^ 2 - (y.1 ^ 2 + y.2 ^ 2))]) := by
    refine toSpace.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
    · exact Real.continuous_sqrt.comp (continuous_const.sub continuous_pair_sq)
  convert (sphereFrame p).symm.continuous.comp hgraph using 1
  exact funext (frameChart_eq p J)

/-- The angular lift is measurable on the plane. -/
theorem measurable_frameChartDirection (p : UnitSphere) (J : ℝ) :
    Measurable (frameChartDirection p J) :=
  measurable_sphereNormalize.comp (continuous_frameChart p J).measurable

/-- Multiplying the angular lift by the physical radius recovers the frame chart on the disk. -/
theorem smul_frameChartDirection {J : ℝ} (hJ : 0 < J) (p : UnitSphere)
    {y : ℝ × ℝ} (hy : y ∈ frameChartDisk J) :
    J • (frameChartDirection p J y : Space) = frameChart p J y := by
  have hnorm := norm_frameChart p (le_of_lt hy)
  have hne : frameChart p J y ≠ 0 := norm_ne_zero_iff.mp (hnorm.trans_ne hJ.ne')
  change J • (sphereNormalize (frameChart p J y) : Space) = _
  rw [coe_sphereNormalize_of_ne_zero hne, hnorm, smul_smul, mul_inv_cancel₀ hJ.ne', one_smul]

/-- The angular lift maps the projection disk into the hemisphere centered at the frame. -/
theorem frameChartDirection_mem_hemisphere {J : ℝ} (hJ : 0 < J) (p : UnitSphere)
    {y : ℝ × ℝ} (hy : y ∈ frameChartDisk J) :
    frameChartDirection p J y ∈ frameChartUnitHemisphere p := by
  have h := (frameChart_mem_hemisphere p hy).2
  rw [← smul_frameChartDirection hJ p hy, map_smul] at h
  change 0 < J * sphereFrame p (frameChartDirection p J y : Space) 2 at h
  exact pos_of_mul_pos_right h hJ.le

private theorem pair_smul_sq (J : ℝ) (y : ℝ × ℝ) :
    (J • y).1 ^ 2 + (J • y).2 ^ 2 = J ^ 2 * (y.1 ^ 2 + y.2 ^ 2) := by
  change (J * y.1) ^ 2 + (J * y.2) ^ 2 = _
  ring

private theorem preimage_smul_frameChartDisk {J : ℝ} (hJ : 0 < J) :
    (J • ·) ⁻¹' frameChartDisk J = frameChartDisk 1 := by
  ext y
  have hnorm : ‖(!₂[(J • y).1, (J • y).2] : EuclideanSpace ℝ (Fin 2))‖ =
      J * ‖(!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2))‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hJ.le (norm_nonneg _))).mp
    rw [mul_pow, frameChart_pair_norm_sq, frameChart_pair_norm_sq, pair_smul_sq]
  change ‖(!₂[(J • y).1, (J • y).2] : EuclideanSpace ℝ (Fin 2))‖ < J ↔
    ‖(!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2))‖ < 1
  rw [hnorm]
  simpa only [mul_one] using
    (mul_lt_mul_iff_of_pos_left hJ :
      J * ‖(!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2))‖ < J * 1 ↔ _)

/-- Planar dilation by `J` pushes forward unit-disk Lebesgue measure multiplied by
`J²` to Lebesgue measure restricted to the radius-`J` disk. -/
theorem map_smul_volume_frameChartDisk {J : ℝ} (hJ : 0 < J) :
    Measure.map (J • ·) (ENNReal.ofReal (J ^ 2) •
      (volume : Measure (ℝ × ℝ)).restrict (frameChartDisk 1)) =
      volume.restrict (frameChartDisk J) := by
  have hm : Measurable (fun y : ℝ × ℝ => J • y) := measurable_const_smul J
  let _ : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  rw [Measure.map_smul _ hm.aemeasurable, ← preimage_smul_frameChartDisk hJ,
    ← Measure.restrict_map hm (measurableSet_frameChartDisk J),
    Measure.map_addHaar_smul volume hJ.ne', hdim,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg J)), Measure.restrict_smul, smul_smul,
    ← ENNReal.ofReal_mul (sq_nonneg J), mul_inv_cancel₀ (pow_ne_zero _ hJ.ne'),
    ENNReal.ofReal_one, one_smul]

private theorem frameChart_sqrt_smul {J : ℝ} (hJ : 0 < J) (y : ℝ × ℝ) :
    Real.sqrt (J ^ 2 - ((J • y).1 ^ 2 + (J • y).2 ^ 2)) =
      J * Real.sqrt (1 ^ 2 - (y.1 ^ 2 + y.2 ^ 2)) := by
  rw [pair_smul_sq, show J ^ 2 - J ^ 2 * (y.1 ^ 2 + y.2 ^ 2) =
    J ^ 2 * (1 ^ 2 - (y.1 ^ 2 + y.2 ^ 2)) by ring,
    Real.sqrt_mul (sq_nonneg J), Real.sqrt_sq hJ.le]

/-- The projection density is invariant under simultaneous dilation of the disk and point. -/
theorem frameChartAreaDensity_smul {J : ℝ} (hJ : 0 < J) (y : ℝ × ℝ) :
    frameChartAreaDensity J (J • y) = frameChartAreaDensity 1 y := by
  apply NNReal.eq
  rw [coe_frameChartAreaDensity hJ, coe_frameChartAreaDensity zero_lt_one,
    frameChart_sqrt_smul hJ]
  simpa only [mul_one] using mul_div_mul_left (1 : ℝ) _ hJ.ne'

private theorem frameChartDirection_smul {J : ℝ} (hJ : 0 < J) (p : UnitSphere)
    {y : ℝ × ℝ} (hy : y ∈ frameChartDisk 1) :
    frameChartDirection p J (J • y) =
      sphereMap (sphereFrame p).symm
        (sphereNormalize !₂[y.1, y.2, Real.sqrt (1 ^ 2 - (y.1 ^ 2 + y.2 ^ 2))]) := by
  let z : Space := !₂[y.1, y.2, Real.sqrt (1 ^ 2 - (y.1 ^ 2 + y.2 ^ 2))]
  have hz : ‖z‖ = 1 := by
    have h := norm_frameChart p (le_of_lt hy)
    rw [frameChart_eq, LinearIsometryEquiv.norm_map] at h
    exact h
  have hz' : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  have hunit : (sphereNormalize z : Space) = z := by
    rw [coe_sphereNormalize_of_ne_zero hz', hz, inv_one, one_smul]
  have hchart : frameChart p J (J • y) = J • (sphereFrame p).symm z := by
    rw [frameChart_eq, frameChart_sqrt_smul hJ, ← map_smul]
    congr 1
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  change sphereNormalize (frameChart p J (J • y)) = sphereMap (sphereFrame p).symm (sphereNormalize z)
  have hcoe : (sphereMap (sphereFrame p).symm (sphereNormalize z) : Space) =
      (sphereFrame p).symm z := congrArg (sphereFrame p).symm hunit
  rw [hchart, ← hcoe, sphereNormalize_pos_smul _ hJ]

variable
    (hnorth : ∀ {g : UnitSphere → ℝ≥0∞}, Measurable g →
      (∫⁻ w in {w : UnitSphere | 0 < (w : Space) 2}, g w ∂sphereProb) =
        ENNReal.ofReal (1 / (4 * Real.pi)) *
          ∫⁻ y in {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 < 1},
            ENNReal.ofReal (Real.sqrt (1 - y.1 ^ 2 - y.2 ^ 2))⁻¹ *
              g (sphereNormalize !₂[y.1, y.2, Real.sqrt (1 - y.1 ^ 2 - y.2 ^ 2)]))

include hnorth

private theorem lintegral_unitNorthArea {g : UnitSphere → ℝ≥0∞} (hg : Measurable g) :
    ENNReal.ofReal (4 * Real.pi) *
      (∫⁻ w in {w : UnitSphere | 0 < (w : Space) 2}, g w ∂sphereProb) =
      ∫⁻ y in frameChartDisk 1,
        ENNReal.ofReal (1 / Real.sqrt (1 ^ 2 - (y.1 ^ 2 + y.2 ^ 2))) *
          g (sphereNormalize !₂[y.1, y.2, Real.sqrt (1 ^ 2 - (y.1 ^ 2 + y.2 ^ 2))]) := by
  have hpos : 0 < 4 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hdisk : {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 < 1} = frameChartDisk 1 := by
    ext y
    change y.1 ^ 2 + y.2 ^ 2 < 1 ↔ ‖(!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2))‖ < 1
    rw [← frameChart_pair_norm_sq]
    simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg _) zero_le_one)
  have hcoeff : ENNReal.ofReal (4 * Real.pi) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  rw [hnorth hg, one_div (4 * Real.pi), ENNReal.ofReal_inv_of_pos hpos, ← mul_assoc,
    ENNReal.mul_inv_cancel hcoeff ENNReal.ofReal_ne_top, one_mul, hdisk]
  apply setLIntegral_congr_fun (measurableSet_frameChartDisk 1)
  intro y _
  dsimp only
  rw [one_div, show 1 - y.1 ^ 2 - y.2 ^ 2 = (1 : ℝ) ^ 2 - (y.1 ^ 2 + y.2 ^ 2) by ring]

/-- The unit north area formula transfers by rotation and planar dilation to every
positive physical radius and every chart center. -/
theorem lintegral_frameChartArea {J : ℝ} (hJ : 0 < J) (p : UnitSphere)
    {g : UnitSphere → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ w in frameChartUnitHemisphere p, g w ∂physicalSphereArea J) =
      ∫⁻ y in frameChartDisk J,
        (frameChartAreaDensity J y : ℝ≥0∞) * g (frameChartDirection p J y) := by
  have hrot := (measurePreserving_sphereMap (sphereFrame p).symm).measurable
  have hscale : ENNReal.ofReal (4 * Real.pi * J ^ 2) =
      ENNReal.ofReal (J ^ 2) * ENNReal.ofReal (4 * Real.pi) := by
    rw [mul_comm, ENNReal.ofReal_mul (sq_nonneg J)]
  let f : ℝ × ℝ → ℝ≥0∞ := fun y =>
    (frameChartAreaDensity J y : ℝ≥0∞) * g (frameChartDirection p J y)
  have hf : Measurable f :=
    (measurable_frameChartAreaDensity J).coe_nnreal_ennreal.mul
      (hg.comp (measurable_frameChartDirection p J))
  have hplanar : (∫⁻ y in frameChartDisk J, f y) =
      ENNReal.ofReal (J ^ 2) * ∫⁻ y in frameChartDisk 1, f (J • y) := by
    rw [← map_smul_volume_frameChartDisk hJ, lintegral_map hf (measurable_const_smul J),
      lintegral_smul_measure, smul_eq_mul]
  rw [physicalSphereArea, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, hscale,
    mul_assoc, frameChartUnitHemisphere, lintegral_frameHemisphere_eq_north (sphereFrame p) hg]
  change ENNReal.ofReal (J ^ 2) * (ENNReal.ofReal (4 * Real.pi) *
    ∫⁻ w in {w : UnitSphere | 0 < (w : Space) 2}, (g ∘ sphereMap (sphereFrame p).symm) w
      ∂sphereProb) = ∫⁻ y in frameChartDisk J, f y
  rw [lintegral_unitNorthArea hnorth (hg.comp hrot), hplanar]
  congr 1
  apply setLIntegral_congr_fun (measurableSet_frameChartDisk 1)
  intro y hy
  have hcoef : (frameChartAreaDensity 1 y : ℝ≥0∞) =
      ENNReal.ofReal (1 / Real.sqrt (1 ^ 2 - (y.1 ^ 2 + y.2 ^ 2))) := by
    rw [← coe_frameChartAreaDensity zero_lt_one y, ENNReal.ofReal_coe_nnreal]
  change _ = (frameChartAreaDensity J (J • y) : ℝ≥0∞) * g (frameChartDirection p J (J • y))
  rw [frameChartDirection_smul hJ p hy, frameChartAreaDensity_smul hJ, hcoef]
  rfl

/-- The chart pushes its weighted planar area onto the physical hemisphere. -/
theorem map_frameChartArea {J : ℝ} (hJ : 0 < J) (p : UnitSphere) :
    Measure.map (frameChartDirection p J) ((volume.restrict (frameChartDisk J)).withDensity
      (fun y => (frameChartAreaDensity J y : ℝ≥0∞))) =
      (physicalSphereArea J).restrict (frameChartUnitHemisphere p) := by
  have hT := measurable_frameChartDirection p J
  have hd := (measurable_frameChartAreaDensity J).coe_nnreal_ennreal
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg hT]
  change (∫⁻ y, (g ∘ frameChartDirection p J) y ∂_) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hd (hg.comp hT)]
  exact (lintegral_frameChartArea hnorth hJ p hg).symm

/-- The physical chart pullback with square-root density and zero extension. -/
noncomputable def l2FrameChartTransfer {J : ℝ} (hJ : 0 < J) (p : UnitSphere) :
    Lp ℂ 2 (physicalSphereArea J) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  l2ChartTransfer (measurable_frameChartDirection p J) (measurableSet_frameChartDisk J)
    (measurable_frameChartAreaDensity J) (map_frameChartArea hnorth hJ p)

/-- The physical chart pullback is contractive. -/
theorem norm_l2FrameChartTransfer_le {J : ℝ} (hJ : 0 < J) (p : UnitSphere) :
    ‖l2FrameChartTransfer hnorth hJ p‖ ≤ 1 := by
  unfold l2FrameChartTransfer
  exact norm_l2ChartTransfer_le _ _ _ _

/-- The output norm is exactly the input seminorm restricted to the physical hemisphere. -/
theorem norm_l2FrameChartTransfer {J : ℝ} (hJ : 0 < J) (p : UnitSphere)
    (u : Lp ℂ 2 (physicalSphereArea J)) :
    ‖l2FrameChartTransfer hnorth hJ p u‖ =
      (eLpNorm u 2 ((physicalSphereArea J).restrict (frameChartUnitHemisphere p))).toReal := by
  unfold l2FrameChartTransfer
  exact norm_l2ChartTransfer _ _ _ _ u

/-- The physical chart pullback preserves the norm of inputs supported in the hemisphere. -/
theorem norm_l2FrameChartTransfer_eq_of_ae_zero_off {J : ℝ} (hJ : 0 < J) (p : UnitSphere)
    (u : Lp ℂ 2 (physicalSphereArea J))
    (hu : ∀ᵐ w ∂physicalSphereArea J, w ∉ frameChartUnitHemisphere p → u w = 0) :
    ‖l2FrameChartTransfer hnorth hJ p u‖ = ‖u‖ := by
  unfold l2FrameChartTransfer
  exact norm_l2ChartTransfer_eq_of_ae_zero_off _ _ _ _
    (measurableSet_frameChartUnitHemisphere p) u hu

/-- The pullback is represented almost everywhere by the zero-extended weighted lift. -/
theorem l2FrameChartTransfer_coeFn {J : ℝ} (hJ : 0 < J) (p : UnitSphere)
    (u : Lp ℂ 2 (physicalSphereArea J)) :
    l2FrameChartTransfer hnorth hJ p u =ᵐ[volume]
      chartTransferFun (frameChartDirection p J) (frameChartDisk J) (frameChartAreaDensity J) u := by
  unfold l2FrameChartTransfer
  exact l2ChartTransfer_coeFn _ _ _ _ u

end NLW
