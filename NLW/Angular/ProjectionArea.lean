module

public import NLW.Angular.ConeSurface
public import Mathlib.MeasureTheory.Measure.WithDensity

import NLW.Angular.ConeJacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Surface probability in northern projection coordinates

The cone Jacobian separates into the radial factor and the reciprocal height.
Integrating the radial factor over the open unit interval gives the surface density.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Matrix

namespace NLW

/-- The open unit disk in the equatorial coordinate plane. -/
@[expose] def northProjectionDisk : Set (ℝ × ℝ) :=
  {z | z.1 ^ 2 + z.2 ^ 2 < 1}

/-- The open northern hemisphere of the unit sphere. -/
@[expose] def northHemisphere : Set UnitSphere :=
  {w | 0 < (w : Space) 2}

/-- The nonnegative height above the equatorial plane. -/
@[expose] noncomputable def northProjectionHeight (z : ℝ × ℝ) : ℝ :=
  Real.sqrt (1 - z.1 ^ 2 - z.2 ^ 2)

/-- The inverse projection on the open disk, extended by radial normalization of the graph. -/
@[expose] noncomputable def northProjectionChart (z : ℝ × ℝ) : UnitSphere :=
  sphereNormalize !₂[z.1, z.2, northProjectionHeight z]

/-- Spherical probability density on the disk, expressed as a finite nonnegative real. -/
@[expose] noncomputable def northProjectionDensity (z : ℝ × ℝ) : ℝ≥0 :=
  Real.toNNReal (1 / (4 * Real.pi * northProjectionHeight z))

/-- The projection disk is measurable. -/
theorem measurableSet_northProjectionDisk : MeasurableSet northProjectionDisk :=
  measurableSet_lt ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)) measurable_const

/-- The open north hemisphere is measurable. -/
theorem measurableSet_northHemisphere : MeasurableSet northHemisphere :=
  measurableSet_lt measurable_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable.comp
    measurable_subtypeVal)

private theorem continuous_northProjectionHeight : Continuous northProjectionHeight := by
  unfold northProjectionHeight
  fun_prop

/-- The projection chart is measurable as an everywhere-defined map into the sphere. -/
theorem measurable_northProjectionChart : Measurable northProjectionChart := by
  apply measurable_sphereNormalize.comp
  apply (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact measurable_fst
  · exact measurable_snd
  · exact continuous_northProjectionHeight.measurable

/-- The projected surface density is measurable. -/
theorem measurable_northProjectionDensity : Measurable northProjectionDensity :=
  (measurable_const.div (measurable_const.mul continuous_northProjectionHeight.measurable)).real_toNNReal

/-- The height is positive on the open disk. -/
theorem northProjectionHeight_pos {z : ℝ × ℝ} (hz : z ∈ northProjectionDisk) :
    0 < northProjectionHeight z := by
  exact Real.sqrt_pos.2 (by rw [sub_sub]; exact sub_pos.mpr hz)

/-- The density in real coordinates is the reciprocal of four pi times the height. -/
theorem coe_northProjectionDensity (z : ℝ × ℝ) :
    (northProjectionDensity z : ℝ) = 1 / (4 * Real.pi * northProjectionHeight z) :=
  Real.coe_toNNReal _ (div_nonneg zero_le_one
    (mul_nonneg (mul_nonneg (by norm_num) Real.pi_nonneg) (Real.sqrt_nonneg _)))

/-- On the disk the chart is the graph of the positive square root on the unit sphere. -/
theorem coe_northProjectionChart {z : ℝ × ℝ} (hz : z ∈ northProjectionDisk) :
    (northProjectionChart z : Space) = !₂[z.1, z.2, northProjectionHeight z] := by
  let p : Space := !₂[1, z.1, z.2]
  have hp : p ∈ northConeDomain := ⟨zero_lt_one, hz⟩
  have he : northCone p = !₂[z.1, z.2, northProjectionHeight z] := by
    change (1 : ℝ) • !₂[z.1, z.2, northProjectionHeight z] = _
    exact one_smul ℝ _
  have hn : ‖(!₂[z.1, z.2, northProjectionHeight z] : Space)‖ = 1 :=
    he ▸ norm_northCone hp
  change (sphereNormalize !₂[z.1, z.2, northProjectionHeight z] : Space) = _
  rw [coe_sphereNormalize_of_ne_zero (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)),
    hn, inv_one, one_smul]

/-- On the disk the chart lands in the open north hemisphere. -/
theorem mapsTo_northProjectionChart : MapsTo northProjectionChart northProjectionDisk northHemisphere := by
  intro z hz
  change 0 < (northProjectionChart z : Space) 2
  rw [coe_northProjectionChart hz]
  exact northProjectionHeight_pos hz

private def northConeSplit : Space ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ)))

private theorem northConeSplit_apply (p : Space) :
    northConeSplit p = (p 0, (p 1, p 2)) := rfl

private theorem measurePreserving_northConeSplit :
    MeasurePreserving northConeSplit volume volume := by
  refine ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_finTwoArrow ℝ)).comp ?_
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
    (PiLp.volume_preserving_ofLp (Fin 3))

private theorem lintegral_radial_sq :
    (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2)) = ENNReal.ofReal (1 / 3) := by
  have hcont : Continuous (fun r : ℝ => r ^ 2) := continuous_id.pow 2
  have hint := hcont.intervalIntegrable (μ := volume) (0 : ℝ) 1
  rw [restrict_Ioo_eq_restrict_Ioc, ← ofReal_integral_eq_lintegral_ofReal
    hint.1 (Filter.Eventually.of_forall (fun r : ℝ => sq_nonneg r)),
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  norm_num

private theorem lintegral_northCone_split {f : UnitSphere → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x : Space, {y : Space | 0 < ‖y‖ ∧ ‖y‖ < 1 ∧ 0 < y 2}.indicator
      (fun y => f (sphereNormalize y)) x) =
      ENNReal.ofReal (1 / 3) *
        ∫⁻ z in northProjectionDisk, ENNReal.ofReal (northProjectionHeight z)⁻¹ *
          f (northProjectionChart z) := by
  let radial : Set Space := {x | ‖x‖ < 1}
  let parameters : Set Space := northConeDomain ∩ {p | p 0 < 1}
  let angular : ℝ × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (northProjectionHeight z)⁻¹ * f (northProjectionChart z)
  have hradial : MeasurableSet radial := measurableSet_lt measurable_norm measurable_const
  have hhalf : MeasurableSet northHalfSpace :=
    measurableSet_lt measurable_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable
  have hparams : MeasurableSet {p : Space | p 0 < 1} :=
    measurableSet_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.measurable measurable_const
  have hcone : {y : Space | 0 < ‖y‖ ∧ ‖y‖ < 1 ∧ 0 < y 2} = radial ∩ northHalfSpace := by
    ext y
    constructor
    · exact fun hy => ⟨hy.2.1, hy.2.2⟩
    · rintro ⟨hr, hh⟩
      change 0 < y 2 at hh
      exact ⟨norm_pos_iff.mpr (fun h => hh.ne' (by rw [h]; rfl)), hr, hh⟩
  have hpre : northConeSplit ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ northProjectionDisk) = parameters := by
    ext p
    rw [mem_preimage, northConeSplit_apply]
    change ((0 < p 0 ∧ p 0 < 1) ∧ p 1 ^ 2 + p 2 ^ 2 < 1) ↔
      ((0 < p 0 ∧ p 1 ^ 2 + p 2 ^ 2 < 1) ∧ p 0 < 1)
    tauto
  have hangular : Measurable angular :=
    continuous_northProjectionHeight.measurable.inv.ennreal_ofReal.mul
      (hf.comp measurable_northProjectionChart)
  rw [hcone, lintegral_indicator (hradial.inter hhalf), ← Measure.restrict_restrict hradial,
    ← lintegral_indicator hradial, lintegral_northHalfSpace_eq_northCone]
  calc
    _ = ∫⁻ p in northConeDomain, {q : Space | q 0 < 1}.indicator
        (fun q => ENNReal.ofReal (q 0 ^ 2) * angular (q 1, q 2)) p := by
      apply setLIntegral_congr_fun isOpen_northConeDomain.measurableSet
      intro p hp
      dsimp only
      have hmem : northCone p ∈ radial ↔ p 0 < 1 := by
        change ‖northCone p‖ < 1 ↔ p 0 < 1
        rw [norm_northCone hp]
      by_cases hr : p 0 < 1
      · have hz : (p 1, p 2) ∈ northProjectionDisk := hp.2
        have hnormalize : sphereNormalize (northCone p) = northProjectionChart (p 1, p 2) := by
          rw [← sphereNormalize_pos_smul (northProjectionChart (p 1, p 2)) hp.1,
            coe_northProjectionChart hz]
          rfl
        rw [indicator_of_mem (hmem.mpr hr), indicator_of_mem (show p ∈ {q : Space | q 0 < 1} from hr),
          hnormalize, div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _)]
        exact mul_assoc _ _ _
      · rw [indicator_of_notMem (fun h => hr (hmem.mp h)),
          indicator_of_notMem (show p ∉ {q : Space | q 0 < 1} from hr), mul_zero]
    _ = ∫⁻ p in parameters, ENNReal.ofReal (p 0 ^ 2) * angular (p 1, p 2) := by
      rw [lintegral_indicator hparams, Measure.restrict_restrict hparams, inter_comm]
    _ = ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ northProjectionDisk, ENNReal.ofReal (w.1 ^ 2) * angular w.2 := by
      rw [← hpre]
      exact measurePreserving_northConeSplit.setLIntegral_comp_preimage_emb
        northConeSplit.measurableEmbedding (fun w => ENNReal.ofReal (w.1 ^ 2) * angular w.2) _
    _ = _ := by
      change (∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ northProjectionDisk,
        ENNReal.ofReal (w.1 ^ 2) * angular w.2 ∂(volume : Measure ℝ).prod volume) = _
      have hsquare : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ 2)) :=
        (continuous_id.pow 2).measurable.ennreal_ofReal
      rw [← Measure.prod_restrict, lintegral_prod_mul
        hsquare.aemeasurable hangular.aemeasurable,
        lintegral_radial_sq]

/-- Spherical probability on the open north hemisphere integrates in projection coordinates
with the reciprocal-height factor and the normalization one over four pi. -/
theorem lintegral_northHemisphere_eq_projection {f : UnitSphere → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w in northHemisphere, f w ∂sphereProb) =
      ENNReal.ofReal (1 / (4 * Real.pi)) *
        ∫⁻ z in northProjectionDisk, ENNReal.ofReal (northProjectionHeight z)⁻¹ *
          f (northProjectionChart z) := by
  have h := (lintegral_indicator_northCone hf).symm.trans (lintegral_northCone_split hf)
  change ENNReal.ofReal (4 * Real.pi / 3) *
    (∫⁻ w in northHemisphere, f w ∂sphereProb) = _ at h
  have hpos : 0 < 4 * Real.pi / 3 := div_pos (mul_pos (by norm_num) Real.pi_pos) (by norm_num)
  have hcoeff : (ENNReal.ofReal (4 * Real.pi / 3))⁻¹ * ENNReal.ofReal (1 / 3) =
      ENNReal.ofReal (1 / (4 * Real.pi)) := by
    rw [← ENNReal.ofReal_inv_of_pos hpos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]
    congr 1
    field_simp [Real.pi_ne_zero]
  calc
    _ = (ENNReal.ofReal (4 * Real.pi / 3))⁻¹ *
        (ENNReal.ofReal (4 * Real.pi / 3) * ∫⁻ w in northHemisphere, f w ∂sphereProb) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top,
        one_mul]
    _ = _ := by rw [h, ← mul_assoc, hcoeff]

/-- The weighted disk measure pushes forward to spherical probability restricted to the open
north hemisphere. The finite density can be used directly with the chart-transfer API. -/
theorem map_northProjectionChart_withDensity :
    Measure.map northProjectionChart (((volume : Measure (ℝ × ℝ)).restrict
      northProjectionDisk).withDensity (fun z => (northProjectionDensity z : ℝ≥0∞))) =
      sphereProb.restrict northHemisphere := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf measurable_northProjectionChart]
  change (∫⁻ z, (f ∘ northProjectionChart) z ∂_) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ measurable_northProjectionDensity.coe_nnreal_ennreal
    (hf.comp measurable_northProjectionChart), lintegral_northHemisphere_eq_projection hf]
  have htest : Measurable (fun z => ENNReal.ofReal ((northProjectionHeight z)⁻¹) *
      f (northProjectionChart z)) :=
    continuous_northProjectionHeight.measurable.inv.ennreal_ofReal.mul
      (hf.comp measurable_northProjectionChart)
  rw [← lintegral_const_mul _ htest]
  apply lintegral_congr
  intro z
  change ENNReal.ofReal (1 / (4 * Real.pi * northProjectionHeight z)) * f (northProjectionChart z) =
    ENNReal.ofReal (1 / (4 * Real.pi)) *
      (ENNReal.ofReal ((northProjectionHeight z)⁻¹) * f (northProjectionChart z))
  rw [show 1 / (4 * Real.pi * northProjectionHeight z) =
      (1 / (4 * Real.pi)) * (northProjectionHeight z)⁻¹ by simp only [one_div, mul_inv],
    ENNReal.ofReal_mul (div_nonneg zero_le_one (mul_nonneg (by norm_num) Real.pi_nonneg)),
    mul_assoc]

end NLW
