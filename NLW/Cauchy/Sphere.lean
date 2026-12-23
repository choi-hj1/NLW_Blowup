module

public import NLW.Statement
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Normalized spherical means in three-dimensional Euclidean space. -/

@[expose] public section

noncomputable section

namespace NLW

open MeasureTheory Set
open scoped Pointwise

/-- The unit sphere centered at the origin in `Space`. -/
abbrev UnitSphere := Metric.sphere (0 : Space) 1

/-- The angular measure induced by Euclidean volume, normalized to have mass one. -/
def sphereProb : Measure UnitSphere :=
  ((volume : Measure Space).toSphere univ)⁻¹ • (volume : Measure Space).toSphere

/-- The normalized angular measure is a probability measure. -/
instance instIsProbabilityMeasureSphereProb : IsProbabilityMeasure sphereProb where
  measure_univ := by
    rw [sphereProb, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel
      (fun h ↦ Measure.toSphere_ne_zero volume (Measure.measure_univ_eq_zero.mp h))
      (measure_ne_top _ _)

/-- The restriction of a linear isometry equivalence to the unit sphere. -/
def sphereMap (e : Space ≃ₗᵢ[ℝ] Space) (ω : UnitSphere) : UnitSphere :=
  ⟨e ω, mem_sphere_zero_iff_norm.mpr <|
    (e.norm_map ω).trans (mem_sphere_zero_iff_norm.mp ω.property)⟩

/-- Linear isometry equivalences preserve the normalized angular measure. -/
theorem measurePreserving_sphereMap (e : Space ≃ₗᵢ[ℝ] Space) :
    MeasurePreserving (sphereMap e) sphereProb sphereProb := by
  have hmap : Measurable (sphereMap e) :=
    ((e.continuous.comp continuous_subtypeVal).subtype_mk _).measurable
  have hangular : MeasurePreserving (sphereMap e) (volume : Measure Space).toSphere
      (volume : Measure Space).toSphere := by
    refine ⟨hmap, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply hmap hs, Measure.toSphere_apply' _ (hmap hs),
      Measure.toSphere_apply' _ hs]
    have hslice : Subtype.val '' (sphereMap e ⁻¹' s) = e.symm '' (Subtype.val '' s) := by
      ext z
      constructor
      · rintro ⟨ω, hω, rfl⟩
        exact ⟨e ω, ⟨sphereMap e ω, hω, rfl⟩, e.symm_apply_apply ω⟩
      · rintro ⟨_, ⟨ω, hω, rfl⟩, rfl⟩
        refine ⟨sphereMap e.symm ω, ?_, rfl⟩
        change sphereMap e (sphereMap e.symm ω) ∈ s
        have hω' : sphereMap e (sphereMap e.symm ω) = ω :=
          Subtype.ext (e.apply_symm_apply ω)
        rwa [hω']
    have hcone : (Ioo (0 : ℝ) 1 • (Subtype.val '' s)).image e.symm =
        Ioo (0 : ℝ) 1 • (e.symm '' (Subtype.val '' s)) := by
      simpa only [image2_smul] using
        (image_image2_distrib_right (s := Ioo (0 : ℝ) 1) (t := Subtype.val '' s)
          (fun (r : ℝ) (y : Space) ↦ e.symm.map_smul r y))
    rw [hslice, ← hcone, e.symm.image_eq_preimage_symm, LinearIsometryEquiv.symm_symm,
      e.measurePreserving.measure_preimage_emb e.toMeasurableEquiv.measurableEmbedding]
  exact hangular.smul_measure _

/-- The spherical mean of `f` about `x` at signed radius `t`. -/
def sphereMean (f : Space → ℝ) (t : ℝ) (x : Space) : ℝ :=
  ∫ ω : UnitSphere, f (x + t • (ω : Space)) ∂sphereProb

/-- Applying a linear isometry equivalence to the integration variable leaves the mean unchanged. -/
theorem sphereMean_linearIsometryEquiv (f : Space → ℝ) (hf : Continuous f) (t : ℝ) (x : Space)
    (e : Space ≃ₗᵢ[ℝ] Space) :
    (∫ ω : UnitSphere, f (x + t • e (ω : Space)) ∂sphereProb) = sphereMean f t x := by
  have h := measurePreserving_sphereMap e
  have hscale : Continuous (fun ω : UnitSphere ↦ t • (ω : Space)) :=
    (continuous_const_smul t).comp continuous_subtypeVal
  have hcont : Continuous (fun ω : UnitSphere ↦ f (x + t • (ω : Space))) :=
    hf.comp (continuous_const.add hscale)
  have hchange := integral_map h.aemeasurable hcont.aestronglyMeasurable
  rw [h.map_eq] at hchange
  exact hchange.symm

/-- At radius zero the spherical mean is evaluation at the center. -/
@[simp] theorem sphereMean_zero (f : Space → ℝ) (x : Space) : sphereMean f 0 x = f x := by
  simp [sphereMean]

end NLW

end
