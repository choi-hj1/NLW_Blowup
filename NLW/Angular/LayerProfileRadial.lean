module

public import NLW.Angular.SlowProfileAlgebra
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import NLW.Angular.WithinIntegration
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! # Radial primitives on the closed slow profile domain

Integrating each lattice coefficient from the left endpoint preserves compact-local
rapidity of all jets. This gives a normalized right inverse for the radial derivation
used in the layer recursion.
-/

public section

open Function MeasureTheory Set
open scoped ContDiff

namespace NLW

variable {a : ℝ}

/-- The oriented radial primitive of a coefficient family with the spatial coordinates fixed. -/
@[expose] noncomputable def profileRadialPrimitive (a : ℝ)
    (f : ProfilePoint → WaveLattice → ℂ) (z : ProfilePoint) (q : WaveLattice) : ℂ :=
  ∫ t in a..z.1, f (t, z.2) q

private def radialSegment (a : ℝ) (z : ProfilePoint) (s : ℝ) : ProfilePoint :=
  (a + (z.1 - a) * s, z.2)

private theorem radialSegment_mem {z : ProfilePoint} (hz : z ∈ profileDomain a)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    radialSegment a z s ∈ profileDomain a :=
  ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hz.1) hs.1), mem_univ _⟩

private theorem contDiff_radialSegment :
    ContDiff ℝ ∞ (uncurry (radialSegment a)) := by
  change ContDiff ℝ ∞ (fun p : ProfilePoint × ℝ ↦ (a + (p.1.1 - a) * p.2, p.1.2))
  fun_prop

private noncomputable def radialSegmentAffine (a s : ℝ) : ProfilePoint →ᴬ[ℝ] ProfilePoint :=
  ((s • ContinuousLinearMap.id ℝ ℝ).prodMap
    (ContinuousLinearMap.id ℝ (ℝ × ℝ))).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ ProfilePoint (a * (1 - s), (0, 0))

private theorem radialSegmentAffine_apply (s : ℝ) (z : ProfilePoint) :
    radialSegmentAffine a s z = radialSegment a z s := by
  change (s * z.1 + a * (1 - s), z.2 + 0) = (a + (z.1 - a) * s, z.2)
  rw [add_zero]
  congr 1
  ring

private theorem norm_radialSegmentAffine_contLinear_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖(radialSegmentAffine a s).contLinear‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z ↦ ?_)
  rw [radialSegmentAffine, ContinuousAffineMap.add_contLinear,
    ContinuousAffineMap.const_contLinear, add_zero,
    ContinuousLinearMap.toContinuousAffineMap_contLinear]
  change ‖(s * z.1, z.2)‖ ≤ 1 * ‖z‖
  rw [one_mul, Prod.norm_def, Prod.norm_def, norm_mul, Real.norm_eq_abs s, abs_of_nonneg hs.1]
  exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) hs.2) le_rfl

private theorem norm_iteratedFDerivWithin_radialSegment_le {g : ProfilePoint → ℂ}
    (hg : ContDiffOn ℝ ∞ g (profileDomain a)) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (fun w ↦ g (radialSegment a w s)) (profileDomain a) z‖ ≤
      ‖iteratedFDerivWithin ℝ n g (profileDomain a) (radialSegment a z s)‖ := by
  have hu := uniqueDiffOn_profile_domain a
  have ht := (hg.ftaylorSeriesWithin hu).comp_continuousAffineMap (radialSegmentAffine a s)
  have hsub : profileDomain a ⊆ radialSegmentAffine a s ⁻¹' profileDomain a := by
    intro w hw
    change radialSegmentAffine a s w ∈ profileDomain a
    rw [radialSegmentAffine_apply]
    exact radialSegment_mem hw hs
  have he := (ht.mono hsub).eq_iteratedFDerivWithin_of_uniqueDiffOn
    (m := n) (by simp) hu hz
  simp only [Function.comp_def, radialSegmentAffine_apply] at he
  rw [← he]
  change ‖ContinuousMultilinearMap.compContinuousLinearMap
    (iteratedFDerivWithin ℝ n g (profileDomain a) (radialSegment a z s))
    (fun _ ↦ (radialSegmentAffine a s).contLinear)‖ ≤ _
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (norm_radialSegmentAffine_contLinear_le hs))

private theorem profileRadialPrimitive_eq_smul_unit (f : ProfilePoint → WaveLattice → ℂ)
    (z : ProfilePoint) (q : WaveLattice) :
    profileRadialPrimitive a f z q =
      (z.1 - a) • ∫ s in (0 : ℝ)..1, f (radialSegment a z s) q := by
  simpa only [profileRadialPrimitive, radialSegment, mul_zero, add_zero, mul_one, add_sub_cancel]
    using (intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
      (fun t ↦ f (t, z.2) q) (z.1 - a) a).symm

/-- Radial integration preserves smoothness and all compact-local weighted jet bounds. -/
theorem LocallyRapidProfile.radial_primitive {f : ProfilePoint → WaveLattice → ℂ}
    (hf : LocallyRapidProfile a f) :
    LocallyRapidProfile a (profileRadialPrimitive a f) := by
  let F (z : ProfilePoint) (s : ℝ) (q : WaveLattice) := f (radialSegment a z s) q
  have hF (q : WaveLattice) : ContDiffOn ℝ ∞ (uncurry fun z s ↦ F z s q)
      (profileDomain a ×ˢ Icc (0 : ℝ) 1) :=
    (hf.contDiffOn q).comp contDiff_radialSegment.contDiffOn
      (fun _ hp ↦ radialSegment_mem hp.1 hp.2)
  have hc : Convex ℝ (profileDomain a) := (convex_Ici a).prod convex_univ
  have hu := uniqueDiffOn_profile_domain a
  have hunit : LocallyRapidProfile a (fun z q ↦ ∫ s in (0 : ℝ)..1, F z s q) := by
    refine LocallyRapidProfile.of_compact_bounds
      (fun q ↦ contDiffOn_unit_intervalIntegral hc hu (hF q)) ?_
    intro K hK hKD n j
    let S := (uncurry (radialSegment a)) '' (K ×ˢ Icc (0 : ℝ) 1)
    have hS : IsCompact S := (hK.prod isCompact_Icc).image contDiff_radialSegment.continuous
    have hSD : S ⊆ profileDomain a := by
      rintro _ ⟨⟨z, s⟩, hzs, rfl⟩
      exact radialSegment_mem (hKD hzs.1) hzs.2
    obtain ⟨C, hC, hbound⟩ := hf.bounded_jet hS hSD n j
    refine ⟨C, hC, fun z hz q ↦ ?_⟩
    rw [iteratedFDerivWithin_unit_intervalIntegral hc hu (hF q) n (hKD hz)]
    have hpos : 0 < latticeWeight q ^ j :=
      pow_pos (zero_lt_one.trans_le (one_le_lattice_weight q)) _
    rw [mul_comm, ← le_div_iff₀ hpos]
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := C / latticeWeight q ^ j)
      (f := fun s ↦ iteratedFDerivWithin ℝ n (fun w ↦ F w s q) (profileDomain a) z)
      (fun s hs ↦ ?_)
    · simpa only [sub_zero, abs_one, mul_one] using hn
    · have hs' : s ∈ Icc (0 : ℝ) 1 :=
        Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at hs)
      have hzs : radialSegment a z s ∈ S := ⟨(z, s), ⟨hz, hs'⟩, rfl⟩
      apply (norm_iteratedFDerivWithin_radialSegment_le (hf.contDiffOn q) (hKD hz) hs' n).trans
      rw [le_div_iff₀ hpos, mul_comm]
      exact hbound _ hzs q
  have hd : ContDiff ℝ ∞ (fun z : ProfilePoint ↦ ((z.1 - a : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_fst.sub contDiff_const)
  refine (hunit.mul_slow hd.contDiffOn).congr (fun z _ ↦ funext fun q ↦ ?_)
  rw [profileRadialPrimitive_eq_smul_unit, Complex.real_smul]

/-- The within derivative of an oriented radial primitive equals the original coefficient
even at the left boundary. -/
theorem fderivWithin_profileRadialPrimitive {f : ProfilePoint → WaveLattice → ℂ}
    (hf : LocallyRapidProfile a f) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (q : WaveLattice) :
    fderivWithin ℝ (fun w ↦ profileRadialPrimitive a f w q) (profileDomain a) z (1, 0, 0) =
      f z q := by
  let g (t : ℝ) := f (t, z.2) q
  have hpath : HasDerivAt (fun t : ℝ ↦ (t, z.2)) (1, 0, 0) z.1 :=
    (hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)
  have hmap : MapsTo (fun t : ℝ ↦ (t, z.2)) (Ici a) (profileDomain a) :=
    fun _ ht ↦ ⟨ht, mem_univ _⟩
  have hz₁ : a ≤ z.1 := hz.1
  have hg : ContinuousOn g (Ici a) :=
    (hf.contDiffOn q).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hmap
  have hright : ContinuousOn g (Ioi z.1) := hg.mono (fun _ ht ↦ hz₁.trans ht.le)
  have hInt : IntervalIntegrable g volume a z.1 :=
    (hg.mono (show Icc a z.1 ⊆ Ici a from fun _ ht ↦ ht.1)).intervalIntegrable_of_Icc hz₁
  have hFTC := intervalIntegral.integral_hasDerivWithinAt_right (s := Ici z.1) (t := Ioi z.1)
    hInt (hright.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi z.1)
    ((hg z.1 hz₁).mono (fun _ ht ↦ hz₁.trans ht.le))
  have hd := ((hf.radial_primitive.contDiffOn q).differentiableOn (by simp) z hz).hasFDerivWithinAt
  have hmapRight : MapsTo (fun t : ℝ ↦ (t, z.2)) (Ici z.1) (profileDomain a) :=
    fun t ht ↦ hmap (show t ∈ Ici a from hz₁.trans ht)
  have hdPath := hd.comp_hasDerivWithinAt_of_eq z.1 hpath.hasDerivWithinAt
    hmapRight (Prod.mk.eta (p := z)).symm
  have hu := uniqueDiffOn_Ici z.1 z.1 self_mem_Ici
  exact (hdPath.derivWithin hu).symm.trans (hFTC.derivWithin hu)

namespace SlowProfile

/-- Integrate each slow-profile coefficient radially from the left endpoint. -/
noncomputable def layerRadialPrimitive (f : SlowProfile a) : SlowProfile a :=
  ofProfile (profileRadialPrimitive a f.representative) f.locallyRapid_representative.radial_primitive

/-- The coefficients of the normalized primitive are the oriented interval integrals. -/
theorem layerRadialPrimitive_apply (f : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    f.layerRadialPrimitive z q = ∫ t in a..z.val.1, f.representative (t, z.val.2) q := by
  rw [layerRadialPrimitive, ofProfile_apply, profileRadialPrimitive]

/-- The radial integral can use any representative agreeing with the source on the domain. -/
theorem layerRadialPrimitive_apply_of_eq (f : SlowProfile a) (g : ProfilePoint → WaveLattice → ℂ)
    (hg : ∀ (w : profileDomain a) q, g w q = f w q)
    (z : profileDomain a) (q : WaveLattice) :
    f.layerRadialPrimitive z q = ∫ t in a..z.val.1, g (t, z.val.2) q := by
  rw [layerRadialPrimitive_apply]
  apply intervalIntegral.integral_congr
  intro t ht
  have hz : a ≤ z.val.1 := z.property.1
  rw [uIcc_of_le hz] at ht
  let w : profileDomain a := ⟨(t, z.val.2), ⟨ht.1, mem_univ _⟩⟩
  exact (f.representative_apply w q).trans (hg w q).symm

/-- The primitive vanishes on the entire left boundary. -/
@[simp] theorem layerRadialPrimitive_apply_boundary (f : SlowProfile a) (y : ℝ × ℝ) :
    f.layerRadialPrimitive ⟨(a, y), ⟨le_rfl, mem_univ _⟩⟩ = 0 := by
  apply RapidSeries.ext
  intro q
  rw [layerRadialPrimitive_apply, intervalIntegral.integral_same, RapidSeries.zero_apply]

/-- The radial derivation recovers the source from its normalized primitive. -/
@[simp] theorem kappaDerivation_layerRadialPrimitive (f : SlowProfile a) :
    kappaDerivation a f.layerRadialPrimitive = f := by
  apply ext
  intro z q
  rw [kappaDerivation, layerRadialPrimitive, directionalDerivation_ofProfile_apply,
    profileDirectionalDerivative,
    fderivWithin_profileRadialPrimitive f.locallyRapid_representative z.property,
    representative_apply]

end SlowProfile

/-- The left-normalized primitive is a right inverse to the radial derivation. -/
theorem rightInverse_kappaDerivation (a : ℝ) :
    RightInverse (SlowProfile.layerRadialPrimitive (a := a)) (SlowProfile.kappaDerivation a) :=
  SlowProfile.kappaDerivation_layerRadialPrimitive

/-- Every slow-profile source has a radial primitive, giving the surjectivity used in
the layer iteration. -/
theorem kappaDerivation_surjective (a : ℝ) :
    Surjective (SlowProfile.kappaDerivation a) :=
  (rightInverse_kappaDerivation a).surjective

end NLW
