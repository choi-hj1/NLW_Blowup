module

public import NLW.Angular.ProfileDivision
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import NLW.Angular.JointSource
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Radial normalization of departure-layer profiles

Subtracting a radially constant extension fixes the integration constant on any
slice of the closed slow domain. The resulting primitive is given by oriented
coefficient integrals and preserves the angular mean subspace.
-/

public section

open Function MeasureTheory Set
open scoped ContDiff

namespace NLW.SlowProfile

noncomputable section

variable {a : ℝ}

private def radialSliceLinear : ProfilePoint →L[ℝ] ProfilePoint :=
  (0 : ProfilePoint →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private def radialSliceAffine (r₀ : ℝ) : ProfilePoint →ᴬ[ℝ] ProfilePoint :=
  radialSliceLinear.toContinuousAffineMap +
    ContinuousAffineMap.const ℝ ProfilePoint (r₀, (0, 0))

private theorem radialSliceAffine_apply (r₀ : ℝ) (z : ProfilePoint) :
    radialSliceAffine r₀ z = (r₀, z.2) := by
  change ((0 : ℝ) + r₀, z.2 + 0) = (r₀, z.2)
  rw [zero_add, add_zero]

private theorem radialSliceAffine_mapsTo {r₀ : ℝ} (hr₀ : a ≤ r₀) :
    MapsTo (radialSliceAffine r₀) (profileDomain a) (profileDomain a) := by
  intro z _
  rw [radialSliceAffine_apply]
  exact ⟨hr₀, mem_univ _⟩

private theorem norm_radialSliceAffine_contLinear_le (r₀ : ℝ) :
    ‖(radialSliceAffine r₀).contLinear‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z ↦ ?_)
  rw [radialSliceAffine, ContinuousAffineMap.add_contLinear,
    ContinuousLinearMap.toContinuousAffineMap_contLinear, ContinuousAffineMap.const_contLinear,
    add_zero]
  change ‖((0 : ℝ), z.2)‖ ≤ 1 * ‖z‖
  rw [one_mul, Prod.norm_def, Prod.norm_def, norm_zero]
  exact max_le_max (norm_nonneg _) le_rfl

private theorem norm_iteratedFDerivWithin_radialSlice_le
    {g : ProfilePoint → ℂ} (hg : ContDiffOn ℝ ∞ g (profileDomain a))
    {r₀ : ℝ} (hr₀ : a ≤ r₀) {z : ProfilePoint} (hz : z ∈ profileDomain a) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (g ∘ radialSliceAffine r₀) (profileDomain a) z‖ ≤
      ‖iteratedFDerivWithin ℝ n g (profileDomain a) (radialSliceAffine r₀ z)‖ := by
  have hu := uniqueDiffOn_profile_domain a
  have ht := (hg.ftaylorSeriesWithin hu).comp_continuousAffineMap (radialSliceAffine r₀)
  have he := (ht.mono (radialSliceAffine_mapsTo hr₀)).eq_iteratedFDerivWithin_of_uniqueDiffOn
    (m := n) (by simp) hu hz
  change (_ : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ ProfilePoint) ℂ) = _ at he
  rw [← he]
  change ‖ContinuousMultilinearMap.compContinuousLinearMap
    (iteratedFDerivWithin ℝ n g (profileDomain a) (radialSliceAffine r₀ z))
    (fun _ ↦ (radialSliceAffine r₀).contLinear)‖ ≤ _
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (norm_radialSliceAffine_contLinear_le r₀))

private theorem locallyRapid_radialSlice (u : SlowProfile a) {r₀ : ℝ} (hr₀ : a ≤ r₀) :
    LocallyRapidProfile a (fun z ↦ u.representative (radialSliceAffine r₀ z)) := by
  have hmap := radialSliceAffine_mapsTo hr₀
  have hs : ContDiff ℝ ∞ (radialSliceAffine r₀ : ProfilePoint → ProfilePoint) := by
    rw [show (radialSliceAffine r₀ : ProfilePoint → ProfilePoint) =
      (fun z ↦ (r₀, z.2)) from funext (radialSliceAffine_apply r₀)]
    fun_prop
  refine LocallyRapidProfile.of_compact_bounds
    (fun q ↦ (u.locallyRapid_representative.contDiffOn q).comp
      hs.contDiffOn hmap) ?_
  intro K hK hKD n j
  obtain ⟨C, hC, hbound⟩ := u.locallyRapid_representative.bounded_jet
    (hK.image (radialSliceAffine r₀).continuous) (image_subset_iff.mpr (hKD.trans hmap)) n j
  refine ⟨C, hC, fun z hz q ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_left
    (norm_iteratedFDerivWithin_radialSlice_le
      (u.locallyRapid_representative.contDiffOn q) hr₀ (hKD hz) n)
    (pow_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (one_le_lattice_weight q)) j)).trans
      (hbound _ (mem_image_of_mem _ hz) q)

/-- Extend the slice at `r₀` constantly in the radial coordinate, retaining the spatial
coordinates and every wave coefficient. -/
def radialSliceExtension (u : SlowProfile a) {r₀ : ℝ} (hr₀ : a ≤ r₀) : SlowProfile a :=
  ofProfile (fun z ↦ u.representative (radialSliceAffine r₀ z)) (locallyRapid_radialSlice u hr₀)

/-- The constant extension has the coefficients of the original slice at `r₀`. -/
@[simp] theorem radialSliceExtension_apply (u : SlowProfile a) {r₀ : ℝ} (hr₀ : a ≤ r₀)
    (z : profileDomain a) (q : WaveLattice) :
    u.radialSliceExtension hr₀ z q = u ⟨(r₀, z.val.2), ⟨hr₀, mem_univ _⟩⟩ q := by
  rw [radialSliceExtension, ofProfile_apply, radialSliceAffine_apply]
  exact u.representative_apply ⟨(r₀, z.val.2), ⟨hr₀, mem_univ _⟩⟩ q

private theorem radialLine_mapsTo (a : ℝ) (y : ℝ × ℝ) :
    MapsTo (fun t : ℝ ↦ (t, y)) (Ici a) (profileDomain a) :=
  fun _ ht ↦ ⟨ht, mem_univ _⟩

private theorem continuousOn_radialLine (u : SlowProfile a) (y : ℝ × ℝ) (q : WaveLattice) :
    ContinuousOn (fun t : ℝ ↦ u.representative (t, y) q) (Ici a) :=
  (u.locallyRapid_representative.contDiffOn q).continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn (radialLine_mapsTo a y)

/-- Along a radial line the coefficient derivative is the radial derivation, including
the within derivative at the left endpoint. -/
theorem hasDerivWithinAt_radialLine (u : SlowProfile a) (z : profileDomain a)
    (q : WaveLattice) :
    HasDerivWithinAt (fun t : ℝ ↦ u.representative (t, z.val.2) q)
      (kappaDerivation a u z q) (Ici a) z.val.1 := by
  rw [kappaDerivation, directionalDerivation_apply]
  have hline : HasDerivAt (fun t : ℝ ↦ (t, z.val.2)) (1, 0, 0) z.val.1 :=
    (hasDerivAt_id' z.val.1).prodMk (hasDerivAt_const z.val.1 z.val.2)
  have hu := ((u.locallyRapid_representative.contDiffOn q).differentiableOn
    (by simp) z.val z.property).hasFDerivWithinAt
  exact hu.comp_hasDerivWithinAt_of_eq z.val.1 hline.hasDerivWithinAt
    (radialLine_mapsTo a z.val.2) (Prod.mk.eta (p := z.val)).symm

/-- The radial derivation kills the constant slice extension. -/
@[simp] theorem kappaDerivation_radialSliceExtension (u : SlowProfile a) {r₀ : ℝ}
    (hr₀ : a ≤ r₀) : kappaDerivation a (u.radialSliceExtension hr₀) = 0 := by
  apply ext
  intro z q
  rw [zero_apply]
  let v := u.radialSliceExtension hr₀
  have hz : z.val.1 ∈ Ici a := z.property.1
  have hconst : HasDerivWithinAt (fun _ : ℝ ↦ u ⟨(r₀, z.val.2), ⟨hr₀, mem_univ _⟩⟩ q)
      0 (Ici a) z.val.1 := (hasDerivAt_const _ _).hasDerivWithinAt
  have hzero := hconst.congr_of_mem (f₁ := fun t ↦ v.representative (t, z.val.2) q) (fun t ht ↦
    (v.representative_apply ⟨(t, z.val.2), radialLine_mapsTo a z.val.2 ht⟩ q).trans
      (u.radialSliceExtension_apply hr₀ _ q)) hz
  have hu := uniqueDiffOn_Ici a z.val.1 hz
  exact ((v.hasDerivWithinAt_radialLine z q).derivWithin hu).symm.trans
    (hzero.derivWithin hu)

/-- Angular averaging commutes with constant radial extension of a slice. -/
theorem angularMean_radialSliceExtension (u : SlowProfile a) {r₀ : ℝ} (hr₀ : a ≤ r₀) :
    angularMean (u.radialSliceExtension hr₀) = (angularMean u).radialSliceExtension hr₀ := by
  apply ext
  intro z q
  rw [angularMean_apply, radialSliceExtension_apply, radialSliceExtension_apply, angularMean_apply]

/-- The constant radial extension of an angular mean is fixed by angular averaging. -/
theorem angularMean_radialSliceExtension_of_mean {u : SlowProfile a} (hu : angularMean u = u)
    {r₀ : ℝ} (hr₀ : a ≤ r₀) :
    angularMean (u.radialSliceExtension hr₀) = u.radialSliceExtension hr₀ := by
  rw [angularMean_radialSliceExtension, hu]

/-- The radial derivative commutes with the angular mean projection. -/
theorem kappaDerivation_angularMean (u : SlowProfile a) :
    kappaDerivation a (angularMean u) = angularMean (kappaDerivation a u) := by
  apply ext
  intro z q
  rw [angularMean_apply, kappaDerivation]
  by_cases hq : q.1 = 0
  · rw [ite_eq_left hq, directionalDerivation_apply (1, 0, 0) u z q]
    exact (angularMean u).directionalDerivation_apply_of_coefficient_eq (1, 0, 0) q
      (fun w ↦ u.representative w q)
      (fun w ↦ by rw [angularMean_apply, ite_eq_left hq, representative_apply]) z
  · rw [ite_eq_right hq]
    exact (angularMean u).directionalDerivation_apply_eq_zero _ q
      (fun w ↦ by rw [angularMean_apply, ite_eq_right hq]) z

private theorem sub_apply_coeff (u v : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    (u - v) z q = u z q - v z q := by
  change eval z (u - v) q = eval z u q - eval z v q
  rw [map_sub, RapidSeries.sub_apply]

/-- Subtract the radially constant extension to set a profile's slice at `r₀` to zero. -/
def normalizeRadial (u : SlowProfile a) {r₀ : ℝ} (hr₀ : a ≤ r₀) : SlowProfile a :=
  u - u.radialSliceExtension hr₀

/-- The normalized profile vanishes on the entire prescribed slice. -/
@[simp] theorem normalizeRadial_apply_base (u : SlowProfile a) {r₀ : ℝ} (hr₀ : a ≤ r₀)
    (y : ℝ × ℝ) : u.normalizeRadial hr₀ ⟨(r₀, y), ⟨hr₀, mem_univ _⟩⟩ = 0 := by
  apply RapidSeries.ext
  intro q
  rw [normalizeRadial, sub_apply_coeff, radialSliceExtension_apply, sub_self, RapidSeries.zero_apply]

/-- Radial normalization preserves the original derivative. -/
@[simp] theorem kappaDerivation_normalizeRadial (u : SlowProfile a) {r₀ : ℝ} (hr₀ : a ≤ r₀) :
    kappaDerivation a (u.normalizeRadial hr₀) = kappaDerivation a u := by
  rw [normalizeRadial, map_sub, kappaDerivation_radialSliceExtension, sub_zero]

/-- The normalized coefficients are oriented integrals of the radial derivative.
This holds on both sides of the chosen base and at the left boundary. -/
theorem normalizeRadial_apply_eq_integral (u : SlowProfile a) {r₀ : ℝ} (hr₀ : a ≤ r₀)
    (z : profileDomain a) (q : WaveLattice) :
    u.normalizeRadial hr₀ z q =
      ∫ t in r₀..z.val.1, (kappaDerivation a u).representative (t, z.val.2) q := by
  have hsub : uIcc r₀ z.val.1 ⊆ Ici a := by
    intro t ht
    exact (le_min hr₀ z.property.1).trans ht.1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right
    ((u.continuousOn_radialLine z.val.2 q).mono hsub)
    (fun t ht ↦ ?_)
    (((kappaDerivation a u).continuousOn_radialLine z.val.2 q).mono hsub).intervalIntegrable
  · rw [normalizeRadial, sub_apply_coeff, radialSliceExtension_apply, hFTC]
    exact (congrArg₂ Sub.sub (u.representative_apply z q)
      (u.representative_apply ⟨(r₀, z.val.2), ⟨hr₀, mem_univ _⟩⟩ q)).symm
  · have htₐ : a < t := lt_of_le_of_lt (le_min hr₀ z.property.1) ht.1
    let w : profileDomain a := ⟨(t, z.val.2), ⟨htₐ.le, mem_univ _⟩⟩
    rw [(kappaDerivation a u).representative_apply w q]
    exact ((u.hasDerivWithinAt_radialLine w q).hasDerivAt
      (Ici_mem_nhds htₐ)).hasDerivWithinAt

/-- The normalized profiles agree whenever their radial derivatives agree. -/
theorem normalizeRadial_eq_of_kappaDerivation_eq {u v : SlowProfile a}
    (h : kappaDerivation a u = kappaDerivation a v) {r₀ : ℝ} (hr₀ : a ≤ r₀) :
    u.normalizeRadial hr₀ = v.normalizeRadial hr₀ := by
  apply ext
  intro z q
  rw [normalizeRadial_apply_eq_integral, normalizeRadial_apply_eq_integral, h]

/-- Angular averaging commutes with radial normalization. -/
theorem angularMean_normalizeRadial (u : SlowProfile a) {r₀ : ℝ} (hr₀ : a ≤ r₀) :
    angularMean (u.normalizeRadial hr₀) = (angularMean u).normalizeRadial hr₀ := by
  apply ext
  intro z q
  rw [angularMean_apply, normalizeRadial, normalizeRadial, sub_apply_coeff, sub_apply_coeff,
    radialSliceExtension_apply, radialSliceExtension_apply, angularMean_apply, angularMean_apply]
  split_ifs <;> simp only [sub_zero]

/-- The normalized primitive of an angular mean source is fixed by angular averaging,
even when the starting primitive has nonzero angular modes. -/
theorem angularMean_normalizeRadial_of_mean_derivative (u : SlowProfile a)
    (hu : angularMean (kappaDerivation a u) = kappaDerivation a u)
    {r₀ : ℝ} (hr₀ : a ≤ r₀) :
    angularMean (u.normalizeRadial hr₀) = u.normalizeRadial hr₀ := by
  rw [angularMean_normalizeRadial]
  apply normalizeRadial_eq_of_kappaDerivation_eq _ hr₀
  rw [kappaDerivation_angularMean, hu]

/-- Normalizing any right inverse gives a right inverse with zero data on the selected
slice, preserves angular mean inputs, and gives the coefficientwise integral formula. -/
theorem exists_normalized_rightInverse_kappaDerivation
    (R : SlowProfile a → SlowProfile a) (hR : RightInverse R (kappaDerivation a))
    {r₀ : ℝ} (hr₀ : a ≤ r₀) :
    ∃ S : SlowProfile a → SlowProfile a,
      RightInverse S (kappaDerivation a) ∧
      (∀ f y, S f ⟨(r₀, y), ⟨hr₀, mem_univ _⟩⟩ = 0) ∧
      (∀ f, angularMean f = f → angularMean (S f) = S f) ∧
      ∀ f (z : profileDomain a) q,
        S f z q = ∫ t in r₀..z.val.1, f.representative (t, z.val.2) q := by
  refine ⟨fun f ↦ (R f).normalizeRadial hr₀, fun f ↦ ?_,
    fun f ↦ (R f).normalizeRadial_apply_base hr₀, fun f hf ↦ ?_, fun f z q ↦ ?_⟩
  · rw [kappaDerivation_normalizeRadial, hR f]
  · apply angularMean_normalizeRadial_of_mean_derivative
    rwa [hR f]
  · rw [normalizeRadial_apply_eq_integral, hR f]

/-- Project an arbitrary primitive to its angular mean before normalizing.
For an angular mean source the projection still differentiates to the source. -/
theorem exists_normalized_mean_primitive {f u : SlowProfile a}
    (hu : kappaDerivation a u = f) (hf : angularMean f = f)
    {r₀ : ℝ} (hr₀ : a ≤ r₀) :
    ∃ v : SlowProfile a, kappaDerivation a v = f ∧ angularMean v = v ∧
      (∀ y, v ⟨(r₀, y), ⟨hr₀, mem_univ _⟩⟩ = 0) ∧
      ∀ (z : profileDomain a) q,
        v z q = ∫ t in r₀..z.val.1, f.representative (t, z.val.2) q := by
  have hmean : kappaDerivation a (angularMean u) = f := by
    rw [kappaDerivation_angularMean, hu, hf]
  refine ⟨(angularMean u).normalizeRadial hr₀, ?_, ?_,
    (angularMean u).normalizeRadial_apply_base hr₀, fun z q ↦ ?_⟩
  · rw [kappaDerivation_normalizeRadial, hmean]
  · apply angularMean_normalizeRadial_of_mean_derivative
    rwa [hmean]
  · rw [normalizeRadial_apply_eq_integral, hmean]

end

end NLW.SlowProfile
