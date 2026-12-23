module

public import NLW.Angular.LayerRoot
public import NLW.Angular.ProfileDivision
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! # The normalized linear layer inverse on slow profiles

The radial slope of the logarithmic root conjugates the linear layer operator
to radial differentiation followed by multiplication by the root.
-/

public section

open Set
open scoped ContDiff Pointwise

namespace NLW

noncomputable section

namespace SlowProfile

variable {a : ℝ}

/-- The point with the given spatial coordinates on the boundary of the slow domain. -/
@[expose] def boundaryPoint (a : ℝ) (y : ℝ × ℝ) : profileDomain a :=
  ⟨(a, y), le_rfl, mem_univ _⟩

private def spatialProjection : ProfilePoint →L[ℝ] ProfilePoint :=
  (0 : ProfilePoint →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private theorem locallyRapid_at_boundary (u : SlowProfile a) :
    LocallyRapidProfile a (fun z q ↦ u.representative (a, z.2) q) := by
  let P := spatialProjection
  let c : ProfilePoint := (a, 0)
  have hP (z : ProfilePoint) : c + P z = (a, z.2) := by
    change (a + 0, 0 + z.2) = (a, z.2)
    rw [add_zero, zero_add]
  have hnorm : ‖P‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖((0 : ℝ), z.2)‖ ≤ 1 * ‖z‖
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), one_mul]
    exact norm_snd_le z
  have hshift : MapsTo (fun z : ProfilePoint ↦ c + z) (profileDomain 0) (profileDomain a) := by
    intro z hz
    exact ⟨le_add_of_nonneg_right hz.1, mem_univ _⟩
  have hmap : MapsTo (fun z : ProfilePoint ↦ (a, z.2)) univ (profileDomain a) :=
    fun z _ ↦ (boundaryPoint a z.2).property
  have htranslate : c +ᵥ profileDomain 0 = profileDomain a := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hshift hw
    · intro hz
      refine ⟨z - c, ⟨sub_nonneg.mpr hz.1, mem_univ _⟩, ?_⟩
      change c + (z - c) = z
      exact add_sub_cancel _ _
  have hpre : P ⁻¹' profileDomain 0 = univ := by
    apply eq_univ_of_forall
    intro z
    exact ⟨le_rfl, mem_univ _⟩
  have hcd : ContDiff ℝ ∞ (fun z : ProfilePoint ↦ (a, z.2)) :=
    contDiff_const.prodMk contDiff_snd
  have hsmooth (q : WaveLattice) :
      ContDiff ℝ ∞ (fun z : ProfilePoint ↦ u.representative (a, z.2) q) :=
    contDiffOn_univ.mp ((u.locallyRapid_representative.contDiffOn q).comp hcd.contDiffOn hmap)
  refine LocallyRapidProfile.of_compact_bounds (fun q ↦ (hsmooth q).contDiffOn) ?_
  intro K hK hKD n j
  obtain ⟨C, hC, hb⟩ := u.locallyRapid_representative.bounded_jet
    (hK.image (continuous_const.prodMk continuous_snd)) (fun _ ⟨z, _, he⟩ ↦ he ▸ hmap (mem_univ z))
    n j
  refine ⟨C, hC, fun z hz q ↦ ?_⟩
  let F := fun w : ProfilePoint ↦ u.representative w q
  let G := fun w : ProfilePoint ↦ F (c + w)
  have hG : ContDiffOn ℝ ∞ G (profileDomain 0) :=
    (u.locallyRapid_representative.contDiffOn q).comp
      (contDiff_const.add contDiff_id).contDiffOn hshift
  have hjet := P.iteratedFDerivWithin_comp_right hG (uniqueDiffOn_profile_domain 0)
      (by rw [hpre]; exact uniqueDiffOn_univ) (x := z) (i := n)
      (show P z ∈ profileDomain 0 from ⟨le_rfl, mem_univ _⟩) (by simp)
  rw [hpre, iteratedFDerivWithin_univ] at hjet
  have hjet' : iteratedFDerivWithin ℝ n (fun w : ProfilePoint ↦ u.representative (a, w.2) q)
      (profileDomain a) z =
      (iteratedFDerivWithin ℝ n F (profileDomain a) (a, z.2)).compContinuousLinearMap
        (fun _ ↦ P) := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_profile_domain a)
      ((hsmooth q).contDiffAt.of_le (by simp)) (hKD hz)]
    have he : G ∘ P = (fun w : ProfilePoint ↦ u.representative (a, w.2) q) :=
      funext fun w ↦ congrArg F (hP w)
    rw [← he, hjet]
    dsimp only [G]
    rw [iteratedFDerivWithin_comp_add_left, htranslate, hP]
  rw [hjet']
  refine (mul_le_mul_of_nonneg_left ?_ (pow_nonneg
    ((zero_le_one : (0 : ℝ) ≤ 1).trans (one_le_lattice_weight q)) _)).trans
    (hb (a, z.2) ⟨z, hz, rfl⟩ q)
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hnorm)))

/-- Extend the boundary slice of a slow profile constantly in the radial variable. -/
def extendBoundary (u : SlowProfile a) : SlowProfile a :=
  ofProfile _ (locallyRapid_at_boundary u)

/-- Boundary extension evaluates at the same spatial point and at radius a. -/
@[simp] theorem extendBoundary_apply (u : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    extendBoundary u z q = u (boundaryPoint a z.val.2) q := by
  rw [extendBoundary, ofProfile_apply, ← u.representative_apply]
  rfl

/-- The radial derivative of a constant boundary extension vanishes. -/
@[simp] theorem kappaDerivation_extendBoundary (u : SlowProfile a) :
    kappaDerivation a (extendBoundary u) = 0 := by
  apply ext
  intro z q
  rw [kappaDerivation, extendBoundary, directionalDerivation_ofProfile_apply, zero_apply]
  change fderivWithin ℝ (fun w : ProfilePoint ↦ u.representative (a, w.2) q)
    (profileDomain a) z.val (1, 0, 0) = 0
  let g := fun y ↦ u.representative (a, y) q
  have hg : ContDiff ℝ ∞ g := by
    rw [← contDiffOn_univ]
    exact (u.locallyRapid_representative.contDiffOn q).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ ↦ (boundaryPoint a y).property)
  have h := (hg.differentiable (by simp) z.val.2).hasFDerivAt.comp z.val hasFDerivAt_snd
  change fderivWithin ℝ (g ∘ Prod.snd) (profileDomain a) z.val (1, 0, 0) = 0
  rw [h.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_profile_domain a _ z.property)]
  change fderiv ℝ g z.val.2 (0 : ℝ × ℝ) = 0
  exact map_zero _

private theorem integral_kappaDerivation (u : SlowProfile a) (z : profileDomain a)
    (q : WaveLattice) :
    (∫ t in a..z.val.1, (kappaDerivation a u).representative (t, z.val.2) q) =
      u z q - u (boundaryPoint a z.val.2) q := by
  let γ : ℝ → ProfilePoint := fun t ↦ (t, z.val.2)
  have hmap : MapsTo γ (Ici a) (profileDomain a) :=
    fun _ ht ↦ ⟨ht, mem_univ _⟩
  have hcont (v : SlowProfile a) :
      ContinuousOn (fun t ↦ v.representative (γ t) q) (Ici a) :=
    (v.locallyRapid_representative.contDiffOn q).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn hmap
  have hsub : Icc a z.val.1 ⊆ Ici a := fun _ ht ↦ ht.1
  rw [← u.representative_apply, ← u.representative_apply]
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le z.property.1
    ((hcont u).mono hsub) ?_
    (((hcont (kappaDerivation a u)).mono hsub).intervalIntegrable_of_Icc z.property.1)
  intro t ht
  let w : profileDomain a := ⟨γ t, hmap ht.1.le⟩
  rw [(kappaDerivation a u).representative_apply w q, kappaDerivation, directionalDerivation_apply]
  have hd := (u.locallyRapid_representative.contDiffOn q).differentiableOn (by simp) _ w.property
  have hline : HasDerivAt γ (1, 0, 0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t z.val.2)
  exact hd.hasFDerivWithinAt.comp_hasDerivWithinAt t (hline.hasDerivWithinAt (s := Ioi t))
    (fun _ hs ↦ hmap (ht.1.trans (show t < _ from hs)).le)

/-- A radial primitive normalized by subtracting the boundary trace of a chosen primitive. -/
def kappaPrimitiveFromBoundary
    (hsurj : Function.Surjective (kappaDerivation a)) (f : SlowProfile a) : SlowProfile a :=
  (hsurj f).choose - extendBoundary (hsurj f).choose

/-- The normalized radial primitive differentiates to its forcing. -/
@[simp] theorem kappaDerivation_kappaPrimitiveFromBoundary
    (hsurj : Function.Surjective (kappaDerivation a)) (f : SlowProfile a) :
    kappaDerivation a (kappaPrimitiveFromBoundary hsurj f) = f := by
  rw [kappaPrimitiveFromBoundary, map_sub, kappaDerivation_extendBoundary, sub_zero]
  exact (hsurj f).choose_spec

/-- Each coefficient of the normalized primitive is the integral from the slow boundary. -/
theorem kappaPrimitiveFromBoundary_apply
    (hsurj : Function.Surjective (kappaDerivation a)) (f : SlowProfile a)
    (z : profileDomain a) (q : WaveLattice) :
    kappaPrimitiveFromBoundary hsurj f z q =
      ∫ t in a..z.val.1, f.representative (t, z.val.2) q := by
  have hd := (hsurj f).choose_spec
  rw [kappaPrimitiveFromBoundary]
  change (hsurj f).choose z q - extendBoundary (hsurj f).choose z q = _
  rw [extendBoundary_apply, ← integral_kappaDerivation, hd]

variable {Γ : ℝ × ℝ → ℝ}

private abbrev root (Γ : ℝ × ℝ → ℝ) (z : ProfilePoint) : ℝ := layerRoot (Γ z.2) z.1

private theorem root_smooth (hΓ : ContDiff ℝ ∞ Γ) (hpos : ∀ y, 0 < Γ y) :
    ContDiff ℝ ∞ (root Γ) :=
  contDiff_iff_contDiffAt.mpr fun z ↦
    (contDiffAt_layer_root (r := z.1) (n := ∞) (hpos z.2)).comp
      (f := fun w : ProfilePoint ↦ (Γ w.2, w.1)) z
      (((hΓ.comp contDiff_snd).prodMk contDiff_fst).contDiffAt)

private def realZeroMode (f : ProfilePoint → ℝ) (hf : ContDiff ℝ ∞ f) : SlowProfile a :=
  zeroMode (Complex.ofRealCLM ∘ f) (Complex.ofRealCLM.contDiff.comp hf).contDiffOn

private theorem realZeroMode_mul_apply (f : ProfilePoint → ℝ) (hf : ContDiff ℝ ∞ f)
    (u : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    (realZeroMode (a := a) f hf * u) z q = (f z.val : ℂ) * u z q :=
  zeroMode_mul_apply _ _ u z q

private theorem realZeroMode_apply (f : ProfilePoint → ℝ) (hf : ContDiff ℝ ∞ f)
    (z : profileDomain a) (q : WaveLattice) :
    realZeroMode f hf z q = (f z.val : ℂ) * latticeDelta q :=
  zeroMode_apply _ _ z q

private theorem kappaDerivation_realZeroMode
    {f g : ProfilePoint → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hd : ∀ t y, HasDerivAt (fun r ↦ f (r, y)) (g (t, y)) t) :
    kappaDerivation a (realZeroMode f hf) = realZeroMode g hg := by
  apply ext
  intro z q
  rw [kappaDerivation, realZeroMode, directionalDerivation_zeroMode_apply, realZeroMode_apply]
  have hF := (hf.differentiable (by simp) z.val).hasFDerivAt
  have h := Complex.ofRealCLM.hasFDerivAt.comp z.val hF
  rw [h.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_profile_domain a _ z.property)]
  have hline : HasDerivAt (fun t : ℝ ↦ (t, z.val.2)) (1, 0, 0) z.val.1 :=
    (hasDerivAt_id' z.val.1).prodMk (hasDerivAt_const z.val.1 z.val.2)
  have he := (hF.comp_hasDerivAt z.val.1 hline).unique (hd z.val.1 z.val.2)
  change (↑(fderiv ℝ f z.val (1, 0, 0)) : ℂ) * latticeDelta q = _
  rw [he]

/-- The positive logarithmic layer root as a slow profile supported in the joint zero mode. -/
def layerRootProfile (hΓ : ContDiff ℝ ∞ Γ) (hpos : ∀ y, 0 < Γ y) : SlowProfile a :=
  realZeroMode (root Γ) (root_smooth hΓ hpos)

/-- The logarithmic root appears in the joint zero coefficient of the root profile. -/
@[simp] theorem layerRootProfile_apply (hΓ : ContDiff ℝ ∞ Γ) (hpos : ∀ y, 0 < Γ y)
    (z : profileDomain a) (q : WaveLattice) :
    layerRootProfile hΓ hpos z q = (layerRoot (Γ z.val.2) z.val.1 : ℂ) * latticeDelta q :=
  realZeroMode_apply _ _ z q

private def layerLead (hΓ : ContDiff ℝ ∞ Γ) (hpos : ∀ y, 0 < Γ y) : SlowProfile a :=
  realZeroMode (fun z ↦ Γ z.2 + root Γ z) ((hΓ.comp contDiff_snd).add (root_smooth hΓ hpos))

private theorem lead_pos (hpos : ∀ y, 0 < Γ y) (z : ProfilePoint) :
    0 < Γ z.2 + root Γ z :=
  add_pos (hpos z.2) (layer_root_pos (hpos z.2))

private def layerSlope (hΓ : ContDiff ℝ ∞ Γ) (hpos : ∀ y, 0 < Γ y) : SlowProfile a :=
  realZeroMode (fun z ↦ root Γ z / (Γ z.2 + root Γ z))
    ((root_smooth hΓ hpos).div ((hΓ.comp contDiff_snd).add (root_smooth hΓ hpos))
      (fun z ↦ (lead_pos hpos z).ne'))

private def layerRootReciprocal
    (hΓ : ContDiff ℝ ∞ Γ) (hpos : ∀ y, 0 < Γ y) : SlowProfile a :=
  realZeroMode (fun z ↦ (root Γ z)⁻¹)
    ((root_smooth hΓ hpos).inv (fun z ↦ (layer_root_pos (r := z.1) (hpos z.2)).ne'))

private theorem kappaDerivation_layerRootProfile
    (hΓ : ContDiff ℝ ∞ Γ) (hpos : ∀ y, 0 < Γ y) :
    kappaDerivation a (layerRootProfile hΓ hpos) = layerSlope hΓ hpos := by
  unfold layerRootProfile layerSlope
  exact kappaDerivation_realZeroMode _ _ (fun _ y ↦ hasDerivAt_layer_root (hpos y))

private theorem kappaDerivation_layerLead
    (hΓ : ContDiff ℝ ∞ Γ) (hpos : ∀ y, 0 < Γ y) :
    kappaDerivation a (layerLead hΓ hpos) = layerSlope hΓ hpos := by
  unfold layerLead layerSlope
  exact kappaDerivation_realZeroMode _ _
    (fun t y ↦ (hasDerivAt_layer_root (r := t) (hpos y)).const_add (Γ y))

private theorem layerLead_mul_layerSlope (hΓ : ContDiff ℝ ∞ Γ) (hpos : ∀ y, 0 < Γ y) :
    layerLead hΓ hpos * layerSlope hΓ hpos = (layerRootProfile hΓ hpos : SlowProfile a) := by
  apply ext
  intro z q
  rw [layerLead, layerSlope, layerRootProfile, realZeroMode_mul_apply,
    realZeroMode_apply, realZeroMode_apply, ← mul_assoc, ← Complex.ofReal_mul,
    mul_div_cancel₀ _ (lead_pos hpos z.val).ne']

private theorem layerRootProfile_mul_reciprocal
    (hΓ : ContDiff ℝ ∞ Γ) (hpos : ∀ y, 0 < Γ y) :
    layerRootProfile hΓ hpos * layerRootReciprocal hΓ hpos = (1 : SlowProfile a) := by
  apply ext
  intro z q
  rw [layerRootProfile, layerRootReciprocal, realZeroMode_mul_apply, realZeroMode_apply,
    ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (layer_root_pos (r := z.val.1) (hpos z.val.2)).ne',
    Complex.ofReal_one, one_mul, one_apply]

/-- The linear layer operator with leading coefficient `Γ + R̂₀` and lower coefficient `∂_r R̂₀ -
1`. -/
def layerProfileLinearOperator (hΓ : ContDiff ℝ ∞ Γ) (hpos : ∀ y, 0 < Γ y)
    (b : SlowProfile a) : SlowProfile a :=
  layerLead hΓ hpos * kappaDerivation a b +
    (kappaDerivation a (layerRootProfile hΓ hpos) - 1) * b

/-- The operator acts on each coefficient by the linearized scalar radial equation. -/
theorem layerProfileLinearOperator_apply (hΓ : ContDiff ℝ ∞ Γ) (hpos : ∀ y, 0 < Γ y)
    (b : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    layerProfileLinearOperator hΓ hpos b z q =
      ((Γ z.val.2 + layerRoot (Γ z.val.2) z.val.1 : ℝ) : ℂ) * kappaDerivation a b z q +
      (Complex.ofReal (deriv (layerRoot (Γ z.val.2)) z.val.1) - 1) * b z q := by
  rw [layerProfileLinearOperator, kappaDerivation_layerRootProfile, sub_mul, one_mul,
    add_apply, layerLead, realZeroMode_mul_apply, deriv_layer_root (hpos z.val.2)]
  change _ + ((layerSlope (a := a) hΓ hpos * b) z q - b z q) = _
  rw [layerSlope, realZeroMode_mul_apply, sub_mul, one_mul]

private theorem layer_linear_factorization (hΓ : ContDiff ℝ ∞ Γ) (hpos : ∀ y, 0 < Γ y)
    (g : SlowProfile a) :
    layerProfileLinearOperator hΓ hpos (layerSlope hΓ hpos * g) =
      layerRootProfile hΓ hpos * kappaDerivation a g := by
  let A : SlowProfile a := layerLead hΓ hpos
  let s : SlowProfile a := layerSlope hΓ hpos
  let u : SlowProfile a := layerRootProfile hΓ hpos
  let D := kappaDerivation a
  have hAs : A * s = u := layerLead_mul_layerSlope hΓ hpos
  have hDu : D u = s := kappaDerivation_layerRootProfile hΓ hpos
  have hDA : D A = s := kappaDerivation_layerLead hΓ hpos
  have h := D.leibniz A s
  rw [hAs, hDu, hDA] at h
  change s = A * D s + s * s at h
  change A * D (s * g) + (D u - 1) * (s * g) = u * D g
  rw [hDu, D.leibniz, ← hAs]
  change A * (s * D g + g * D s) + (s - 1) * (s * g) = (A * s) * D g
  calc
    _ = (A * s) * D g + (A * D s + s * s - s) * g := by ring
    _ = _ := by rw [← h, sub_self, zero_mul, add_zero]

/-- The normalized right inverse multiplies the primitive of `f / R̂₀` by `∂_r R̂₀`. -/
def layerProfileLinearInverse (hΓ : ContDiff ℝ ∞ Γ) (hpos : ∀ y, 0 < Γ y)
    (hsurj : Function.Surjective (kappaDerivation a)) (f : SlowProfile a) : SlowProfile a :=
  layerSlope hΓ hpos * kappaPrimitiveFromBoundary hsurj (layerRootReciprocal hΓ hpos * f)

/-- The normalized inverse solves the full linear equation for every slow forcing. -/
theorem layerProfileLinearOperator_layerProfileLinearInverse
    (hΓ : ContDiff ℝ ∞ Γ) (hpos : ∀ y, 0 < Γ y)
    (hsurj : Function.Surjective (kappaDerivation a)) (f : SlowProfile a) :
    layerProfileLinearOperator hΓ hpos (layerProfileLinearInverse hΓ hpos hsurj f) = f := by
  rw [layerProfileLinearInverse, layer_linear_factorization,
    kappaDerivation_kappaPrimitiveFromBoundary, ← mul_assoc, layerRootProfile_mul_reciprocal,
    one_mul]

/-- On profiles with zero boundary trace, the normalized right inverse is also a left inverse. -/
theorem layerProfileLinearInverse_layerProfileLinearOperator
    (hΓ : ContDiff ℝ ∞ Γ) (hpos : ∀ y, 0 < Γ y)
    (hsurj : Function.Surjective (kappaDerivation a)) (b : SlowProfile a)
    (hb : ∀ y q, b (boundaryPoint a y) q = 0) :
    layerProfileLinearInverse hΓ hpos hsurj (layerProfileLinearOperator hΓ hpos b) = b := by
  let g := layerLead hΓ hpos * (layerRootReciprocal hΓ hpos * b)
  have hsg : layerSlope hΓ hpos * g = b := by
    calc
      _ = ((layerLead hΓ hpos * layerSlope hΓ hpos) * layerRootReciprocal hΓ hpos) * b := by
        dsimp only [g]
        ring
      _ = b := by rw [layerLead_mul_layerSlope, layerRootProfile_mul_reciprocal, one_mul]
  have hg (y : ℝ × ℝ) (q : WaveLattice) : g (boundaryPoint a y) q = 0 := by
    dsimp only [g]
    rw [layerLead, layerRootReciprocal, realZeroMode_mul_apply, realZeroMode_mul_apply, hb,
      mul_zero, mul_zero]
  have hD : layerRootReciprocal hΓ hpos * layerProfileLinearOperator hΓ hpos b =
      kappaDerivation a g := by
    conv_lhs => rw [← hsg]
    rw [layer_linear_factorization, ← mul_assoc, mul_comm (layerRootReciprocal hΓ hpos),
      layerRootProfile_mul_reciprocal, one_mul]
  rw [layerProfileLinearInverse, hD]
  have hp : kappaPrimitiveFromBoundary hsurj (kappaDerivation a g) = g := by
    apply ext
    intro z q
    rw [kappaPrimitiveFromBoundary_apply, integral_kappaDerivation, hg, sub_zero]
  rw [hp, hsg]

/-- Coefficientwise formula for the inverse, with the integral starting at the slow boundary. -/
theorem layerProfileLinearInverse_apply
    (hΓ : ContDiff ℝ ∞ Γ) (hpos : ∀ y, 0 < Γ y)
    (hsurj : Function.Surjective (kappaDerivation a)) (f : SlowProfile a)
    (z : profileDomain a) (q : WaveLattice) :
    layerProfileLinearInverse hΓ hpos hsurj f z q =
      Complex.ofReal (deriv (layerRoot (Γ z.val.2)) z.val.1) *
        ∫ t in a..z.val.1, f.representative (t, z.val.2) q / (layerRoot (Γ z.val.2) t : ℂ) := by
  rw [layerProfileLinearInverse, layerSlope, realZeroMode_mul_apply, kappaPrimitiveFromBoundary_apply,
    deriv_layer_root (hpos z.val.2)]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have hta : a ≤ t := by
    rw [uIcc_of_le z.property.1] at ht
    exact ht.1
  let w : profileDomain a := ⟨(t, z.val.2), hta, mem_univ _⟩
  change (layerRootReciprocal hΓ hpos * f).representative w.val q =
    f.representative w.val q / (root Γ w.val : ℂ)
  rw [representative_apply, representative_apply, layerRootReciprocal, realZeroMode_mul_apply,
    Complex.ofReal_inv, div_eq_inv_mul]

/-- The inverse vanishes at the slow boundary. -/
@[simp] theorem layerProfileLinearInverse_boundary
    (hΓ : ContDiff ℝ ∞ Γ) (hpos : ∀ y, 0 < Γ y)
    (hsurj : Function.Surjective (kappaDerivation a)) (f : SlowProfile a)
    (y : ℝ × ℝ) (q : WaveLattice) :
    layerProfileLinearInverse hΓ hpos hsurj f (boundaryPoint a y) q = 0 := by
  rw [layerProfileLinearInverse_apply]
  change _ * (∫ t in a..a, _) = 0
  rw [intervalIntegral.integral_same, mul_zero]

/-- The normalized inverse maps angular means to angular means. -/
theorem angularMean_layerProfileLinearInverse_of_angularMean_eq
    (hΓ : ContDiff ℝ ∞ Γ) (hpos : ∀ y, 0 < Γ y)
    (hsurj : Function.Surjective (kappaDerivation a)) {f : SlowProfile a}
    (hf : angularMean f = f) :
    angularMean (layerProfileLinearInverse hΓ hpos hsurj f) =
      layerProfileLinearInverse hΓ hpos hsurj f := by
  apply ext
  intro z q
  rw [angularMean_apply]
  by_cases hq : q.1 = 0
  · rw [ite_eq_left hq]
  rw [ite_eq_right hq, layerProfileLinearInverse_apply]
  suffices h : (∫ t in a..z.val.1, f.representative (t, z.val.2) q /
      (layerRoot (Γ z.val.2) t : ℂ)) = 0 by rw [h, mul_zero]
  rw [← intervalIntegral.integral_zero]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le z.property.1] at ht
  let w : profileDomain a := ⟨(t, z.val.2), ht.1, mem_univ _⟩
  have he := congrArg (fun g : SlowProfile a ↦ g w q) hf
  change angularMean f w q = f w q at he
  rw [angularMean_apply, ite_eq_right hq] at he
  change f.representative w.val q / _ = 0
  rw [representative_apply, ← he, zero_div]

end SlowProfile

end

end NLW
