module

public import NLW.Angular.LayerProfileRadial
public import NLW.Angular.LayerProfileNormalize
public import NLW.Angular.LayerUniform
public import Mathlib.Analysis.Complex.Exponential

import all NLW.Angular.LayerProfileNormalize
import all NLW.Angular.LayerRadialDecay
import Mathlib.Tactic.Positivity

/-! # Uniform layer radial primitive bounds on a compact radial interval

Split the primitive into its constant radial trace at zero and the integral from
zero to the evaluation point. The latter preserves the lattice weight.
-/

public section

open Set
open scoped ContDiff

namespace NLW.SlowProfile

variable {a : ℝ}

private theorem profileDomain_zero_subset (ha : a ≤ 0) : profileDomain 0 ⊆ profileDomain a :=
  fun _ hz ↦ ⟨ha.trans hz.1, hz.2⟩

private theorem iteratedFDerivWithin_profileDomain_zero_eq
    {g : ProfilePoint → ℂ} (hg : ContDiffOn ℝ ∞ g (profileDomain a))
    (ha : a ≤ 0) (n : ℕ) (z : profileDomain 0) :
    iteratedFDerivWithin ℝ n g (profileDomain 0) z =
      iteratedFDerivWithin ℝ n g (profileDomain a) z := by
  exact (((hg.ftaylorSeriesWithin (uniqueDiffOn_profile_domain a)).mono
    (profileDomain_zero_subset ha)).eq_iteratedFDerivWithin_of_uniqueDiffOn
    (m := n) (by simp) (uniqueDiffOn_profile_domain 0) z.property).symm

private noncomputable def restrictToNonnegative (f : SlowProfile a) (ha : a ≤ 0) : SlowProfile 0 :=
  ofProfile f.representative (by
    refine LocallyRapidProfile.of_compact_bounds
      (fun q ↦ (f.locallyRapid_representative.contDiffOn q).mono (profileDomain_zero_subset ha)) ?_
    intro K hK hKD n j
    obtain ⟨C, hC, hbound⟩ :=
      f.locallyRapid_representative.bounded_jet hK (hKD.trans (profileDomain_zero_subset ha)) n j
    refine ⟨C, hC, fun z hz q ↦ ?_⟩
    rw [iteratedFDerivWithin_profileDomain_zero_eq
      (f.locallyRapid_representative.contDiffOn q) ha n ⟨z, hKD hz⟩]
    exact hbound z hz q)

private theorem restrictToNonnegative_apply (f : SlowProfile a) (ha : a ≤ 0)
    (z : profileDomain 0) (q : WaveLattice) :
    f.restrictToNonnegative ha z q = f ⟨z, profileDomain_zero_subset ha z.property⟩ q := by
  rw [restrictToNonnegative, ofProfile_apply, ← representative_apply]

private theorem jetSeminorm_restrictToNonnegative (f : SlowProfile a) (ha : a ≤ 0)
    (n j : ℕ) (z : profileDomain 0) :
    (f.restrictToNonnegative ha).jetSeminorm n j z =
      f.jetSeminorm n j ⟨z, profileDomain_zero_subset ha z.property⟩ := by
  rw [jetSeminorm_eq_of_representative (f.restrictToNonnegative ha) f.representative
    (fun w q ↦ by rw [restrictToNonnegative_apply, ← representative_apply])]
  unfold jetSeminorm profileJetSeminorm
  exact tsum_congr fun q ↦ by
    rw [iteratedFDerivWithin_profileDomain_zero_eq
      (f.locallyRapid_representative.contDiffOn q) ha n z]

/-- Constant radial extension is bounded by the same-order joint jet on the
original slice, with the same lattice weight. -/
theorem jetSeminorm_radialSliceExtension_le (u : SlowProfile a) {r₀ : ℝ} (ha : a ≤ r₀)
    (n j : ℕ) (z : profileDomain a) :
    (u.radialSliceExtension ha).jetSeminorm n j z ≤
      u.jetSeminorm n j ⟨(r₀, z.val.2), ⟨ha, mem_univ _⟩⟩ := by
  let w : profileDomain a := ⟨(r₀, z.val.2), ⟨ha, mem_univ _⟩⟩
  unfold jetSeminorm profileJetSeminorm
  refine ((u.radialSliceExtension ha).summable_jetSeminorm n j z).tsum_le_tsum
    (fun q ↦ ?_) (u.summable_jetSeminorm n j w)
  rw [(u.radialSliceExtension ha).iteratedFDerivWithin_representative_eq
    (fun x q ↦ u.representative (radialSliceAffine r₀ x) q)
    (fun x q ↦ by
      rw [radialSliceExtension_apply, radialSliceAffine_apply]
      exact u.representative_apply ⟨(r₀, x.val.2), ⟨ha, mem_univ _⟩⟩ q)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _)
  exact norm_iteratedFDerivWithin_radialSlice_le
    (u.locallyRapid_representative.contDiffOn q) ha z.property n |>.trans_eq (by
      rw [radialSliceAffine_apply])

private theorem restrictToNonnegative_normalizeRadial_primitive (f : SlowProfile a) (ha : a ≤ 0) :
    (f.layerRadialPrimitive.normalizeRadial ha).restrictToNonnegative ha =
      (f.restrictToNonnegative ha).layerRadialPrimitive := by
  apply SlowProfile.ext
  intro z q
  rw [restrictToNonnegative_apply, normalizeRadial_apply_eq_integral,
    kappaDerivation_layerRadialPrimitive, layerRadialPrimitive_apply]
  have hz : 0 ≤ z.val.1 := z.property.1
  refine intervalIntegral.integral_congr (fun t ht ↦ ?_)
  rw [uIcc_of_le hz] at ht
  let w : profileDomain 0 := ⟨(t, z.val.2), ⟨ht.1, mem_univ _⟩⟩
  rw [(f.restrictToNonnegative ha).representative_apply w q, restrictToNonnegative_apply,
    ← representative_apply]

private theorem jetDensity_integral_le_of_nonnegative_bound
    (f : SlowProfile 0) (k j : ℕ) (z : profileDomain 0) {C : ℝ}
    (hf : ∀ w : profileDomain 0, w.val.2 = z.val.2 → w.val.1 ≤ z.val.1 →
      f.jetSeminorm k j w ≤ C) :
    (∫ s in (0 : ℝ)..1, ∑' q, jetDensity f k j q z s) ≤ C := by
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    ((continuousOn_tsum_jetDensity f k j z).intervalIntegrable_of_Icc zero_le_one)
    (intervalIntegrable_const (c := C)) (fun s hs ↦ by
      let w : profileDomain 0 := ⟨segment 0 z s, segment_mem z.property hs⟩
      change f.jetSeminorm k j w ≤ C
      exact hf w rfl (segment_le z.property hs))
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using h

/-- The integral from zero to a nonnegative radius is bounded by the source jets
on that segment, with the same lattice weight. The within derivatives are taken
on the original domain, including at radius zero. -/
theorem jetSeminorm_normalizeRadial_layerRadialPrimitive_le
    (f : SlowProfile a) (ha : a ≤ 0) (n j : ℕ) (z : profileDomain a) (hz : 0 ≤ z.val.1)
    {C : ℝ} (hf : ∀ k ≤ n, ∀ w : profileDomain a, w.val.2 = z.val.2 →
      0 ≤ w.val.1 → w.val.1 ≤ z.val.1 → f.jetSeminorm k j w ≤ C) :
    (f.layerRadialPrimitive.normalizeRadial ha).jetSeminorm n j z ≤ (z.val.1 + n) * C := by
  let x : profileDomain 0 := ⟨z, ⟨hz, mem_univ _⟩⟩
  let g := f.restrictToNonnegative ha
  have hjet (k : ℕ) (hk : k ≤ n) :
      (∫ s in (0 : ℝ)..1, ∑' q, jetDensity g k j q x s) ≤ C := by
    apply jetDensity_integral_le_of_nonnegative_bound
    intro w hwy hwr
    rw [jetSeminorm_restrictToNonnegative]
    exact hf k hk ⟨w, profileDomain_zero_subset ha w.property⟩ hwy w.property.1 hwr
  rw [← jetSeminorm_restrictToNonnegative (f.layerRadialPrimitive.normalizeRadial ha) ha n j x,
    restrictToNonnegative_normalizeRadial_primitive]
  calc
    _ ≤ _ := jetSeminorm_primitive_le g n j x
    _ ≤ z.val.1 * C + (n : ℝ) * C := by
      rw [sub_zero]
      exact add_le_add (mul_le_mul_of_nonneg_left (hjet n le_rfl) hz)
        (mul_le_mul_of_nonneg_left (hjet (n - 1) (Nat.sub_le n 1)) (Nat.cast_nonneg _))
    _ = _ := (add_mul _ _ _).symm

/-- The primitive at a nonnegative radius is controlled by its jet on the zero
slice and a bound for source jets on the intervening segment. -/
theorem jetSeminorm_layerRadialPrimitive_le_of_zero_slice
    (f : SlowProfile a) (ha : a ≤ 0) (n j : ℕ) (z : profileDomain a) (hz : 0 ≤ z.val.1)
    {C : ℝ} (hf : ∀ k ≤ n, ∀ w : profileDomain a, w.val.2 = z.val.2 →
      0 ≤ w.val.1 → w.val.1 ≤ z.val.1 → f.jetSeminorm k j w ≤ C) :
    f.layerRadialPrimitive.jetSeminorm n j z ≤
      f.layerRadialPrimitive.jetSeminorm n j ⟨(0, z.val.2), ⟨ha, mem_univ _⟩⟩ +
        (z.val.1 + n) * C := by
  let u := f.layerRadialPrimitive
  have hsplit : u = u.radialSliceExtension ha + u.normalizeRadial ha := by
    rw [normalizeRadial, add_comm, sub_add_cancel]
  calc
    u.jetSeminorm n j z ≤
        (u.radialSliceExtension ha).jetSeminorm n j z + (u.normalizeRadial ha).jetSeminorm n j z := by
      conv_lhs => rw [hsplit]
      exact jetSeminorm_add_le (u.radialSliceExtension ha) (u.normalizeRadial ha) n j z
    _ ≤ _ := add_le_add (jetSeminorm_radialSliceExtension_le u ha n j z)
      (jetSeminorm_normalizeRadial_layerRadialPrimitive_le f ha n j z hz hf)

/-- Exponential-polynomial decay at nonpositive radii and a uniform bound on
the compact radial interval control the primitive's jet of order n there. Only
the spatial fiber at the evaluation point and source jets through n are used. -/
theorem jetSeminorm_layerRadialPrimitive_le_on_nonnegative
    (f : SlowProfile a) (ha : a ≤ 0) (n j N : ℕ) (z : profileDomain a)
    {R g G B C : ℝ} (hz : z.val.1 ∈ Icc 0 R) (hg : 0 < g) (hgG : g ≤ G)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hleft : ∀ k ≤ n, ∀ w : profileDomain a, w.val.2 = z.val.2 → w.val.1 ≤ 0 →
      f.jetSeminorm k j w ≤ B * (1 + |w.val.1|) ^ N * Real.exp (w.val.1 / g))
    (hright : ∀ k ≤ n, ∀ w : profileDomain a, w.val.2 = z.val.2 → w.val.1 ∈ Icc 0 R →
      f.jetSeminorm k j w ≤ C) :
    f.layerRadialPrimitive.jetSeminorm n j z ≤
      (2 * G + n) * B * ((2 * G) ^ N * (N.factorial : ℝ) * Real.exp (1 / (2 * G))) +
        (R + n) * C := by
  let x : profileDomain a := ⟨(0, z.val.2), ⟨ha, mem_univ _⟩⟩
  have hzero := f.jetSeminorm_layerRadialPrimitive_le_exp_poly n j N x
    (show x.val.1 ≤ 0 from le_rfl) hg hgG hB (fun k hk w hw hr ↦
      hleft k (hk.elim (fun h ↦ h.le) (fun h ↦ h ▸ Nat.sub_le n 1)) w hw hr)
  change _ ≤ _ * (1 + |(0 : ℝ)|) ^ N * Real.exp (0 / g) at hzero
  simp only [abs_zero, add_zero, one_pow, mul_one, zero_div, Real.exp_zero] at hzero
  exact (f.jetSeminorm_layerRadialPrimitive_le_of_zero_slice ha n j z hz.1
    (fun k hk w hw hwr hwz ↦ hright k hk w hw ⟨hwr, hwz.trans hz.2⟩)).trans
    (add_le_add hzero (mul_le_mul_of_nonneg_right (add_le_add_left hz.2 _) hC))

/-- A family with a uniform inward exponential-polynomial bound and uniform
source jets on a fixed compact radial interval has uniformly bounded primitive
jets there. The constant works through the requested order for all left endpoints. -/
theorem LayerUniformBound.layerRadialPrimitive_on_nonnegative
    {ι : Type} {a : ι → ℝ} {Γ : ι → ℝ × ℝ → ℝ} {f : ∀ i, SlowProfile (a i)}
    (hf : LayerUniformBound a (fun i x ↦ Real.exp (x.1 / Γ i x.2)) f)
    (ha : ∀ i, a i ≤ 0) {R G : ℝ} (hR : 0 ≤ R) (hG : 0 < G)
    (hΓ : ∀ i y, 0 < Γ i y ∧ Γ i y ≤ G) (n j : ℕ)
    (hright : ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ n, ∀ i (z : profileDomain (a i)),
      z.val.1 ∈ Icc 0 R → (f i).jetSeminorm k j z ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k ≤ n, ∀ i (z : profileDomain (a i)),
      z.val.1 ∈ Icc 0 R → (f i).layerRadialPrimitive.jetSeminorm k j z ≤ D := by
  obtain ⟨B, hB, N, hleft⟩ := hf.uniform (fun _ _ _ ↦ (Real.exp_pos _).le) n j
  obtain ⟨C, hC, hright⟩ := hright
  let T := (2 * G) ^ N * (N.factorial : ℝ) * Real.exp (1 / (2 * G))
  have hT : 0 ≤ T := by dsimp [T]; positivity
  refine ⟨(2 * G + n) * B * T + (R + n) * C, by positivity, fun k hk i z hz ↦ ?_⟩
  have hk' : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
  have hb := (f i).jetSeminorm_layerRadialPrimitive_le_on_nonnegative (ha i) k j N z
    hz (hΓ i z.val.2).1 (hΓ i z.val.2).2 hB hC
    (fun m hm w hw hwr ↦ by rw [← hw]; exact hleft m (hm.trans hk) i w hwr)
    (fun m hm w _ hwr ↦ hright m (hm.trans hk) i w hwr)
  exact hb.trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add_right hk' _) hB) hT)
    (mul_le_mul_of_nonneg_right (add_le_add_right hk' _) hC))

end NLW.SlowProfile
