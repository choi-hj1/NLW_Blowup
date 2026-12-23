module

public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.NormNum

/-! # Seeley extension on a product half-space

A cutoff in the normal variable makes the reflection formula locally summable
in every derivative order. The moments match the multilinear jets on the
boundary, while the formula preserves tangential translations.
-/

public section

open Filter Set Function
open scoped BigOperators ContDiff Topology

namespace NLW

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private abbrev rightHalf (E : Type*) : Set (ℝ × E) := Ici 0 ×ˢ univ
private abbrev leftHalf (E : Type*) : Set (ℝ × E) := Iic 0 ×ˢ univ
private abbrev openLeftHalf (E : Type*) : Set (ℝ × E) := Iio 0 ×ˢ univ

private theorem rightHalf_uniqueDiff : UniqueDiffOn ℝ (rightHalf E) :=
  (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ

private theorem leftHalf_uniqueDiff : UniqueDiffOn ℝ (leftHalf E) :=
  (uniqueDiffOn_Iic 0).prod uniqueDiffOn_univ

private def seeleyBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def localizeNormal (f : ℝ × E → F) (x : ℝ × E) : F :=
  seeleyBump x.1 • f x

private theorem contDiffOn_localizeNormal {f : ℝ × E → F}
    (hf : ContDiffOn ℝ ∞ f (rightHalf E)) :
    ContDiffOn ℝ ∞ (localizeNormal f) (rightHalf E) :=
  (seeleyBump.contDiff.comp contDiff_fst).contDiffOn.smul hf

private theorem iteratedFDerivWithin_localizeNormal_zero {f : ℝ × E → F}
    {x : ℝ × E} (hx : 1 < x.1) (m : ℕ) :
    iteratedFDerivWithin ℝ m (localizeNormal f) (rightHalf E) x = 0 := by
  have he : localizeNormal f =ᶠ[𝓝 x] (fun _ ↦ (0 : F)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hx] with y hy
    have hzero : seeleyBump y.1 = 0 := seeleyBump.zero_of_le_dist (by
      change 1 ≤ dist y.1 0
      rw [Real.dist_eq, sub_zero, abs_of_pos (zero_lt_one.trans hy)]
      exact hy.le)
    simp only [localizeNormal, hzero, zero_smul]
  rw [(he.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq
    (he.eq_of_nhds) m, iteratedFDerivWithin_fun_zero]

private theorem iteratedFDerivWithin_localizeNormal_boundary (f : ℝ × E → F)
    {x : ℝ × E} (hx : x.1 = 0) (m : ℕ) :
    iteratedFDerivWithin ℝ m (localizeNormal f) (rightHalf E) x =
      iteratedFDerivWithin ℝ m f (rightHalf E) x := by
  have hfst := continuous_fst.continuousAt (x := x)
  rw [ContinuousAt, hx] at hfst
  have he : localizeNormal f =ᶠ[𝓝 x] f := by
    filter_upwards [seeleyBump.eventuallyEq_one.comp_tendsto hfst] with y hy
    change seeleyBump y.1 = 1 at hy
    simp only [localizeNormal, hy, one_smul]
  exact (he.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq he.eq_of_nhds m

private theorem locally_bounded_localized_jet {f : ℝ × E → F}
    (hf : ContDiffOn ℝ ∞ f (rightHalf E)) (m : ℕ) (y : E) :
    ∃ V ∈ 𝓝 y, ∃ B : ℝ, 0 ≤ B ∧
      ∀ x ∈ rightHalf E, x.2 ∈ V →
        ‖iteratedFDerivWithin ℝ m (localizeNormal f) (rightHalf E) x‖ ≤ B := by
  let g := fun x : ℝ × E ↦ ‖iteratedFDerivWithin ℝ m (localizeNormal f) (rightHalf E) x‖
  have hg : ContinuousOn g (rightHalf E) :=
    ((contDiffOn_localizeNormal hf).continuousOn_iteratedFDerivWithin (by simp)
      rightHalf_uniqueDiff).norm
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ {y}) := isCompact_Icc.prod isCompact_singleton
  have hsub : Icc (0 : ℝ) 1 ×ˢ {y} ⊆ rightHalf E :=
    prod_mono (fun _ h ↦ h.1) (subset_univ _)
  obtain ⟨B, hB⟩ := (hK.image_of_continuousOn (hg.mono hsub)).bddAbove
  let D := {x | g x < max 0 B + 1}
  have hD : D ∈ 𝓝ˢ[Icc (0 : ℝ) 1 ×ˢ (univ : Set E)] (Icc (0 : ℝ) 1 ×ˢ {y}) := by
    rw [mem_nhdsSetWithin_iff_forall]
    intro x hx
    have hlt : g x < max 0 B + 1 :=
      (hB (mem_image_of_mem g hx)).trans_lt
        ((le_max_right 0 B).trans_lt (lt_add_of_pos_right _ zero_lt_one))
    exact ((hg x (hsub hx)).mono (prod_mono (fun _ (h : _ ∈ Icc (0 : ℝ) 1) ↦ h.1) Subset.rfl)).preimage_mem_nhdsWithin
      (Iio_mem_nhds hlt)
  obtain ⟨V, hV, hVD⟩ :=
    generalized_tube_lemma_right (s := Icc (0 : ℝ) 1) isCompact_Icc isCompact_singleton hD
  refine ⟨V, by simpa using hV, max 0 B + 1,
    add_nonneg (le_max_left _ _) zero_le_one, ?_⟩
  intro x hx hxV
  by_cases h : x.1 ≤ 1
  · exact le_of_lt (hVD ⟨⟨hx.1, h⟩, hxV⟩)
  · rw [iteratedFDerivWithin_localizeNormal_zero (lt_of_not_ge h), norm_zero]
    exact add_nonneg (le_max_left _ _) zero_le_one

private def reflectNormal (j : ℕ) : (ℝ × E) →L[ℝ] (ℝ × E) :=
  ((-(2 : ℝ)^j) • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ E)

private theorem reflectNormal_apply (j : ℕ) (x : ℝ × E) :
    reflectNormal j x = ((-(2 : ℝ)^j) * x.1, x.2) := rfl

private theorem reflectNormal_preimage (j : ℕ) :
    (reflectNormal j (E := E)) ⁻¹' rightHalf E = leftHalf E := by
  ext x
  simp only [mem_preimage, reflectNormal_apply, rightHalf, leftHalf, mem_prod, mem_univ, and_true,
    mem_Iic, mem_Ici, neg_mul, neg_nonneg]
  exact smul_nonpos_iff_nonpos_of_pos_left (show 0 < (2 : ℝ)^j from pow_pos (by norm_num) j)

private theorem norm_reflectNormal_le (j : ℕ) : ‖reflectNormal j (E := E)‖ ≤ (2 : ℝ)^j := by
  have h : 1 ≤ (2 : ℝ)^j := one_le_pow₀ (by norm_num)
  refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans h) fun x ↦ ?_
  rw [reflectNormal_apply, norm_prod_le_iff, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg (zero_le_one.trans h)]
  exact ⟨mul_le_mul_of_nonneg_left (norm_fst_le x) (zero_le_one.trans h),
    (norm_snd_le x).trans (le_mul_of_one_le_left (norm_nonneg x) h)⟩

private def reflectedTerm (c : ℕ → ℝ) (f : ℝ × E → F) (j : ℕ) (x : ℝ × E) : F :=
  c j • localizeNormal f (reflectNormal j x)

private theorem contDiffOn_reflectedTerm (c : ℕ → ℝ) {f : ℝ × E → F}
    (hf : ContDiffOn ℝ ∞ f (rightHalf E)) (j : ℕ) :
    ContDiffOn ℝ ∞ (reflectedTerm c f j) (leftHalf E) := by
  have h := (contDiffOn_localizeNormal hf).comp_continuousLinearMap (reflectNormal j)
  rw [reflectNormal_preimage] at h
  exact h.const_smul (c j)

private theorem jet_reflectedTerm (c : ℕ → ℝ) {f : ℝ × E → F}
    (hf : ContDiffOn ℝ ∞ f (rightHalf E)) (j m : ℕ) {x : ℝ × E} (hx : x ∈ leftHalf E) :
    iteratedFDerivWithin ℝ m (reflectedTerm c f j) (leftHalf E) x =
      c j • (iteratedFDerivWithin ℝ m (localizeNormal f) (rightHalf E) (reflectNormal j x)
        ).compContinuousLinearMap (fun _ ↦ reflectNormal j) := by
  have hp : x ∈ (reflectNormal j (E := E)) ⁻¹' rightHalf E := by rwa [reflectNormal_preimage]
  have hu : UniqueDiffOn ℝ ((reflectNormal j (E := E)) ⁻¹' rightHalf E) := by
    rw [reflectNormal_preimage]
    exact leftHalf_uniqueDiff
  have h := (reflectNormal j).iteratedFDerivWithin_comp_right
    (contDiffOn_localizeNormal hf) rightHalf_uniqueDiff hu hp (i := m) (by simp)
  rw [reflectNormal_preimage] at h
  have hs : ContDiffOn ℝ ∞ (localizeNormal f ∘ reflectNormal j) (leftHalf E) := by
    rw [← reflectNormal_preimage j]
    exact (contDiffOn_localizeNormal hf).comp_continuousLinearMap _
  ext v
  change iteratedFDerivWithin ℝ m (c j • (localizeNormal f ∘ reflectNormal j))
      (leftHalf E) x v = _
  rw [iteratedFDerivWithin_const_smul_apply ((hs x hx).of_le (by simp))
    leftHalf_uniqueDiff hx, h, smul_apply]



private theorem locally_summable_reflected_jet (c : ℕ → ℝ) {f : ℝ × E → F}
    (hf : ContDiffOn ℝ ∞ f (rightHalf E))
    (hc : ∀ m : ℕ, Summable (fun j ↦ |c j| * (2 : ℝ)^(j*m))) (m : ℕ) (x : ℝ × E) :
    ∃ V ∈ 𝓝[leftHalf E] x, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ j y, y ∈ V → ‖iteratedFDerivWithin ℝ m (reflectedTerm c f j) (leftHalf E) y‖ ≤ u j := by
  obtain ⟨V, hV, B, hB, hbound⟩ := locally_bounded_localized_jet hf m x.2
  refine ⟨leftHalf E ∩ Prod.snd ⁻¹' V,
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt hV)),
    (fun j ↦ B * (|c j| * (2 : ℝ)^(j*m))), (hc m).mul_left B, ?_⟩
  intro j y hy
  rw [jet_reflectedTerm c hf j m hy.1, norm_smul, Real.norm_eq_abs]
  have hmap : reflectNormal j y ∈ rightHalf E := by
    change y ∈ (reflectNormal j (E := E)) ⁻¹' rightHalf E
    rw [reflectNormal_preimage]
    exact hy.1
  have hprod : (∏ _ : Fin m, ‖reflectNormal j (E := E)‖) ≤ (2 : ℝ)^(j*m) := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_reflectNormal_le j) _
  calc
    _ ≤ |c j| *
        (‖iteratedFDerivWithin ℝ m (localizeNormal f) (rightHalf E) (reflectNormal j y)‖ *
          ∏ _ : Fin m, ‖reflectNormal j (E := E)‖) :=
      mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
        (abs_nonneg _)
    _ ≤ |c j| * (B * (2 : ℝ)^(j*m)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (hbound _ hmap hy.2) hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hB)
        (abs_nonneg _)
    _ = _ := by rw [← mul_assoc, mul_comm |c j| B, mul_assoc]

variable [CompleteSpace F]

private theorem reflected_taylor_series (c : ℕ → ℝ) {f : ℝ × E → F}
    (hf : ContDiffOn ℝ ∞ f (rightHalf E))
    (hc : ∀ m : ℕ, Summable (fun j ↦ |c j| * (2 : ℝ)^(j*m))) :
    HasFTaylorSeriesUpToOn ∞ (fun x ↦ ∑' j, reflectedTerm c f j x)
      (fun x m ↦ ∑' j, iteratedFDerivWithin ℝ m (reflectedTerm c f j) (leftHalf E) x) (leftHalf E) := by
  let P := fun m j x ↦ iteratedFDerivWithin ℝ m (reflectedTerm c f j) (leftHalf E) x
  let S := fun m x ↦ ∑' j, P m j x
  have hloc := locally_summable_reflected_jet c hf hc
  have hsum (m : ℕ) {x : ℝ × E} (hx : x ∈ leftHalf E) : Summable (fun j ↦ P m j x) := by
    obtain ⟨V, hV, u, hu, hbound⟩ := hloc m x
    exact Summable.of_norm_bounded hu (fun j ↦ hbound j x (mem_of_mem_nhdsWithin hx hV))
  have hunif (m : ℕ) :
      TendstoLocallyUniformlyOn (fun t : Finset ℕ ↦ fun x ↦ ∑ j ∈ t, P m j x)
        (S m) atTop (leftHalf E) := by
    apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
    intro x _
    obtain ⟨V, hV, u, hu, hbound⟩ := hloc m x
    exact ⟨V, hV, tendstoUniformlyOn_tsum hu hbound⟩
  have hcont (m : ℕ) : ContinuousOn (S m) (leftHalf E) := by
    apply (hunif m).continuousOn
    exact Frequently.of_forall fun t ↦ continuousOn_finsetSum _ fun j _ ↦
      (contDiffOn_reflectedTerm c hf j).continuousOn_iteratedFDerivWithin (by simp) leftHalf_uniqueDiff
  have hclosed : closure (openLeftHalf E) = leftHalf E := by
    simp only [openLeftHalf, closure_prod_eq, closure_Iio, closure_univ, leftHalf]
  have hopen : IsOpen (openLeftHalf E) := isOpen_Iio.prod isOpen_univ
  have hsub : openLeftHalf E ⊆ leftHalf E := prod_mono Iio_subset_Iic_self Subset.rfl
  refine ⟨?_, ?_, fun m _ ↦ hcont m⟩
  · intro x hx
    let v : Fin 0 → ℝ × E := fun _ ↦ 0
    change (ContinuousMultilinearMap.apply ℝ _ F v) (∑' j, P 0 j x) = _
    rw [ContinuousLinearMap.map_tsum _ (hsum 0 hx)]
    exact tsum_congr fun _ ↦ rfl
  · intro m _ x hx
    let C := (continuousMultilinearCurryLeftEquiv ℝ
      (Ei := fun _ : Fin (m + 1) ↦ ℝ × E) (G := F)).toContinuousLinearEquiv.toContinuousLinearMap
    have hAt (y : ℝ × E) (hy : y ∈ openLeftHalf E) :
        HasFDerivAt (S m) (C (S (m + 1) y)) y := by
      refine hasFDerivAt_of_tendstoLocallyUniformlyOn (s := openLeftHalf E) (l := atTop)
        (g := S m) (g' := fun z ↦ C (S (m+1) z))
        (f := fun t : Finset ℕ ↦ fun z ↦ ∑ j ∈ t, P m j z)
        (f' := fun t z ↦ C (∑ j ∈ t, P (m+1) j z)) hopen ?_ ?_ ?_ hy
      · exact C.uniformContinuous.comp_tendstoLocallyUniformlyOn ((hunif (m+1)).mono hsub)
      · intro t z hz
        rw [map_sum]
        apply HasFDerivAt.fun_sum
        intro j _
        exact (((contDiffOn_reflectedTerm c hf j).ftaylorSeriesWithin leftHalf_uniqueDiff
          ).fderivWithin m (by simp) z (hsub hz)).hasFDerivAt
          (mem_of_superset (hopen.mem_nhds hz) hsub)
      · exact fun z hz ↦ (hsum m (hsub hz)).hasSum
    change HasFDerivWithinAt (S m) (C (S (m + 1) x)) (leftHalf E) x
    rw [← hclosed]
    apply hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy ↦ (hAt y hy).differentiableAt.differentiableWithinAt)
      ((convex_Iio (𝕜 := ℝ) 0).prod convex_univ) hopen
    · rw [hclosed]
      exact fun y hy ↦ (hcont m y hy).mono hsub
    · have ht := (C.continuous.continuousAt.comp_continuousWithinAt
          (hcont (m+1) x hx)).mono hsub
      apply ht.tendsto.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hAt y hy).fderiv.symm

omit [CompleteSpace F] in
private theorem hasSum_reflected_multilinear (c : ℕ → ℝ)
    (hc : ∀ m : ℕ, HasSum (fun j : ℕ ↦ c j * (-(2 : ℝ)^j)^m) 1)
    {m : ℕ} (A : (ℝ × E) [×m]→L[ℝ] F) (v : Fin m → ℝ × E) :
    HasSum (fun j ↦ c j • A (fun i ↦ reflectNormal j (v i))) (A v) := by
  classical
  let n : Fin m → ℝ × E := fun i ↦ ((v i).1, 0)
  let t : Fin m → ℝ × E := fun i ↦ (0, (v i).2)
  have hdecomp (b : ℝ) : (fun i ↦ (b * (v i).1, (v i).2)) = b • n + t := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Prod.smul_mk, smul_zero, Prod.mk_add_mk,
      smul_eq_mul, add_zero, zero_add, n, t]
  have hA (b : ℝ) (s : Finset (Fin m)) :
      A (s.piecewise (b • n) t) = b ^ s.card • A (s.piecewise n t) := by
    have he : s.piecewise (b • n) t =
        s.piecewise (fun i ↦ b • (s.piecewise n t) i) (s.piecewise n t) := by
      funext i
      by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
    rw [he]
    change A.toMultilinearMap _ = _ • A.toMultilinearMap _
    rw [A.toMultilinearMap.map_piecewise_smul]
    simp
  have hV : A v = ∑ s : Finset (Fin m), A (s.piecewise n t) := by
    have hv : v = n + t := by
      simpa only [one_mul, one_smul] using hdecomp 1
    conv_lhs => rw [hv]
    exact A.toMultilinearMap.map_add_univ n t
  rw [hV]
  have H (s : Finset (Fin m)) :
      HasSum (fun j ↦ (c j * (-(2 : ℝ)^j)^s.card) • A (s.piecewise n t)) (A (s.piecewise n t)) := by
    simpa only [one_smul] using (hc s.card).smul_const (A (s.piecewise n t))
  refine (hasSum_sum (s := Finset.univ) fun s _ ↦ H s).congr_fun ?_
  intro j
  symm
  change (∑ s : Finset (Fin m), (c j * (-(2 : ℝ)^j)^s.card) • A (s.piecewise n t)) =
    c j • A (fun i ↦ reflectNormal j (v i))
  simp only [reflectNormal_apply, hdecomp]
  change _ = c j • A.toMultilinearMap ((-(2 : ℝ)^j) • n + t)
  rw [A.toMultilinearMap.map_add_univ, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s _
  change _ = c j • A (s.piecewise ((-(2 : ℝ)^j) • n) t)
  rw [hA, mul_smul]

private theorem reflected_boundary_jet (c : ℕ → ℝ) {f : ℝ × E → F}
    (hf : ContDiffOn ℝ ∞ f (rightHalf E))
    (hc : ∀ m : ℕ, HasSum (fun j : ℕ ↦ c j * (-(2 : ℝ)^j)^m) 1 ∧
      Summable (fun j ↦ |c j| * (2 : ℝ)^(j*m)))
    (m : ℕ) {x : ℝ × E} (hx : x.1 = 0) :
    (∑' j, iteratedFDerivWithin ℝ m (reflectedTerm c f j) (leftHalf E) x) =
      iteratedFDerivWithin ℝ m f (rightHalf E) x := by
  have hxL : x ∈ leftHalf E := ⟨hx.le, mem_univ _⟩
  obtain ⟨V, hV, u, hu, hbound⟩ := locally_summable_reflected_jet c hf (fun k ↦ (hc k).2) m x
  have hs := Summable.of_norm_bounded hu (fun j ↦ hbound j x (mem_of_mem_nhdsWithin hxL hV))
  ext v
  have he (j : ℕ) : reflectNormal j x = x := by
    rw [reflectNormal_apply, hx, mul_zero]
    exact Prod.ext hx.symm rfl
  have hsum := hasSum_reflected_multilinear c (fun k ↦ (hc k).1)
    (iteratedFDerivWithin ℝ m f (rightHalf E) x) v
  have happ := (ContinuousMultilinearMap.apply ℝ _ F v).hasSum hs.hasSum
  apply (happ.congr_fun ?_).unique hsum
  intro j
  simp only [ContinuousMultilinearMap.apply_apply, jet_reflectedTerm c hf _ _ hxL, he,
    iteratedFDerivWithin_localizeNormal_boundary f hx, smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]

private theorem contDiff_centered_extension (c : ℕ → ℝ) {f : ℝ × E → F}
    (hf : ContDiffOn ℝ ∞ f (rightHalf E))
    (hc : ∀ m : ℕ, HasSum (fun j : ℕ ↦ c j * (-(2 : ℝ)^j)^m) 1 ∧
      Summable (fun j ↦ |c j| * (2 : ℝ)^(j*m))) :
    ContDiff ℝ ∞ (fun x ↦ if 0 ≤ x.1 then f x else ∑' j, reflectedTerm c f j x) := by
  let g := fun x ↦ ∑' j, reflectedTerm c f j x
  let R := ftaylorSeriesWithin ℝ f (rightHalf E)
  let L : (ℝ × E) → FormalMultilinearSeries ℝ (ℝ × E) F :=
    fun x m ↦ ∑' j, iteratedFDerivWithin ℝ m (reflectedTerm c f j) (leftHalf E) x
  let p := fun x ↦ if 0 ≤ x.1 then R x else L x
  let G := fun x ↦ if 0 ≤ x.1 then f x else g x
  have hr : HasFTaylorSeriesUpToOn ∞ f R (rightHalf E) :=
    hf.ftaylorSeriesWithin rightHalf_uniqueDiff
  have hl : HasFTaylorSeriesUpToOn ∞ g L (leftHalf E) :=
    reflected_taylor_series c hf (fun m ↦ (hc m).2)
  have hb (x : ℝ × E) (hx : x.1 = 0) (m : ℕ) : L x m = R x m :=
    reflected_boundary_jet c hf hc m hx
  have hg (x : ℝ × E) (hx : x.1 = 0) : g x = f x := by
    rw [← hl.zero_eq x ⟨hx.le, mem_univ _⟩,
      ← hr.zero_eq x ⟨hx.ge, mem_univ _⟩, hb x hx 0]
  have hr' : HasFTaylorSeriesUpToOn ∞ G p (rightHalf E) :=
    (hr.congr fun x hx ↦ ite_eq_left (show 0 ≤ x.1 from hx.1)).congr_series (fun m _ x hx ↦ by
      change R x m = (if 0 ≤ x.1 then R x else L x) m
      rw [ite_eq_left (show 0 ≤ x.1 from hx.1)])
  have hl' : HasFTaylorSeriesUpToOn ∞ G p (leftHalf E) := by
    refine (hl.congr fun x hx ↦ ?_).congr_series (fun m _ x hx ↦ ?_)
    · change (if 0 ≤ x.1 then f x else g x) = g x
      split_ifs with h
      · exact (hg x (le_antisymm hx.1 h)).symm
      · rfl
    · change L x m = (if 0 ≤ x.1 then R x else L x) m
      split_ifs with h
      · exact hb x (le_antisymm hx.1 h) m
      · rfl
  have hcover : rightHalf E ∪ leftHalf E = univ := by
    ext x
    simp only [mem_union, mem_univ, iff_true]
    exact (le_total 0 x.1).imp (fun h ↦ ⟨h, mem_univ _⟩) (fun h ↦ ⟨h, mem_univ _⟩)
  have hR : IsClosed (rightHalf E) := isClosed_Ici.prod isClosed_univ
  have hL : IsClosed (leftHalf E) := isClosed_Iic.prod isClosed_univ
  have H : HasFTaylorSeriesUpToOn ∞ G p (rightHalf E ∪ leftHalf E) := by
    refine ⟨fun x hx ↦ hx.elim (hr'.zero_eq x) (hl'.zero_eq x), ?_, fun m hm ↦
      (continuousOn_union_iff_of_isClosed hR hL).2 ⟨hr'.cont m hm, hl'.cont m hm⟩⟩
    intro m hm x _
    have hdR : HasFDerivWithinAt (p · m) (p x m.succ).curryLeft (rightHalf E) x := by
      by_cases h : x ∈ rightHalf E
      · exact hr'.fderivWithin m hm x h
      · exact HasFDerivWithinAt.of_notMem_closure (by rwa [hR.closure_eq])
    have hdL : HasFDerivWithinAt (p · m) (p x m.succ).curryLeft (leftHalf E) x := by
      by_cases h : x ∈ leftHalf E
      · exact hl'.fderivWithin m hm x h
      · exact HasFDerivWithinAt.of_notMem_closure (by rwa [hL.closure_eq])
    exact hdR.union hdL
  rw [hcover] at H
  exact contDiffOn_univ.mp H.contDiffOn

/-- Seeley extension from a closed normal half-space. The extension is smooth on the entire
product, agrees with the original data and their within-set jets on the half-space, and
preserves every tangential translation period of the data. -/
theorem exists_contDiff_seeley_extension (c : ℕ → ℝ)
    (hc : ∀ m : ℕ, HasSum (fun j : ℕ ↦ c j * (-(2 : ℝ)^j)^m) 1 ∧
      Summable (fun j ↦ |c j| * (2 : ℝ)^(j*m)))
    (a : ℝ) {f : ℝ × E → F}
    (hf : ContDiffOn ℝ ∞ f (Ici a ×ˢ univ)) :
    ∃ g : ℝ × E → F, ContDiff ℝ ∞ g ∧ EqOn g f (Ici a ×ˢ univ) ∧
      (∀ m : ℕ, EqOn (iteratedFDeriv ℝ m g)
        (iteratedFDerivWithin ℝ m f (Ici a ×ˢ univ)) (Ici a ×ˢ univ)) ∧
      ∀ v : E, (∀ x : ℝ × E, a ≤ x.1 → f (x.1, x.2 + v) = f x) →
        ∀ x : ℝ × E, g (x.1, x.2 + v) = g x := by
  let h := fun x : ℝ × E ↦ f (x + (a, 0))
  have hmaps : MapsTo (fun x : ℝ × E ↦ x + (a, 0)) (rightHalf E) (Ici a ×ˢ univ) :=
    fun x hx ↦ ⟨le_add_of_nonneg_left hx.1, mem_univ _⟩
  have hh : ContDiffOn ℝ ∞ h (rightHalf E) :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn hmaps
  let G := fun x : ℝ × E ↦ if 0 ≤ x.1 then h x else ∑' j, reflectedTerm c h j x
  let g := fun x : ℝ × E ↦ G (x - (a, 0))
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_centered_extension c hh hc).comp (contDiff_id.sub contDiff_const)
  have he : EqOn g f (Ici a ×ˢ univ) := by
    intro x hx
    change (if 0 ≤ x.1 - a then h (x - (a, 0)) else _) = f x
    rw [ite_eq_left (sub_nonneg.mpr hx.1)]
    simp only [h, sub_add_cancel]
  refine ⟨g, hg, he, ?_, ?_⟩
  · intro m x hx
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv
      ((uniqueDiffOn_Ici a).prod uniqueDiffOn_univ) (hg.of_le (by simp)).contDiffAt hx]
    exact iteratedFDerivWithin_congr he hx m
  · intro v hv x
    change G (x.1 - a, x.2 + v - 0) = G (x.1 - a, x.2 - 0)
    simp only [sub_zero, G]
    split_ifs with hx
    · change f (x.1 - a + a, x.2 + v + 0) = f (x.1 - a + a, x.2 + 0)
      simp only [sub_add_cancel, add_zero]
      exact hv x (sub_nonneg.mp hx)
    · apply tsum_congr
      intro j
      simp only [reflectedTerm, reflectNormal_apply, localizeNormal, h, Prod.mk_add_mk, add_zero]
      congr 2
      apply hv ((-(2 : ℝ)^j) * (x.1 - a) + a, x.2)
      exact le_add_of_nonneg_left
        (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (pow_nonneg (by norm_num) _))
          (le_of_not_ge hx))

end

end NLW
