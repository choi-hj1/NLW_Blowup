module

public import NLW.Scalar.TrialReflection
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.Ring

/-!
# Finite reflection on a product halfspace

The scalar reflection weights also reproduce every Fréchet jet at the boundary of
a product halfspace. The reflection scales the first coordinate and fixes the second.
-/

public section

noncomputable section

open Set
open scoped BigOperators ContDiff

namespace NLW

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The closed right halfspace of the product, with time as the first coordinate. -/
@[expose] def trialReflectionHalfspace (E : Type*) (a : ℝ) : Set (ℝ × E) :=
  Ici a ×ˢ univ

private def leftHalfspace (E : Type*) (a : ℝ) : Set (ℝ × E) :=
  Iic a ×ˢ univ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem mem_right {a : ℝ} {x : ℝ × E} :
    x ∈ trialReflectionHalfspace E a ↔ a ≤ x.1 :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, mem_univ _⟩⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem mem_left {a : ℝ} {x : ℝ × E} :
    x ∈ leftHalfspace E a ↔ x.1 ≤ a :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, mem_univ _⟩⟩

private theorem uniqueDiffOn_right (a : ℝ) :
    UniqueDiffOn ℝ (trialReflectionHalfspace E a) :=
  (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ

private theorem uniqueDiffOn_left (a : ℝ) :
    UniqueDiffOn ℝ (leftHalfspace E a) :=
  (uniqueDiffOn_Iic a).prod uniqueDiffOn_univ

/-- The linear part of the product reflection at one of the scalar nodes. -/
@[expose] def trialReflectionProdLinear (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (i : Fin (k + 1)) : (ℝ × E) →L[ℝ] (ℝ × E) :=
  (trialReflectionNode i • ContinuousLinearMap.fst ℝ ℝ E).prod
    (ContinuousLinearMap.snd ℝ ℝ E)

/-- The product reflection scales the time component of a direction and fixes its other component. -/
theorem trialReflectionProdLinear_apply {k : ℕ} (i : Fin (k + 1)) (x : ℝ × E) :
    trialReflectionProdLinear E i x = (trialReflectionNode i * x.1, x.2) := rfl

private def reflectionAffine {k : ℕ} (a : ℝ) (i : Fin (k + 1)) :
    (ℝ × E) →ᴬ[ℝ] (ℝ × E) :=
  (trialReflectionProdLinear E i).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (ℝ × E) (a - trialReflectionNode i * a, 0)

private theorem reflectionAffine_apply {k : ℕ} (a : ℝ) (i : Fin (k + 1)) (x : ℝ × E) :
    reflectionAffine a i x = (trialReflectionTime a i x.1, x.2) := by
  rw [reflectionAffine, ContinuousAffineMap.add_apply, ContinuousAffineMap.coe_const,
    ContinuousLinearMap.coe_toContinuousAffineMap, trialReflectionProdLinear_apply]
  apply Prod.ext
  · change trialReflectionNode i * x.1 + (a - trialReflectionNode i * a) =
      a + trialReflectionNode i * (x.1 - a)
    ring
  · exact add_zero x.2

private theorem reflectionAffine_contLinear {k : ℕ} (a : ℝ) (i : Fin (k + 1)) :
    (reflectionAffine (E := E) a i).contLinear = trialReflectionProdLinear E i := by
  simp [reflectionAffine]

private theorem reflectionAffine_preimage {k : ℕ} (a : ℝ) (i : Fin (k + 1)) :
    reflectionAffine a i ⁻¹' trialReflectionHalfspace E a = leftHalfspace E a := by
  ext x
  simp only [mem_preimage, reflectionAffine_apply, mem_right, mem_left]
  constructor
  · intro h
    have hn : trialReflectionNode i < 0 := by
      unfold trialReflectionNode
      exact neg_neg_of_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
    change a ≤ a + trialReflectionNode i * (x.1 - a) at h
    have hmul := nonneg_of_le_add_right h
    by_contra! hlt
    exact (mul_neg_of_neg_of_pos hn (sub_pos.mpr hlt)).not_ge hmul
  · exact trialReflectionTime_mem_Ici i

/-- The scalar moments reproduce a whole multilinear map after scaling all its time slots. -/
theorem sum_trialReflectionWeight_smul_comp_prodLinear {k j : ℕ} (hj : j ≤ k)
    (A : (ℝ × E) [×j]→L[ℝ] F) :
    (∑ i : Fin (k + 1), trialReflectionWeight i •
      A.compContinuousLinearMap (fun _ ↦ trialReflectionProdLinear E i)) = A := by
  classical
  ext v
  let time : Fin j → ℝ × E := fun l ↦ ((v l).1, 0)
  let space : Fin j → ℝ × E := fun l ↦ (0, (v l).2)
  have hsplit (c : ℝ) : A (c • time + space) =
      ∑ s : Finset (Fin j), c ^ s.card • A (s.piecewise time space) := by
    rw [A.map_add_univ]
    apply Finset.sum_congr rfl
    intro s _
    have hs : s.piecewise (c • time) space =
        s.piecewise (fun l ↦ c • s.piecewise time space l) (s.piecewise time space) := by
      ext l <;> by_cases hl : l ∈ s <;> simp [Finset.piecewise, hl]
    rw [hs, A.map_piecewise_smul, Finset.prod_const]
  have hv (i : Fin (k + 1)) :
      (fun l ↦ trialReflectionProdLinear E i (v l)) =
        trialReflectionNode i • time + space := by
    funext l
    rw [trialReflectionProdLinear_apply]
    apply Prod.ext <;> simp [time, space]
  have hv' : v = (1 : ℝ) • time + space := by
    funext l
    apply Prod.ext <;> simp [time, space]
  simp only [sum_apply, smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, hv, hsplit, Finset.smul_sum]
  rw [Finset.sum_comm, hv', hsplit]
  apply Finset.sum_congr rfl
  intro s _
  simp only [smul_smul, ← Finset.sum_smul, one_pow, one_smul]
  have hcard : s.card ≤ j := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ s
  rw [sum_trialReflectionWeight_mul_pow (hcard.trans hj), one_smul]

/-- At a boundary point, the reflected jet formula reproduces the data jet as a
continuous multilinear map, including all mixed time and spatial directions. -/
theorem trialReflectionProduct_boundary_jets {k j : ℕ} (hj : j ≤ k)
    {a : ℝ} {f : ℝ × E → F} (e : E) :
    (∑ i : Fin (k + 1), trialReflectionWeight i •
      (iteratedFDerivWithin ℝ j f (trialReflectionHalfspace E a)
        (trialReflectionTime a i a, e)).compContinuousLinearMap
          (fun _ ↦ trialReflectionProdLinear E i)) =
      iteratedFDerivWithin ℝ j f (trialReflectionHalfspace E a) (a, e) := by
  simp only [trialReflectionTime, sub_self, mul_zero, add_zero]
  exact sum_trialReflectionWeight_smul_comp_prodLinear hj _

private def reflectedBranch (k : ℕ) (a : ℝ) (f : ℝ × E → F) (x : ℝ × E) : F :=
  ∑ i : Fin (k + 1), trialReflectionWeight i • f (reflectionAffine a i x)

/-- Extend the original data across the endpoint using the scalar reflection weights. -/
def trialReflectionProduct (k : ℕ) (a : ℝ) (f : ℝ × E → F) (x : ℝ × E) : F :=
  if a ≤ x.1 then f x else reflectedBranch k a f x

/-- The extension agrees with the input throughout the original closed halfspace. -/
theorem trialReflectionProduct_eq_of_le {k : ℕ} {a : ℝ} {f : ℝ × E → F} {x : ℝ × E}
    (hx : a ≤ x.1) : trialReflectionProduct k a f x = f x := by
  unfold trialReflectionProduct
  exact ite_eq_left hx

/-- The reflected formula holds throughout the left halfspace, including its boundary. -/
theorem trialReflectionProduct_eq_sum_of_le {k : ℕ} {a : ℝ} {f : ℝ × E → F} {x : ℝ × E}
    (hx : x.1 ≤ a) : trialReflectionProduct k a f x =
      ∑ i : Fin (k + 1), trialReflectionWeight i • f (trialReflectionTime a i x.1, x.2) := by
  rcases hx.lt_or_eq with h | h
  · simp only [trialReflectionProduct, ite_eq_right h.not_ge, reflectedBranch, reflectionAffine_apply]
  · rw [trialReflectionProduct_eq_of_le h.ge]
    have ht (i : Fin (k + 1)) : trialReflectionTime a i x.1 = x.1 := by
      rw [h]
      simp only [trialReflectionTime, sub_self, mul_zero, add_zero]
    simp only [ht, Prod.mk.eta]
    rw [← Finset.sum_smul]
    have hw := sum_trialReflectionWeight_mul_pow (Nat.zero_le k)
    simp only [pow_zero, mul_one] at hw
    rw [hw, one_smul]

private theorem contDiffOn_reflectionComp {k n : ℕ} {a : ℝ} {f : ℝ × E → F}
    (hf : ContDiffOn ℝ n f (trialReflectionHalfspace E a)) (i : Fin (k + 1)) :
    ContDiffOn ℝ n (f ∘ reflectionAffine a i) (leftHalfspace E a) := by
  have h := ((hf.ftaylorSeriesWithin (uniqueDiffOn_right a)).comp_continuousAffineMap
    (reflectionAffine a i)).contDiffOn
  simpa only [reflectionAffine_preimage, WithTop.coe_natCast] using h

private theorem contDiffOn_reflectedBranch {k : ℕ} {a : ℝ} {f : ℝ × E → F}
    (hf : ContDiffOn ℝ k f (trialReflectionHalfspace E a)) :
    ContDiffOn ℝ k (reflectedBranch k a f) (leftHalfspace E a) :=
  ContDiffOn.sum fun i _ ↦ (contDiffOn_reflectionComp hf i).const_smul _

private theorem iteratedFDerivWithin_reflectedBranch {k j : ℕ} (hj : j ≤ k) {a : ℝ}
    {f : ℝ × E → F} (hf : ContDiffOn ℝ k f (trialReflectionHalfspace E a))
    {x : ℝ × E} (hx : x ∈ leftHalfspace E a) :
    iteratedFDerivWithin ℝ j (reflectedBranch k a f) (leftHalfspace E a) x =
      ∑ i : Fin (k + 1), trialReflectionWeight i •
        (iteratedFDerivWithin ℝ j f (trialReflectionHalfspace E a)
          (reflectionAffine a i x)).compContinuousLinearMap (fun _ ↦ trialReflectionProdLinear E i) := by
  have hle : (j : ℕ∞ω) ≤ k := Nat.cast_le.mpr hj
  have hcomp (i : Fin (k + 1)) := contDiffOn_reflectionComp (hf.of_le hle) i
  unfold reflectedBranch
  have hsum := iteratedFDerivWithin_fun_sum_apply
    (f := fun i : Fin (k + 1) ↦ trialReflectionWeight i • (f ∘ reflectionAffine a i))
    (u := Finset.univ) (uniqueDiffOn_left a) hx
    (fun i _ ↦ (hcomp i x hx).const_smul (trialReflectionWeight i))
  simp only [Pi.smul_apply, Function.comp_apply] at hsum
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDerivWithin_const_smul_apply (hcomp i x hx) (uniqueDiffOn_left a) hx]
  have hseries := (hf.ftaylorSeriesWithin (uniqueDiffOn_right a)).comp_continuousAffineMap
    (reflectionAffine a i)
  rw [reflectionAffine_preimage] at hseries
  rw [← hseries.eq_iteratedFDerivWithin_of_uniqueDiffOn hle (uniqueDiffOn_left a) hx]
  simp only [ftaylorSeriesWithin, reflectionAffine_contLinear]

private theorem reflectedBranch_boundary {k j : ℕ} (hj : j ≤ k) {a : ℝ}
    {f : ℝ × E → F} (hf : ContDiffOn ℝ k f (trialReflectionHalfspace E a))
    {x : ℝ × E} (hx : x.1 = a) :
    iteratedFDerivWithin ℝ j (reflectedBranch k a f) (leftHalfspace E a) x =
      iteratedFDerivWithin ℝ j f (trialReflectionHalfspace E a) x := by
  rw [iteratedFDerivWithin_reflectedBranch hj hf (mem_left.mpr hx.le)]
  obtain ⟨t, e⟩ := x
  change t = a at hx
  subst t
  simpa only [reflectionAffine_apply] using trialReflectionProduct_boundary_jets hj (f := f) e

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem left_union_right (a : ℝ) :
    leftHalfspace E a ∪ trialReflectionHalfspace E a = univ := by
  ext x
  exact iff_true_intro ((le_total x.1 a).imp mem_left.mpr mem_right.mpr)

private theorem reflectedBranch_eqOn {k : ℕ} {a : ℝ} {f : ℝ × E → F} :
    EqOn (trialReflectionProduct k a f) (reflectedBranch k a f) (leftHalfspace E a) := by
  intro x hx
  rw [trialReflectionProduct_eq_sum_of_le (mem_left.mp hx)]
  simp only [reflectedBranch, reflectionAffine_apply]

private def productTaylor (k : ℕ) (a : ℝ) (f : ℝ × E → F) (x : ℝ × E) :
    FormalMultilinearSeries ℝ (ℝ × E) F :=
  if a ≤ x.1 then ftaylorSeriesWithin ℝ f (trialReflectionHalfspace E a) x
  else ftaylorSeriesWithin ℝ (reflectedBranch k a f) (leftHalfspace E a) x

private theorem productTaylor_right {k : ℕ} {a : ℝ} {f : ℝ × E → F}
    {x : ℝ × E} (hx : x ∈ trialReflectionHalfspace E a) (j : ℕ) :
    productTaylor k a f x j = iteratedFDerivWithin ℝ j f (trialReflectionHalfspace E a) x := by
  rw [productTaylor, ite_eq_left (mem_right.mp hx)]
  rfl

private theorem productTaylor_left {k j : ℕ} (hj : j ≤ k) {a : ℝ}
    {f : ℝ × E → F} (hf : ContDiffOn ℝ k f (trialReflectionHalfspace E a))
    {x : ℝ × E} (hx : x ∈ leftHalfspace E a) :
    productTaylor k a f x j =
      iteratedFDerivWithin ℝ j (reflectedBranch k a f) (leftHalfspace E a) x := by
  rcases (mem_left.mp hx).lt_or_eq with h | h
  · rw [productTaylor, ite_eq_right h.not_ge]
    rfl
  · rw [productTaylor_right (mem_right.mpr h.ge), reflectedBranch_boundary hj hf h]

private theorem hasFTaylorSeriesUpToOn_trialReflectionProduct {k : ℕ} {a : ℝ}
    {f : ℝ × E → F} (hf : ContDiffOn ℝ k f (trialReflectionHalfspace E a)) :
    HasFTaylorSeriesUpToOn (k : ℕ∞ω) (trialReflectionProduct k a f) (productTaylor k a f) univ := by
  have hr := ((hf.ftaylorSeriesWithin (uniqueDiffOn_right a)).congr
    (f₁ := trialReflectionProduct k a f) (fun _ hx ↦ trialReflectionProduct_eq_of_le (mem_right.mp hx))).congr_series
    (q := productTaylor k a f) (fun j _ _ hx ↦ (productTaylor_right hx j).symm)
  have hl := (((contDiffOn_reflectedBranch hf).ftaylorSeriesWithin (uniqueDiffOn_left a)).congr
    (reflectedBranch_eqOn (k := k))).congr_series (q := productTaylor k a f)
    (fun _ hj _ hx ↦ (productTaylor_left (Nat.cast_le.mp hj) hf hx).symm)
  constructor
  · intro x _
    rcases le_total x.1 a with hx | hx
    · exact hl.zero_eq x (mem_left.mpr hx)
    · exact hr.zero_eq x (mem_right.mpr hx)
  · intro j hj x _
    apply HasFDerivAt.hasFDerivWithinAt
    rcases lt_trichotomy x.1 a with hx | hx | hx
    · exact (hl.fderivWithin j hj x (mem_left.mpr hx.le)).hasFDerivAt
        (Filter.mem_of_superset (continuous_fst.continuousAt.preimage_mem_nhds (Iic_mem_nhds hx))
          (fun _ hy ↦ mem_left.mpr hy))
    · have h := (hl.fderivWithin j hj x (mem_left.mpr hx.le)).union
        (hr.fderivWithin j hj x (mem_right.mpr hx.ge))
      rw [left_union_right] at h
      exact h.hasFDerivAt_of_univ
    · exact (hr.fderivWithin j hj x (mem_right.mpr hx.le)).hasFDerivAt
        (Filter.mem_of_superset (continuous_fst.continuousAt.preimage_mem_nhds (Ici_mem_nhds hx))
          (fun _ hy ↦ mem_right.mpr hy))
  · intro j hj
    have hleft : IsClosed (leftHalfspace E a) := isClosed_Iic.prod isClosed_univ
    have hright : IsClosed (trialReflectionHalfspace E a) := isClosed_Ici.prod isClosed_univ
    rw [← left_union_right (E := E) a]
    exact (continuousOn_union_iff_of_isClosed hleft hright).mpr ⟨hl.cont j hj, hr.cont j hj⟩

/-- Jointly `C^k` data on the closed product halfspace extend to a globally `C^k` function. -/
theorem contDiff_trialReflectionProduct {k : ℕ} {a : ℝ} {f : ℝ × E → F}
    (hf : ContDiffOn ℝ k f (trialReflectionHalfspace E a)) :
    ContDiff ℝ k (trialReflectionProduct k a f) := by
  have h := (hasFTaylorSeriesUpToOn_trialReflectionProduct hf).contDiffOn
  simpa only [WithTop.coe_natCast, contDiffOn_univ] using h

private theorem iteratedFDeriv_trialReflectionProduct_eq_taylor {k j : ℕ} (hj : j ≤ k)
    {a : ℝ} {f : ℝ × E → F} (hf : ContDiffOn ℝ k f (trialReflectionHalfspace E a))
    (x : ℝ × E) :
    iteratedFDeriv ℝ j (trialReflectionProduct k a f) x = productTaylor k a f x j := by
  rw [← iteratedFDerivWithin_univ]
  exact ((hasFTaylorSeriesUpToOn_trialReflectionProduct hf).eq_iteratedFDerivWithin_of_uniqueDiffOn
    (Nat.cast_le.mpr hj) uniqueDiffOn_univ (mem_univ x)).symm

/-- Every full Fréchet jet through order `k` agrees with the data jet on the original
closed halfspace, including at the boundary. -/
theorem iteratedFDeriv_trialReflectionProduct_right {k j : ℕ} (hj : j ≤ k)
    {a : ℝ} {f : ℝ × E → F} (hf : ContDiffOn ℝ k f (trialReflectionHalfspace E a))
    {x : ℝ × E} (hx : a ≤ x.1) :
    iteratedFDeriv ℝ j (trialReflectionProduct k a f) x =
      iteratedFDerivWithin ℝ j f (trialReflectionHalfspace E a) x := by
  rw [iteratedFDeriv_trialReflectionProduct_eq_taylor hj hf, productTaylor_right (mem_right.mpr hx)]

/-- Every full Fréchet jet on the reflected closed halfspace is the weighted sum of the
data jets at the reflected points, precomposed in each slot with the linear reflection. -/
theorem iteratedFDeriv_trialReflectionProduct_left {k j : ℕ} (hj : j ≤ k)
    {a : ℝ} {f : ℝ × E → F} (hf : ContDiffOn ℝ k f (trialReflectionHalfspace E a))
    {x : ℝ × E} (hx : x.1 ≤ a) :
    iteratedFDeriv ℝ j (trialReflectionProduct k a f) x =
      ∑ i : Fin (k + 1), trialReflectionWeight i •
        (iteratedFDerivWithin ℝ j f (trialReflectionHalfspace E a)
          (trialReflectionTime a i x.1, x.2)).compContinuousLinearMap
            (fun _ ↦ trialReflectionProdLinear E i) := by
  rw [iteratedFDeriv_trialReflectionProduct_eq_taylor hj hf,
    productTaylor_left hj hf (mem_left.mpr hx),
    iteratedFDerivWithin_reflectedBranch hj hf (mem_left.mpr hx)]
  simp only [reflectionAffine_apply]

end NLW
