module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Topology.MetricSpace.Contracting

/-! # Seed iteration in a weaker norm

Weak compactness of bounded closed convex sets in a Hilbert space gives
completeness in the metric pulled back from a weaker Banach space. Subtracting
two linear equations with the same source gives the seed contraction estimate.
-/

public section

open Function Metric Set
open scoped NNReal RealInnerProductSpace

namespace NLW

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A closed ball about zero in a real Hilbert space is weakly compact. -/
theorem isCompact_weak_hilbert_closedBall (r : ℝ) (hr : 0 ≤ r) :
    IsCompact (toWeakSpace ℝ H '' closedBall (0 : H) r) := by
  let K : Set (H → ℝ) := {f | (∀ x, ‖f x‖ ≤ r * ‖x‖) ∧
    (∀ x y, f (x + y) = f x + f y) ∧ (∀ (a : ℝ) x, f (a • x) = a * f x)}
  have hclosed : IsClosed K := by
    dsimp only [K]
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun x =>
      isClosed_le (continuous_apply x).norm continuous_const).inter
      ((isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_eq (continuous_apply (x + y)) ((continuous_apply x).add (continuous_apply y))).inter
        (isClosed_iInter fun a => isClosed_iInter fun x =>
          isClosed_eq (continuous_apply (a • x)) (continuous_const.mul (continuous_apply x))))
  have hK : IsCompact K :=
    (isCompact_pi_infinite fun x : H => isCompact_closedBall (0 : ℝ) (r * ‖x‖)).of_isClosed_subset
      hclosed (fun f hf => fun x => mem_closedBall_zero_iff.mpr (hf.1 x))
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let dual (f : K) : StrongDual ℝ H :=
    LinearMap.mkContinuous
      { toFun := f.val
        map_add' := f.property.2.1
        map_smul' := f.property.2.2 } r f.property.1
  let lift (f : K) : WeakSpace ℝ H :=
    toWeakSpace ℝ H ((InnerProductSpace.toDual ℝ H).symm (dual f))
  have hlift : Continuous lift := by
    apply WeakSpace.continuous_of_continuous_eval
    intro l
    let v := (InnerProductSpace.toDual ℝ H).symm l
    have heq (f : K) : WeakSpace.pairing ℝ H (lift f) l = f.val v := by
      let u := (InnerProductSpace.toDual ℝ H).symm (dual f)
      calc
        WeakSpace.pairing ℝ H (lift f) l = l u := WeakSpace.pairing_apply_toWeakSpace_apply u l
        _ = ⟪v, u⟫ := (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).symm
        _ = ⟪u, v⟫ := real_inner_comm _ _
        _ = dual f v := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
        _ = f.val v := rfl
    simp only [heq]
    exact (continuous_apply v).comp continuous_subtypeVal
  have himage : range lift = toWeakSpace ℝ H '' closedBall (0 : H) r := by
    ext z
    constructor
    · rintro ⟨f, rfl⟩
      refine ⟨(InnerProductSpace.toDual ℝ H).symm (dual f), mem_closedBall_zero_iff.mpr ?_, rfl⟩
      rw [(InnerProductSpace.toDual ℝ H).symm.norm_map]
      exact LinearMap.mkContinuous_norm_le _ hr _
    · rintro ⟨x, hx, rfl⟩
      let l := InnerProductSpace.toDual ℝ H x
      have hl : ‖l‖ ≤ r := by
        rw [show ‖l‖ = ‖x‖ from (InnerProductSpace.toDual ℝ H).norm_map x]
        exact mem_closedBall_zero_iff.mp hx
      let f : K := ⟨l, l.le_of_opNorm_le hl, l.map_add, l.map_smul⟩
      have hdual : dual f = l := by
        ext y
        rfl
      exact ⟨f, by simp only [lift, hdual, l, LinearIsometryEquiv.symm_apply_apply]⟩
  rw [← himage]
  exact isCompact_range hlift

/-- A bounded closed convex subset of a real Hilbert space is weakly compact. -/
theorem isCompact_weak_image_of_bounded_closed_convex {s : Set H}
    (hb : Bornology.IsBounded s) (hc : IsClosed s) (hv : Convex ℝ s) :
    IsCompact (toWeakSpace ℝ H '' s) := by
  obtain ⟨r, hr⟩ := (isBounded_iff_subset_closedBall (0 : H)).mp hb
  have hs : IsClosed (toWeakSpace ℝ H '' s) := by
    apply isClosed_of_closure_subset
    rw [← hv.toWeakSpace_closure ℝ, hc.closure_eq]
  exact IsCompact.of_isClosed_subset
    (isCompact_weak_hilbert_closedBall (H := H) (max r 0) (le_max_right _ _)) hs
    (image_mono (hr.trans (closedBall_subset_closedBall (le_max_left _ _))))

/-- The image of a bounded closed convex Hilbert set under any bounded linear
map into a normed space is norm closed. -/
theorem isClosed_image_of_bounded_closed_convex (i : H →L[ℝ] E) {s : Set H}
    (hb : Bornology.IsBounded s) (hc : IsClosed s) (hv : Convex ℝ s) :
    IsClosed (i '' s) := by
  have hcompact := (isCompact_weak_image_of_bounded_closed_convex hb hc hv).image
    (WeakSpace.map i).continuous
  have hcomp (x : H) : WeakSpace.map i (toWeakSpace ℝ H x) = toWeakSpace ℝ E (i x) :=
    (WeakSpace.map_apply i (toWeakSpace ℝ H x)).trans
      (congrArg (fun y => toWeakSpace ℝ E (i y)) ((toWeakSpace ℝ H).symm_apply_apply x))
  simp only [Set.image_image, hcomp] at hcompact
  rw [← Set.image_image] at hcompact
  rw [← Set.preimage_image_eq (i '' s) (toWeakSpace ℝ E).injective]
  exact hcompact.isClosed.preimage WeakSpace.continuous_toWeakSpace

/-- A bounded closed convex Hilbert set is complete in the metric induced by a continuous
linear map to a Banach space. For injective maps this gives completeness of the
original set in the metric pulled back from the target. -/
theorem isComplete_image_of_bounded_closed_convex [CompleteSpace E] (i : H →L[ℝ] E)
    {s : Set H} (hb : Bornology.IsBounded s) (hc : IsClosed s) (hv : Convex ℝ s) :
    IsComplete (i '' s) :=
  (isClosed_image_of_bounded_closed_convex i hb hc hv).isComplete

/-- A high-norm Hilbert ball has complete image in the weaker Banach norm. -/
theorem isComplete_image_hilbert_closedBall [CompleteSpace E] (i : H →L[ℝ] E) (c : H) (r : ℝ) :
    IsComplete (i '' closedBall c r) :=
  isComplete_image_of_bounded_closed_convex i isBounded_closedBall isClosed_closedBall
    (convex_closedBall c r)

section Seed

variable [CompleteSpace E]
variable {F G C : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- The seed equation has a unique solution in the high-norm ball. The
right inverse acts on the high source space, with the equations compared in
the low source space via `j`. The trial-independent operator `A` cancels in
the difference, so the contraction constant involves the coefficient
Lipschitz bound and the radius of the high ball. -/
theorem exists_seed_fixedPoint_and_unique_solution (i : H →L[ℝ] E) (hi : Injective i) (j : G →L[ℝ] F)
    (A : H →L[ℝ] F) (B : C →L[ℝ] H →L[ℝ] F) (coeff : H → C)
    (R : H → G →L[ℝ] H) (g : G) (r high low lip : ℝ≥0)
    (hsolve : ∀ v ∈ closedBall (0 : H) r, ∀ f : G,
      (A + B (coeff v)) (R v f) = j f)
    (hhigh : ∀ v ∈ closedBall (0 : H) r, ‖R v‖ ≤ high)
    (hlow : ∀ v ∈ closedBall (0 : H) r, ∀ w : H,
      ‖i w‖ ≤ low * ‖(A + B (coeff v)) w‖)
    (hcoeff : ∀ v ∈ closedBall (0 : H) r, ∀ w ∈ closedBall (0 : H) r,
      ‖coeff v - coeff w‖ ≤ lip * ‖i (v - w)‖)
    (hsource : (high : ℝ) * ‖g‖ ≤ r)
    (hsmall : (low : ℝ) * ‖B‖ * lip * r < 1) :
    ∃ u : H, ‖u‖ ≤ r ∧ R u g = u ∧ (A + B (coeff u)) u = j g ∧
      ∀ v : H, ‖v‖ ≤ r → (A + B (coeff v)) v = j g → v = u := by
  let s := closedBall (0 : H) (r : ℝ)
  let L (v : H) := A + B (coeff v)
  have hout (v : H) (hv : v ∈ s) : R v g ∈ s :=
    mem_closedBall_zero_iff.mpr <| (R v).le_of_opNorm_le (hhigh v hv) g |>.trans hsource
  let q : ℝ≥0 := low * ‖B‖₊ * lip * r
  have hqval : (q : ℝ) = (low : ℝ) * ‖B‖ * lip * r := rfl
  have hq : q < 1 := NNReal.coe_lt_coe.mp (hqval.trans_lt hsmall)
  have hdiff (v w : H) (hv : v ∈ s) (hw : w ∈ s) :
      ‖i (R v g - R w g)‖ ≤ q * ‖i (v - w)‖ := by
    have heq : L v (R v g - R w g) = B (coeff w - coeff v) (R w g) := by
      calc
        L v (R v g - R w g) = L w (R w g) - L v (R w g) := by
          rw [map_sub, hsolve v hv g, hsolve w hw g]
        _ = B (coeff w - coeff v) (R w g) := by
          simp only [L, map_sub, add_apply, sub_apply, add_sub_add_left_eq_sub]
    have hB : ‖B (coeff w - coeff v) (R w g)‖ ≤
        ‖B‖ * (lip * ‖i (v - w)‖) * r := by
      have hc : ‖coeff w - coeff v‖ ≤ lip * ‖i (v - w)‖ := by
        rw [norm_sub_rev]
        exact hcoeff v hv w hw
      exact (B (coeff w - coeff v)).le_of_opNorm_le_of_le
        ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left hc (norm_nonneg B)))
        (mem_closedBall_zero_iff.mp (hout w hw))
    calc
      ‖i (R v g - R w g)‖ ≤ low * ‖L v (R v g - R w g)‖ :=
        hlow v hv _
      _ ≤ low * (‖B‖ * (lip * ‖i (v - w)‖) * r) := by
        rw [heq]
        exact mul_le_mul_of_nonneg_left hB low.coe_nonneg
      _ = q * ‖i (v - w)‖ := by rw [hqval]; ac_rfl
  let lift (z : i '' s) : H := Classical.choose z.property
  have hlift (z : i '' s) : lift z ∈ s ∧ i (lift z) = z.val :=
    Classical.choose_spec z.property
  let T (z : i '' s) : i '' s :=
    ⟨i (R (lift z) g), mem_image_of_mem i (hout (lift z) (hlift z).1)⟩
  have hT : ContractingWith q T := by
    refine ⟨hq, lipschitzWith_iff_dist_le_mul.mpr fun z z' => ?_⟩
    change dist (i (R (lift z) g)) (i (R (lift z') g)) ≤ q * dist z.val z'.val
    rw [← (hlift z).2, ← (hlift z').2]
    simpa only [dist_eq_norm, map_sub] using hdiff (lift z) (lift z') (hlift z).1 (hlift z').1
  let : CompleteSpace (i '' s) := (isComplete_image_hilbert_closedBall i 0 r).completeSpace_coe
  have hzero : (0 : H) ∈ s := mem_closedBall_zero_iff.mpr (by simpa only [norm_zero] using r.coe_nonneg)
  let : Nonempty (i '' s) := ⟨⟨i 0, mem_image_of_mem i hzero⟩⟩
  let z := hT.fixedPoint T
  let u := lift z
  have hu : u ∈ s := (hlift z).1
  have hfix : R u g = u := hi <|
    (congrArg Subtype.val hT.fixedPoint_isFixedPt).trans (hlift z).2.symm
  refine ⟨u, mem_closedBall_zero_iff.mp hu, hfix, ?_, ?_⟩
  · simpa only [hfix] using hsolve u hu g
  · intro v hv hEq
    have hv' : v ∈ s := mem_closedBall_zero_iff.mpr hv
    have hRv : R v g = v := by
      apply hi
      apply sub_eq_zero.mp
      rw [← map_sub]
      apply norm_eq_zero.mp
      apply le_antisymm _ (norm_nonneg _)
      simpa only [L, map_sub, hsolve v hv', hEq, sub_self, norm_zero, mul_zero] using
        hlow v hv' (R v g - v)
    let zv : i '' s := ⟨i v, mem_image_of_mem i hv'⟩
    have hLiftv : lift zv = v := hi (hlift zv).2
    have hZv : IsFixedPt T zv := Subtype.ext (by
      change i (R (lift zv) g) = i v
      rw [hLiftv, hRv])
    exact hLiftv.symm.trans (congrArg lift (hT.fixedPoint_unique hZv))

end Seed

end NLW
