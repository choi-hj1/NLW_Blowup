module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.LocallyConvex.Separation

/-! # Interior feasibility for a convex cone

Dual inequalities on functionals that vanish on a linear range give strict
primal feasibility after a positive perturbation in an interior direction.
-/

public section

open Set
open scoped Pointwise

namespace NLW

private theorem nonpos_of_smul_le {r b : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → t * r ≤ b) : r ≤ 0 := by
  by_contra! hr
  obtain ⟨n, hn⟩ := exists_lt_nsmul hr b
  rw [nsmul_eq_mul] at hn
  exact hn.not_ge (h n (Nat.cast_nonneg n))

/-- If every real continuous linear functional nonnegative on a convex cone and
vanishing on the range of `S` is nonnegative at `g`, then every positive perturbation
of `g` along an interior direction belongs to the interior cone modulo the range of `S`.
The cone is given by its convexity and closure under nonnegative scalar multiplication. -/
theorem exists_sub_mem_interior_cone_of_dual_nonneg
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : E →L[ℝ] F) {P : Set F} (hP : Convex ℝ P)
    (hsmul : ∀ (t : ℝ) (p : F), 0 ≤ t → p ∈ P → t • p ∈ P)
    {I g : F} (hI : I ∈ interior P)
    (hdual : ∀ f : F →L[ℝ] ℝ, (∀ p ∈ P, 0 ≤ f p) → (∀ h : E, f (S h) = 0) →
      0 ≤ f g) :
    ∀ ε : ℝ, 0 < ε → ∃ h : E, g + ε • I - S h ∈ interior P := by
  intro ε hε
  by_contra hnone
  let x := g + ε • I
  have hconv : Convex ℝ (({x} : Set F) - range S) := by
    apply (convex_singleton x).sub
    exact S.toLinearMap.range.convex
  have hdisj : Disjoint (interior P) (({x} : Set F) - range S) := by
    refine Set.disjoint_left.2 ?_
    intro y hy hy'
    obtain ⟨a, ha, b, ⟨h, rfl⟩, rfl⟩ := Set.mem_sub.1 hy'
    rw [Set.mem_singleton_iff.1 ha] at hy
    exact hnone ⟨h, hy⟩
  have hmem (h : E) : x - S h ∈ ({x} : Set F) - range S :=
    Set.sub_mem_sub (Set.mem_singleton x) (Set.mem_range_self h)
  obtain ⟨f, u, hf, hleft, hright⟩ :=
    geometric_hahn_banach_of_nonempty_interior hP hconv hdisj ⟨I, hI⟩ ⟨_, hmem 0⟩
  have hzero : (0 : F) ∈ P := by
    simpa only [zero_smul] using hsmul 0 I le_rfl (interior_subset hI)
  have hu : 0 ≤ u := by
    simpa only [map_zero] using hleft 0 hzero
  have hcone (p : F) (hp : p ∈ P) : f p ≤ 0 := by
    apply nonpos_of_smul_le (b := u)
    intro t ht
    simpa only [map_smul, smul_eq_mul] using hleft (t • p) (hsmul t p ht hp)
  have hrange_le (h : E) : f (S h) ≤ 0 := by
    apply nonpos_of_smul_le (b := f x - u)
    intro t _
    have hb := hright _ (hmem (t • h))
    rw [map_sub, map_smul, map_smul, smul_eq_mul] at hb
    exact le_sub_comm.mp hb
  have hrange (h : E) : f (S h) = 0 := by
    have hneg := hrange_le (-h)
    rw [map_neg, map_neg, neg_nonpos] at hneg
    exact le_antisymm (hrange_le h) hneg
  have hstrict : f I < 0 := by
    have himage : f '' interior P ⊆ Iic (0 : ℝ) :=
      Set.image_subset_iff.2 fun p hp => hcone p (interior_subset hp)
    have hi := interior_maximal himage (f.isOpenMap_of_ne_zero hf _ isOpen_interior)
      (Set.mem_image_of_mem f hI)
    simpa only [interior_Iic, Set.mem_Iio] using hi
  have hg : f g ≤ 0 := by
    simpa only [neg_apply, neg_nonneg] using
      hdual (-f) (fun p hp => neg_nonneg.mpr (hcone p hp))
        (fun h => by rw [neg_apply, hrange, neg_zero])
  have hx : u ≤ f x := by
    simpa only [map_zero, sub_zero] using hright _ (hmem 0)
  have hxneg : f x < 0 := by
    dsimp only [x]
    rw [map_add, map_smul, smul_eq_mul]
    exact add_neg_of_nonpos_of_neg hg (mul_neg_of_pos_of_neg hε hstrict)
  exact hxneg.not_ge (hu.trans hx)

end NLW
