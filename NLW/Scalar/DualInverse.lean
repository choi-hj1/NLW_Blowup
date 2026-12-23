module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Hilbert space representation of a pairing bounded through a test map

The representing vectors are taken in the closure of the test map's range.
-/

public section

open scoped RealInnerProductSpace

namespace NLW

variable {T E H : Type*} [AddCommGroup T] [Module ℝ T]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Inner products against the image of a test map determine a vector in the closure of its
range. -/
theorem eq_of_inner_eq_on_range (A : T →ₗ[ℝ] H) {x y : H}
    (hx : x ∈ (LinearMap.range A).topologicalClosure)
    (hy : y ∈ (LinearMap.range A).topologicalClosure)
    (h : ∀ t, ⟪A t, x⟫ = ⟪A t, y⟫) : x = y := by
  have hclosed : IsClosed {z : H | ⟪z, x⟫ = ⟪z, y⟫} :=
    isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  have hrange : (LinearMap.range A : Set H) ⊆ {z : H | ⟪z, x⟫ = ⟪z, y⟫} := by
    rintro z ⟨t, rfl⟩
    exact h t
  have hdiff : ⟪x - y, x⟫ = ⟪x - y, y⟫ :=
    closure_minimal hrange hclosed ((LinearMap.range A).topologicalClosure.sub_mem hx hy)
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_right, hdiff, sub_self]

/-- A pairing bounded by `C * ‖A t‖ * ‖f‖` has a unique representing continuous real linear
map with operator norm at most `C` and values in the closure of the range of `A`. -/
theorem existsUnique_dualInverse [CompleteSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : T →ₗ[ℝ] H) (B : T →ₗ[ℝ] E →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ t f, |B t f| ≤ C * ‖A t‖ * ‖f‖) :
    ∃! S : E →L[ℝ] H, ‖S‖ ≤ C ∧
      (∀ f, S f ∈ (LinearMap.range A).topologicalClosure) ∧
      ∀ t f, ⟪A t, S f⟫ = B t f := by
  let K := (LinearMap.range A).topologicalClosure
  let a : T →ₗ[ℝ] K := A.codRestrict K fun t ↦
    (LinearMap.range A).le_topologicalClosure (LinearMap.mem_range_self A t)
  have hdense : DenseRange a := by
    have hi := (denseRange_inclusion_iff (LinearMap.range A).le_topologicalClosure).mpr
      (Set.Subset.rfl : (K : Set H) ⊆ (K : Set H))
    exact hi.comp A.surjective_rangeRestrict.denseRange (continuous_inclusion _)
  let b (f : E) : T →ₗ[ℝ] ℝ := (LinearMap.applyₗ (R := ℝ) (M₂ := ℝ) f).comp B
  have hb (f : E) (t : T) : ‖b f t‖ ≤ (C * ‖f‖) * ‖a t‖ := by
    change ‖B t f‖ ≤ (C * ‖f‖) * ‖A t‖
    rw [Real.norm_eq_abs, mul_right_comm]
    exact hB t f
  let ℓ (f : E) := (b f).extendOfNorm a
  let v (f : E) : K := (InnerProductSpace.toDual ℝ K).symm (ℓ f)
  have hrep (t : T) (f : E) : ⟪A t, (v f : H)⟫ = B t f := by
    change ⟪a t, v f⟫ = b f t
    rw [real_inner_comm (v f) (a t)]
    exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).trans
      (LinearMap.extendOfNorm_eq hdense ⟨C * ‖f‖, hb f⟩ t)
  let s : E →ₗ[ℝ] H :=
    { toFun := fun f ↦ (v f : H)
      map_add' := by
        intro f g
        apply eq_of_inner_eq_on_range A (v (f + g)).property
          (K.add_mem (v f).property (v g).property)
        intro t
        rw [inner_add_right, hrep, hrep, hrep, map_add]
      map_smul' := by
        intro c f
        change (v (c • f) : H) = c • (v f : H)
        apply eq_of_inner_eq_on_range A (v (c • f)).property (K.smul_mem c (v f).property)
        intro t
        rw [real_inner_smul_right, hrep, hrep, map_smul, smul_eq_mul] }
  have hs (f : E) : ‖s f‖ ≤ C * ‖f‖ := by
    change ‖v f‖ ≤ C * ‖f‖
    rw [(InnerProductSpace.toDual ℝ K).symm.norm_map]
    exact LinearMap.opNorm_extendOfNorm_le hdense (mul_nonneg hC (norm_nonneg f)) (hb f)
  refine ⟨s.mkContinuous C hs, ⟨s.mkContinuous_norm_le hC hs, ?_, hrep⟩, ?_⟩
  · exact fun f ↦ (v f).property
  · intro S hS
    ext f
    exact eq_of_inner_eq_on_range A (hS.2.1 f) (v f).property
      fun t ↦ (hS.2.2 t f).trans (hrep t f).symm

end NLW
