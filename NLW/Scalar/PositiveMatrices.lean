module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Topology.PartitionOfUnity

/-! # Positivity on continuous matrix fields

Finite continuous partitions of unity approximate a field by scalar weights times
its values at the centers of the cover. Each frozen positive semidefinite matrix
is a finite sum of Hermitian outer products.
-/

public section

namespace NLW

open Set
open scoped BigOperators ComplexOrder

/-- A scalar continuous weight times a fixed vector. -/
@[expose] def weightedConst {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [SMul ℝ E] [ContinuousSMul ℝ E] (w : C(X, ℝ)) (a : E) : C(X, E) :=
  ⟨fun x => w x • a, w.continuous.smul continuous_const⟩

/-- Evaluation of a weighted constant field. -/
@[simp] theorem weightedConst_apply {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [SMul ℝ E] [ContinuousSMul ℝ E] (w : C(X, ℝ)) (a : E) (x : X) :
    weightedConst w a x = w x • a := rfl

/-- Weighting a finite sum of constants gives the sum of the weighted fields. -/
theorem weightedConst_sum {X E ι : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] [DistribSMul ℝ E] [ContinuousSMul ℝ E]
    (w : C(X, ℝ)) (s : Finset ι) (a : ι → E) :
    weightedConst w (∑ i ∈ s, a i) = ∑ i ∈ s, weightedConst w (a i) := by
  ext x
  rw [weightedConst_apply, Finset.smul_sum]
  symm
  simpa only [FunLike.evalAddMonoidHom_apply, weightedConst_apply] using
    (map_sum (FunLike.evalAddMonoidHom C(X, E) x) (fun i => weightedConst w (a i)) s)

/-- A continuous field on a compact Hausdorff space is uniformly approximated by
a finite partition of unity with values frozen at the indexing points. -/
theorem exists_finite_frozen_approximation {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [NormedAddCommGroup E] [NormedSpace ℝ E] (A : C(X, E))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset X) (w : X → C(X, ℝ)),
      (∀ i x, 0 ≤ w i x) ∧ (∀ x, ∑ i ∈ s, w i x = 1) ∧
        dist A (∑ i ∈ s, weightedConst (w i) (A i)) ≤ ε := by
  classical
  let U (i : X) := A ⁻¹' Metric.ball (A i) ε
  have hU : (univ : Set X) ⊆ ⋃ i, U i := by
    intro x _
    exact mem_iUnion.mpr ⟨x, by simpa [U, Metric.mem_ball] using hε⟩
  obtain ⟨w, hw⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U
    (fun i => Metric.isOpen_ball.preimage A.continuous) hU
  let s : Finset X := w.locallyFinite.finite_nonempty_of_compact.toFinset
  have hsum (x : X) : ∑ i ∈ s, w i x = 1 := by
    apply w.sum_finsupport' (mem_univ x)
    intro i hi
    exact (Set.Finite.mem_toFinset _).mpr ⟨x, (w.mem_finsupport x).mp hi⟩
  refine ⟨s, w, w.nonneg, hsum, ?_⟩
  rw [dist_eq_norm]
  apply (ContinuousMap.norm_le _ hε.le).mpr
  intro x
  change ‖A x - (∑ i ∈ s, weightedConst (w i) (A i)) x‖ ≤ ε
  have hsum_apply :
      (∑ i ∈ s, weightedConst (w i) (A i)) x = ∑ i ∈ s, w i x • A i := by
    simpa only [FunLike.evalAddMonoidHom_apply, weightedConst_apply] using
      (map_sum (FunLike.evalAddMonoidHom C(X, E) x)
        (fun i => weightedConst (w i) (A i)) s)
  have herr :
      A x - (∑ i ∈ s, weightedConst (w i) (A i)) x =
        ∑ i ∈ s, w i x • (A x - A i) := by
    rw [hsum_apply]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
  rw [herr]
  calc
    ‖∑ i ∈ s, w i x • (A x - A i)‖ ≤ ∑ i ∈ s, ‖w i x • (A x - A i)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ s, w i x * ε := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : w i x = 0
      · simp only [h, zero_smul, norm_zero, zero_mul, le_refl]
      · have hx : x ∈ U i := hw i (subset_closure h)
        have hi : ‖A x - A i‖ < ε := by
          simpa only [U, mem_preimage, Metric.mem_ball, dist_eq_norm] using hx
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (w.nonneg i x)]
        exact mul_le_mul_of_nonneg_left hi.le (w.nonneg i x)
    _ = ε := by rw [← Finset.sum_mul, hsum, one_mul]

open Matrix in
/-- A finite positive semidefinite complex matrix is a sum of Hermitian outer products. -/
theorem exists_sum_vecMulVec_of_posSemidef {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ v : n → n → ℂ, A = ∑ k, vecMulVec (v k) (star (v k)) := by
  classical
  open scoped MatrixOrder in
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hA.nonneg
  refine ⟨fun k i => B i k, ?_⟩
  rw [hB]
  ext i j
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply]

open scoped Matrix.Norms.Elementwise

/-- A real continuous linear functional on continuous complex matrix fields is
nonnegative on pointwise positive semidefinite fields if it is nonnegative on
each constant Hermitian outer product times a continuous nonnegative real weight. -/
theorem nonneg_apply_of_nonneg_weighted_outer_products {X n : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [Fintype n]
    (Λ : C(X, Matrix n n ℂ) →L[ℝ] ℝ)
    (hΛ : ∀ (w : C(X, ℝ)), (∀ x, 0 ≤ w x) → ∀ v : n → ℂ,
      0 ≤ Λ (weightedConst w (Matrix.vecMulVec v (star v))))
    (A : C(X, Matrix n n ℂ)) (hA : ∀ x, (A x).PosSemidef) : 0 ≤ Λ A := by
  classical
  have hconst (w : C(X, ℝ)) (hw : ∀ x, 0 ≤ w x) (B : Matrix n n ℂ) (hB : B.PosSemidef) :
      0 ≤ Λ (weightedConst w B) := by
    obtain ⟨v, hv⟩ := exists_sum_vecMulVec_of_posSemidef hB
    rw [hv, weightedConst_sum, map_sum]
    exact Finset.sum_nonneg fun k _ => hΛ w hw (v k)
  let S : Set C(X, Matrix n n ℂ) := {B | 0 ≤ Λ B}
  have hS : IsClosed S := isClosed_le continuous_const Λ.continuous
  suffices h : A ∈ closure S by
    rw [hS.closure_eq] at h
    exact h
  let fieldMetric : PseudoMetricSpace C(X, Matrix n n ℂ) := ContinuousMap.instPseudoMetricSpace _ _
  refine (@Metric.mem_closure_iff _ fieldMetric S A).mpr ?_
  intro ε hε
  obtain ⟨s, w, hw, _, hclose⟩ := exists_finite_frozen_approximation A (half_pos hε)
  refine ⟨∑ i ∈ s, weightedConst (w i) (A i), ?_, ?_⟩
  · change 0 ≤ Λ (∑ i ∈ s, weightedConst (w i) (A i))
    rw [map_sum]
    exact Finset.sum_nonneg fun i _ => hconst (w i) (hw i) (A i) (hA i)
  · exact hclose.trans_lt (half_lt_self hε)

end NLW
