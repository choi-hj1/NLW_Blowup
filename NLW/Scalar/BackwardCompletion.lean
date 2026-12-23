module

public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Analysis.Normed.Operator.Basic
public import NLW.Scalar.BackwardSlope

import Mathlib.Analysis.Normed.Operator.Extend

/-! # Simultaneous completion of the backward solution map

A single map on the common dense subspace extends in the ambient norm. Each
seminorm estimate and each closed relation on the source and solution passes
to this extension. The four backward weight pairs give estimates for both the
solution and its time derivative.
-/

public section

open scoped BigOperators

namespace NLW

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem seminorm_le_const_mul_norm (p : Seminorm ℝ E) (hp : Continuous p) :
    ∃ B : ℝ, ∀ x : E, p x ≤ B * ‖x‖ := by
  obtain ⟨δ, hδ, hsmall⟩ :=
    Metric.continuousAt_iff.mp (hp.continuousAt (x := (0 : E))) (1 : ℝ) zero_lt_one
  have htwo : 1 < ‖(2 : ℝ)‖ := by norm_num
  refine ⟨(δ / ‖(2 : ℝ)‖)⁻¹, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp only [hx, map_zero, norm_zero, mul_zero, le_refl]
  · apply (normSeminorm ℝ E).bound_of_shell p hδ htwo _ (norm_ne_zero_iff.mpr hx)
    intro y hylo hyhi
    have hy : p y < 1 := by
      have h := hsmall (by simpa only [dist_zero_right, coe_normSeminorm] using hyhi)
      rwa [map_zero, Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg p y)] at h
    have hpos : 0 < δ / ‖(2 : ℝ)‖ := div_pos hδ (zero_lt_one.trans htwo)
    exact hy.le.trans ((le_inv_mul_iff₀ hpos).2 (by simpa only [mul_one] using hylo))

/-- Any closed relation on continuous observations of the input and output
persists under extension from a dense subspace. This includes weak identities
tested by continuous functionals. -/
theorem mem_closed_of_dense_linear_extension {D : Submodule ℝ E} (hD : Dense (D : Set E))
    {f : D →ₗ[ℝ] F} {G : E →L[ℝ] F} (hG : ∀ x : D, G x = f x)
    {W : Type*} [TopologicalSpace W] {observe : E × F → W}
    (hobserve : Continuous observe) {R : Set W} (hR : IsClosed R)
    (hcore : ∀ x : D, observe ((x : E), f x) ∈ R) (x : E) : observe (x, G x) ∈ R := by
  have hd : DenseRange ((↑) : D → E) := by
    rw [DenseRange, Subtype.range_coe]
    exact hD
  exact hd.induction_on x (hR.preimage (hobserve.comp (continuous_id.prodMk G.continuous)))
    (fun y ↦ by simpa only [hG y] using hcore y)

/-- A real-linear map on a common dense subspace has a unique continuous
linear extension with all its separate seminorm estimates, provided the
finite family of output seminorms controls the output norm. Every closed
relation containing the graph on the dense subspace contains the extended
graph. -/
theorem existsUnique_linear_extension_of_seminorm_bounds [CompleteSpace F]
    {ι : Type*} [Fintype ι] {D : Submodule ℝ E} (hD : Dense (D : Set E))
    (f : D →ₗ[ℝ] F) (p : ι → Seminorm ℝ E) (q : ι → Seminorm ℝ F)
    (hp : ∀ i, Continuous (p i)) (hq : ∀ i, Continuous (q i))
    (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i) {K : ℝ} (hK : 0 ≤ K)
    (hnorm : ∀ y : F, ‖y‖ ≤ K * ∑ i, q i y)
    (hbound : ∀ (i) (x : D), q i (f x) ≤ C i * p i x) :
    ∃! G : E →L[ℝ] F,
      (∀ x : D, G x = f x) ∧ (∀ (i) (x : E), q i (G x) ≤ C i * p i x) ∧
      ∀ R : Set (E × F), IsClosed R → (∀ x : D, ((x : E), f x) ∈ R) →
        ∀ x : E, (x, G x) ∈ R := by
  have hd : DenseRange D.subtype := by
    rw [DenseRange, Submodule.coe_subtype, Subtype.range_coe]
    exact hD
  choose B hB using fun i ↦ seminorm_le_const_mul_norm (p i) (hp i)
  have hbounded : ∃ M : ℝ, ∀ x : D, ‖f x‖ ≤ M * ‖D.subtype x‖ := by
    refine ⟨K * ∑ i, C i * B i, fun x ↦ ?_⟩
    calc
      ‖f x‖ ≤ K * ∑ i, q i (f x) := hnorm (f x)
      _ ≤ K * ∑ i, (C i * B i) * ‖D.subtype x‖ := by
        apply mul_le_mul_of_nonneg_left _ hK
        apply Finset.sum_le_sum
        intro i _
        rw [mul_assoc]
        exact (hbound i x).trans (mul_le_mul_of_nonneg_left (hB i (x : E)) (hC i))
      _ = (K * ∑ i, C i * B i) * ‖D.subtype x‖ := by
        rw [mul_assoc, Finset.sum_mul]
  let G := f.extendOfNorm D.subtype
  have hG (x : D) : G x = f x := LinearMap.extendOfNorm_eq hd hbounded x
  refine ⟨G, ⟨hG, ?_, ?_⟩, ?_⟩
  · intro i x
    exact hd.induction_on x
      (isClosed_le ((hq i).comp G.continuous) (continuous_const.mul (hp i)))
      (fun y ↦ by simpa only [Submodule.subtype_apply, hG y] using hbound i y)
  · intro R hR hcore x
    exact mem_closed_of_dense_linear_extension hD hG continuous_id hR hcore x
  · intro G' hG'
    apply ContinuousLinearMap.ext
    exact congr_fun (hd.equalizer G'.continuous G.continuous
      (funext fun x ↦ (hG'.1 x).trans (hG x).symm))

/-- For the four backward weight pairs, take the norms of the weighted source,
solution, and time derivative components. If the sum of the two output
seminorms over the four pairs controls the solution norm, all four estimates
hold with their original constants for one extension. -/
theorem existsUnique_backward_wave_extension [CompleteSpace F]
    {D : Submodule ℝ E} (hD : Dense (D : Set E)) (f : D →ₗ[ℝ] F)
    {X Y Z : ↥backwardWavePairs → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
    (source : ∀ i, E →L[ℝ] X i) (solution : ∀ i, F →L[ℝ] Y i)
    (timeDeriv : ∀ i, F →L[ℝ] Z i) (C : ↥backwardWavePairs → ℝ)
    (hC : ∀ i, 0 ≤ C i) {K : ℝ} (hK : 0 ≤ K)
    (hnorm : ∀ y : F, ‖y‖ ≤ K * ∑ i, (‖solution i y‖ + ‖timeDeriv i y‖))
    (hbound : ∀ (i) (x : D),
      ‖solution i (f x)‖ + ‖timeDeriv i (f x)‖ ≤ C i * ‖source i x‖) :
    ∃! G : E →L[ℝ] F,
      (∀ x : D, G x = f x) ∧
      (∀ (i) (x : E), ‖solution i (G x)‖ + ‖timeDeriv i (G x)‖ ≤ C i * ‖source i x‖) ∧
      ∀ R : Set (E × F), IsClosed R → (∀ x : D, ((x : E), f x) ∈ R) →
        ∀ x : E, (x, G x) ∈ R := by
  let p := fun i ↦ (normSeminorm ℝ (X i)).comp (source i).toLinearMap
  let q := fun i ↦ (normSeminorm ℝ (Y i)).comp (solution i).toLinearMap +
    (normSeminorm ℝ (Z i)).comp (timeDeriv i).toLinearMap
  have hp_apply (i) (x : E) : p i x = ‖source i x‖ := by
    simp only [p, Seminorm.comp_apply, coe_normSeminorm, ContinuousLinearMap.coe_coe]
  have hq_apply (i) (y : F) : q i y = ‖solution i y‖ + ‖timeDeriv i y‖ := by
    simp only [q, add_apply, Seminorm.comp_apply, coe_normSeminorm,
      ContinuousLinearMap.coe_coe]
  have hp (i) : Continuous (p i) := by
    rw [show (p i : E → ℝ) = (fun x ↦ ‖source i x‖) from funext (hp_apply i)]
    exact (source i).continuous.norm
  have hq (i) : Continuous (q i) := by
    rw [show (q i : F → ℝ) = (fun y ↦ ‖solution i y‖ + ‖timeDeriv i y‖) from
      funext (hq_apply i)]
    exact (solution i).continuous.norm.add (timeDeriv i).continuous.norm
  simpa only [hp_apply, hq_apply] using
    existsUnique_linear_extension_of_seminorm_bounds hD f p q hp hq C hC hK
      (by simpa only [hq_apply] using hnorm)
      (by simpa only [hp_apply, hq_apply] using hbound)

end NLW
