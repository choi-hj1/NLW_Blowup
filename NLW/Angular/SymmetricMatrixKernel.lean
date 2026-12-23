module

public import NLW.Angular.SymmetricKernel
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Ring

/-! # Symmetric averaging on finite arrays

The array norm is the Hilbert sum of the scalar real L² norms. Entrywise bounds
on the coefficient give a factor of the number of components in matrix estimates.
-/

public section

open MeasureTheory Filter
open scoped BigOperators ENNReal NNReal

namespace NLW

/-- Finite arrays of real L² functions with the Hilbert sum norm. -/
abbrev L2Array (ι : Type*) {X : Type*} [MeasurableSpace X] (μ : Measure X) :=
  PiLp 2 (fun _ : ι ↦ Lp ℝ 2 μ)

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] {μ : Measure X}

private noncomputable def arrayOfRows (T : ι → L2Array ι μ →L[ℝ] Lp ℝ 2 μ) :
    L2Array ι μ →L[ℝ] L2Array ι μ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ Lp ℝ 2 μ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi T)

omit [Fintype ι] in
private theorem arrayOfRows_apply (T : ι → L2Array ι μ →L[ℝ] Lp ℝ 2 μ)
    (f : L2Array ι μ) (i : ι) : arrayOfRows T f i = T i f :=
  rfl

private noncomputable def arrayOfBlocks (T : ι → ι → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
    L2Array ι μ →L[ℝ] L2Array ι μ :=
  arrayOfRows fun i ↦ ∑ j, (T i j).comp (PiLp.proj 2 (fun _ : ι ↦ Lp ℝ 2 μ) j)

private theorem arrayOfBlocks_apply (T : ι → ι → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (f : L2Array ι μ) (i : ι) : arrayOfBlocks T f i = ∑ j, T i j (f j) := by
  rw [arrayOfBlocks, arrayOfRows_apply, sum_apply]
  rfl

private theorem norm_arrayOfBlocks_le (T : ι → ι → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    {D : ℝ} (hD : 0 ≤ D) (hT : ∀ i j, ‖T i j‖ ≤ D) :
    ‖arrayOfBlocks T‖ ≤ (Fintype.card ι : ℝ) * D := by
  have hcard : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hcard hD)
  intro f
  have hrow (i : ι) : ‖arrayOfBlocks T f i‖ ≤ D * ∑ j, ‖f j‖ := by
    rw [arrayOfBlocks_apply, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
      ((T i j).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hT i j) (norm_nonneg _)))
  have hsum : (∑ j, ‖f j‖) ^ 2 ≤ (Fintype.card ι : ℝ) * ‖f‖ ^ 2 := by
    simpa [PiLp.norm_sq_eq_of_L2] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1 : ℝ)) (fun j ↦ ‖f j‖))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hcard hD) (norm_nonneg _))).mp
  calc
    ‖arrayOfBlocks T f‖ ^ 2 ≤ ∑ _ : ι, (D * ∑ j, ‖f j‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2
    _ = (Fintype.card ι : ℝ) * D ^ 2 * (∑ j, ‖f j‖) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, mul_assoc]
    _ ≤ ((Fintype.card ι : ℝ) * D ^ 2) * ((Fintype.card ι : ℝ) * ‖f‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hcard (sq_nonneg _))
    _ = _ := by ring

/-- Multiplication on finite arrays by a matrix with bounded measurable entries. -/
noncomputable def l2MatrixMultiplier {a : X → Matrix ι ι ℝ}
    (ha : ∀ i j, Measurable (fun x ↦ a x i j)) {B : ℝ≥0}
    (hB : ∀ x i j, ‖a x i j‖ ≤ B) : L2Array ι μ →L[ℝ] L2Array ι μ :=
  arrayOfBlocks fun i j ↦ l2ScalarMultiplier (ha i j) (fun x ↦ hB x i j)

/-- A row of the matrix multiplier is the sum of the scalar multipliers. -/
theorem l2MatrixMultiplier_apply {a : X → Matrix ι ι ℝ}
    (ha : ∀ i j, Measurable (fun x ↦ a x i j)) {B : ℝ≥0}
    (hB : ∀ x i j, ‖a x i j‖ ≤ B) (f : L2Array ι μ) (i : ι) :
    l2MatrixMultiplier ha hB f i =
      ∑ j, l2ScalarMultiplier (ha i j) (fun x ↦ hB x i j) (f j) :=
  arrayOfBlocks_apply _ f i

/-- The array multiplier agrees almost everywhere with pointwise matrix multiplication. -/
theorem l2MatrixMultiplier_apply_ae {a : X → Matrix ι ι ℝ}
    (ha : ∀ i j, Measurable (fun x ↦ a x i j)) {B : ℝ≥0}
    (hB : ∀ x i j, ‖a x i j‖ ≤ B) (f : L2Array ι μ) :
    ∀ᵐ x ∂μ, ∀ i, l2MatrixMultiplier ha hB f i x = ∑ j, a x i j * f j x := by
  refine eventually_all.mpr fun i ↦ ?_
  rw [l2MatrixMultiplier_apply]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun j ↦ l2ScalarMultiplier (ha i j) (fun x ↦ hB x i j) (f j)),
    eventually_all.mpr (fun j ↦ l2ScalarMultiplier_apply_ae (ha i j)
      (fun x ↦ hB x i j) (f j))] with x hsum hentry
  exact hsum.trans (Finset.sum_congr rfl fun j _ ↦ hentry j)

/-- An entrywise bound controls the operator norm of matrix multiplication. -/
theorem norm_l2MatrixMultiplier_le {a : X → Matrix ι ι ℝ}
    (ha : ∀ i j, Measurable (fun x ↦ a x i j)) {B : ℝ≥0}
    (hB : ∀ x i j, ‖a x i j‖ ≤ B) :
    ‖l2MatrixMultiplier (μ := μ) ha hB‖ ≤ (Fintype.card ι : ℝ) * B := by
  apply norm_arrayOfBlocks_le _ B.coe_nonneg
  intro i j
  apply ContinuousLinearMap.opNorm_le_bound _ B.coe_nonneg
  intro f
  rw [Lp.norm_def, Lp.norm_def f, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top f))
  rw [← ENNReal.ofReal_coe_nnreal]
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _) _ 2
  filter_upwards [l2ScalarMultiplier_apply_ae (ha i j) (fun x ↦ hB x i j) f] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (hB x i j) (norm_nonneg _)

namespace SymmetricAveragingKernel

variable [SFinite μ] (K : SymmetricAveragingKernel μ)

/-- Apply the same symmetric kernel to each component of a finite array. -/
noncomputable def arrayAverage : L2Array ι μ →L[ℝ] L2Array ι μ :=
  arrayOfRows fun i ↦ K.average.comp (PiLp.proj 2 (fun _ : ι ↦ Lp ℝ 2 μ) i)

omit [Fintype ι] in
/-- Each output component is the scalar average of the corresponding input component. -/
@[simp] theorem arrayAverage_apply (f : L2Array ι μ) (i : ι) :
    K.arrayAverage f i = K.average (f i) :=
  arrayOfRows_apply _ f i

/-- All components of array averaging are represented by their kernel integrals on a common
set of full measure. -/
theorem arrayAverage_apply_ae (f : L2Array ι μ) :
    ∀ᵐ x ∂μ, ∀ i, K.arrayAverage f i x = ∫ y, (K.weight (x, y) : ℝ) * f i y ∂μ := by
  exact eventually_all.mpr fun i ↦ by
    filter_upwards [K.average_apply_ae (f i)] with x hx
    rw [arrayAverage_apply]
    exact hx

/-- Componentwise symmetric averaging is a contraction for the Hilbert sum norm. -/
theorem norm_arrayAverage_le_one : ‖K.arrayAverage (ι := ι)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro i _
  rw [arrayAverage_apply]
  refine pow_le_pow_left₀ (norm_nonneg _) ((K.average.le_opNorm _).trans ?_) 2
  exact mul_le_of_le_one_left (norm_nonneg _) K.norm_average_le_one

/-- Componentwise symmetric averaging is symmetric for the Hilbert sum inner product. -/
theorem isSymmetric_arrayAverage :
    (K.arrayAverage (ι := ι) : L2Array ι μ →ₗ[ℝ] L2Array ι μ).IsSymmetric := by
  intro f g
  change inner ℝ (K.arrayAverage f) g = inner ℝ f (K.arrayAverage g)
  simp only [PiLp.inner_apply, arrayAverage_apply]
  exact Finset.sum_congr rfl fun i _ ↦ K.isSymmetric_average (f i) (g i)

/-- Componentwise symmetric averaging is self-adjoint. -/
theorem isSelfAdjoint_arrayAverage : IsSelfAdjoint (K.arrayAverage (ι := ι)) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr K.isSymmetric_arrayAverage

section Metric

variable [PseudoMetricSpace X] [OpensMeasurableSpace X]

/-- The matrix coefficient-difference kernel of a localized array average. Boundedness
of the coefficient is unnecessary for this integral realization. -/
noncomputable def localizedMatrixCommutator {τ C : ℝ≥0}
    (hsupp : ∀ x y, τ < dist x y → K.weight (x, y) = 0)
    {a : X → Matrix ι ι ℝ} (ha : ∀ i j, LipschitzWith C (fun x ↦ a x i j)) :
    L2Array ι μ →L[ℝ] L2Array ι μ :=
  arrayOfBlocks fun i j ↦ K.localizedCommutator hsupp (ha i j)

/-- Each row of the localized matrix commutator is a sum of scalar difference operators. -/
theorem localizedMatrixCommutator_apply {τ C : ℝ≥0}
    (hsupp : ∀ x y, τ < dist x y → K.weight (x, y) = 0)
    {a : X → Matrix ι ι ℝ} (ha : ∀ i j, LipschitzWith C (fun x ↦ a x i j))
    (f : L2Array ι μ) (i : ι) :
    K.localizedMatrixCommutator hsupp ha f i =
      ∑ j, K.localizedCommutator hsupp (ha i j) (f j) :=
  arrayOfBlocks_apply _ f i

/-- The coefficient-difference operator is represented almost everywhere by the sum
of the integrals against the matrix entries. -/
theorem localizedMatrixCommutator_apply_ae {τ C : ℝ≥0}
    (hsupp : ∀ x y, τ < dist x y → K.weight (x, y) = 0)
    {a : X → Matrix ι ι ℝ} (ha : ∀ i j, LipschitzWith C (fun x ↦ a x i j))
    (f : L2Array ι μ) :
    ∀ᵐ x ∂μ, ∀ i, K.localizedMatrixCommutator hsupp ha f i x =
      ∑ j, ∫ y, (K.weight (x, y) : ℝ) * (a y i j - a x i j) * f j y ∂μ := by
  refine eventually_all.mpr fun i ↦ ?_
  rw [localizedMatrixCommutator_apply]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun j ↦ K.localizedCommutator hsupp (ha i j) (f j)),
    eventually_all.mpr (fun j ↦ K.localizedCommutator_apply_ae hsupp (ha i j) (f j))]
    with x hsum hentry
  exact hsum.trans (Finset.sum_congr rfl fun j _ ↦ hentry j)

/-- Equivalently, the localized matrix commutator integrates the whole coefficient
difference against the input array in each row. -/
theorem localizedMatrixCommutator_apply_ae_integral {τ C : ℝ≥0}
    (hsupp : ∀ x y, τ < dist x y → K.weight (x, y) = 0)
    {a : X → Matrix ι ι ℝ} (ha : ∀ i j, LipschitzWith C (fun x ↦ a x i j))
    (f : L2Array ι μ) :
    ∀ᵐ x ∂μ, ∀ i, K.localizedMatrixCommutator hsupp ha f i x =
      ∫ y, (K.weight (x, y) : ℝ) * (∑ j, (a y i j - a x i j) * f j y) ∂μ := by
  have hint (i j : ι) : ∀ᵐ x ∂μ, Integrable
      (fun y ↦ (K.weight (x, y) : ℝ) * (a y i j - a x i j) * f j y) μ := by
    have hm := (ha i j).continuous.measurable
    refine K.ae_integrable_row (C := C * τ)
      (K.measurable_weight.coe_nnreal_real.mul
        ((hm.comp measurable_snd).sub (hm.comp measurable_fst))) ?_ (f j)
    rintro ⟨x, y⟩
    change ‖(K.weight (x, y) : ℝ) * (a y i j - a x i j)‖ ≤
      ((C * τ : ℝ≥0) : ℝ) * K.weight (x, y)
    rcases le_or_gt (dist x y) (τ : ℝ) with hnear | hfar
    · have hdiff : ‖a y i j - a x i j‖ ≤ (C : ℝ) * τ := by
        rw [← dist_eq_norm, dist_comm (a y i j)]
        exact ((ha i j).dist_le_mul x y).trans (mul_le_mul_of_nonneg_left hnear C.coe_nonneg)
      rw [norm_mul, Real.norm_of_nonneg (K.weight (x, y)).coe_nonneg, NNReal.coe_mul,
        mul_comm ((C : ℝ) * τ)]
      exact mul_le_mul_of_nonneg_left hdiff (K.weight (x, y)).coe_nonneg
    · rw [hsupp x y hfar, NNReal.coe_zero, zero_mul, norm_zero, mul_zero]
  filter_upwards [K.localizedMatrixCommutator_apply_ae hsupp ha f,
    eventually_all.mpr (fun i ↦ eventually_all.mpr (hint i))] with x hformula hx
  intro i
  calc
    _ = ∑ j, ∫ y, (K.weight (x, y) : ℝ) * (a y i j - a x i j) * f j y ∂μ :=
      hformula i
    _ = ∫ y, ∑ j, (K.weight (x, y) : ℝ) * (a y i j - a x i j) * f j y ∂μ :=
      (integral_finsetSum Finset.univ fun j _ ↦ hx i j).symm
    _ = _ := by simp only [Finset.mul_sum, mul_assoc]

/-- The difference operator costs at most the support radius times the entrywise
Lipschitz bound times the number of components. -/
theorem norm_localizedMatrixCommutator_le {τ C : ℝ≥0}
    (hsupp : ∀ x y, τ < dist x y → K.weight (x, y) = 0)
    {a : X → Matrix ι ι ℝ} (ha : ∀ i j, LipschitzWith C (fun x ↦ a x i j)) :
    ‖K.localizedMatrixCommutator hsupp ha‖ ≤ (Fintype.card ι : ℝ) * ((C : ℝ) * τ) :=
  norm_arrayOfBlocks_le _ (mul_nonneg C.coe_nonneg τ.coe_nonneg)
    (fun i j ↦ K.norm_localizedCommutator_le hsupp (ha i j))

/-- For a bounded matrix coefficient, the difference operator is the commutator
of componentwise averaging and matrix multiplication. -/
theorem localizedMatrixCommutator_eq_sub_comp {τ C B : ℝ≥0}
    (hsupp : ∀ x y, τ < dist x y → K.weight (x, y) = 0)
    {a : X → Matrix ι ι ℝ} (ha : ∀ i j, LipschitzWith C (fun x ↦ a x i j))
    (hB : ∀ x i j, ‖a x i j‖ ≤ B) :
    K.localizedMatrixCommutator hsupp ha =
      K.arrayAverage.comp (l2MatrixMultiplier (fun i j ↦ (ha i j).continuous.measurable) hB) -
      (l2MatrixMultiplier (fun i j ↦ (ha i j).continuous.measurable) hB).comp K.arrayAverage := by
  let M : L2Array ι μ →L[ℝ] L2Array ι μ :=
    l2MatrixMultiplier (fun i j ↦ (ha i j).continuous.measurable) hB
  apply ContinuousLinearMap.ext
  intro f
  apply (WithLp.equiv _ _).injective
  funext i
  change K.localizedMatrixCommutator hsupp ha f i =
    (K.arrayAverage (M f) - M (K.arrayAverage f)) i
  simp only [M, PiLp.sub_apply,
    arrayAverage_apply, localizedMatrixCommutator_apply, l2MatrixMultiplier_apply,
    map_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦
    DFunLike.congr_fun (K.localizedCommutator_eq_sub_comp hsupp (ha i j)
      (fun x ↦ hB x i j)) (f j)

/-- The commutator with a bounded Lipschitz matrix costs at most its entrywise
Lipschitz bound times the support radius and the array dimension. -/
theorem norm_arrayAverage_commutator_le {τ C B : ℝ≥0}
    (hsupp : ∀ x y, τ < dist x y → K.weight (x, y) = 0)
    {a : X → Matrix ι ι ℝ} (ha : ∀ i j, LipschitzWith C (fun x ↦ a x i j))
    (hB : ∀ x i j, ‖a x i j‖ ≤ B) :
    ‖K.arrayAverage.comp (l2MatrixMultiplier (fun i j ↦ (ha i j).continuous.measurable) hB) -
      (l2MatrixMultiplier (fun i j ↦ (ha i j).continuous.measurable) hB).comp K.arrayAverage‖ ≤
        (Fintype.card ι : ℝ) * ((C : ℝ) * τ) := by
  rw [← K.localizedMatrixCommutator_eq_sub_comp hsupp ha hB]
  exact K.norm_localizedMatrixCommutator_le hsupp ha

end Metric

/-- Pairing a bounded matrix derivative on two averaged fields costs the matrix entry
bound times the dimension and the product of the input norms. -/
theorem abs_inner_matrixMultiplier_arrayAverage_le {b : X → Matrix ι ι ℝ}
    (hb : ∀ i j, Measurable (fun x ↦ b x i j)) {B : ℝ≥0}
    (hB : ∀ x i j, ‖b x i j‖ ≤ B) (f g : L2Array ι μ) :
    |inner ℝ (l2MatrixMultiplier hb hB (K.arrayAverage f)) (K.arrayAverage g)| ≤
      (Fintype.card ι : ℝ) * B * (‖f‖ * ‖g‖) := by
  let P : L2Array ι μ →L[ℝ] L2Array ι μ := K.arrayAverage
  let M : L2Array ι μ →L[ℝ] L2Array ι μ := l2MatrixMultiplier hb hB
  let c : ℝ := (Fintype.card ι : ℝ) * B
  change |inner ℝ (M (P f)) (P g)| ≤ c * (‖f‖ * ‖g‖)
  have hP : ‖P‖ ≤ 1 := K.norm_arrayAverage_le_one (ι := ι)
  have hM : ‖M‖ ≤ c := norm_l2MatrixMultiplier_le (μ := μ) hb hB
  have havg (v : L2Array ι μ) : ‖P v‖ ≤ ‖v‖ :=
    (P.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) hP)
  have hc : 0 ≤ c := (norm_nonneg M).trans hM
  have hmul : ‖M (P f)‖ ≤ c * ‖f‖ :=
    (M.le_opNorm (P f)).trans
      ((mul_le_mul_of_nonneg_right hM (norm_nonneg (P f))).trans
        (mul_le_mul_of_nonneg_left (havg f) hc))
  calc
    _ ≤ ‖M (P f)‖ * ‖P g‖ := abs_real_inner_le_norm _ _
    _ ≤ (c * ‖f‖) * ‖g‖ :=
      mul_le_mul hmul (havg g) (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))
    _ = _ := mul_assoc _ _ _

end SymmetricAveragingKernel

end NLW
