module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import NLW.Angular.ConeCounting

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Finite chart operators

A square-sum estimate for the chart maps bounds the transferred operator and its
quadratic errors uniformly in the number of charts. Disjoint real cutoffs on
complex Hilbert-space-valued L² give the square-sum estimate before or after
isometric transfer to chart coordinates.
-/

public section

open MeasureTheory
open scoped BigOperators InnerProduct InnerProductSpace

namespace NLW

section Hilbert

variable {ι 𝕜 H : Type*} {G : ι → Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace 𝕜 (G i)]
  [∀ i, CompleteSpace (G i)]

/-- Transfer a finite family of chart operators to the ambient Hilbert space. -/
noncomputable def chartOperatorSum (s : Finset ι) (B : ∀ i, H →L[𝕜] G i)
    (M : ∀ i, G i →L[𝕜] G i) : H →L[𝕜] H :=
  ∑ i ∈ s, (B i)† ∘L M i ∘L B i

/-- Pairing the transferred operator applies the chart map to both arguments. -/
theorem inner_chartOperatorSum (s : Finset ι) (B : ∀ i, H →L[𝕜] G i)
    (M : ∀ i, G i →L[𝕜] G i) (u v : H) :
    ⟪chartOperatorSum s B M u, v⟫_𝕜 = ∑ i ∈ s, ⟪M i (B i u), B i v⟫_𝕜 := by
  simp only [chartOperatorSum, sum_apply, sum_inner,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]

/-- A simultaneous square-sum bound transfers a common operator norm bound to
mixed ambient pairings with the same constant. -/
theorem norm_inner_chartOperatorSum_le (s : Finset ι) (B : ∀ i, H →L[𝕜] G i)
    (M : ∀ i, G i →L[𝕜] G i) {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ i ∈ s, ‖M i‖ ≤ C)
    (hB : ∀ u, ∑ i ∈ s, ‖B i u‖ ^ 2 ≤ ‖u‖ ^ 2) (u v : H) :
    ‖⟪chartOperatorSum s B M u, v⟫_𝕜‖ ≤ C * (‖u‖ * ‖v‖) := by
  have hcs : ∑ i ∈ s, ‖B i u‖ * ‖B i v‖ ≤ ‖u‖ * ‖v‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [mul_pow]
    exact (Finset.sum_mul_sq_le_sq_mul_sq s _ _).trans
      (mul_le_mul (hB u) (hB v) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _))
  rw [inner_chartOperatorSum]
  calc
    _ ≤ ∑ i ∈ s, ‖⟪M i (B i u), B i v⟫_𝕜‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, C * (‖B i u‖ * ‖B i v‖) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← mul_assoc]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (((M i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM i hi) (norm_nonneg _)))
        (norm_nonneg _))
    _ ≤ C * (‖u‖ * ‖v‖) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hcs hC

/-- The ambient operator norm is bounded by the common chart bound. -/
theorem norm_chartOperatorSum_le (s : Finset ι) (B : ∀ i, H →L[𝕜] G i)
    (M : ∀ i, G i →L[𝕜] G i) {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ i ∈ s, ‖M i‖ ≤ C)
    (hB : ∀ u, ∑ i ∈ s, ‖B i u‖ ^ 2 ≤ ‖u‖ ^ 2) :
    ‖chartOperatorSum s B M‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u
  let v := chartOperatorSum s B M u
  change ‖v‖ ≤ C * ‖u‖
  by_cases hv : ‖v‖ = 0
  · rw [hv]
    exact mul_nonneg hC (norm_nonneg _)
  have h := norm_inner_chartOperatorSum_le s B M hC hM hB u v
  change ‖⟪v, v⟫_𝕜‖ ≤ C * (‖u‖ * ‖v‖) at h
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), pow_two, ← mul_assoc] at h
  exact le_of_mul_le_mul_right h (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv))

/-- A finite transfer of self-adjoint chart operators is self-adjoint. -/
theorem isSelfAdjoint_chartOperatorSum (s : Finset ι) (B : ∀ i, H →L[𝕜] G i)
    (M : ∀ i, G i →L[𝕜] G i) (hM : ∀ i ∈ s, IsSelfAdjoint (M i)) :
    IsSelfAdjoint (chartOperatorSum s B M) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', chartOperatorSum, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    (hM i hi).adjoint_eq, ContinuousLinearMap.comp_assoc]

/-- A vector killed by all chart maps is killed by the transferred operator. -/
theorem chartOperatorSum_apply_eq_zero (s : Finset ι) (B : ∀ i, H →L[𝕜] G i)
    (M : ∀ i, G i →L[𝕜] G i) (u : H) (hu : ∀ i ∈ s, B i u = 0) :
    chartOperatorSum s B M u = 0 := by
  rw [chartOperatorSum, sum_apply]
  exact Finset.sum_eq_zero fun i hi ↦ by simp only [ContinuousLinearMap.comp_apply, hu i hi, map_zero]

/-- A common self-adjoint localization fixing the chart maps can be inserted
on either side of the transferred operator. -/
theorem chartOperatorSum_supported (s : Finset ι) (B : ∀ i, H →L[𝕜] G i)
    (M : ∀ i, G i →L[𝕜] G i) (P : H →L[𝕜] H) (hP : IsSelfAdjoint P)
    (hBP : ∀ i ∈ s, ∀ u, B i (P u) = B i u) :
    chartOperatorSum s B M ∘L P = chartOperatorSum s B M ∧
      P ∘L chartOperatorSum s B M = chartOperatorSum s B M := by
  constructor
  · ext u : 1
    apply ext_inner_right 𝕜
    intro v
    simp only [ContinuousLinearMap.comp_apply, inner_chartOperatorSum]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hBP i hi]
  · ext u : 1
    apply ext_inner_right 𝕜
    intro v
    change ⟪P (chartOperatorSum s B M u), v⟫_𝕜 = _
    rw [← ContinuousLinearMap.adjoint_inner_right, hP.adjoint_eq]
    simp only [inner_chartOperatorSum]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hBP i hi]

/-- Uniform local errors in real quadratic pairings transfer with the same
constant against the squared ambient norm. -/
theorem abs_re_inner_chartOperatorSum_sub_le (s : Finset ι) (B : ∀ i, H →L[𝕜] G i)
    (M : ∀ i, G i →L[𝕜] G i) (q : ∀ i, G i → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hB : ∀ u, ∑ i ∈ s, ‖B i u‖ ^ 2 ≤ ‖u‖ ^ 2)
    (hq : ∀ i ∈ s, ∀ w, |RCLike.re ⟪M i w, w⟫_𝕜 - q i w| ≤ δ * ‖w‖ ^ 2)
    (u : H) :
    |RCLike.re ⟪chartOperatorSum s B M u, u⟫_𝕜 - ∑ i ∈ s, q i (B i u)| ≤ δ * ‖u‖ ^ 2 := by
  rw [inner_chartOperatorSum, map_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ s, |RCLike.re ⟪M i (B i u), B i u⟫_𝕜 - q i (B i u)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, δ * ‖B i u‖ ^ 2 := Finset.sum_le_sum fun i hi ↦ hq i hi _
    _ ≤ δ * ‖u‖ ^ 2 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hB u) hδ

end Hilbert

section Localization

variable {α F : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

local notation "L2μ" => Lp F 2 μ

/-- Pointwise multiplication by a measurable real chart cutoff on L². -/
noncomputable def l2ChartCutoff (χ : α → ℝ) (hχ : Measurable χ)
    (hbound : ∀ x, |χ x| ≤ 1) : L2μ →L[ℂ] L2μ :=
  LinearMap.mkContinuous
    { toFun := l2Cutoff χ hχ hbound
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [l2Cutoff_coeFn χ hχ hbound (u + v),
          l2Cutoff_coeFn χ hχ hbound u, l2Cutoff_coeFn χ hχ hbound v,
          Lp.coeFn_add u v, Lp.coeFn_add (l2Cutoff χ hχ hbound u) (l2Cutoff χ hχ hbound v)]
          with x huv hu hv hin hout
        rw [huv, hin, hout, Pi.add_apply, Pi.add_apply, hu, hv]
        exact smul_add _ _ _
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [l2Cutoff_coeFn χ hχ hbound (c • u),
          l2Cutoff_coeFn χ hχ hbound u, Lp.coeFn_smul c u,
          Lp.coeFn_smul c (l2Cutoff χ hχ hbound u)] with x hcu hu hin hout
        rw [RingHom.id_apply, hcu, hin, hout]
        change (χ x : ℂ) • (c • u x) = c • l2Cutoff χ hχ hbound u x
        rw [hu]
        exact smul_comm _ _ _ } 1
    (fun u ↦ by
      change ‖l2Cutoff χ hχ hbound u‖ ≤ 1 * ‖u‖
      rw [one_mul]
      exact norm_l2Cutoff_le χ hχ hbound u)

/-- Applying the continuous cutoff gives the underlying L² multiplier. -/
theorem l2ChartCutoff_apply (χ : α → ℝ) (hχ : Measurable χ)
    (hbound : ∀ x, |χ x| ≤ 1) (u : L2μ) :
    l2ChartCutoff χ hχ hbound u = l2Cutoff χ hχ hbound u := by
  rw [l2ChartCutoff, LinearMap.mkContinuous_apply]
  rfl

/-- The chart cutoff acts by multiplication on almost-everywhere representatives. -/
theorem l2ChartCutoff_coeFn (χ : α → ℝ) (hχ : Measurable χ)
    (hbound : ∀ x, |χ x| ≤ 1) (u : L2μ) :
    l2ChartCutoff χ hχ hbound u =ᵐ[μ] fun x ↦ (χ x : ℂ) • u x :=
  l2Cutoff_coeFn χ hχ hbound u

/-- Real chart cutoffs are self-adjoint. -/
theorem isSelfAdjoint_l2ChartCutoff [CompleteSpace F]
    (χ : α → ℝ) (hχ : Measurable χ) (hbound : ∀ x, |χ x| ≤ 1) :
    IsSelfAdjoint (l2ChartCutoff (F := F) (μ := μ) χ hχ hbound) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  exact inner_l2Cutoff_left χ hχ hbound

/-- Localized chart coordinates are obtained by a cutoff followed by coordinate transfer. -/
noncomputable def l2ChartMap {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (T : L2μ →L[ℂ] G) (χ : α → ℝ) (hχ : Measurable χ)
    (hbound : ∀ x, |χ x| ≤ 1) : L2μ →L[ℂ] G :=
  T ∘L l2ChartCutoff χ hχ hbound

/-- Applying the chart map multiplies by the cutoff before transfer. -/
theorem l2ChartMap_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (T : L2μ →L[ℂ] G) (χ : α → ℝ) (hχ : Measurable χ)
    (hbound : ∀ x, |χ x| ≤ 1) (u : L2μ) :
    l2ChartMap T χ hχ hbound u = T (l2Cutoff χ hχ hbound u) := by
  rw [l2ChartMap, ContinuousLinearMap.comp_apply, l2ChartCutoff_apply]

/-- A contractive coordinate transfer makes the localized chart map contractive. -/
theorem norm_l2ChartMap_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (T : L2μ →L[ℂ] G) (hT : ‖T‖ ≤ 1) (χ : α → ℝ) (hχ : Measurable χ)
    (hbound : ∀ x, |χ x| ≤ 1) : ‖l2ChartMap T χ hχ hbound‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [l2ChartMap_apply, one_mul]
  exact ((T.le_of_opNorm_le hT _).trans_eq (one_mul _)).trans
    (norm_l2Cutoff_le χ hχ hbound u)

/-- Disjoint spatial cutoffs have total squared L² norm at most the squared input
norm, also after a separate contractive coordinate transfer on each chart. -/
theorem sum_norm_sq_l2ChartMap_le {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    (s : Finset ι) (T : ∀ i, L2μ →L[ℂ] G i) (hT : ∀ i ∈ s, ‖T i‖ ≤ 1)
    (χ : ι → α → ℝ) (hχ : ∀ i, Measurable (χ i)) (hbound : ∀ i x, |χ i x| ≤ 1)
    (hdisj : (↑s : Set ι).PairwiseDisjoint (fun i ↦ Function.support (χ i))) (u : L2μ) :
    ∑ i ∈ s, ‖l2ChartMap (T i) (χ i) (hχ i) (hbound i) u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  calc
    _ ≤ ∑ i ∈ s, ‖l2Cutoff (χ i) (hχ i) (hbound i) u‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      change ‖T i (l2Cutoff (χ i) (hχ i) (hbound i) u)‖ ≤ ‖l2Cutoff (χ i) (hχ i) (hbound i) u‖
      simpa only [one_mul] using (T i).le_of_opNorm_le (hT i hi)
        (l2Cutoff (χ i) (hχ i) (hbound i) u)
    _ ≤ ‖u‖ ^ 2 := by
      simpa only [Set.compl_empty, Set.inter_univ, Set.indicator_univ] using
        sum_norm_sq_l2Cutoff_compl_le s MeasurableSet.empty χ hχ hbound
          (by simpa only [Set.compl_empty, Set.inter_univ] using hdisj) u

/-- A cutoff supported in a measurable region is unchanged by restricting its input there. -/
theorem l2ChartCutoff_comp_indicator {U : Set α} (hU : MeasurableSet U)
    (χ : α → ℝ) (hχ : Measurable χ) (hbound : ∀ x, |χ x| ≤ 1)
    (hsupp : Function.support χ ⊆ U) (u : L2μ) :
    l2ChartCutoff χ hχ hbound
      (l2ChartCutoff (U.indicator fun _ ↦ 1) (measurable_const.indicator hU)
        (abs_indicator_le_one fun _ ↦ abs_one.le) u) = l2ChartCutoff χ hχ hbound u := by
  let P : L2μ →L[ℂ] L2μ := l2ChartCutoff (U.indicator fun _ ↦ 1)
    (measurable_const.indicator hU) (abs_indicator_le_one fun _ ↦ abs_one.le)
  change l2ChartCutoff χ hχ hbound (P u) = l2ChartCutoff χ hχ hbound u
  apply Lp.ext
  filter_upwards [l2ChartCutoff_coeFn χ hχ hbound (P u), l2ChartCutoff_coeFn χ hχ hbound u,
    l2ChartCutoff_coeFn (U.indicator fun _ ↦ 1) (measurable_const.indicator hU)
      (abs_indicator_le_one fun _ ↦ abs_one.le) u] with x hleft hright hP
  change P u x = ((U.indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ) • u x at hP
  rw [hleft, hright, hP]
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx, Complex.ofReal_one, one_smul]
  · have hzero : χ x = 0 := by
      by_contra hne
      exact hx (hsupp (Function.mem_support.mpr hne))
    simp only [hzero, Complex.ofReal_zero, zero_smul]

/-- The chart sum absorbs the sharp cutoff to any measurable region containing
all chart supports, on both the input and the output. -/
theorem chartOperatorSum_l2ChartMap_supported [CompleteSpace F]
    {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]
    [∀ i, CompleteSpace (G i)]
    (s : Finset ι) (T : ∀ i, L2μ →L[ℂ] G i)
    (χ : ι → α → ℝ) (hχ : ∀ i, Measurable (χ i)) (hbound : ∀ i x, |χ i x| ≤ 1)
    (M : ∀ i, G i →L[ℂ] G i) {U : Set α} (hU : MeasurableSet U)
    (hsupp : ∀ i ∈ s, Function.support (χ i) ⊆ U) :
    let P : L2μ →L[ℂ] L2μ := l2ChartCutoff (U.indicator fun _ ↦ 1)
      (measurable_const.indicator hU) (abs_indicator_le_one fun _ ↦ abs_one.le)
    let S := chartOperatorSum s (fun i ↦ l2ChartMap (T i) (χ i) (hχ i) (hbound i)) M
    S ∘L P = S ∧ P ∘L S = S := by
  apply chartOperatorSum_supported
  · exact isSelfAdjoint_l2ChartCutoff _ _ _
  · intro i hi u
    exact congrArg (T i)
      (l2ChartCutoff_comp_indicator hU (χ i) (hχ i) (hbound i) (hsupp i hi) u)

/-- The transferred chart sum is zero almost everywhere off a measurable region
containing the supports of the cutoffs. -/
theorem chartOperatorSum_l2ChartMap_ae_zero_off [CompleteSpace F]
    {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]
    [∀ i, CompleteSpace (G i)]
    (s : Finset ι) (T : ∀ i, L2μ →L[ℂ] G i)
    (χ : ι → α → ℝ) (hχ : ∀ i, Measurable (χ i)) (hbound : ∀ i x, |χ i x| ≤ 1)
    (M : ∀ i, G i →L[ℂ] G i) {U : Set α} (hU : MeasurableSet U)
    (hsupp : ∀ i ∈ s, Function.support (χ i) ⊆ U) (u : L2μ) :
    ∀ᵐ x ∂μ, x ∉ U →
      chartOperatorSum s (fun i ↦ l2ChartMap (T i) (χ i) (hχ i) (hbound i)) M u x = 0 := by
  let S := chartOperatorSum s (fun i ↦ l2ChartMap (T i) (χ i) (hχ i) (hbound i)) M
  have hfix : l2ChartCutoff (U.indicator fun _ ↦ 1) (measurable_const.indicator hU)
      (abs_indicator_le_one fun _ ↦ abs_one.le) (S u) = S u :=
    DFunLike.congr_fun (chartOperatorSum_l2ChartMap_supported s T χ hχ hbound M hU hsupp).2 u
  filter_upwards [l2ChartCutoff_coeFn (U.indicator fun _ ↦ 1) (measurable_const.indicator hU)
    (abs_indicator_le_one fun _ ↦ abs_one.le) (S u)] with x hx hxU
  rw [hfix] at hx
  change S u x = 0
  rw [hx, Set.indicator_of_notMem hxU, Complex.ofReal_zero, zero_smul]

end Localization

end NLW
