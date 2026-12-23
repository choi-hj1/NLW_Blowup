module

public import NLW.Radial.JoinedEnergyInverse
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.LinearAlgebra.Matrix.Trace
public import NLW.Radial.CompactInverse
public import NLW.Acoustic.AcousticDirectionalAverages
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

import NLW.Cauchy.CompactIntegral
import NLW.Radial.EvenAxis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-! # Fixed-width kernel regularization of joined sources

Localized averages pair the field and its first derivative slots with kernels on the
extended charts. The differentiated exterior kernel in the radial divergence term
is kept separate from the kernel applied to the radial energy slot.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

section Overlap

/-- The shell's share of the overlap partition. The complementary share
is used in regular physical coordinates. -/
@[expose] noncomputable def joinedShellErrorCutoff (K κ : ℝ) : ℝ :=
  1 - Real.smoothTransition ((κ - 11 * K / 10) / (K / 5))

/-- The overlap cutoff is smooth in the radial variable. -/
theorem contDiff_joinedShellErrorCutoff (K : ℝ) :
    ContDiff ℝ ∞ (joinedShellErrorCutoff K) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))

/-- At and beyond the upper overlap threshold the shell term vanishes. -/
theorem joinedShellErrorCutoff_eq_zero {K κ : ℝ} (hK : 0 < K)
    (hκ : 13 * K / 10 ≤ κ) : joinedShellErrorCutoff K κ = 0 := by
  rw [joinedShellErrorCutoff, Real.smoothTransition.one_of_one_le, sub_self]
  exact (le_div_iff₀ (by positivity)).2 (by linarith)

/-- Up to the lower overlap threshold the physical-coordinate term vanishes. -/
theorem joinedShellErrorCutoff_eq_one {K κ : ℝ} (hK : 0 < K)
    (hκ : κ ≤ 11 * K / 10) : joinedShellErrorCutoff K κ = 1 := by
  rw [joinedShellErrorCutoff, Real.smoothTransition.zero_of_nonpos, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hκ) (by positivity)

/-- The two localized coefficients sum to the original coefficient in a common chart. -/
theorem joined_error_partition (K κ c : ℝ) :
    joinedShellErrorCutoff K κ * c + (1 - joinedShellErrorCutoff K κ) * c = c := by
  rw [← add_mul, add_sub_cancel, one_mul]

end Overlap

section Kernels

variable {X Z : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Z]
variable [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ]

/-- Pair an energy slot against a continuous test kernel. -/
noncomputable def joinedKernelPairing (w : C(X, ℝ)) : Lp ℝ 2 μ →L[ℝ] ℝ :=
  (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing μ 2 2 (ContinuousMap.toLp 2 μ ℝ w)

/-- The kernel pairing is the integral against the chosen representative of the energy slot. -/
theorem joinedKernelPairing_apply (w : C(X, ℝ)) (u : Lp ℝ 2 μ) :
    joinedKernelPairing μ w u = ∫ y, w y * u y ∂μ := by
  rw [joinedKernelPairing, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) μ w] with y hy
  change ContinuousMap.toLp 2 μ ℝ w y = w y at hy
  change ContinuousMap.toLp 2 μ ℝ w y * u y = w y * u y
  rw [hy]

/-- A jointly continuous kernel defines a continuous family of bounded energy pairings. -/
noncomputable def joinedKernelFamily (k : C(Z × X, ℝ)) : C(Z, Lp ℝ 2 μ →L[ℝ] ℝ) where
  toFun z := joinedKernelPairing μ (k.curry z)
  continuous_toFun :=
    ((ContinuousLinearMap.lsmul ℝ ℝ).lpPairing μ 2 2).continuous.comp
      ((ContinuousMap.toLp 2 μ ℝ).continuous.comp k.curry.continuous)

/-- Evaluation of the chart kernel against an energy slot. -/
theorem joinedKernelFamily_apply (k : C(Z × X, ℝ)) (z : Z) (u : Lp ℝ 2 μ) :
    joinedKernelFamily μ k z u = ∫ y, k (z, y) * u y ∂μ :=
  joinedKernelPairing_apply μ (k.curry z) u

/-- A radial or chart-direction derivative of the inner average differentiates
its kernel against the given energy slot. The slot is only in L². -/
theorem hasDerivAt_joinedKernelFamily (k k' : C(ℝ × X, ℝ)) (u : Lp ℝ 2 μ)
    (hD : ∀ t y, HasDerivAt (fun r ↦ k (r, y)) (k' (t, y)) t) (t : ℝ) :
    HasDerivAt (fun r ↦ joinedKernelFamily μ k r u) (joinedKernelFamily μ k' t u) t := by
  simp_rw [joinedKernelFamily_apply]
  let J := Icc (t - 1) (t + 1)
  let _ : CompactSpace J := isCompact_iff_compactSpace.1 isCompact_Icc
  let b : C(J × X, ℝ) :=
    ⟨fun p ↦ k' (p.1.1, p.2),
      k'.continuous.comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)⟩
  have hfun (r : ℝ) : Continuous (fun y ↦ k (r, y)) := (k.curry r).continuous
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (s := Ioo (t - 1) (t + 1))
    (F := fun r y ↦ k (r, y) * u y) (F' := fun r y ↦ k' (r, y) * u y)
    (bound := fun y ↦ ‖b‖ * ‖u y‖)
    (Ioo_mem_nhds (by linarith) (by linarith)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun r ↦ (hfun r).aestronglyMeasurable.mul (Lp.memLp u).aestronglyMeasurable
  · exact (ContinuousMap.memLp (p := 2) (μ := μ) ℝ (k.curry t)).integrable_mul (Lp.memLp u)
  · exact (k'.curry t).continuous.aestronglyMeasurable.mul (Lp.memLp u).aestronglyMeasurable
  · exact Eventually.of_forall fun y r hr ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (ContinuousMap.norm_coe_le_norm b (⟨r, Ioo_subset_Icc_self hr⟩, y)) (norm_nonneg _)
  · exact (((Lp.memLp u).integrable (by norm_num)).norm.const_mul ‖b‖)
  · exact Eventually.of_forall fun y r _ ↦ (hD r y).mul_const (u y)

end Kernels

section Family

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluate a norm-continuous family of functionals on a compact set. -/
@[expose] noncomputable def joinedKernelOperator (k : C(X, E →L[ℝ] ℝ)) : E →L[ℝ] C(X, ℝ) := by
  let f : E →ₗ[ℝ] C(X, ℝ) :=
    { toFun := fun u ↦ ⟨fun x ↦ k x u, (ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
        k.continuous⟩
      map_add' := fun u v ↦ ContinuousMap.ext fun x ↦ (k x).map_add u v
      map_smul' := fun c u ↦ ContinuousMap.ext fun x ↦ (k x).map_smul c u }
  refine f.mkContinuous ‖k‖ fun u ↦
    (ContinuousMap.norm_le (f u) (mul_nonneg (norm_nonneg k) (norm_nonneg u))).2 fun x ↦ ?_
  exact ((k x).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm k x) (norm_nonneg u))

/-- Evaluation of the operator at an output point. -/
theorem joinedKernelOperator_apply (k : C(X, E →L[ℝ] ℝ)) (u : E) (x : X) :
    joinedKernelOperator k u x = k x u := rfl

private theorem norm_joinedKernelOperator_apply_le
    (k : C(X, E →L[ℝ] ℝ)) {u : E} (hu : ‖u‖ ≤ 1) (x : X) :
    ‖joinedKernelOperator k u x‖ ≤ ‖k x‖ := by
  rw [joinedKernelOperator_apply]
  exact ((k x).le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg _) hu)

private theorem dist_joinedKernelOperator_apply_le
    (k : C(X, E →L[ℝ] ℝ)) {u : E} (hu : ‖u‖ ≤ 1) (x y : X) :
    dist (joinedKernelOperator k u x) (joinedKernelOperator k u y) ≤ ‖k x - k y‖ := by
  rw [joinedKernelOperator_apply, joinedKernelOperator_apply, dist_eq_norm]
  change ‖(k x - k y) u‖ ≤ ‖k x - k y‖
  exact ((k x - k y).le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg _) hu)

/-- A norm-continuous family of testing functionals on a compact space
defines a compact operator into continuous functions. -/
theorem isCompactOperator_joinedKernelOperator (k : C(X, E →L[ℝ] ℝ)) :
    IsCompactOperator (joinedKernelOperator k) := by
  let P : Set (X → ℝ) := {f | (∀ x, ‖f x‖ ≤ ‖k x‖) ∧
    ∀ x y, dist (f x) (f y) ≤ ‖k x - k y‖}
  have hPclosed : IsClosed P := by
    simp only [P, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun x ↦ isClosed_le (continuous_apply x).norm continuous_const).inter
      (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_le ((continuous_apply x).dist (continuous_apply y)) continuous_const)
  have hP : IsCompact P := by
    apply IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun x ↦ isCompact_closedBall (0 : ℝ) ‖k x‖) hPclosed
    intro f hf x _
    simpa only [Metric.mem_closedBall, dist_zero_right] using hf.1 x
  let F : P → C(X, ℝ) := fun f ↦ ⟨f.1, by
    rw [continuous_iff_continuousAt]
    intro x
    apply Metric.continuousAt_iff'.2
    intro ε hε
    filter_upwards [(k.continuous.continuousAt (x := x)).eventually
      (Metric.ball_mem_nhds (k x) hε)] with y hy
    exact (f.2.2 y x).trans_lt (by simpa only [Metric.mem_ball, dist_eq_norm] using hy)⟩
  have hF : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro f
    apply Metric.continuousAt_iff'.2
    intro ε hε
    let U : X → Set X := fun x ↦ k ⁻¹' Metric.ball (k x) (ε / 4)
    have hsmall : 0 < ε / 4 := by positivity
    obtain ⟨s, hs⟩ := finite_cover_nhds (U := U) fun x ↦
      k.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hsmall)
    have hev (x : X) : ∀ᶠ g : P in 𝓝 f, dist (g.1 x) (f.1 x) < ε / 4 := by
      have h : Continuous (fun g : P ↦ g.1 x) :=
        (continuous_apply x).comp continuous_subtypeVal
      exact Metric.continuousAt_iff'.1 h.continuousAt _ hsmall
    filter_upwards [(Filter.eventually_all_finset s).2 (fun x _ ↦ hev x)] with g hg
    have hdist : dist (F g) (F f) ≤ 3 * (ε / 4) := by
      apply (ContinuousMap.dist_le (f := F g) (g := F f) (by positivity)).2
      intro y
      obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (hs.symm ▸ mem_univ y)
      have hy' : ‖k y - k x‖ < ε / 4 := by
        simpa only [U, mem_preimage, Metric.mem_ball, dist_eq_norm] using hy
      have h₁ := g.2.2 y x
      have h₂ := f.2.2 y x
      have h₃ := hg x hx
      change dist (g.1 y) (f.1 y) ≤ _
      calc
        dist (g.1 y) (f.1 y) ≤
            dist (g.1 y) (g.1 x) + dist (g.1 x) (f.1 x) + dist (f.1 x) (f.1 y) :=
          by
            have h₄ := dist_triangle (g.1 y) (f.1 x) (f.1 y)
            have h₅ := dist_triangle (g.1 y) (g.1 x) (f.1 x)
            linarith only [h₄, h₅]
        _ ≤ 3 * (ε / 4) := by
          rw [dist_comm (f.1 x)]
          linarith
    exact hdist.trans_lt (by linarith)
  let _ : CompactSpace P := isCompact_iff_compactSpace.1 hP
  refine (isCompactOperator_iff_exists_mem_nhds_image_subset_compact
    (joinedKernelOperator k)).2
    ⟨Metric.closedBall 0 1, Metric.closedBall_mem_nhds _ zero_lt_one, range F, isCompact_range hF, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hu' : ‖u‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hu
  refine ⟨⟨joinedKernelOperator k u, norm_joinedKernelOperator_apply_le k hu',
    dist_joinedKernelOperator_apply_le k hu'⟩, ?_⟩
  exact ContinuousMap.ext fun _ ↦ rfl

end Family

section ChartTerms

variable {X Y Z E S : Type*}
variable [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
variable [TopologicalSpace Z] [CompactSpace Z]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup S] [NormedSpace ℝ S]
variable (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]

/-- One chart summand of the averaged perturbation. The inner kernel tests the
chosen zeroth or first energy slot. A second-order term uses an inner kernel
differentiated once, with the other derivative read from its energy slot. -/
@[expose] noncomputable def joinedAveragedChartTerm (outer : C(Z × Y, ℝ)) (c : C(Y, ℝ))
    (inner : C(Y × X, ℝ)) (slot : E →L[ℝ] Lp ℝ 2 μ) : E →L[ℝ] C(Z, ℝ) :=
  (joinedKernelOperator (joinedKernelFamily ν outer)).comp
    ((ContinuousMap.toLp 2 ν ℝ).comp
      ((ContinuousLinearMap.mul ℝ C(Y, ℝ) c).comp
        ((joinedKernelOperator (joinedKernelFamily μ inner)).comp slot)))

/-- Both integrals in a localized chart term, evaluated on the energy data. -/
theorem joinedAveragedChartTerm_apply (outer : C(Z × Y, ℝ)) (c : C(Y, ℝ))
    (inner : C(Y × X, ℝ)) (slot : E →L[ℝ] Lp ℝ 2 μ) (u : E) (z : Z) :
    joinedAveragedChartTerm μ ν outer c inner slot u z =
      ∫ y, outer (z, y) * (c y * ∫ x, inner (y, x) * slot u x ∂μ) ∂ν := by
  let v := joinedKernelOperator (joinedKernelFamily μ inner) (slot u)
  change joinedKernelOperator (joinedKernelFamily ν outer) (ContinuousMap.toLp 2 ν ℝ (c * v)) z = _
  rw [joinedKernelOperator_apply, joinedKernelFamily_apply]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) ν (c * v)] with y hy
  change ContinuousMap.toLp 2 ν ℝ (c * v) y = c y * v y at hy
  rw [hy]
  congr 2
  exact (joinedKernelOperator_apply _ _ _).trans (joinedKernelFamily_apply _ _ _ _)

/-- A chart contribution remains compact after a bounded source transfer. -/
theorem isCompactOperator_joinedAveragedChartTerm (outer : C(Z × Y, ℝ)) (c : C(Y, ℝ))
    (inner : C(Y × X, ℝ)) (slot : E →L[ℝ] Lp ℝ 2 μ) (transfer : C(Z, ℝ) →L[ℝ] S) :
    IsCompactOperator (transfer.comp (joinedAveragedChartTerm μ ν outer c inner slot)) := by
  exact ((isCompactOperator_joinedKernelOperator (joinedKernelFamily ν outer)).comp_clm
    ((ContinuousMap.toLp 2 ν ℝ).comp
      ((ContinuousLinearMap.mul ℝ C(Y, ℝ) c).comp
        ((joinedKernelOperator (joinedKernelFamily μ inner)).comp slot)))).clm_comp transfer

/-- In the radial divergence term, the derivative outside the average acts
on the exterior kernel, while the interior kernel is paired with the radial energy slot. -/
theorem hasDerivAt_joinedAveragedRadialTerm (outer outerX : C(ℝ × Y, ℝ)) (P₁ : C(Y, ℝ))
    (inner : C(Y × X, ℝ)) (uX : Lp ℝ 2 μ)
    (hd : ∀ x y, HasDerivAt (fun t ↦ outer (t, y)) (outerX (x, y)) x) (x : ℝ) :
    HasDerivAt
      (fun t ↦ ∫ y, outer (t, y) * (P₁ y * ∫ q, inner (y, q) * uX q ∂μ) ∂ν)
      (∫ y, outerX (x, y) * (P₁ y * ∫ q, inner (y, q) * uX q ∂μ) ∂ν) x := by
  let v := joinedKernelOperator (joinedKernelFamily μ inner) uX
  have hv (y : Y) : v y = ∫ q, inner (y, q) * uX q ∂μ :=
    (joinedKernelOperator_apply _ _ _).trans (joinedKernelFamily_apply _ _ _ _)
  simp_rw [← hv]
  exact hasDerivAt_compact_integral (μ := ν)
    (F := fun t y ↦ outer (t, y) * (P₁ y * v y))
    (F' := fun t y ↦ outerX (t, y) * (P₁ y * v y))
    (outer.continuous.mul ((P₁.continuous.mul v.continuous).comp continuous_snd))
    (outerX.continuous.mul ((P₁.continuous.mul v.continuous).comp continuous_snd))
    (fun t y ↦ (hd t y).mul_const (P₁ y * v y)) x


/-- Restrict the differentiated exterior kernel of the radial divergence
term to its compact output interval. -/
@[expose] noncomputable def joinedRadialDivergenceChartTerm {a b : ℝ}
    (outerX : C(ℝ × Y, ℝ)) (P₁ : C(Y, ℝ)) (inner : C(Y × X, ℝ))
    (radialSlot : E →L[ℝ] Lp ℝ 2 μ) : E →L[ℝ] C(Icc a b, ℝ) :=
  joinedAveragedChartTerm μ ν
    (outerX.comp ⟨fun q ↦ (q.1.1, q.2),
      (continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd⟩) P₁ inner radialSlot

/-- The compact chart term for the radial divergence is the derivative of
the undifferentiated double average. -/
theorem joinedRadialDivergenceChartTerm_apply {a b : ℝ}
    (outer outerX : C(ℝ × Y, ℝ)) (P₁ : C(Y, ℝ)) (inner : C(Y × X, ℝ))
    (radialSlot : E →L[ℝ] Lp ℝ 2 μ)
    (hd : ∀ x y, HasDerivAt (fun t ↦ outer (t, y)) (outerX (x, y)) x)
    (u : E) (x : Icc a b) :
    joinedRadialDivergenceChartTerm μ ν outerX P₁ inner radialSlot u x =
      deriv (fun t ↦ ∫ y, outer (t, y) *
        (P₁ y * ∫ q, inner (y, q) * radialSlot u q ∂μ) ∂ν) x := by
  rw [joinedRadialDivergenceChartTerm, joinedAveragedChartTerm_apply]
  exact (hasDerivAt_joinedAveragedRadialTerm μ ν outer outerX P₁ inner (radialSlot u) hd x).deriv.symm

/-- The radial divergence remains compact after transferring its chart
output into the source space. -/
theorem isCompactOperator_joinedRadialDivergenceChartTerm {a b : ℝ}
    (outerX : C(ℝ × Y, ℝ)) (P₁ : C(Y, ℝ)) (inner : C(Y × X, ℝ))
    (radialSlot : E →L[ℝ] Lp ℝ 2 μ) (transfer : C(Icc a b, ℝ) →L[ℝ] S) :
    IsCompactOperator (transfer.comp
      (joinedRadialDivergenceChartTerm μ ν outerX P₁ inner radialSlot)) := by
  unfold joinedRadialDivergenceChartTerm
  exact isCompactOperator_joinedAveragedChartTerm μ ν _ P₁ inner radialSlot transfer

/-- A finite sum of localized integral terms is compact in the assembled
source space. Each term carries its own compact chart supports and transfer. -/
theorem isCompactOperator_sum_joinedAveragedChartTerms {ι : Type*}
    {X Y Z : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [∀ i, TopologicalSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    [∀ i, TopologicalSpace (Z i)] [∀ i, CompactSpace (Z i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (μ i)]
    (ν : ∀ i, Measure (Y i)) [∀ i, IsFiniteMeasure (ν i)]
    (indices : Finset ι) (outer : ∀ i, C(Z i × Y i, ℝ)) (c : ∀ i, C(Y i, ℝ))
    (inner : ∀ i, C(Y i × X i, ℝ)) (slot : ∀ i, E →L[ℝ] Lp ℝ 2 (μ i))
    (transfer : ∀ i, C(Z i, ℝ) →L[ℝ] S) :
    IsCompactOperator ((∑ i ∈ indices,
      (transfer i).comp (joinedAveragedChartTerm (μ i) (ν i) (outer i) (c i) (inner i) (slot i))) :
      E →L[ℝ] S) := by
  classical
  induction indices using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isCompactOperator_zero
  | insert i indices hi ih =>
    rw [Finset.sum_insert hi]
    exact (isCompactOperator_joinedAveragedChartTerm (μ i) (ν i)
      (outer i) (c i) (inner i) (slot i) (transfer i)).add ih

/-- The compact perturbation equivalence for a finite collection of localized
kernel terms, given injectivity of the perturbed continuous linear map. -/
theorem exists_equiv_add_sum_joinedAveragedChartTerms {ι : Type*}
    [CompleteSpace E] [CompleteSpace S]
    {X Y Z : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [∀ i, TopologicalSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    [∀ i, TopologicalSpace (Z i)] [∀ i, CompactSpace (Z i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (μ i)]
    (ν : ∀ i, Measure (Y i)) [∀ i, IsFiniteMeasure (ν i)]
    (indices : Finset ι) (outer : ∀ i, C(Z i × Y i, ℝ)) (c : ∀ i, C(Y i, ℝ))
    (inner : ∀ i, C(Y i × X i, ℝ)) (slot : ∀ i, E →L[ℝ] Lp ℝ 2 (μ i))
    (transfer : ∀ i, C(Z i, ℝ) →L[ℝ] S) (L : E ≃L[ℝ] S)
    (hinj : Function.Injective ((L : E →L[ℝ] S) + ∑ i ∈ indices,
      (transfer i).comp (joinedAveragedChartTerm (μ i) (ν i) (outer i) (c i) (inner i) (slot i)))) :
    ∃ A : E ≃L[ℝ] S, (A : E →L[ℝ] S) = (L : E →L[ℝ] S) + ∑ i ∈ indices,
      (transfer i).comp (joinedAveragedChartTerm (μ i) (ν i) (outer i) (c i) (inner i) (slot i)) := by
  have hK := isCompactOperator_sum_joinedAveragedChartTerms μ ν indices outer c inner slot transfer
  refine ⟨compactPerturbationEquiv L _ hK hinj, ?_⟩
  exact ContinuousLinearMap.ext (compactPerturbationEquiv_apply L _ hK hinj)

end ChartTerms

section NativeSource

/-- Assemble continuous native ball and shell sources in the joined weighted
L² source space. -/
noncomputable def joinedContinuousSourceMap {R a xc S : ℝ}
    (ρb : C(BallForcingDomain R, ℝ)) (ρx : C(UnitSphere, ℝ)) :
    (C(BallForcingDomain R, ℝ) × C(ShellForcingDomain a xc, ℝ)) →L[ℝ]
      JoinedL2Source R a xc S ρb ρx :=
  (WithLp.prodContinuousLinearEquiv 1 ℝ _ _).symm.toContinuousLinearMap.comp
    (((ContinuousMap.toLp 2 (ballForcingMeasure R ρb) ℝ).comp
      (ContinuousLinearMap.fst ℝ _ _)).prod
      ((ContinuousMap.toLp 2 (shellForcingMeasure a xc S ρx) ℝ).comp
        (ContinuousLinearMap.snd ℝ _ _)))

/-- Continuous native kernel families on the two compact regions give a compact
map into the joined weighted source space. The energy space can be a closed
Dirichlet subspace, with the functionals restricted to that subspace. -/
theorem isCompactOperator_joinedContinuousKernelSource
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R a xc S : ℝ} (ρb : C(BallForcingDomain R, ℝ)) (ρx : C(UnitSphere, ℝ))
    (ball : C(BallForcingDomain R, E →L[ℝ] ℝ))
    (shell : C(ShellForcingDomain a xc, E →L[ℝ] ℝ)) :
    IsCompactOperator ((joinedContinuousSourceMap (S := S) ρb ρx).comp
      ((joinedKernelOperator ball).prod (joinedKernelOperator shell))) := by
  obtain ⟨Kb, hKb, hb⟩ := isCompactOperator_joinedKernelOperator ball
  obtain ⟨Kx, hKx, hx⟩ := isCompactOperator_joinedKernelOperator shell
  let assemble := joinedContinuousSourceMap (a := a) (xc := xc) (S := S) ρb ρx
  refine ⟨assemble '' (Kb ×ˢ Kx), (hKb.prod hKx).image assemble.continuous, ?_⟩
  filter_upwards [hb, hx] with u hub hux
  exact mem_image_of_mem assemble (show (joinedKernelOperator ball u, joinedKernelOperator shell u) ∈
    Kb ×ˢ Kx from ⟨hub, hux⟩)

end NativeSource

section SmoothOutput

variable {Y G V : Type*}
variable [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
variable (ν : Measure Y) [IsFiniteMeasure ν]

/-- A smooth exterior kernel in ambient chart coordinates smooths a continuous
input with only a continuous coefficient. The coefficient and input enter
through the weight attached to the integration variable. -/
theorem contDiff_joinedExteriorIntegral (chart : C(Y, V)) (w : C(Y, ℝ))
    {kernel : G × V → ℝ} (hk : ContDiff ℝ ∞ kernel) :
    ContDiff ℝ ∞ (fun x ↦ ∫ y, kernel (x, chart y) * w y ∂ν) := by
  exact contDiff_compact_integral_image (A := fun y ↦ (chart y, w y))
    (chart.continuous.prodMk w.continuous)
    (F := fun x (q : V × ℝ) ↦ kernel (x, q.1) * q.2)
    ((hk.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).mul
      (contDiff_snd.comp contDiff_snd))

/-- On compact output sets, every exterior jet is uniformly bounded for inputs
in a fixed supremum ball. The bound uses derivatives of the kernel and the
mass of the chart measure. -/
theorem exists_norm_iteratedFDeriv_joinedExteriorIntegral_le
    [ProperSpace G] [SecondCountableTopology Y]
    (chart : C(Y, V)) {kernel : G × V → ℝ} (hk : ContDiff ℝ ∞ kernel)
    {s : Set G} (hs : IsCompact s) (n : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, ∀ w : C(Y, ℝ), ‖w‖ ≤ M → ∀ x ∈ s,
      ‖iteratedFDeriv ℝ n (fun t ↦ ∫ y, kernel (t, chart y) * w y ∂ν) x‖ ≤ C := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : G)).1 hs.isBounded
  let U := Metric.ball (0 : G) (R + 1)
  let K := Metric.closedBall (0 : G) (R + 1) ×ˢ range chart
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_range chart.continuous)
  have hU : IsOpen U := Metric.isOpen_ball
  have hcont (j : ℕ) : Continuous (iteratedFDeriv ℝ j kernel) :=
    hk.continuous_iteratedFDeriv (by simp)
  choose B hB using fun j ↦ hK.exists_bound_of_continuousOn (hcont j).continuousOn
  refine ⟨(M * max 0 (B n)) * ν.real univ, ?_⟩
  intro w hw x hx
  let p (t : G) (y : Y) : FormalMultilinearSeries ℝ G ℝ := fun j ↦
    (ContinuousLinearMap.mul ℝ ℝ (w y)).compContinuousMultilinearMap
      ((iteratedFDeriv ℝ j kernel (t, chart y)).compContinuousLinearMap
        fun _ ↦ ContinuousLinearMap.inl ℝ G V)
  have hp y : HasFTaylorSeriesUpToOn (n : ℕ∞ω) (fun t ↦ kernel (t, chart y) * w y)
      (p · y) U := by
    let lift : G →ᴬ[ℝ] G × V :=
      { toFun := fun t ↦ (t, chart y)
        linear := LinearMap.inl ℝ G V
        map_vadd' := fun a b ↦ by simp
        cont := continuous_id.prodMk continuous_const }
    have ht := (hk.of_le (show (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).ftaylorSeries
    have h := (ht.hasFTaylorSeriesUpToOn univ).comp_continuousAffineMap lift
    have h' := h.continuousLinearMap_comp (ContinuousLinearMap.mul ℝ ℝ (w y))
    have hlift (t : G) : lift t = (t, chart y) := rfl
    have hleft : lift.contLinear = ContinuousLinearMap.inl ℝ G V := by
      ext t <;> rfl
    have hsub : U ⊆ lift ⁻¹' univ := fun _ _ ↦ mem_univ _
    simpa only [p, hlift, hleft, ftaylorSeries, ContinuousLinearMap.mul_apply',
      mul_comm, Function.comp_def] using h'.mono hsub
  have hpbound : ∀ t ∈ U, ∀ y j, ‖p t y j‖ ≤ M * max 0 (B j) := by
    intro t ht y j
    have hw' : ‖w y‖ ≤ M := (ContinuousMap.norm_coe_le_norm w y).trans hw
    have hderiv := (hB j (t, chart y)
      ⟨Metric.ball_subset_closedBall ht, mem_range_self y⟩).trans (le_max_right 0 (B j))
    apply (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    refine mul_le_mul ((ContinuousLinearMap.opNorm_mul_apply_le ℝ ℝ (w y)).trans hw')
      ?_ (norm_nonneg _) hM
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    calc
      _ ≤ ‖iteratedFDeriv ℝ j kernel (t, chart y)‖ * 1 := by
        gcongr
        exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦
          ContinuousLinearMap.norm_inl_le_one ℝ G V
      _ ≤ _ := by simpa only [mul_one] using hderiv
  have hpcont (t : G) (j : ℕ) : Continuous (fun y ↦ p t y j) := by
    have h₀ : Continuous (fun y ↦
        (iteratedFDeriv ℝ j kernel (t, chart y)).compContinuousLinearMap
          (fun _ ↦ ContinuousLinearMap.inl ℝ G V)) :=
      (ContinuousMultilinearMap.compContinuousLinearMapL _).continuous.comp
        ((hcont j).comp (continuous_const.prodMk chart.continuous))
    convert w.continuous.smul h₀ using 1
    ext y v
    change (ContinuousLinearMap.mul ℝ ℝ (w y))
      (((iteratedFDeriv ℝ j kernel (t, chart y)).compContinuousLinearMap
        fun _ ↦ ContinuousLinearMap.inl ℝ G V) v) = _
    rw [ContinuousLinearMap.mul_apply']
    rfl
  have htaylor := hasFTaylorSeriesUpToOn_integral_of_le_bound
    (μ := ν) (F := fun t y ↦ kernel (t, chart y) * w y) (p := p)
    (bound := fun j _ ↦ M * max 0 (B j)) hU
    (fun t _ j _ ↦ (hpcont t j).aestronglyMeasurable)
    (Eventually.of_forall fun y t ht j _ ↦ hpbound t ht y j)
    (fun _ _ ↦ integrable_const _) (Eventually.of_forall hp)
  have hxU : x ∈ U := Metric.mem_ball.2 ((Metric.mem_closedBall.1 (hR hx)).trans_lt (lt_add_one R))
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
    ((contDiff_joinedExteriorIntegral ν chart w hk).contDiffAt.of_le (by simp)) hxU,
    ← htaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hU.uniqueDiffOn hxU]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun y ↦ hpbound x hxU y n)

/-- Bounded chart maps from energy data to the intermediate integrand give
uniform exterior jet bounds on the unit energy ball. -/
theorem exists_norm_iteratedFDeriv_joinedExteriorEnergy_le
    [ProperSpace G] [SecondCountableTopology Y]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (chart : C(Y, V)) (input : E →L[ℝ] C(Y, ℝ))
    {kernel : G × V → ℝ} (hk : ContDiff ℝ ∞ kernel)
    {s : Set G} (hs : IsCompact s) (n : ℕ) :
    ∃ C : ℝ, ∀ u : E, ‖u‖ ≤ 1 → ∀ x ∈ s,
      ‖iteratedFDeriv ℝ n (fun t ↦ ∫ y, kernel (t, chart y) * input u y ∂ν) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_joinedExteriorIntegral_le ν chart hk hs n
    ‖input‖ (norm_nonneg input)
  exact ⟨C, fun u hu ↦ hC (input u)
    ((input.le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg _) hu))⟩

end SmoothOutput

section HyperbolicKernel

/-- The time component of a point of the upper unit hyperboloid in spatial
Cartesian coordinates. -/
@[expose] noncomputable def joinedHyperboloidTime (x : Space) : ℝ :=
  Real.sqrt (1 + ‖x‖ ^ 2)

private theorem joinedHyperboloidTime_pos (x : Space) : 0 < joinedHyperboloidTime x := by
  exact Real.sqrt_pos.2 (by positivity)

private theorem norm_le_joinedHyperboloidTime (x : Space) : ‖x‖ ≤ joinedHyperboloidTime x :=
  Real.le_sqrt_of_sq_le (by linarith)

/-- The spatial component after the Lorentz boost sending the point with
spatial coordinate y to the pole. -/
@[expose] noncomputable def joinedHyperboloidBoost (x y : Space) : Space :=
  x + (⟪x, y⟫_ℝ / (1 + joinedHyperboloidTime y) - joinedHyperboloidTime x) • y

private theorem contDiff_joinedHyperboloidTime :
    ContDiff ℝ ∞ joinedHyperboloidTime :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun _ ↦ ne_of_gt (by positivity)

private theorem contDiff_joinedHyperboloidBoost :
    ContDiff ℝ ∞ (fun q : Space × Space ↦ joinedHyperboloidBoost q.1 q.2) := by
  have hc : ContDiff ℝ ∞ (fun q : Space × Space ↦
      ⟪q.1, q.2⟫_ℝ / (1 + joinedHyperboloidTime q.2) - joinedHyperboloidTime q.1) :=
    (((contDiff_fst.inner ℝ contDiff_snd).div
      (contDiff_const.add (contDiff_joinedHyperboloidTime.comp contDiff_snd))
      (fun q ↦ ne_of_gt (add_pos zero_lt_one (joinedHyperboloidTime_pos q.2))))).sub
      (contDiff_joinedHyperboloidTime.comp contDiff_fst)
  exact contDiff_fst.add (hc.smul contDiff_snd)

/-- The hyperbolic distance squared in regular spatial hyperboloid coordinates.
The formula uses the norm of the boosted spatial component. -/
@[expose] noncomputable def joinedHyperbolicSqDistance (x y : Space) : ℝ :=
  Real.arsinh ‖joinedHyperboloidBoost x y‖ ^ 2

/-- The boosted distance has the Lorentz-product characterization of hyperbolic
distance, including when the two Cartesian coordinates coincide. -/
theorem cosh_arsinh_norm_joinedHyperboloidBoost (x y : Space) :
    Real.cosh (Real.arsinh ‖joinedHyperboloidBoost x y‖) =
      joinedHyperboloidTime x * joinedHyperboloidTime y - ⟪x, y⟫_ℝ := by
  let a := joinedHyperboloidTime x
  let b := joinedHyperboloidTime y
  let u := ⟪x, y⟫_ℝ
  have ha : a ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hb : b ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hb₀ : 0 < b := joinedHyperboloidTime_pos _
  have hden : 1 + b ≠ 0 := ne_of_gt (add_pos zero_lt_one hb₀)
  have hpos : 0 ≤ a * b - u := by
    apply sub_nonneg.mpr
    exact (real_inner_le_norm x y).trans
      (mul_le_mul (norm_le_joinedHyperboloidTime _) (norm_le_joinedHyperboloidTime _)
        (norm_nonneg _) (joinedHyperboloidTime_pos _).le)
  have hx : ‖x‖ ^ 2 = a ^ 2 - 1 := by linarith only [ha]
  have hy : ‖y‖ ^ 2 = (b - 1) * (1 + b) := by nlinarith only [hb]
  rw [Real.cosh_arsinh]
  change Real.sqrt (1 + ‖x + (u / (1 + b) - a) • y‖ ^ 2) = a * b - u
  have heq : 1 + ‖x + (u / (1 + b) - a) • y‖ ^ 2 = (a * b - u) ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hx, hy]
    change 1 + (a ^ 2 - 1 + 2 * ((u / (1 + b) - a) * u) +
      (u / (1 + b) - a) ^ 2 * ((b - 1) * (1 + b))) = _
    field_simp [hden]
    ring
  rw [heq, Real.sqrt_sq hpos]

/-- The squared-distance kernel has smooth arguments even at the diagonal
and at the origin of the hyperboloid chart. -/
theorem contDiff_joinedHyperbolicSqDistance :
    ContDiff ℝ ∞ (fun q : Space × Space ↦ joinedHyperbolicSqDistance q.1 q.2) := by
  have hf : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.arsinh t ^ 2) := Real.contDiff_arsinh.pow 2
  have he : Function.Even (fun t : ℝ ↦ Real.arsinh t ^ 2) := fun t ↦ by
    simp only [Real.arsinh_neg, neg_sq]
  exact (contDiff_even_comp_norm hf he).comp contDiff_joinedHyperboloidBoost

/-- The normalized squared-distance kernel at a fixed width. The normalizing
mass is the integral of the profile at the pole in hyperbolic volume. -/
@[expose] noncomputable def joinedHyperbolicKernel (φ : ℝ → ℝ) (τ mass : ℝ)
    (x y : Space) : ℝ :=
  φ (joinedHyperbolicSqDistance x y / τ ^ 2) / mass

/-- Both variables of the fixed-width hyperbolic kernel can be differentiated
to every order in the regular Cartesian chart. -/
theorem contDiff_joinedHyperbolicKernel {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (τ mass : ℝ) :
    ContDiff ℝ ∞ (fun q : Space × Space ↦ joinedHyperbolicKernel φ τ mass q.1 q.2) :=
  (hφ.comp (contDiff_joinedHyperbolicSqDistance.div_const _)).div_const _


/-- The fixed-width ball average uses the squared-distance kernel in the
regular spatial chart and the periodized angular average in the torus. -/
@[expose] noncomputable def joinedHyperbolicTorusAverage {p : ℝ}
    (ν : Measure Space) (φ : ℝ → ℝ) (τ mass : ℝ)
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    (f : (AddCircle p × AddCircle p) → Space → ℝ)
    (θ : AddCircle p × AddCircle p) (x : Space) : ℝ :=
  ∫ y, joinedHyperbolicKernel φ τ mass x y *
    acousticDirectionalAverage k v w τ η (fun z ↦ f z.2 y) (0, θ) ∂ν

/-- In the physical average the field ignores the radial displacement of the
cylinder kernel. Its torus displacement is the same periodized factor as
in the shell average. -/
theorem joinedHyperbolicTorusAverage_eq_integral_periodicKernel {p : ℝ}
    (ν : Measure Space) (φ : ℝ → ℝ) (τ mass : ℝ)
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {f : (AddCircle p × AddCircle p) → Space → ℝ} (hf : Continuous (uncurry f))
    (θ : AddCircle p × AddCircle p) (x : Space) :
    joinedHyperbolicTorusAverage ν φ τ mass k v w η f θ x =
      ∫ y, joinedHyperbolicKernel φ τ mass x y *
        (∫ d, f (θ + d.2) y ∂acousticPeriodicKernel p k v w τ η) ∂ν := by
  unfold joinedHyperbolicTorusAverage
  congr 1
  funext y
  have hy : Continuous (fun z : AcousticCylinder p ↦ f z.2 y) :=
    hf.comp (continuous_snd.prodMk continuous_const)
  exact congrArg (fun b : ℝ ↦ joinedHyperbolicKernel φ τ mass x y * b)
    (acoustic_directional_average_eq_integral_periodicKernel k v w τ η hy (0, θ))

end HyperbolicKernel

/-- The radial factor of the full-line average written as a kernel in
the input coordinate. -/
@[expose] noncomputable def joinedRadialAverageKernel
    (k : AcousticAverageProfile) (τ x y : ℝ) : ℝ :=
  k.toFun ((y - x) / τ) / τ

/-- Differentiation in the output coordinate of the radial factor produces
the signed derivative of the rescaled profile. -/
theorem hasDerivAt_joinedRadialAverageKernel (k : AcousticAverageProfile)
    {τ : ℝ} (hτ : 0 < τ) (x y : ℝ) :
    HasDerivAt (fun t ↦ joinedRadialAverageKernel k τ t y)
      (-deriv k.toFun ((y - x) / τ) / τ ^ 2) x := by
  have hd := (k.contDiff.differentiable one_ne_zero ((y - x) / τ)).hasDerivAt
  have h := ((hd.comp x
    (((hasDerivAt_const x y).sub (hasDerivAt_id x)).div_const τ))).div_const τ
  have heq : -deriv k.toFun ((y - x) / τ) / τ ^ 2 =
      deriv k.toFun ((y - x) / τ) * ((0 - 1) / τ) / τ := by
    field_simp [hτ.ne']
    ring
  rw [heq]
  exact h

section ShellRotation

variable {G Y : Type*} [Group G] [TopologicalSpace Y] [MulAction G Y]
variable [MeasurableSpace G]

/-- An angle-profile rotation bump expressed in the matrix trace. For a
spatial rotation of angle theta the trace deficit is twice one minus
the cosine of theta. -/
@[expose] noncomputable def joinedRotationBump
    (rotation : G →* (Matrix (Fin 3) (Fin 3) ℝ)ˣ)
    (φ : ℝ → ℝ) (τ radius : ℝ) (g : G) : ℝ :=
  φ ((3 - Matrix.trace ((rotation g : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) :
    Matrix (Fin 3) (Fin 3) ℝ)) / (2 * (1 - Real.cos (τ / radius))))

omit [MeasurableSpace G] in
/-- The trace profile is central, so conjugating before applying the shell
kernel leaves its value unchanged. -/
theorem joinedRotationBump_conj (rotation : G →* (Matrix (Fin 3) (Fin 3) ℝ)ˣ)
    (φ : ℝ → ℝ) (τ radius : ℝ) (a g : G) :
    joinedRotationBump rotation φ τ radius (a * g * a⁻¹) =
      joinedRotationBump rotation φ τ radius g := by
  unfold joinedRotationBump
  simp only [map_mul, map_inv, Units.val_mul, Matrix.trace_units_conj]

/-- Normalize the central rotation profile with respect to the chosen Haar measure. -/
@[expose] noncomputable def joinedRotationDensity
    (haar : Measure G) (rotation : G →* (Matrix (Fin 3) (Fin 3) ℝ)ˣ)
    (φ : ℝ → ℝ) (τ radius : ℝ) (g : G) : ℝ :=
  joinedRotationBump rotation φ τ radius g /
    (∫ r, joinedRotationBump rotation φ τ radius r ∂haar)

/-- The normalized density has mass one when the profile has nonzero mass. -/
theorem integral_joinedRotationDensity (haar : Measure G)
    (rotation : G →* (Matrix (Fin 3) (Fin 3) ℝ)ˣ) (φ : ℝ → ℝ) (τ radius : ℝ)
    (h : (∫ r, joinedRotationBump rotation φ τ radius r ∂haar) ≠ 0) :
    ∫ g, joinedRotationDensity haar rotation φ τ radius g ∂haar = 1 := by
  simp only [joinedRotationDensity, integral_div]
  exact div_self h

/-- The shell average takes the cylinder product average and the rotation
average against its angle-profile density in Haar measure. -/
@[expose] noncomputable def joinedShellRotationAverage {p : ℝ}
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (τ η : ℝ)
    (haar : Measure G) (density : G → ℝ) (f : AcousticCylinder p → Y → ℝ)
    (z : AcousticCylinder p) (y : Y) : ℝ :=
  ∫ g, density g * acousticDirectionalAverage k v w τ η (fun t ↦ f t (g • y)) z ∂haar

/-- In the shell rotation average the radial and torus factor is the
periodized product measure. -/
theorem joinedShellRotationAverage_eq_integral_periodicKernel {p : ℝ}
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (τ η : ℝ)
    (haar : Measure G) (density : G → ℝ) {f : AcousticCylinder p → Y → ℝ}
    (hf : Continuous (uncurry f)) (z : AcousticCylinder p) (y : Y) :
    joinedShellRotationAverage k v w τ η haar density f z y =
      ∫ g, density g * (∫ d, f (z + d) (g • y) ∂acousticPeriodicKernel p k v w τ η) ∂haar := by
  unfold joinedShellRotationAverage
  congr 1
  funext g
  have hg : Continuous (fun t ↦ f t (g • y)) :=
    hf.comp (continuous_id.prodMk continuous_const)
  rw [acoustic_directional_average_eq_integral_periodicKernel k v w τ η hg]

/-- Pulling the sphere output back to a rotation of a fixed pole moves the
rotation parameter from the field to the kernel by right invariance of Haar
measure. The radial and torus factor remains the periodized product measure. -/
theorem joinedShellRotationAverage_eq_integral_rotationLift {p : ℝ} [MeasurableMul G]
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (τ η : ℝ)
    (haar : Measure G) [Measure.IsMulRightInvariant haar]
    (density : G → ℝ) {f : AcousticCylinder p → Y → ℝ}
    (hf : Continuous (uncurry f)) (z : AcousticCylinder p) (pole : Y) (a : G) :
    joinedShellRotationAverage k v w τ η haar density f z (a • pole) =
      ∫ g, density (g * a⁻¹) *
        (∫ d, f (z + d) (g • pole) ∂acousticPeriodicKernel p k v w τ η) ∂haar := by
  rw [joinedShellRotationAverage_eq_integral_periodicKernel k v w τ η haar density hf]
  let F : G → ℝ := fun g ↦ density (g * a⁻¹) *
    (∫ d, f (z + d) (g • pole) ∂acousticPeriodicKernel p k v w τ η)
  calc
    _ = ∫ g, F (g * a) ∂haar := by
      congr 1
      funext g
      simp only [F, mul_smul, mul_inv_cancel_right]
    _ = ∫ g, F g ∂haar := integral_mul_right_eq_self F a

end ShellRotation

end NLW
