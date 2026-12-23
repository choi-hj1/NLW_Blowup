module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Abel

/-! # Time Leibniz rules for spatial convolution

A jointly smooth kernel with common compact spatial support on compact time sets
acts on smooth compactly supported spacetime tests. Time differentiation of the
transposed action is computed using only derivatives of kernels and tests.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Partial time derivative in the direction `(1, 0)`. -/
@[expose] noncomputable def spacetimeDt (f : ℝ × E → ℂ) (z : ℝ × E) : ℂ :=
  fderiv ℝ f z (1, 0)

/-- The partial time derivative is the ordinary derivative of each time slice. -/
theorem spacetimeDt_eq_deriv {f : ℝ × E → ℂ} (hf : Differentiable ℝ f) (t : ℝ) (x : E) :
    spacetimeDt f (t, x) = deriv (fun r => f (r, x)) t := by
  have hline : HasDerivAt (fun r => (r, x)) (1, 0) t :=
    HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x)
  exact ((hf (t, x)).hasFDerivAt.comp_hasDerivAt t hline).deriv.symm

/-- A partial time derivative of a smooth spacetime function is smooth. -/
theorem contDiff_spacetimeDt {f : ℝ × E → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (spacetimeDt f) :=
  (hf.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiff_const

/-- A partial time derivative is supported inside the original topological support. -/
theorem tsupport_spacetimeDt_subset (f : ℝ × E → ℂ) :
    tsupport (spacetimeDt f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ (1, 0)

/-- A smooth spatial convolution kernel with common compact support on compact time sets. -/
structure CompactTimeKernel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The kernel as a function of time and spatial displacement. -/
  toFun : ℝ × E → ℂ
  /-- Joint smoothness in time and space. -/
  contDiff : ContDiff ℝ ∞ toFun
  /-- Each compact time set has a common compact spatial support bound. -/
  compact_support : ∀ T : Set ℝ, IsCompact T →
    ∃ K : Set E, IsCompact K ∧ ∀ t ∈ T, ∀ y ∉ K, toFun (t, y) = 0

namespace CompactTimeKernel

/-- A fixed smooth compactly supported spatial cutoff makes a smooth kernel compact in space. -/
@[expose] def ofSpatialCutoff {ρ : E → ℂ} (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) {k : ℝ × E → ℂ} (hk : ContDiff ℝ ∞ k) :
    CompactTimeKernel E where
  toFun z := ρ z.2 * k z
  contDiff := (hρ.comp (by fun_prop)).mul hk
  compact_support _ _ := ⟨tsupport ρ, hρc, fun _ _ _ hy => by
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]⟩

/-- Pointwise evaluation of a spatially cut off kernel. -/
@[simp] theorem ofSpatialCutoff_apply {ρ : E → ℂ} (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) {k : ℝ × E → ℂ} (hk : ContDiff ℝ ∞ k) (z : ℝ × E) :
    (ofSpatialCutoff hρ hρc hk).toFun z = ρ z.2 * k z :=
  rfl

private theorem exists_compact_eventually_zero (k : CompactTimeKernel E) {T : Set ℝ}
    (hT : IsCompact T) :
    ∃ K : Set E, IsCompact K ∧ ∀ t ∈ T, ∀ᶠ r in 𝓝 t, ∀ y ∉ K, k.toFun (r, y) = 0 := by
  let U : Set ℝ := (fun p : ℝ × ℝ => p.1 + p.2) '' (T ×ˢ Icc (-1) 1)
  obtain ⟨K, hK, hz⟩ := k.compact_support U
    ((hT.prod isCompact_Icc).image (continuous_fst.add continuous_snd))
  refine ⟨K, hK, fun t ht => ?_⟩
  have hn : Ioo (t - 1) (t + 1) ∈ 𝓝 t :=
    Ioo_mem_nhds (sub_lt_self _ zero_lt_one) (lt_add_of_pos_right _ zero_lt_one)
  filter_upwards [hn] with r hr
  apply hz r
  refine ⟨(t, r - t), ⟨ht, ?_⟩, by simp⟩
  exact ⟨le_sub_iff_add_le.mpr (by simpa only [sub_eq_add_neg, add_comm] using hr.1.le),
    sub_le_iff_le_add.mpr (by simpa only [add_comm] using hr.2.le)⟩

private theorem dt_eq_zero_of_eventually_zero {f : ℝ × E → ℂ} (hf : ContDiff ℝ ∞ f)
    {t : ℝ} {y : E} (h : ∀ᶠ r in 𝓝 t, f (r, y) = 0) : spacetimeDt f (t, y) = 0 := by
  rw [spacetimeDt_eq_deriv (hf.differentiable (by simp)) t y]
  exact ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq h).deriv

/-- The time derivative is another smooth kernel with locally uniform compact support. -/
@[expose] noncomputable def dt (k : CompactTimeKernel E) : CompactTimeKernel E where
  toFun := spacetimeDt k.toFun
  contDiff := contDiff_spacetimeDt k.contDiff
  compact_support T hT := by
    obtain ⟨K, hK, h⟩ := k.exists_compact_eventually_zero hT
    exact ⟨K, hK, fun t ht y hy => dt_eq_zero_of_eventually_zero k.contDiff
      ((h t ht).mono (fun _ hr => hr y hy))⟩

/-- Pointwise evaluation of the differentiated kernel. -/
@[simp] theorem dt_apply (k : CompactTimeKernel E) (z : ℝ × E) :
    k.dt.toFun z = spacetimeDt k.toFun z :=
  rfl

/-- The kernel and its first two time derivatives have one common spatial support bound
on each compact time set. -/
theorem common_tsupport_dt_dt (k : CompactTimeKernel E) {T : Set ℝ} (hT : IsCompact T) :
    ∃ K : Set E, IsCompact K ∧ ∀ t ∈ T,
      tsupport (fun y => k.toFun (t, y)) ⊆ K ∧
      tsupport (fun y => k.dt.toFun (t, y)) ⊆ K ∧
      tsupport (fun y => k.dt.dt.toFun (t, y)) ⊆ K := by
  obtain ⟨K, hK, hz⟩ := k.compact_support T hT
  obtain ⟨K₁, hK₁, hz₁⟩ := k.dt.compact_support T hT
  obtain ⟨K₂, hK₂, hz₂⟩ := k.dt.dt.compact_support T hT
  refine ⟨K ∪ K₁ ∪ K₂, (hK.union hK₁).union hK₂, fun t ht => ⟨?_, ?_, ?_⟩⟩
  · exact (closure_minimal (fun y hy => not_imp_comm.mp (hz t ht y) hy) hK.isClosed).trans
      (subset_union_left.trans subset_union_left)
  · exact (closure_minimal (fun y hy => not_imp_comm.mp (hz₁ t ht y) hy) hK₁.isClosed).trans
      (subset_union_right.trans subset_union_left)
  · exact (closure_minimal (fun y hy => not_imp_comm.mp (hz₂ t ht y) hy) hK₂.isClosed).trans
      subset_union_right

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ]

/-- Spatial convolution of each time slice with the kernel at that time. -/
@[expose] noncomputable def convolve (k : CompactTimeKernel E) (f : ℝ × E → ℂ)
    (z : ℝ × E) : ℂ :=
  ∫ y, k.toFun (z.1, y) * f (z.1, z.2 - y) ∂μ

omit [MeasurableSpace E] [BorelSpace E] in
private theorem contDiff_integrand (k : CompactTimeKernel E) {f : ℝ × E → ℂ}
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : (ℝ × E) × E =>
      k.toFun (p.1.1, p.2) * f (p.1.1, p.1.2 - p.2)) :=
  (k.contDiff.comp (by fun_prop)).mul (hf.comp (by fun_prop))

/-- Spatial convolution preserves joint smoothness in spacetime. -/
theorem contDiff_convolve (k : CompactTimeKernel E) {f : ℝ × E → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (k.convolve μ f) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨K, hK, hz⟩ := k.exists_compact_eventually_zero (isCompact_singleton (x := z.1))
  let F (z : ℝ × E) (y : E) := k.toFun (z.1, y) * f (z.1, z.2 - y)
  have hs : ContDiff ℝ ∞ (fun w => ∫ y in K, F w y ∂μ) :=
    (contDiff_integrand k hf).parametric_integral (f := F) hK Subset.rfl hK.measure_ne_top
  have he := continuous_fst.continuousAt.eventually (hz z.1 (mem_singleton _))
  apply hs.contDiffAt.congr_of_eventuallyEq
  filter_upwards [he] with w hw
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => show F w y = 0 by simp only [F, hw y hy, zero_mul])).symm

omit [BorelSpace E] [IsFiniteMeasureOnCompacts μ] in
/-- Convolution of a compactly supported spacetime test has compact spacetime support. -/
theorem hasCompactSupport_convolve (k : CompactTimeKernel E) {f : ℝ × E → ℂ}
    (hf : HasCompactSupport f) : HasCompactSupport (k.convolve μ f) := by
  let T := Prod.fst '' tsupport f
  obtain ⟨K, hK, hz⟩ := k.compact_support T (hf.image continuous_fst)
  let S := (fun p : (ℝ × E) × E => (p.1.1, p.1.2 + p.2)) '' (tsupport f ×ˢ K)
  have hS : IsCompact S := (hf.prod hK).image (by fun_prop)
  apply hS.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hS.isClosed
  intro z hz'
  by_contra hnot
  have hzero (y : E) : k.toFun (z.1, y) * f (z.1, z.2 - y) = 0 := by
    by_cases hmem : (z.1, z.2 - y) ∈ tsupport f
    · have hy : y ∉ K := fun hy =>
        hnot ⟨((z.1, z.2 - y), y), ⟨hmem, hy⟩, by simp⟩
      rw [hz z.1 ⟨(z.1, z.2 - y), hmem, rfl⟩ y hy, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hmem, mul_zero]
  exact hz' (by simp only [convolve, hzero, integral_zero])

private theorem integrable_integrand (k : CompactTimeKernel E) {f : ℝ × E → ℂ}
    (hf : ContDiff ℝ ∞ f) (z : ℝ × E) :
    Integrable (fun y => k.toFun (z.1, y) * f (z.1, z.2 - y)) μ := by
  obtain ⟨K, hK, hz⟩ := k.compact_support {z.1} isCompact_singleton
  have hc : Continuous (fun y => k.toFun (z.1, y) * f (z.1, z.2 - y)) :=
    (contDiff_integrand k hf).continuous.comp (continuous_const.prodMk continuous_id)
  apply hc.integrable_of_hasCompactSupport
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  intro y hy
  by_contra hy'
  exact hy (show k.toFun (z.1, y) * f (z.1, z.2 - y) = 0 by
    rw [hz _ (mem_singleton _) _ hy', zero_mul])

/-- The first time derivative of a spatial convolution is the sum of the two
convolutions obtained by differentiating each factor once. -/
theorem spacetimeDt_convolve (k : CompactTimeKernel E) {f : ℝ × E → ℂ}
    (hf : ContDiff ℝ ∞ f) :
    spacetimeDt (k.convolve μ f) = k.dt.convolve μ f + k.convolve μ (spacetimeDt f) := by
  funext z
  rcases z with ⟨t, x⟩
  obtain ⟨K, hK, hz⟩ := k.exists_compact_eventually_zero (isCompact_singleton (x := t))
  have hz' := hz t (mem_singleton t)
  let F (r : ℝ) (y : E) := k.toFun (r, y) * f (r, x - y)
  let G (y : E) := k.dt.toFun (t, y) * f (t, x - y)
  let H (y : E) := k.toFun (t, y) * spacetimeDt f (t, x - y)
  have hc : ContDiff ℝ ∞ (Function.uncurry F) := by
    exact (k.contDiff.mul (hf.comp (by fun_prop :
      ContDiff ℝ ∞ (fun p : ℝ × E => (p.1, x - p.2)))))
  have hder : HasFDerivAt (fun r => ∫ y in K, F r y ∂μ)
      (∫ y in K, fderiv ℝ (fun r => F r y) t ∂μ) t :=
    hasFDerivAt_integral_of_contDiffOn (f := F) univ_mem hK hK.measure_ne_top Subset.rfl
      (hc.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn
  have hint : IntegrableOn (fun y => fderiv ℝ (fun r => F r y) t) K μ := by
    let J (y : E) (r : ℝ) := F r y
    have hJ : ContDiff ℝ ∞ (Function.uncurry J) :=
      hc.comp (by fun_prop : ContDiff ℝ ∞ (fun p : E × ℝ => (p.2, p.1)))
    have hDc := hJ.fderiv (contDiff_const (c := t)) (by simp : (0 : ℕ∞ω) + 1 ≤ ∞)
    exact hDc.continuous.continuousOn.integrableOn_compact hK
  have hrule (y : E) : (fderiv ℝ (fun r => F r y) t) 1 = G y + H y := by
    rw [fderiv_apply_one_eq_deriv]
    have hk' : HasDerivAt (fun r => k.toFun (r, y)) (k.dt.toFun (t, y)) t := by
      change HasDerivAt _ (spacetimeDt k.toFun (t, y)) _
      rw [spacetimeDt_eq_deriv (k.contDiff.differentiable (by simp))]
      exact (k.contDiff.comp (by fun_prop :
        ContDiff ℝ ∞ (fun r : ℝ => (r, y)))).differentiable (by simp) t |>.hasDerivAt
    have hf' : HasDerivAt (fun r => f (r, x - y)) (spacetimeDt f (t, x - y)) t := by
      rw [spacetimeDt_eq_deriv (hf.differentiable (by simp))]
      exact (hf.comp (by fun_prop :
        ContDiff ℝ ∞ (fun r : ℝ => (r, x - y)))).differentiable (by simp) t |>.hasDerivAt
    exact (hk'.mul hf').deriv
  have heq : (fun r => k.convolve μ f (r, x)) =ᶠ[𝓝 t] fun r => ∫ y in K, F r y ∂μ := by
    filter_upwards [hz'] with r hr
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => show F r y = 0 by simp only [F, hr y hy, zero_mul])).symm
  have hG (y : E) (hy : y ∉ K) : G y = 0 := by
    change spacetimeDt k.toFun (t, y) * _ = _
    rw [dt_eq_zero_of_eventually_zero k.contDiff (hz'.mono fun _ hr => hr y hy), zero_mul]
  have hH (y : E) (hy : y ∉ K) : H y = 0 := by
    simp only [H, hz'.self_of_nhds y hy, zero_mul]
  change spacetimeDt (k.convolve μ f) (t, x) = (∫ y, G y ∂μ) + ∫ y, H y ∂μ
  rw [spacetimeDt_eq_deriv ((k.contDiff_convolve μ hf).differentiable (by simp)),
    (hder.hasDerivAt.congr_of_eventuallyEq heq).deriv, ContinuousLinearMap.integral_apply hint]
  simp_rw [hrule]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by rw [hG y hy, hH y hy, add_zero]),
    integral_add (k.dt.integrable_integrand μ hf (t, x))
      (k.integrable_integrand μ (contDiff_spacetimeDt hf) (t, x))]


omit [MeasurableSpace E] [BorelSpace E] in
/-- The partial time derivative is additive on differentiable spacetime functions. -/
theorem spacetimeDt_add {f g : ℝ × E → ℂ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    spacetimeDt (f + g) = spacetimeDt f + spacetimeDt g := by
  funext z
  change fderiv ℝ (f + g) z (1, 0) = fderiv ℝ f z (1, 0) + fderiv ℝ g z (1, 0)
  rw [fderiv_add (hf z) (hg z)]
  rfl

/-- The second time derivative of the convolution has the two pure derivatives
and two copies of the mixed derivative. -/
theorem spacetimeDt_spacetimeDt_convolve (k : CompactTimeKernel E) {f : ℝ × E → ℂ}
    (hf : ContDiff ℝ ∞ f) :
    spacetimeDt (spacetimeDt (k.convolve μ f)) =
      k.dt.dt.convolve μ f + 2 • k.dt.convolve μ (spacetimeDt f) +
        k.convolve μ (spacetimeDt (spacetimeDt f)) := by
  rw [k.spacetimeDt_convolve μ hf, spacetimeDt_add
    ((k.dt.contDiff_convolve μ hf).differentiable (by simp))
    ((k.contDiff_convolve μ (contDiff_spacetimeDt hf)).differentiable (by simp)),
    k.dt.spacetimeDt_convolve μ hf, k.spacetimeDt_convolve μ (contDiff_spacetimeDt hf), two_nsmul]
  ac_rfl

end CompactTimeKernel

/-- Complex-valued smooth tests of compact support on spacetime. -/
@[expose] def spacetimeTests (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℂ (ℝ × E → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, hf.2.smul_left⟩

/-- Partial time differentiation as a linear map on compactly supported smooth tests. -/
@[expose] noncomputable def spacetimeTestDt : spacetimeTests E →ₗ[ℂ] spacetimeTests E where
  toFun f := ⟨spacetimeDt f, contDiff_spacetimeDt f.property.1,
    f.property.2.of_isClosed_subset (isClosed_tsupport _) (tsupport_spacetimeDt_subset _)⟩
  map_add' f g := Subtype.ext (CompactTimeKernel.spacetimeDt_add
    (f.property.1.differentiable (by simp)) (g.property.1.differentiable (by simp)))
  map_smul' c f := Subtype.ext (funext fun z => by
    change fderiv ℝ (c • (f : ℝ × E → ℂ)) z (1, 0) = c • fderiv ℝ (f : ℝ × E → ℂ) z (1, 0)
    rw [fderiv_const_smul (f.property.1.differentiable (by simp) z)]
    rfl)

/-- Pointwise evaluation of time differentiation of a test. -/
@[simp] theorem spacetimeTestDt_apply (f : spacetimeTests E) (z : ℝ × E) :
    (spacetimeTestDt f : ℝ × E → ℂ) z = spacetimeDt f z :=
  rfl

namespace CompactTimeKernel

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ]

/-- Spatial convolution as a linear map on compactly supported smooth spacetime tests. -/
@[expose] noncomputable def convolveTest (k : CompactTimeKernel E) :
    spacetimeTests E →ₗ[ℂ] spacetimeTests E where
  toFun f := ⟨k.convolve μ f, k.contDiff_convolve μ f.property.1,
    k.hasCompactSupport_convolve μ f.property.2⟩
  map_add' f g := Subtype.ext (funext fun z => by
    change k.convolve μ ((f : ℝ × E → ℂ) + (g : ℝ × E → ℂ)) z =
      k.convolve μ f z + k.convolve μ g z
    simp only [convolve, Pi.add_apply, mul_add]
    exact integral_add (k.integrable_integrand μ f.property.1 z)
      (k.integrable_integrand μ g.property.1 z))
  map_smul' c f := Subtype.ext (funext fun z => by
    change k.convolve μ (c • (f : ℝ × E → ℂ)) z = c • k.convolve μ f z
    simp only [convolve, Pi.smul_apply, mul_smul_comm, integral_smul])

/-- Pointwise evaluation of convolution on a test. -/
@[simp] theorem convolveTest_apply (k : CompactTimeKernel E) (f : spacetimeTests E) (z : ℝ × E) :
    (k.convolveTest μ f : ℝ × E → ℂ) z = k.convolve μ f z :=
  rfl

/-- First-order time Leibniz rule as an equality of tests. -/
theorem spacetimeTestDt_convolveTest (k : CompactTimeKernel E) (f : spacetimeTests E) :
    spacetimeTestDt (k.convolveTest μ f) =
      k.dt.convolveTest μ f + k.convolveTest μ (spacetimeTestDt f) :=
  Subtype.ext (k.spacetimeDt_convolve μ f.property.1)

/-- Second-order time Leibniz rule as an equality of tests. -/
theorem spacetimeTestDt_spacetimeTestDt_convolveTest (k : CompactTimeKernel E)
    (f : spacetimeTests E) :
    spacetimeTestDt (spacetimeTestDt (k.convolveTest μ f)) =
      k.dt.dt.convolveTest μ f + 2 • k.dt.convolveTest μ (spacetimeTestDt f) +
        k.convolveTest μ (spacetimeTestDt (spacetimeTestDt f)) :=
  Subtype.ext (k.spacetimeDt_spacetimeDt_convolve μ f.property.1)

end CompactTimeKernel

/-- The weak time derivative, defined by testing against the negative time derivative. -/
@[expose] noncomputable def weakSpacetimeDt (u : spacetimeTests E →ₗ[ℂ] ℂ) :
    spacetimeTests E →ₗ[ℂ] ℂ :=
  -u.comp spacetimeTestDt

/-- Evaluation of the weak time derivative on a test. -/
@[simp] theorem weakSpacetimeDt_apply (u : spacetimeTests E →ₗ[ℂ] ℂ) (f : spacetimeTests E) :
    weakSpacetimeDt u f = -u (spacetimeTestDt f) :=
  rfl

namespace CompactTimeKernel

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ]

/-- Transposition of spatial convolution on tests. The kernel here is the test-side
kernel. With Euclidean volume and a bilinear pairing, the field-side kernel is its reflection. -/
@[expose] noncomputable def transposeConvolve (k : CompactTimeKernel E)
    (u : spacetimeTests E →ₗ[ℂ] ℂ) : spacetimeTests E →ₗ[ℂ] ℂ :=
  u.comp (k.convolveTest μ)

/-- Testing a transposed convolution amounts to convolving the test. -/
@[simp] theorem transposeConvolve_apply (k : CompactTimeKernel E)
    (u : spacetimeTests E →ₗ[ℂ] ℂ) (f : spacetimeTests E) :
    k.transposeConvolve μ u f = u (k.convolveTest μ f) :=
  rfl

/-- First-order distributional time Leibniz rule, obtained by transposition. -/
theorem weakSpacetimeDt_transposeConvolve (k : CompactTimeKernel E)
    (u : spacetimeTests E →ₗ[ℂ] ℂ) :
    weakSpacetimeDt (k.transposeConvolve μ u) =
      k.dt.transposeConvolve μ u + k.transposeConvolve μ (weakSpacetimeDt u) := by
  ext f
  simp only [weakSpacetimeDt_apply, transposeConvolve_apply, LinearMap.add_apply]
  rw [k.spacetimeTestDt_convolveTest μ f, map_add]
  abel

/-- Second-order weak time Leibniz rule. All derivatives of the field are weak. -/
theorem weakSpacetimeDt_weakSpacetimeDt_transposeConvolve (k : CompactTimeKernel E)
    (u : spacetimeTests E →ₗ[ℂ] ℂ) :
    weakSpacetimeDt (weakSpacetimeDt (k.transposeConvolve μ u)) =
      k.transposeConvolve μ (weakSpacetimeDt (weakSpacetimeDt u)) +
        2 • k.dt.transposeConvolve μ (weakSpacetimeDt u) + k.dt.dt.transposeConvolve μ u := by
  ext f
  simp only [two_nsmul, LinearMap.add_apply, weakSpacetimeDt_apply, transposeConvolve_apply, neg_neg]
  rw [k.spacetimeTestDt_spacetimeTestDt_convolveTest μ f, k.dt.spacetimeTestDt_convolveTest μ f]
  simp only [two_nsmul, map_add]
  abel

/-- In the weak commutator with the second time derivative, the surviving first-order
term can be put in divergence form using only the original field pairing. -/
theorem weakSpacetimeDt_sq_commutator (k : CompactTimeKernel E)
    (u : spacetimeTests E →ₗ[ℂ] ℂ) :
    weakSpacetimeDt (weakSpacetimeDt (k.transposeConvolve μ u)) -
        k.transposeConvolve μ (weakSpacetimeDt (weakSpacetimeDt u)) =
      2 • weakSpacetimeDt (k.dt.transposeConvolve μ u) - k.dt.dt.transposeConvolve μ u := by
  rw [k.weakSpacetimeDt_weakSpacetimeDt_transposeConvolve μ u,
    k.dt.weakSpacetimeDt_transposeConvolve μ u, two_nsmul, two_nsmul]
  abel

/-- The tested second-order commutator pairs the original field with convolutions
of the test and its first time derivative. -/
theorem weakSpacetimeDt_sq_commutator_apply (k : CompactTimeKernel E)
    (u : spacetimeTests E →ₗ[ℂ] ℂ) (f : spacetimeTests E) :
    (weakSpacetimeDt (weakSpacetimeDt (k.transposeConvolve μ u)) -
      k.transposeConvolve μ (weakSpacetimeDt (weakSpacetimeDt u))) f =
      -(2 • u (k.dt.convolveTest μ (spacetimeTestDt f))) - u (k.dt.dt.convolveTest μ f) := by
  rw [k.weakSpacetimeDt_sq_commutator μ u]
  simp only [two_nsmul, LinearMap.sub_apply, LinearMap.add_apply, weakSpacetimeDt_apply,
    transposeConvolve_apply, neg_add_rev]

end CompactTimeKernel

end NLW
