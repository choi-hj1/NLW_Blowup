module

public import NLW.Scalar.JoinKernelWeak
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Spacetime test locality for a time-dependent joined kernel -/

public section

open MeasureTheory Set
open scoped ContDiff FourierTransform Pointwise SchwartzMap

namespace NLW

local instance : (volume : Measure (ℝ × Space)).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

/-- Time-dependent spatial convolution. The time argument of the test is held fixed. -/
@[expose] noncomputable def joinSpacetimeTest (k : ℝ → Space → ℂ)
    (φ : ℝ × Space → ℂ) (z : ℝ × Space) : ℂ :=
  complexConvolution (k z.1) (fun x => φ (z.1, x)) z.2

/-- At each spacetime point, the joined value depends only on the almost-everywhere
input on the spatial kernel ball at that time. -/
theorem joinSpacetimeTest_eq_of_ae_eq_closedBall {k : ℝ → Space → ℂ}
    {u v : ℝ × Space → ℂ} {r : ℝ} {t : ℝ} {x : Space}
    (hk : tsupport (k t) ⊆ Metric.closedBall 0 r)
    (huv : (fun y => u (t, y)) =ᵐ[volume.restrict (Metric.closedBall x r)] fun y => v (t, y)) :
    joinSpacetimeTest k u (t, x) = joinSpacetimeTest k v (t, x) :=
  complexConvolution_eq_of_ae_eq_closedBall hk huv

/-- At each time the join enlarges spatial support by at most the closed kernel ball. -/
theorem tsupport_joinSpacetimeTest_slice_subset {k : ℝ → Space → ℂ}
    {φ : ℝ × Space → ℂ} {r : ℝ} {S : Set Space} (hS : IsCompact S) (t : ℝ)
    (hk : tsupport (k t) ⊆ Metric.closedBall 0 r)
    (hφ : tsupport (fun x => φ (t, x)) ⊆ S) :
    tsupport (fun x => joinSpacetimeTest k φ (t, x)) ⊆ Metric.closedBall 0 r + S := by
  change tsupport (complexConvolution (k t) (fun x => φ (t, x))) ⊆ _
  rw [complexConvolution_eq]
  apply closure_minimal _ ((isCompact_closedBall (0 : Space) r).add hS).isClosed
  exact (support_convolution_subset (ContinuousLinearMap.mul ℂ ℂ)).trans
    (add_subset_add (subset_closure.trans hk) (subset_closure.trans hφ))

/-- The join preserves any closed time support bound and enlarges the spatial support by
at most the common kernel radius. -/
theorem tsupport_joinSpacetimeTest_subset {k : ℝ → Space → ℂ}
    {φ : ℝ × Space → ℂ} {r : ℝ} {T : Set ℝ} {S : Set Space}
    (hT : IsClosed T) (hS : IsCompact S)
    (hk : ∀ t, tsupport (k t) ⊆ Metric.closedBall 0 r)
    (hφ : tsupport φ ⊆ T ×ˢ S) :
    tsupport (joinSpacetimeTest k φ) ⊆ T ×ˢ (Metric.closedBall 0 r + S) := by
  apply closure_minimal _ (hT.prod ((isCompact_closedBall (0 : Space) r).add hS).isClosed)
  intro z hz
  have ht : z.1 ∈ T := by
    by_contra ht
    apply hz
    change complexConvolution (k z.1) (fun x => φ (z.1, x)) z.2 = 0
    simp only [complexConvolution]
    calc
      (∫ y, k z.1 y * φ (z.1, z.2 - y)) = ∫ _ : Space, (0 : ℂ) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y =>
          mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
            (fun hy => ht (hφ hy).1))
      _ = 0 := integral_zero _ _
  refine ⟨ht, tsupport_joinSpacetimeTest_slice_subset hS z.1 (hk z.1) ?_
    (subset_closure hz)⟩
  apply closure_minimal _ hS.isClosed
  intro x hx
  exact (hφ (subset_closure (show (z.1, x) ∈ Function.support φ from hx))).2

/-- A uniformly finite-range kernel maps compactly supported spacetime tests
to compactly supported spacetime tests. -/
theorem hasCompactSupport_joinSpacetimeTest {k : ℝ → Space → ℂ}
    {φ : ℝ × Space → ℂ} {r : ℝ}
    (hk : ∀ t, tsupport (k t) ⊆ Metric.closedBall 0 r) (hc : HasCompactSupport φ) :
    HasCompactSupport (joinSpacetimeTest k φ) := by
  have hT := hc.image (f := Prod.fst) continuous_fst
  have hS := hc.image (f := Prod.snd) continuous_snd
  have hφ : tsupport φ ⊆ (Prod.fst '' tsupport φ) ×ˢ (Prod.snd '' tsupport φ) :=
    fun z hz => ⟨⟨z, hz, rfl⟩, ⟨z, hz, rfl⟩⟩
  exact (hT.prod ((isCompact_closedBall (0 : Space) r).add hS)).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_joinSpacetimeTest_subset hT.isClosed hS hk hφ)

/-- Joint smoothness of a finite-range time-dependent kernel and of the input
implies joint smoothness of the joined test. -/
theorem contDiff_joinSpacetimeTest {k : ℝ → Space → ℂ}
    {φ : ℝ × Space → ℂ} {r : ℝ}
    (hk : ∀ t, tsupport (k t) ⊆ Metric.closedBall 0 r)
    (hks : ContDiff ℝ ∞ (Function.uncurry k)) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (joinSpacetimeTest k φ) := by
  let f (z : ℝ × Space) (y : Space) := k z.1 y * φ (z.1, z.2 - y)
  have hf : ContDiff ℝ ∞ (Function.uncurry f) := by
    exact (hks.comp (contDiff_fst.fst.prodMk contDiff_snd)).mul
      (hφ.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.sub contDiff_snd)))
  have hcompact := isCompact_closedBall (0 : Space) r
  have heq (z : ℝ × Space) :
      (∫ y in Metric.closedBall (0 : Space) r, f z y) = joinSpacetimeTest k φ z := by
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
      mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport fun h => hy (hk z.1 h)) _
  rw [← funext heq]
  exact hf.parametric_integral hcompact Subset.rfl hcompact.measure_lt_top.ne

/-- The physical join on a Schwartz input is the time slice of the spacetime convolution. -/
theorem joinSpacetimeTest_physicalKernel_apply (ρ : 𝓢(Space, ℂ))
    (p u : ℝ → 𝓢(Space, ℂ)) (t : ℝ) (x : Space) :
    joinSpacetimeTest (fun a y => joinPhysicalKernel ρ (p a) y) (fun z => u z.1 z.2) (t, x) =
      SchwartzMap.fourierMultiplierCLM ℂ
        (complexConvolution (𝓕 (ρ : Space → ℂ)) (p t)) (u t) x := by
  change complexConvolution (joinPhysicalKernel ρ (p t)) (u t) x = _
  rw [funext (joinPhysicalKernel_apply ρ (p t))]
  exact (fourierMultiplier_join_apply_schwartz ρ (p t) (u t) x).symm

private theorem tsupport_reflected_kernel_subset {k : Space → ℂ} {r : ℝ}
    (hk : tsupport k ⊆ Metric.closedBall 0 r) :
    tsupport (fun x => k (-x)) ⊆ Metric.closedBall 0 r := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have h := hk (subset_closure (show -x ∈ Function.support k from hx))
  simpa only [Metric.mem_closedBall, dist_zero_right, norm_neg] using h

private theorem integral_swap_join_kernel {k : ℝ → Space → ℂ}
    {u φ : ℝ × Space → ℂ} {r : ℝ}
    (hk : ∀ t, tsupport (k t) ⊆ Metric.closedBall 0 r)
    (hks : Continuous (Function.uncurry k)) (hu : Continuous u)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    (∫ z : ℝ × Space, ∫ y : Space, k z.1 y * u (z.1, z.2 - y) * φ z) =
      ∫ y : Space, ∫ z : ℝ × Space, k z.1 y * u (z.1, z.2 - y) * φ z := by
  let F (z : ℝ × Space) (y : Space) := k z.1 y * u (z.1, z.2 - y) * φ z
  have hF : Continuous (Function.uncurry F) :=
    ((hks.comp (continuous_fst.fst.prodMk continuous_snd)).mul
      (hu.comp (continuous_fst.fst.prodMk (continuous_fst.snd.sub continuous_snd)))).mul
      (hφ.comp continuous_fst)
  have hFc : HasCompactSupport (Function.uncurry F) := by
    apply (hc.prod (isCompact_closedBall (0 : Space) r)).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ ((isClosed_tsupport φ).prod Metric.isClosed_closedBall)
    intro z hz
    refine ⟨?_, ?_⟩
    · by_contra h
      exact hz (show F z.1 z.2 = 0 from mul_eq_zero_of_right _
        (image_eq_zero_of_notMem_tsupport h))
    · by_contra h
      exact hz (show F z.1 z.2 = 0 from mul_eq_zero_of_left (mul_eq_zero_of_left
        (image_eq_zero_of_notMem_tsupport fun hy => h (hk z.1.1 hy)) _) _)
  exact integral_integral_swap_of_hasCompactSupport hF hFc

/-- In the bilinear spacetime pairing, the transpose of a time-dependent spatial
convolution is convolution with the spatially reflected kernel. -/
theorem integral_joinSpacetimeTest_mul_eq_integral_mul_reflected {k : ℝ → Space → ℂ}
    {u φ : ℝ × Space → ℂ} {r : ℝ}
    (hk : ∀ t, tsupport (k t) ⊆ Metric.closedBall 0 r)
    (hks : Continuous (Function.uncurry k)) (hu : Continuous u) (hcu : HasCompactSupport u)
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) :
    (∫ z, joinSpacetimeTest k u z * φ z) =
      ∫ z, u z * joinSpacetimeTest (fun t x => k t (-x)) φ z := by
  have hr : ∀ t, tsupport (fun x => k t (-x)) ⊆ Metric.closedBall 0 r :=
    fun t => tsupport_reflected_kernel_subset (hk t)
  have hrs : Continuous (Function.uncurry (fun t x => k t (-x))) :=
    hks.comp (continuous_fst.prodMk continuous_snd.neg)
  calc
    (∫ z, joinSpacetimeTest k u z * φ z) =
        ∫ z : ℝ × Space, ∫ y : Space, k z.1 y * u (z.1, z.2 - y) * φ z := by
      simp only [joinSpacetimeTest, complexConvolution, integral_mul_const]
    _ = ∫ y : Space, ∫ z : ℝ × Space, k z.1 y * u (z.1, z.2 - y) * φ z :=
      integral_swap_join_kernel hk hks hu hφ hcφ
    _ = ∫ y : Space, ∫ z : ℝ × Space, k z.1 y * u z * φ (z.1, z.2 + y) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        have heq (z : ℝ × Space) : z - (0, y) = (z.1, z.2 - y) :=
          Prod.ext (sub_zero z.1) rfl
        simpa only [heq, sub_add_cancel] using
          (integral_sub_right_eq_self
            (fun z : ℝ × Space => k z.1 y * u z * φ (z.1, z.2 + y)) (0, y) (μ := volume))
    _ = ∫ y : Space, ∫ z : ℝ × Space, k z.1 (-y) * φ (z.1, z.2 - y) * u z := by
      calc
        _ = ∫ y : Space, ∫ z : ℝ × Space, k z.1 (-y) * u z * φ (z.1, z.2 + (-y)) :=
          (integral_neg_eq_self
            (fun y : Space => ∫ z : ℝ × Space, k z.1 y * u z * φ (z.1, z.2 + y))
            (μ := volume)).symm
        _ = _ := by simp only [sub_eq_add_neg, mul_right_comm]
    _ = ∫ z : ℝ × Space, ∫ y : Space, k z.1 (-y) * φ (z.1, z.2 - y) * u z :=
      (integral_swap_join_kernel hr hrs hφ hu hcu).symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by
        change (∫ y : Space, k z.1 (-y) * φ (z.1, z.2 - y) * u z) =
          u z * ∫ y : Space, k z.1 (-y) * φ (z.1, z.2 - y)
        rw [integral_mul_const, mul_comm]

/-- All time derivatives of a test preserve a uniform closed spatial support. -/
theorem tsupport_iteratedDeriv_spacetime_slice_subset {φ : ℝ × Space → ℂ} {S : Set Space}
    (hS : IsClosed S) (hφ : ∀ t, tsupport (fun x => φ (t, x)) ⊆ S)
    (n : ℕ) (t : ℝ) :
    tsupport (fun x => iteratedDeriv n (fun a => φ (a, x)) t) ⊆ S := by
  apply closure_minimal _ hS
  intro x hx
  by_contra hxs
  have hz : (fun a => φ (a, x)) = fun _ => (0 : ℂ) :=
    funext fun a =>
      image_eq_zero_of_notMem_tsupport (f := fun y => φ (a, y)) fun h => hxs (hφ a h)
  apply hx
  change iteratedDeriv n (fun a => φ (a, x)) t = 0
  rw [hz]
  exact iteratedDeriv_const_zero

/-- Time derivatives of the joined test retain the spatial support bound of the
join, even for a time-varying kernel. -/
theorem tsupport_iteratedDeriv_joinSpacetimeTest_slice_subset {k : ℝ → Space → ℂ}
    {φ : ℝ × Space → ℂ} {r : ℝ} {S : Set Space} (hS : IsCompact S)
    (hk : ∀ t, tsupport (k t) ⊆ Metric.closedBall 0 r)
    (hφ : ∀ t, tsupport (fun x => φ (t, x)) ⊆ S) (n : ℕ) (t : ℝ) :
    tsupport (fun x => iteratedDeriv n (fun a => joinSpacetimeTest k φ (a, x)) t) ⊆
      Metric.closedBall 0 r + S :=
  tsupport_iteratedDeriv_spacetime_slice_subset
    ((isCompact_closedBall (0 : Space) r).add hS).isClosed
    (fun a => tsupport_joinSpacetimeTest_slice_subset hS a (hk a) (hφ a)) n t

/-- Finite differential expressions on spacetime with smooth multiplication
coefficients and constant directions. Composition allows derivatives to act on
coefficients as in divergence form. -/
inductive JoinDifferentialOperator where
  | mul (c : ℝ × Space → ℂ) (hc : ContDiff ℝ ∞ c)
  | direction (v : ℝ × Space)
  | add (A B : JoinDifferentialOperator)
  | comp (A B : JoinDifferentialOperator)

namespace JoinDifferentialOperator

/-- Apply the differential expression to a spacetime function. -/
@[expose] noncomputable def apply (A : JoinDifferentialOperator)
    (φ : ℝ × Space → ℂ) : ℝ × Space → ℂ :=
  match A with
  | .mul c _ => c * φ
  | .direction v => fun z => fderiv ℝ φ z v
  | .add B C => B.apply φ + C.apply φ
  | .comp B C => B.apply (C.apply φ)

/-- Formal transpose for the bilinear test pairing. -/
@[expose] def transpose : JoinDifferentialOperator → JoinDifferentialOperator
  | .mul c hc => .mul c hc
  | .direction v => .comp (.mul (fun _ => -1) contDiff_const) (.direction v)
  | .add A B => .add A.transpose B.transpose
  | .comp A B => .comp B.transpose A.transpose

private theorem tsupport_sub_subset_of_subset {φ ψ : ℝ × Space → ℂ} {K : Set (ℝ × Space)}
    (hK : IsClosed K) (hφ : tsupport φ ⊆ K) (hψ : tsupport ψ ⊆ K) :
    tsupport (φ - ψ) ⊆ K := by
  apply closure_minimal _ hK
  intro z hz
  by_contra hzK
  exact hz (sub_eq_zero.mpr ((image_eq_zero_of_notMem_tsupport (fun h => hzK (hφ h))).trans
    (image_eq_zero_of_notMem_tsupport (fun h => hzK (hψ h))).symm))

/-- A differential expression preserves any closed support bound, including a
common spatial support bound across time. -/
theorem tsupport_apply_subset (A : JoinDifferentialOperator) (φ : ℝ × Space → ℂ) :
    tsupport (A.apply φ) ⊆ tsupport φ := by
  induction A generalizing φ with
  | mul c hc => exact tsupport_mul_subset_right
  | direction v => exact tsupport_fderiv_apply_subset ℝ v
  | add A B hA hB =>
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    by_contra hzφ
    have ha := image_eq_zero_of_notMem_tsupport (fun h => hzφ (hA φ h))
    have hb := image_eq_zero_of_notMem_tsupport (fun h => hzφ (hB φ h))
    exact hz (show A.apply φ z + B.apply φ z = 0 by rw [ha, hb, zero_add])
  | comp A B hA hB => exact (hA (B.apply φ)).trans (hB φ)

/-- A differential expression with smooth coefficients preserves smoothness. -/
theorem contDiff_apply (A : JoinDifferentialOperator) {φ : ℝ × Space → ℂ}
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (A.apply φ) := by
  induction A generalizing φ with
  | mul c hc => exact hc.mul hφ
  | direction v => exact (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  | add A B hA hB => exact (hA hφ).add (hB hφ)
  | comp A B hA hB => exact hA (hB hφ)

/-- A differential expression preserves compact support. -/
theorem hasCompactSupport_apply (A : JoinDifferentialOperator) {φ : ℝ × Space → ℂ}
    (hφ : HasCompactSupport φ) : HasCompactSupport (A.apply φ) :=
  hφ.of_isClosed_subset (isClosed_tsupport _) (A.tsupport_apply_subset φ)

private theorem integrable_mul_test {u φ : ℝ × Space → ℂ} (hu : Continuous u)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun z => u z * φ z) :=
  (hu.mul hφ).integrable_of_hasCompactSupport
    (hc.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right)

/-- Integration by parts identifies the differential expression's transpose on
a compact spacetime test. -/
theorem integral_apply_mul_eq_integral_mul_transpose (A : JoinDifferentialOperator)
    {u φ : ℝ × Space → ℂ} (hu : ContDiff ℝ ∞ u)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ z, A.apply u z * φ z) = ∫ z, u z * A.transpose.apply φ z := by
  induction A generalizing u φ with
  | mul c h =>
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      change (c z * u z) * φ z = u z * (c z * φ z)
      rw [mul_comm (c z) (u z), mul_assoc]
  | direction v =>
    have hdu : Continuous (fun z => fderiv ℝ u z v) :=
      ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
    have hdφ : Continuous (fun z => fderiv ℝ φ z v) :=
      ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (integrable_mul_test hdu hφ.continuous hc)
      (integrable_mul_test hu.continuous hdφ (hc.fderiv_apply ℝ v))
      (integrable_mul_test hu.continuous hφ.continuous hc)
      (fun z _ => hu.differentiable (by simp) z)
      (fun z _ => hφ.differentiable (by simp) z)
    change (∫ z, fderiv ℝ u z v * φ z) = ∫ z, u z * (-1 * fderiv ℝ φ z v)
    simp only [neg_mul, one_mul, mul_neg, integral_neg, hibp, neg_neg]
  | add A B hA hB =>
    have hleft (D : JoinDifferentialOperator) :
        Integrable (fun z => D.apply u z * φ z) :=
      integrable_mul_test (D.contDiff_apply hu).continuous hφ.continuous hc
    have hright (D : JoinDifferentialOperator) :
        Integrable (fun z => u z * D.transpose.apply φ z) :=
      integrable_mul_test hu.continuous (D.transpose.contDiff_apply hφ).continuous
        (D.transpose.hasCompactSupport_apply hc)
    simp only [apply, transpose, Pi.add_apply, add_mul, mul_add]
    rw [integral_add (hleft A) (hleft B), integral_add (hright A) (hright B),
      hA hu hφ hc, hB hu hφ hc]
  | comp A B hA hB =>
    exact (hA (B.contDiff_apply hu) hφ hc).trans
      (hB hu (A.transpose.contDiff_apply hφ) (A.transpose.hasCompactSupport_apply hc))

/-- The test for the weak commutator `[A,P]`, where `P` convolves in space at each time.
The kernel is reflected in space for the bilinear pairing. -/
@[expose] noncomputable def joinCommutatorTest (A : JoinDifferentialOperator)
    (k : ℝ → Space → ℂ) (φ : ℝ × Space → ℂ) : ℝ × Space → ℂ :=
  let P := joinSpacetimeTest (fun t x => k t (-x))
  P (A.transpose.apply φ) - A.transpose.apply (P φ)

/-- Both orders of composition in the weak commutator fit in the same spatial
enlargement by one kernel radius. -/
theorem tsupport_joinCommutatorTest_subset (A : JoinDifferentialOperator)
    {k : ℝ → Space → ℂ} {φ : ℝ × Space → ℂ} {r : ℝ} {T : Set ℝ} {S : Set Space}
    (hT : IsClosed T) (hS : IsCompact S)
    (hk : ∀ t, tsupport (k t) ⊆ Metric.closedBall 0 r)
    (hφ : tsupport φ ⊆ T ×ˢ S) :
    tsupport (A.joinCommutatorTest k φ) ⊆ T ×ˢ (Metric.closedBall 0 r + S) := by
  have hr : ∀ t, tsupport (fun x => k t (-x)) ⊆ Metric.closedBall 0 r :=
    fun t => tsupport_reflected_kernel_subset (hk t)
  apply tsupport_sub_subset_of_subset (hT.prod ((isCompact_closedBall (0 : Space) r).add hS).isClosed)
  · exact tsupport_joinSpacetimeTest_subset hT hS hr ((A.transpose.tsupport_apply_subset φ).trans hφ)
  · exact (A.transpose.tsupport_apply_subset _).trans (tsupport_joinSpacetimeTest_subset hT hS hr hφ)

/-- The commutator test is smooth for a jointly smooth finite-range kernel. -/
theorem contDiff_joinCommutatorTest (A : JoinDifferentialOperator)
    {k : ℝ → Space → ℂ} {φ : ℝ × Space → ℂ} {r : ℝ}
    (hk : ∀ t, tsupport (k t) ⊆ Metric.closedBall 0 r)
    (hks : ContDiff ℝ ∞ (Function.uncurry k)) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (A.joinCommutatorTest k φ) := by
  have hr : ∀ t, tsupport (fun x => k t (-x)) ⊆ Metric.closedBall 0 r :=
    fun t => tsupport_reflected_kernel_subset (hk t)
  have hrs : ContDiff ℝ ∞ (Function.uncurry (fun t x => k t (-x))) :=
    hks.comp (contDiff_fst.prodMk contDiff_snd.neg)
  exact (contDiff_joinSpacetimeTest hr hrs (A.transpose.contDiff_apply hφ)).sub
    (A.transpose.contDiff_apply (contDiff_joinSpacetimeTest hr hrs hφ))

/-- The weak commutator pairs the field only with the transposed commutator test. -/
@[expose] noncomputable def weakJoinCommutator (A : JoinDifferentialOperator)
    (k : ℝ → Space → ℂ) (w φ : ℝ × Space → ℂ) : ℂ :=
  ∫ z, w z * A.joinCommutatorTest k φ z

/-- On smooth compactly supported inputs the weak pairing agrees with the
ordinary commutator, with its derivatives acting on the field. -/
theorem weakJoinCommutator_eq_integral (A : JoinDifferentialOperator)
    {k : ℝ → Space → ℂ} {w φ : ℝ × Space → ℂ} {r : ℝ}
    (hk : ∀ t, tsupport (k t) ⊆ Metric.closedBall 0 r)
    (hks : ContDiff ℝ ∞ (Function.uncurry k))
    (hw : ContDiff ℝ ∞ w) (hcw : HasCompactSupport w)
    (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ) :
    A.weakJoinCommutator k w φ =
      ∫ z, (A.apply (joinSpacetimeTest k w) z - joinSpacetimeTest k (A.apply w) z) * φ z := by
  let k' (t : ℝ) (x : Space) := k t (-x)
  have hr : ∀ t, tsupport (k' t) ⊆ Metric.closedBall 0 r :=
    fun t => tsupport_reflected_kernel_subset (hk t)
  have hrs : ContDiff ℝ ∞ (Function.uncurry k') :=
    hks.comp (contDiff_fst.prodMk contDiff_snd.neg)
  have hPφ := contDiff_joinSpacetimeTest hr hrs hφ
  have hcPφ := hasCompactSupport_joinSpacetimeTest hr hcφ
  have hAφ := A.transpose.contDiff_apply hφ
  have hcAφ := A.transpose.hasCompactSupport_apply hcφ
  have hi₁ := integrable_mul_test hw.continuous
    (contDiff_joinSpacetimeTest hr hrs hAφ).continuous
    (hasCompactSupport_joinSpacetimeTest hr hcAφ)
  have hi₂ := integrable_mul_test hw.continuous (A.transpose.contDiff_apply hPφ).continuous
    (A.transpose.hasCompactSupport_apply hcPφ)
  have hPw := contDiff_joinSpacetimeTest hk hks hw
  have hAw := A.contDiff_apply hw
  have hil := integrable_mul_test (A.contDiff_apply hPw).continuous hφ.continuous hcφ
  have hir := integrable_mul_test (contDiff_joinSpacetimeTest hk hks hAw).continuous
    hφ.continuous hcφ
  have he₁ := (A.integral_apply_mul_eq_integral_mul_transpose hPw hφ hcφ).trans
    (integral_joinSpacetimeTest_mul_eq_integral_mul_reflected hk hks.continuous
      hw.continuous hcw hAφ.continuous hcAφ)
  have he₂ := (integral_joinSpacetimeTest_mul_eq_integral_mul_reflected hk hks.continuous
    hAw.continuous (A.hasCompactSupport_apply hcw) hφ.continuous hcφ).trans
    (A.integral_apply_mul_eq_integral_mul_transpose hw hPφ hcPφ)
  change (∫ z, w z * (joinSpacetimeTest k' (A.transpose.apply φ) z -
    A.transpose.apply (joinSpacetimeTest k' φ) z)) = _
  simp only [mul_sub, sub_mul]
  rw [integral_sub hi₁ hi₂, integral_sub hil hir, he₁, he₂]

/-- A locally integrable field can be tested against the weak joined commutator.
The smooth compactly supported test absorbs all spacetime derivatives. -/
theorem integrable_weakJoinCommutator (A : JoinDifferentialOperator)
    {k : ℝ → Space → ℂ} {w φ : ℝ × Space → ℂ} {r : ℝ} {T : Set ℝ} {S : Set Space}
    (hT : IsCompact T) (hS : IsCompact S)
    (hk : ∀ t, tsupport (k t) ⊆ Metric.closedBall 0 r)
    (hks : ContDiff ℝ ∞ (Function.uncurry k)) (hφs : ContDiff ℝ ∞ φ)
    (hφ : tsupport φ ⊆ T ×ˢ S) (hw : LocallyIntegrable w volume) :
    Integrable (fun z => w z * A.joinCommutatorTest k φ z) := by
  have hc : HasCompactSupport (A.joinCommutatorTest k φ) :=
    (hT.prod ((isCompact_closedBall (0 : Space) r).add hS)).of_isClosed_subset (isClosed_tsupport _)
      (A.tsupport_joinCommutatorTest_subset hT.isClosed hS hk hφ)
  exact hw.integrable_smul_right_of_hasCompactSupport
    (A.contDiff_joinCommutatorTest hk hks hφs).continuous hc

/-- It suffices that the field be locally integrable on a domain containing the
enlarged test support. -/
theorem integrable_weakJoinCommutator_of_locallyIntegrableOn (A : JoinDifferentialOperator)
    {k : ℝ → Space → ℂ} {w φ : ℝ × Space → ℂ} {r : ℝ} {T : Set ℝ} {S : Set Space}
    {U : Set (ℝ × Space)} (hT : IsCompact T) (hS : IsCompact S)
    (hk : ∀ t, tsupport (k t) ⊆ Metric.closedBall 0 r)
    (hks : ContDiff ℝ ∞ (Function.uncurry k)) (hφs : ContDiff ℝ ∞ φ)
    (hφ : tsupport φ ⊆ T ×ˢ S) (hU : T ×ˢ (Metric.closedBall 0 r + S) ⊆ U)
    (hw : LocallyIntegrableOn w U volume) :
    Integrable (fun z => w z * A.joinCommutatorTest k φ z) := by
  let K := T ×ˢ (Metric.closedBall (0 : Space) r + S)
  have hK : IsCompact K := hT.prod ((isCompact_closedBall (0 : Space) r).add hS)
  have hi : Integrable (K.indicator w) :=
    (integrable_indicator_iff hK.measurableSet).2 (hw.integrableOn_compact_subset hU hK)
  apply (A.integrable_weakJoinCommutator hT hS hk hks hφs hφ hi.locallyIntegrable).congr
  exact Filter.Eventually.of_forall fun z => by
    change K.indicator w z * A.joinCommutatorTest k φ z = w z * A.joinCommutatorTest k φ z
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz]
    · have hzero := image_eq_zero_of_notMem_tsupport
        (fun h => hz (A.tsupport_joinCommutatorTest_subset hT.isClosed hS hk hφ h))
      rw [hzero, mul_zero, mul_zero]

/-- The original and spatially cut-off fields give the same commutator integrand
at every spacetime point. -/
theorem mul_joinCommutatorTest_cutoff_eq (A : JoinDifferentialOperator)
    {k : ℝ → Space → ℂ} {w φ : ℝ × Space → ℂ} {χ₁ : Space → ℂ}
    {r : ℝ} {T : Set ℝ} {S : Set Space} (hT : IsClosed T) (hS : IsCompact S)
    (hk : ∀ t, tsupport (k t) ⊆ Metric.closedBall 0 r)
    (hφ : tsupport φ ⊆ T ×ˢ S)
    (hχ₁ : ∀ x ∈ S, ∀ y ∈ Metric.closedBall x r, χ₁ y = 1) (z : ℝ × Space) :
    (χ₁ z.2 * w z) * A.joinCommutatorTest k φ z = w z * A.joinCommutatorTest k φ z := by
  by_cases hz : z ∈ tsupport (A.joinCommutatorTest k φ)
  · obtain ⟨y, hy, x, hx, heq⟩ :=
      (show z.2 ∈ Metric.closedBall 0 r + S from
        (A.tsupport_joinCommutatorTest_subset hT hS hk hφ hz).2)
    have hball : z.2 ∈ Metric.closedBall x r := by
      rw [← heq, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]
      simpa only [Metric.mem_closedBall, dist_zero_right] using hy
    rw [hχ₁ x hx z.2 hball, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]

/-- The weak commutator is unchanged when the field is multiplied by a cutoff
equal to one within twice the kernel radius of the test region. -/
theorem weakJoinCommutator_cutoff_eq (A : JoinDifferentialOperator)
    {k : ℝ → Space → ℂ} {w φ : ℝ × Space → ℂ} {χ₁ : Space → ℂ}
    {r : ℝ} {T : Set ℝ} {S : Set Space} (hr : 0 ≤ r) (hT : IsClosed T) (hS : IsCompact S)
    (hk : ∀ t, tsupport (k t) ⊆ Metric.closedBall 0 r)
    (hφ : tsupport φ ⊆ T ×ˢ S)
    (hχ₁ : ∀ x ∈ S, ∀ y ∈ Metric.closedBall x (2 * r), χ₁ y = 1) :
    A.weakJoinCommutator k (fun z => χ₁ z.2 * w z) φ = A.weakJoinCommutator k w φ := by
  have hχ : ∀ x ∈ S, ∀ y ∈ Metric.closedBall x r, χ₁ y = 1 := fun x hx y hy =>
    hχ₁ x hx y (Metric.closedBall_subset_closedBall
      (by rw [two_mul]; exact le_add_of_nonneg_left hr) hy)
  exact integral_congr_ae (Filter.Eventually.of_forall
    (A.mul_joinCommutatorTest_cutoff_eq hT hS hk hφ hχ))

/-- For the physically truncated join, testing the outer localization by `χ`
allows the input cutoff `χ₁` from the twice-radius neighborhood of its support. -/
theorem weakJoinCommutator_physicalKernel_outerCutoff_eq (A : JoinDifferentialOperator)
    (ρ : 𝓢(Space, ℂ)) (p : ℝ → 𝓢(Space, ℂ))
    {w φ : ℝ × Space → ℂ} {χ χ₁ : Space → ℂ} {r : ℝ} {T : Set ℝ}
    (hr : 0 ≤ r) (hT : IsClosed T) (hχ : HasCompactSupport χ)
    (hρ : tsupport (ρ : Space → ℂ) ⊆ Metric.closedBall 0 r)
    (hφ : tsupport φ ⊆ T ×ˢ (univ : Set Space))
    (hχ₁ : ∀ x ∈ tsupport χ, ∀ y ∈ Metric.closedBall x (2 * r), χ₁ y = 1) :
    A.weakJoinCommutator (fun t x => joinPhysicalKernel ρ (p t) x) (fun z => χ₁ z.2 * w z)
        (fun z => χ z.2 * φ z) =
      A.weakJoinCommutator (fun t x => joinPhysicalKernel ρ (p t) x) w
        (fun z => χ z.2 * φ z) := by
  apply A.weakJoinCommutator_cutoff_eq hr hT hχ
    (fun t => (tsupport_joinPhysicalKernel_subset ρ (p t)).trans hρ) _ hχ₁
  apply closure_minimal _ (hT.prod (isClosed_tsupport χ))
  intro z hz
  refine ⟨(hφ (subset_closure (fun h => hz (mul_eq_zero_of_right _ h)))).1, ?_⟩
  exact subset_closure (fun h => hz (mul_eq_zero_of_left h _))

end JoinDifferentialOperator

end NLW
