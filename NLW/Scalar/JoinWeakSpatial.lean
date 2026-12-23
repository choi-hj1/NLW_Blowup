module

public import NLW.Scalar.JoinCycleBracket
public import NLW.Scalar.JoinWeakFamily

import NLW.Scalar.JoinTestLocality
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Weak spatial brackets of a localized convolution

In the bilinear pairing the kernel is reflected in space. A spatial
monomial transposes by reversing its derivatives and contributing a minus
sign for each derivative. These operations preserve compact smooth tests.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped ContDiff LineDeriv SchwartzMap Convolution Pointwise

local notation "ST" => ℝ × Space
local notation "Tests" => spacetimeTests Space

local notation "mulCLM" => ContinuousLinearMap.mul ℂ ℂ
local notation "e[" i "]" => (EuclideanSpace.single i (1 : ℝ) : Space)

private instance : (volume : Measure ST).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

/-- Differentiation of a compact spacetime test along a constant direction. -/
@[expose] noncomputable def joinTestDeriv (v : ST) : Tests →ₗ[ℂ] Tests where
  toFun f := ⟨fun z ↦ fderiv ℝ (f : ST → ℂ) z v,
    (f.property.1.fderiv_right (by simp)).clm_apply contDiff_const, f.property.2.fderiv_apply ℝ v⟩
  map_add' f g := Subtype.ext (funext fun z ↦ by
    change fderiv ℝ ((f : ST → ℂ) + (g : ST → ℂ)) z v = _
    rw [fderiv_add (f.property.1.differentiable (by simp) z)
      (g.property.1.differentiable (by simp) z)]
    rfl)
  map_smul' c f := Subtype.ext (funext fun z ↦ by
    change fderiv ℝ (c • (f : ST → ℂ)) z v = _
    rw [fderiv_const_smul (f.property.1.differentiable (by simp) z)]
    rfl)

/-- At direction `(1, 0)` this is partial time differentiation. -/
theorem joinTestDeriv_time (f : Tests) : joinTestDeriv (1, 0) f = spacetimeTestDt f := rfl

/-- Spatial monomials acting on compact spacetime tests. -/
@[expose] noncomputable def JoinSpatialMonomial.testApply : JoinSpatialMonomial → Tests →ₗ[ℂ] Tests
  | .zero => LinearMap.id
  | .first i => joinTestDeriv (0, e[i])
  | .second i j => (joinTestDeriv (0, e[i])).comp (joinTestDeriv (0, e[j]))

/-- Formal transpose of a spatial monomial on compact spacetime tests. -/
@[expose] noncomputable def JoinSpatialMonomial.testTranspose :
    JoinSpatialMonomial → Tests →ₗ[ℂ] Tests
  | .zero => LinearMap.id
  | .first i => -joinTestDeriv (0, e[i])
  | .second i j => (joinTestDeriv (0, e[j])).comp (joinTestDeriv (0, e[i]))

/-- Multiplication of a compact spacetime test by a smooth coefficient. -/
@[expose] noncomputable def joinTestMul {c : ST → ℂ} (hc : ContDiff ℝ ∞ c) : Tests →ₗ[ℂ] Tests where
  toFun f := ⟨c * f, hc.mul f.property.1, f.property.2.mul_left⟩
  map_add' f g := Subtype.ext (mul_add c (f : ST → ℂ) g)
  map_smul' a f := Subtype.ext (funext fun z ↦ mul_left_comm (c z) a (f.val z))

/-- Reflection of the spatial displacement of a compact time-dependent kernel. -/
@[expose] def CompactTimeKernel.reflectSpace (k : CompactTimeKernel Space) : CompactTimeKernel Space where
  toFun z := k.toFun (z.1, -z.2)
  contDiff := k.contDiff.comp (contDiff_fst.prodMk contDiff_snd.neg)
  compact_support T hT := by
    obtain ⟨K, hK, hzero⟩ := k.compact_support T hT
    exact ⟨-K, hK.neg, fun t ht y hy ↦ hzero t ht (-y) hy⟩

/-- Test-side transpose of `[c D, K*]`: the reflected convolution of
`Dᵗ(c φ)` minus `Dᵗ(c (Ǩ * φ))`. -/
@[expose] noncomputable def joinSpatialBracketTest (d : JoinSpatialMonomial)
    (k : CompactTimeKernel Space) {c : ST → ℂ} (hc : ContDiff ℝ ∞ c) : Tests →ₗ[ℂ] Tests :=
  let J := k.reflectSpace.convolveTest volume
  let T := d.testTranspose.comp (joinTestMul hc)
  J.comp T - T.comp J

/-- Distributional action of `c D` by its formal transpose on tests. -/
@[expose] noncomputable def weakJoinSpatialMonomial (d : JoinSpatialMonomial)
    {c : ST → ℂ} (hc : ContDiff ℝ ∞ c) (u : Tests →ₗ[ℂ] ℂ) : Tests →ₗ[ℂ] ℂ :=
  u.comp (d.testTranspose.comp (joinTestMul hc))

/-- The distributional commutator of `c D` with spatial convolution by `k`. -/
@[expose] noncomputable def weakJoinSpatialBracket (d : JoinSpatialMonomial)
    (k : CompactTimeKernel Space) {c : ST → ℂ} (hc : ContDiff ℝ ∞ c)
    (u : Tests →ₗ[ℂ] ℂ) : Tests →ₗ[ℂ] ℂ :=
  weakJoinSpatialMonomial d hc (k.reflectSpace.transposeConvolve volume u) -
    k.reflectSpace.transposeConvolve volume (weakJoinSpatialMonomial d hc u)

/-- Transposing the commutator gives the reflected convolution in reversed order. -/
theorem weakJoinSpatialBracket_apply (d : JoinSpatialMonomial) (k : CompactTimeKernel Space)
    {c : ST → ℂ} (hc : ContDiff ℝ ∞ c) (u : Tests →ₗ[ℂ] ℂ) (f : Tests) :
    weakJoinSpatialBracket d k hc u f = u (joinSpatialBracketTest d k hc f) := by
  change u _ - u _ = u (_ - _)
  rw [map_sub]
  rfl

/-- For a locally integrable field, all derivatives in the commutator are on the test. -/
theorem weakJoinSpatialBracket_field (d : JoinSpatialMonomial) (k : CompactTimeKernel Space)
    {c w : ST → ℂ} (hc : ContDiff ℝ ∞ c) (hw : LocallyIntegrable w volume) (f : Tests) :
    weakJoinSpatialBracket d k hc (spacetimeFieldPairing hw) f =
      ∫ z, w z * (joinSpatialBracketTest d k hc f : ST → ℂ) z := by
  rw [weakJoinSpatialBracket_apply, spacetimeFieldPairing_apply]

/-- For the first distributional derivative of a locally integrable field,
the extra derivative falls on the entire adjoint test with a minus sign. -/
theorem weakJoinSpatialBracket_field_deriv (d : JoinSpatialMonomial) (k : CompactTimeKernel Space)
    {c w : ST → ℂ} (hc : ContDiff ℝ ∞ c) (hw : LocallyIntegrable w volume)
    (v : ST) (f : Tests) :
    weakJoinSpatialBracket d k hc (-(spacetimeFieldPairing hw).comp (joinTestDeriv v)) f =
      -(∫ z, w z * (joinTestDeriv v (joinSpatialBracketTest d k hc f) : ST → ℂ) z) := by
  rw [weakJoinSpatialBracket_apply]
  rfl

/-- The adjoint test integral is absolutely integrable for every locally integrable field. -/
theorem integrable_joinSpatialBracketTest (d : JoinSpatialMonomial) (k : CompactTimeKernel Space)
    {c w : ST → ℂ} (hc : ContDiff ℝ ∞ c) (hw : LocallyIntegrable w volume) (f : Tests) :
    Integrable (fun z ↦ w z * (joinSpatialBracketTest d k hc f : ST → ℂ) z) :=
  hw.integrable_smul_right_of_hasCompactSupport
    (joinSpatialBracketTest d k hc f).property.1.continuous
    (joinSpatialBracketTest d k hc f).property.2

private theorem fderiv_spatial_slice {f : ST → ℂ} (hf : Differentiable ℝ f)
    (t : ℝ) (x v : Space) :
    fderiv ℝ (fun y : Space ↦ f (t, y)) x v = fderiv ℝ f (t, x) (0, v) := by
  have h := (hf (t, x)).hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x))
  change fderiv ℝ (f ∘ Prod.mk t) x v = _
  rw [h.fderiv]
  rfl

/-- A spatial slice of a compactly supported spacetime function is compactly supported. -/
theorem hasCompactSupport_spatial_slice {f : ST → ℂ} (hf : HasCompactSupport f)
    (t : ℝ) : HasCompactSupport (fun x : Space ↦ f (t, x)) := by
  refine (hf.image continuous_snd).of_isClosed_subset (isClosed_tsupport _) ?_
  refine closure_minimal (fun x hx ↦ ⟨(t, x), subset_closure hx, rfl⟩)
    (hf.image continuous_snd).isClosed

private theorem CompactTimeKernel.integrable_slice (k : CompactTimeKernel Space) (t : ℝ) :
    Integrable (fun x => k.toFun (t, x)) := by
  obtain ⟨K, hK, hzero⟩ := k.compact_support {t} isCompact_singleton
  have hc : Continuous (fun x : Space => k.toFun (t, x)) :=
    k.contDiff.continuous.comp (continuous_const.prodMk continuous_id)
  exact hc.integrable_of_hasCompactSupport
      (hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
        (fun x hx ↦ by by_contra hn; exact hx (hzero t rfl x hn)) hK.isClosed))

/-- A constant spatial directional derivative commutes with convolution, even
when the kernel depends on time. -/
theorem joinTestDeriv_convolveTest (k : CompactTimeKernel Space) (f : Tests) (v : Space) :
    joinTestDeriv (0, v) (k.convolveTest volume f) =
      k.convolveTest volume (joinTestDeriv (0, v) f) := by
  apply Subtype.ext
  funext z
  rcases z with ⟨t, x⟩
  let g : Space → ℂ := fun y ↦ f.val (t, y)
  let q : Space → ℂ := fun y ↦ k.toFun (t, y)
  have hg : ContDiff ℝ 1 g := f.property.1.of_le (by simp) |>.comp
    (contDiff_const.prodMk contDiff_id)
  have hgc : HasCompactSupport g := hasCompactSupport_spatial_slice f.property.2 t
  have hq : LocallyIntegrable q volume := (k.integrable_slice t).locallyIntegrable
  let B := ContinuousLinearMap.mul ℝ ℂ
  change fderiv ℝ (k.convolve volume f.val) (t, x) (0, v) =
    (q ⋆[B] fun y ↦ fderiv ℝ f.val (t, y) (0, v)) x
  rw [← fderiv_spatial_slice ((k.contDiff_convolve volume f.property.1).differentiable (by simp))]
  change fderiv ℝ (q ⋆[B] g) x v = _
  rw [(hgc.hasFDerivAt_convolution_right B hq hg x).fderiv,
    convolution_precompR_apply B hq (hgc.fderiv ℝ) (hg.continuous_fderiv one_ne_zero)]
  simp_rw [g, fderiv_spatial_slice (f.property.1.differentiable (by simp))]

/-- All three spatial monomials commute with spatial convolution on tests. -/
theorem JoinSpatialMonomial.testApply_convolveTest (d : JoinSpatialMonomial)
    (k : CompactTimeKernel Space) (f : Tests) :
    d.testApply (k.convolveTest volume f) = k.convolveTest volume (d.testApply f) := by
  cases d <;> simp [testApply, joinTestDeriv_convolveTest]

/-- The formally transposed spatial monomials also commute with convolution. -/
theorem JoinSpatialMonomial.testTranspose_convolveTest (d : JoinSpatialMonomial)
    (k : CompactTimeKernel Space) (f : Tests) :
    d.testTranspose (k.convolveTest volume f) = k.convolveTest volume (d.testTranspose f) := by
  cases d <;> simp [testTranspose, joinTestDeriv_convolveTest]

private theorem integrable_test_mul (f g : Tests) :
    Integrable (fun z => f.val z * g.val z) :=
  (f.property.1.continuous.mul g.property.1.continuous).integrable_of_hasCompactSupport
    f.property.2.mul_right

/-- Classical integration by parts for compact spacetime tests in any constant direction. -/
theorem integral_joinTestDeriv_mul (v : ST) (f g : Tests) :
    (∫ z, (joinTestDeriv v f).val z * g.val z) =
      -(∫ z, f.val z * (joinTestDeriv v g).val z) := by
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ)
    (integrable_test_mul (joinTestDeriv v f) g)
    (integrable_test_mul f (joinTestDeriv v g))
    (integrable_test_mul f g)
    (fun z _ ↦ f.property.1.differentiable (by simp) z)
    (fun z _ ↦ g.property.1.differentiable (by simp) z)
  change (∫ z, f.val z * (joinTestDeriv v g).val z) =
    -(∫ z, (joinTestDeriv v f).val z * g.val z) at h
  rw [h, neg_neg]

/-- Classical integration by parts for a spatial monomial of order zero, one, or two. -/
theorem integral_joinSpatialMonomial_mul (d : JoinSpatialMonomial) (f g : Tests) :
    (∫ z, (d.testApply f).val z * g.val z) =
      ∫ z, f.val z * (d.testTranspose g).val z := by
  cases d with
  | zero => rfl
  | first i =>
    change (∫ z, (joinTestDeriv (0, e[i]) f).val z * g.val z) =
      ∫ z, f.val z * -((joinTestDeriv (0, e[i]) g).val z)
    rw [integral_joinTestDeriv_mul]
    simp only [mul_neg, integral_neg]
  | second i j =>
    change (∫ z, (joinTestDeriv (0, e[i]) (joinTestDeriv (0, e[j]) f)).val z * g.val z) =
      ∫ z, f.val z * (joinTestDeriv (0, e[j]) (joinTestDeriv (0, e[i]) g)).val z
    rw [integral_joinTestDeriv_mul, integral_joinTestDeriv_mul, neg_neg]

/-- Compact smooth spacetime tests see the spatially reflected convolution
as the bilinear transpose of field-side convolution. -/
theorem integral_convolveTest_mul_of_support (k : CompactTimeKernel Space)
    {r : ℝ} (hk : ∀ t, tsupport (fun x ↦ k.toFun (t, x)) ⊆ Metric.closedBall 0 r)
    (f g : Tests) :
    (∫ z, (k.convolveTest volume f).val z * g.val z) =
      ∫ z, f.val z * (k.reflectSpace.convolveTest volume g).val z :=
  integral_joinSpacetimeTest_mul_eq_integral_mul_reflected hk k.contDiff.continuous
    f.property.1.continuous f.property.2 g.property.1.continuous g.property.2

/-- The classical commutator on compact smooth spacetime inputs has the same
adjoint test as the distributional commutator. -/
theorem integral_joinSpatialBracket_adjoint (d : JoinSpatialMonomial) (k : CompactTimeKernel Space)
    {r : ℝ} (hk : ∀ t, tsupport (fun x ↦ k.toFun (t, x)) ⊆ Metric.closedBall 0 r)
    {c : ST → ℂ} (hc : ContDiff ℝ ∞ c) (f g : Tests) :
    let T := (joinTestMul hc).comp d.testApply
    (∫ z, ((T (k.convolveTest volume f) - k.convolveTest volume (T f)) : Tests).val z *
      g.val z) = ∫ z, f.val z * (joinSpatialBracketTest d k hc g).val z := by
  let J := k.convolveTest volume
  let R := k.reflectSpace.convolveTest volume
  let T := (joinTestMul hc).comp d.testApply
  let S := d.testTranspose.comp (joinTestMul hc)
  have hT (u v : Tests) : (∫ z, (T u).val z * v.val z) = ∫ z, u.val z * (S v).val z := by
    calc
      _ = ∫ z, (d.testApply u).val z * (joinTestMul hc v).val z :=
        integral_congr_ae (.of_forall fun z ↦ by
          change (c z * (d.testApply u).val z) * v.val z = _
          rw [mul_comm (c z), mul_assoc]
          rfl)
      _ = _ := integral_joinSpatialMonomial_mul d u (joinTestMul hc v)
  change (∫ z, ((T (J f)).val z - (J (T f)).val z) * g.val z) =
    ∫ z, f.val z * ((R (S g)).val z - (S (R g)).val z)
  simp only [sub_mul, mul_sub]
  rw [integral_sub (integrable_test_mul (T (J f)) g) (integrable_test_mul (J (T f)) g),
    integral_sub (integrable_test_mul f (R (S g))) (integrable_test_mul f (S (R g))),
    hT, integral_convolveTest_mul_of_support k hk f (S g),
    integral_convolveTest_mul_of_support k hk (T f) g, hT]

/-- A fixed compactly supported Schwartz kernel as a spacetime convolution kernel. -/
@[expose] def joinFixedSpatialKernel (k : 𝓢(Space, ℂ))
    (hk : HasCompactSupport (k : Space → ℂ)) : CompactTimeKernel Space where
  toFun z := k z.2
  contDiff := (k.smooth ⊤).comp contDiff_snd
  compact_support _ _ := ⟨tsupport (k : Space → ℂ), hk,
    fun _ _ _ hy ↦ image_eq_zero_of_notMem_tsupport hy⟩

private theorem joinFixedSpatialKernel_support (k : 𝓢(Space, ℂ))
    (hk : HasCompactSupport (k : Space → ℂ)) :
    ∃ r : ℝ, ∀ t, tsupport (fun x ↦ (joinFixedSpatialKernel k hk).toFun (t, x)) ⊆
      Metric.closedBall 0 r := by
  obtain ⟨r, hr⟩ := hk.isBounded.subset_closedBall (0 : Space)
  exact ⟨r, fun _ => hr⟩

/-- A fixed time slice of a compact spacetime test, as a Schwartz function. -/
@[expose] noncomputable def joinSpatialTestSlice (f : Tests) (t : ℝ) : 𝓢(Space, ℂ) :=
  (hasCompactSupport_spatial_slice f.property.2 t).toSchwartzMap
    (f.property.1.comp (contDiff_const.prodMk contDiff_id))

private theorem joinSpatialTestSlice_deriv (f : Tests) (t : ℝ) (v : Space) :
    joinSpatialTestSlice (joinTestDeriv (0, v) f) t = ∂_{v} (joinSpatialTestSlice f t) := by
  ext x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact (fderiv_spatial_slice (f.property.1.differentiable (by simp)) t x v).symm

private theorem joinSpatialTestSlice_monomial (d : JoinSpatialMonomial) (f : Tests) (t : ℝ) :
    joinSpatialTestSlice (d.testApply f) t = d.apply (joinSpatialTestSlice f t) := by
  cases d <;> simp [JoinSpatialMonomial.testApply, JoinSpatialMonomial.apply,
    joinSpatialTestSlice_deriv]

private theorem joinSpatialTestSlice_convolve (k : 𝓢(Space, ℂ))
    (hk : HasCompactSupport (k : Space → ℂ)) (f : Tests) (t : ℝ) :
    joinSpatialTestSlice ((joinFixedSpatialKernel k hk).convolveTest volume f) t =
      SchwartzMap.convolution mulCLM k (joinSpatialTestSlice f t) := by
  ext x
  rw [SchwartzMap.convolution_apply, convolution_def]
  rfl

private theorem joinSpatialTestSlice_coeff (c : 𝓢(Space, ℂ)) (f : Tests) (t : ℝ) :
    joinSpatialTestSlice (joinTestMul ((c.smooth ⊤).comp contDiff_snd) f) t =
      SchwartzMap.pairing mulCLM c (joinSpatialTestSlice f t) := by
  ext x
  rw [SchwartzMap.pairing_apply_apply]
  rfl

/-- On compact smooth spacetime inputs, the fixed-kernel weak commutator agrees
with the slice-by-slice Schwartz bracket from `JoinCycleBracket`. -/
theorem integral_joinKernelSpatialBracket_adjoint (d : JoinSpatialMonomial)
    (k c : 𝓢(Space, ℂ)) (hk : HasCompactSupport (k : Space → ℂ)) (f g : Tests) :
    (∫ z : ST, joinKernelSpatialBracket d k c (joinSpatialTestSlice f z.1) z.2 * g.val z) =
      ∫ z, f.val z *
        (joinSpatialBracketTest d (joinFixedSpatialKernel k hk) ((c.smooth ⊤).comp contDiff_snd) g).val z := by
  obtain ⟨r, hr⟩ := joinFixedSpatialKernel_support k hk
  refine Eq.trans ?_ (integral_joinSpatialBracket_adjoint d _ hr ((c.smooth ⊤).comp contDiff_snd) f g)
  apply integral_congr_ae
  refine .of_forall fun z ↦ ?_
  apply congrArg (fun a : ℂ ↦ a * g.val z)
  let J := (joinFixedSpatialKernel k hk).convolveTest volume
  let T := (joinTestMul ((c.smooth ⊤).comp contDiff_snd)).comp d.testApply
  change joinKernelSpatialBracket d k c (joinSpatialTestSlice f z.1) z.2 =
    joinSpatialTestSlice (T (J f)) z.1 z.2 - joinSpatialTestSlice (J (T f)) z.1 z.2
  simp only [T, J, LinearMap.comp_apply, joinSpatialTestSlice_coeff, joinSpatialTestSlice_convolve,
    joinSpatialTestSlice_monomial, joinKernelSpatialBracket, sub_apply]

/-- Equivalently, the transposed spatial monomial acts on the commutator
of reflected convolution with multiplication. This gives the respective
actions of orders zero, one, and two, with the transpose sign and order. -/
theorem joinSpatialBracketTest_eq (d : JoinSpatialMonomial) (k : CompactTimeKernel Space)
    {c : ST → ℂ} (hc : ContDiff ℝ ∞ c) (f : Tests) :
    joinSpatialBracketTest d k hc f =
      d.testTranspose (k.reflectSpace.convolveTest volume (joinTestMul hc f) -
        joinTestMul hc (k.reflectSpace.convolveTest volume f)) := by
  change k.reflectSpace.convolveTest volume (d.testTranspose (joinTestMul hc f)) -
    d.testTranspose (joinTestMul hc (k.reflectSpace.convolveTest volume f)) = _
  rw [map_sub, d.testTranspose_convolveTest]

/-- The time derivative version pairs the original field with minus the partial
time derivative of the complete adjoint test, including the kernel and coefficient. -/
theorem weakJoinSpatialBracket_field_dt (d : JoinSpatialMonomial) (k : CompactTimeKernel Space)
    {c w : ST → ℂ} (hc : ContDiff ℝ ∞ c) (hw : LocallyIntegrable w volume) (f : Tests) :
    weakJoinSpatialBracket d k hc (weakSpacetimeDt (spacetimeFieldPairing hw)) f =
      -(∫ z, w z * spacetimeDt (joinSpatialBracketTest d k hc f) z) :=
  weakJoinSpatialBracket_field_deriv d k hc hw (1, 0) f

/-- Integration by parts also identifies the weak first derivative of a
compact smooth field with the classical derivative in every constant direction. -/
theorem integral_joinTestDeriv_mul_joinSpatialBracketTest (d : JoinSpatialMonomial)
    (k : CompactTimeKernel Space) {c : ST → ℂ} (hc : ContDiff ℝ ∞ c)
    (v : ST) (f g : Tests) :
    (∫ z, (joinTestDeriv v f).val z * (joinSpatialBracketTest d k hc g).val z) =
      -(∫ z, f.val z * (joinTestDeriv v (joinSpatialBracketTest d k hc g)).val z) :=
  integral_joinTestDeriv_mul v f (joinSpatialBracketTest d k hc g)

/-- Spatial convolution also commutes with the first weak spatial derivative. -/
theorem weakJoinSpatialDeriv_transposeConvolve (k : CompactTimeKernel Space)
    (u : Tests →ₗ[ℂ] ℂ) (v : Space) :
    -(k.reflectSpace.transposeConvolve volume u).comp (joinTestDeriv (0, v)) =
      k.reflectSpace.transposeConvolve volume (-u.comp (joinTestDeriv (0, v))) := by
  ext f
  change -u (k.reflectSpace.convolveTest volume (joinTestDeriv (0, v) f)) =
    -u (joinTestDeriv (0, v) (k.reflectSpace.convolveTest volume f))
  rw [joinTestDeriv_convolveTest]

/-- The pairing with an additional derivative on the adjoint test is
absolutely integrable for every locally integrable field. -/
theorem integrable_joinTestDeriv_joinSpatialBracketTest (d : JoinSpatialMonomial)
    (k : CompactTimeKernel Space) {c w : ST → ℂ} (hc : ContDiff ℝ ∞ c)
    (hw : LocallyIntegrable w volume) (v : ST) (f : Tests) :
    Integrable (fun z ↦ w z * (joinTestDeriv v (joinSpatialBracketTest d k hc f)).val z) :=
  hw.integrable_smul_right_of_hasCompactSupport
    (joinTestDeriv v (joinSpatialBracketTest d k hc f)).property.1.continuous
    (joinTestDeriv v (joinSpatialBracketTest d k hc f)).property.2

/-- Evaluation of a compact spacetime test on its Schwartz spatial slice. -/
@[simp] theorem joinSpatialTestSlice_apply (f : Tests) (t : ℝ) (x : Space) :
    joinSpatialTestSlice f t x = f.val (t, x) :=
  rfl

private theorem complexConvolution_eq_convolution_swap (k u : Space → ℂ) :
    complexConvolution k u = u ⋆[ContinuousLinearMap.mul ℝ ℂ] k := by
  funext x
  rw [complexConvolution, convolution_eq_swap]
  exact integral_congr_ae (.of_forall fun y ↦ mul_comm (k y) (u (x - y)))

/-- For a locally integrable spatial input, differentiating the convolution
places the entire spatial derivative on the compact smooth kernel. -/
theorem fderiv_complexConvolution_compactKernel {k u : Space → ℂ}
    (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k) (hu : LocallyIntegrable u volume)
    (x v : Space) :
    fderiv ℝ (complexConvolution k u) x v =
      complexConvolution (fun y ↦ fderiv ℝ k y v) u x := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  rw [complexConvolution_eq_convolution_swap, complexConvolution_eq_convolution_swap,
    (hkc.hasFDerivAt_convolution_right B hu hk x).fderiv,
    convolution_precompR_apply B hu (hkc.fderiv ℝ) (hk.continuous_fderiv one_ne_zero)]

/-- The mixed second derivative of convolution with a locally integrable
spatial field is convolution by the corresponding second kernel derivative. -/
theorem fderiv_fderiv_complexConvolution_compactKernel {k u : Space → ℂ}
    (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) (hu : LocallyIntegrable u volume)
    (x v w : Space) :
    fderiv ℝ (fun y ↦ fderiv ℝ (complexConvolution k u) y w) x v =
      complexConvolution (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ k z w) y v) u x := by
  simp_rw [fderiv_complexConvolution_compactKernel (hk.of_le (by norm_num)) hkc hu]
  exact fderiv_complexConvolution_compactKernel
    ((hk.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply contDiff_const)
    (hkc.fderiv_apply ℝ w) hu x v

/-- Convolution by a fixed spatial kernel commutes with time differentiation on tests. -/
theorem spacetimeTestDt_joinFixedSpatialKernel_convolveTest (k : 𝓢(Space, ℂ))
    (hk : HasCompactSupport (k : Space → ℂ)) (f : Tests) :
    spacetimeTestDt ((joinFixedSpatialKernel k hk).convolveTest volume f) =
      (joinFixedSpatialKernel k hk).convolveTest volume (spacetimeTestDt f) := by
  let K := joinFixedSpatialKernel k hk
  have hzero (t : ℝ) (y : Space) : K.dt.toFun (t, y) = 0 := by
    change spacetimeDt K.toFun (t, y) = 0
    rw [spacetimeDt_eq_deriv (K.contDiff.differentiable (by simp))]
    exact deriv_const t (k y)
  have hz : K.dt.convolveTest volume f = 0 := by
    apply Subtype.ext
    funext z
    change (∫ y, K.dt.toFun (z.1, y) * f.val (z.1, z.2 - y)) = 0
    simp only [hzero, zero_mul, integral_zero]
  rw [K.spacetimeTestDt_convolveTest volume f, hz, zero_add]

end NLW
