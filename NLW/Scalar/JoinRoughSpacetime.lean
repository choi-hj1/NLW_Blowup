module

public import NLW.Scalar.JoinRoughCycles
public import NLW.Scalar.JoinTestExpansion
public import NLW.Scalar.JoinWeakMixed
public import NLW.Scalar.TemporalPhysicalProducts

import NLW.Scalar.BackwardTestCoordinates
import NLW.Scalar.TerminalCoefficient

/-! # Spacetime pairing of the rough spatial join brackets

The weak bracket acts by transposition on compact spacetime tests. In
Fourier coordinates the corresponding bilinear test is the inverse spatial
Fourier transform of the physical test.
-/

public section

noncomputable section

namespace NLW

open Filter FourierTransform MeasureTheory Set TemperedDistribution
open scoped ContDiff Convolution ENNReal FourierTransform LineDeriv SchwartzMap

local notation "ST" => ℝ × Space
local notation "S" => 𝓢(Space, ℂ)
local notation "D" => 𝓢'(Space, ℂ)
local notation "Tests" => spacetimeTests Space
local notation "dx" => (volume : Measure Space)
local notation "L²" => Lp ℂ 2 dx
local notation "bw[" s "]" => (fun x : Space ↦ ((japaneseBracket x ^ (s : ℤ) : ℝ) : ℂ))

private theorem slice_testDeriv (f : Tests) (t : ℝ) (v : Space) :
    joinSpatialTestSlice (joinTestDeriv (0, v) f) t = ∂_{v} (joinSpatialTestSlice f t) := by
  ext x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have h := (f.property.1.differentiable (by simp) (t, x)).hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x))
  change fderiv ℝ f.val (t, x) (0, v) = fderiv ℝ (f.val ∘ Prod.mk t) x v
  rw [h.fderiv]
  rfl

private theorem applyDistribution_slice (d : JoinSpatialMonomial) (w : D)
    (f : Tests) (t : ℝ) :
    d.applyDistribution w (joinSpatialTestSlice f t) =
      w (joinSpatialTestSlice (d.testTranspose f) t) := by
  have hneg (g : Tests) : joinSpatialTestSlice (-g) t = -joinSpatialTestSlice g t := by
    ext x
    rfl
  cases d <;> simp only [JoinSpatialMonomial.applyDistribution, JoinSpatialMonomial.testTranspose,
    LinearMap.id_apply, LinearMap.comp_apply, LinearMap.neg_apply, lineDerivOp_apply_apply,
    hneg, slice_testDeriv, map_neg, neg_neg]

private theorem slice_testMul {b : ST → ℂ} (hb : ContDiff ℝ ∞ b)
    (f : Tests) (t : ℝ) (hg : (fun x ↦ b (t, x)).HasTemperateGrowth) :
    joinSpatialTestSlice (joinTestMul hb f) t =
      SchwartzMap.smulLeftCLM ℂ (fun x ↦ b (t, x)) (joinSpatialTestSlice f t) := by
  ext x
  rw [SchwartzMap.smulLeftCLM_apply_apply hg]
  rfl

private def reflectSchwartz (k : S) : S :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := Space)) k

private theorem multiplier_apply_reflect (k : S) (w : D) (φ : S) :
    fourierMultiplierCLM ℂ (𝓕 k : S) w φ =
      w (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (reflectSchwartz k) φ) := by
  rw [fourierMultiplierCLM_apply_apply]
  congr 1
  apply (fourierEquiv ℂ S).symm.injective
  rw [fourierEquiv_symm_apply, fourierEquiv_symm_apply, fourierInv_fourier_eq]
  have href (g : S) (x : Space) : (𝓕⁻ g : S) x = (𝓕 g : S) (-x) := by
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq_fourier_neg]
  ext x
  rw [SchwartzMap.smulLeftCLM_apply_apply (𝓕 k : S).hasTemperateGrowth,
    href φ x, href _ x, SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]
  change (𝓕 k : S) x * (𝓕⁻ φ : S) x = (𝓕 (reflectSchwartz k) : S) (-x) * (𝓕 φ : S) (-x)
  rw [href]
  congr 1
  change (𝓕 (k : Space → ℂ)) x = (𝓕 (reflectSchwartz k : Space → ℂ)) (-x)
  rw [show (reflectSchwartz k : Space → ℂ) = (fun y ↦ k (-y)) from rfl,
    ← Real.fourierInv_eq_fourier_comp_neg, Real.fourierInv_eq_fourier_neg, neg_neg]

private theorem slice_reflectConvolve (K : CompactTimeKernel Space)
    (k : S) (f : Tests) (t : ℝ) (hk : ∀ x, K.toFun (t, x) = k x) :
    joinSpatialTestSlice (K.reflectSpace.convolveTest dx f) t =
      SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (reflectSchwartz k)
        (joinSpatialTestSlice f t) := by
  ext x
  rw [SchwartzMap.convolution_apply, convolution_def]
  change (∫ y : Space, K.toFun (t, -y) * f.val (t, x - y)) =
    ∫ y : Space, k (-y) * f.val (t, x - y)
  simp only [hk]

/-- The spatial rough bracket acts on the slice of a compact spacetime test
by the slice of the physical adjoint test, for a kernel varying in time. -/
theorem joinRoughBracket_spatialTestSlice (d : JoinSpatialMonomial)
    (K : CompactTimeKernel Space) (k c : S) (c₀ : ℂ) (w : D)
    {b : ST → ℂ} (hb : ContDiff ℝ ∞ b) (f : Tests) (t : ℝ)
    (hk : ∀ x, K.toFun (t, x) = k x) (hc : ∀ x, b (t, x) = c₀ + c x) :
    joinRoughBracket d k c c₀ w (joinSpatialTestSlice f t) =
      w (joinSpatialTestSlice (joinSpatialBracketTest d K hb f) t) := by
  have hg : (fun x ↦ b (t, x)).HasTemperateGrowth := by
    simp only [hc]
    exact (Function.HasTemperateGrowth.const c₀).add c.hasTemperateGrowth
  have hmul (g : Tests) :
      SchwartzMap.smulLeftCLM ℂ (fun x ↦ c₀ + c x) (joinSpatialTestSlice g t) =
        joinSpatialTestSlice (joinTestMul hb g) t := by
    simpa only [hc] using (slice_testMul hb g t hg).symm
  have hconv (g : Tests) (v : D) :
      fourierMultiplierCLM ℂ (𝓕 k : S) v (joinSpatialTestSlice g t) =
        v (joinSpatialTestSlice (K.reflectSpace.convolveTest dx g) t) := by
    rw [multiplier_apply_reflect, slice_reflectConvolve K k g t hk]
  have hsub (g₁ g₂ : Tests) :
      joinSpatialTestSlice (g₁ - g₂) t =
        joinSpatialTestSlice g₁ t - joinSpatialTestSlice g₂ t := by
    ext x
    rfl
  change ((smulLeftCLM ℂ (fun x ↦ c₀ + c x)
      (d.applyDistribution (fourierMultiplierCLM ℂ (𝓕 k : S) w))) -
      fourierMultiplierCLM ℂ (𝓕 k : S)
        (smulLeftCLM ℂ (fun x ↦ c₀ + c x) (d.applyDistribution w)))
        (joinSpatialTestSlice f t) = _
  change
    (smulLeftCLM ℂ (fun x ↦ c₀ + c x)
      (d.applyDistribution (fourierMultiplierCLM ℂ (𝓕 k : S) w))) (joinSpatialTestSlice f t) -
    (fourierMultiplierCLM ℂ (𝓕 k : S)
      (smulLeftCLM ℂ (fun x ↦ c₀ + c x) (d.applyDistribution w))) (joinSpatialTestSlice f t) = _
  simp only [smulLeftCLM_apply_apply, hmul,
    applyDistribution_slice, hconv, joinSpatialBracketTest, LinearMap.sub_apply,
    LinearMap.comp_apply, hsub, map_sub]

private theorem continuous_bw (s : ℤ) : Continuous bw[s] := by
  apply Complex.continuous_ofReal.comp
  simpa only [Real.rpow_intCast] using continuous_japaneseBracket_rpow (s : ℝ)

private theorem bw_mul_neg (s : ℤ) (x : Space) : bw[s] x * bw[-s] x = 1 := by
  dsimp only
  rw [← Complex.ofReal_mul, ← zpow_add₀ (japaneseBracket_pos x).ne', add_neg_cancel,
    zpow_zero, Complex.ofReal_one]

/-- The frequency-side test for the bilinear physical pairing. -/
@[expose] def joinSpacetimeFourierTest (f : Tests) (z : ST) : ℂ :=
  (𝓕⁻ (joinSpatialTestSlice f z.1) : S) z.2

private theorem measurable_joinSpacetimeFourierTest (f : Tests) :
    Measurable (joinSpacetimeFourierTest f) := by
  have he : joinSpacetimeFourierTest f = fun z ↦ 𝓕⁻ (fun x ↦ f.val (z.1, x)) z.2 := by
    funext z
    unfold joinSpacetimeFourierTest
    rw [SchwartzMap.fourierInv_coe]
    rfl
  rw [he]
  exact measurable_fourierInv_spatial_slices (u := fun t x ↦ f.val (t, x))
    f.property.1.continuous.measurable

private def reflectTest (f : Tests) : Tests := by
  let A : ST ≃L[ℝ] ST := ContinuousLinearEquiv.prodCongr
    (ContinuousLinearEquiv.refl ℝ ℝ) (ContinuousLinearEquiv.neg ℝ)
  exact ⟨f.val ∘ A, f.property.1.comp A.contDiff,
    f.property.2.comp_homeomorph A.toHomeomorph⟩

private theorem fourier_reflectTest (f : Tests) (t : ℝ) (x : Space) :
    (𝓕 (backwardTestSlice (reflectTest f).property.1 (reflectTest f).property.2 t) : S) x =
      joinSpacetimeFourierTest f (t, x) := by
  simp only [joinSpacetimeFourierTest, SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe]
  rw [show (backwardTestSlice (reflectTest f).property.1 (reflectTest f).property.2 t : Space → ℂ) =
    (fun y ↦ f.val (t, -y)) from funext fun y ↦ backwardTestSlice_apply _ _ t y]
  rw [show (joinSpatialTestSlice f t : Space → ℂ) = (fun y ↦ f.val (t, y)) from rfl]
  rw [Real.fourierInv_eq_fourier_comp_neg]

/-- Each inverse Fourier test belongs to every integer-order spatial Bessel
chart in spacetime, for any time measure finite on compact sets. -/
theorem memLp_joinSpacetimeFourierTest {ν : Measure ℝ} [IsFiniteMeasureOnCompacts ν]
    (s : ℤ) (f : Tests) :
    MemLp (fun z ↦ bw[s] z.2 * joinSpacetimeFourierTest f z) 2 (ν.prod dx) := by
  let g := reflectTest f
  let U := backwardTestCoordinates s g.property.1 g.property.2
  let F := fun z : ST ↦ bw[s] z.2 * joinSpacetimeFourierTest f z
  have hF : AEStronglyMeasurable F (ν.prod dx) :=
    (((continuous_bw s).comp continuous_snd).measurable.mul
      (measurable_joinSpacetimeFourierTest f)).aestronglyMeasurable
  have hrep (t : ℝ) : ⇑(U t) =ᵐ[dx] (fun x ↦ F (t, x)) := by
    simpa only [U, F, ← fourier_reflectTest, Complex.real_smul] using
      backwardTestCoordinates_ae s g.property.1 g.property.2 t
  have hU : Continuous U := continuous_backwardTestCoordinates s g.property.1 g.property.2
  let T := Prod.fst '' tsupport f.val
  have hT : IsCompact T := f.property.2.image continuous_fst
  have hzero (t : ℝ) (ht : t ∉ T) : U t = 0 := by
    apply Lp.ext
    filter_upwards [hrep t, Lp.coeFn_zero ℂ 2 dx] with x hx hz
    have hh : joinSpatialTestSlice f t = 0 := by
      ext y
      change f.val (t, y) = 0
      exact image_eq_zero_of_notMem_tsupport (fun hy ↦ ht ⟨(t, y), hy, rfl⟩)
    simp only [hx, hz, F, joinSpacetimeFourierTest, hh, fourierInv_zero,
      zero_apply, mul_zero, Pi.zero_apply]
  have hi : Integrable (fun t ↦ ‖U t‖ ^ 2) ν :=
    (hU.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hT fun t ht ↦
        by
          by_contra hn
          apply ht
          change ‖U t‖ ^ 2 = 0
          rw [hzero t hn, norm_zero]
          norm_num)
  apply (memLp_two_iff_integrable_sq_norm hF).2
  apply (integrable_prod_iff (hF.norm.pow 2)).2
  constructor
  · exact .of_forall fun t ↦
      (memLp_two_iff_integrable_sq_norm (MemLp.ae_eq (hrep t) (Lp.memLp (U t))).aestronglyMeasurable).1
        (MemLp.ae_eq (hrep t) (Lp.memLp (U t)))
  · refine hi.congr (.of_forall fun t ↦ ?_)
    have hnorm : ∫ x, ‖U t x‖ ^ 2 = ‖U t‖ ^ 2 := by
      have hn : 0 ≤ ∫ x, ‖U t x‖ ^ (2 : ℝ) :=
        integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
      rw [Lp.norm_def, toReal_eLpNorm,
        lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
          (Lp.memLp (U t)).aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat] at hn ⊢
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn]
      norm_num
    change ‖U t‖ ^ 2 = ∫ x, |‖F (t, x)‖ ^ 2|
    rw [← hnorm]
    exact integral_congr_ae ((hrep t).mono fun x hx ↦ by
      change ‖U t x‖ ^ 2 = |‖F (t, x)‖ ^ 2|
      rw [hx, abs_of_nonneg (sq_nonneg _)])

private theorem measurable_input {ν : Measure ℝ} (s : ℤ) {v : ST → ℂ}
    (hv : MemLp (fun z ↦ bw[s] z.2 * v z) 2 (ν.prod dx)) :
    AEStronglyMeasurable v (ν.prod dx) := by
  apply (((continuous_bw (-s)).comp continuous_snd).aestronglyMeasurable.mul
    hv.aestronglyMeasurable).congr
  exact .of_forall fun z ↦ by
    change bw[-s] z.2 * (bw[s] z.2 * v z) = v z
    rw [← mul_assoc, mul_comm (bw[-s] z.2), bw_mul_neg, one_mul]

private theorem memLp_weighted_multiplier {ν : Measure ℝ} (s : ℤ) (n : ℕ)
    {p v : ST → ℂ} {C : ℝ} (hp : AEStronglyMeasurable p (ν.prod dx))
    (hbound : ∀ᵐ z ∂(ν.prod dx), ‖p z‖ ≤ C * japaneseBracket z.2 ^ n)
    (hv : MemLp (fun z ↦ bw[s] z.2 * v z) 2 (ν.prod dx)) :
    MemLp (fun z ↦ bw[s - (n : ℤ)] z.2 * (p z * v z)) 2 (ν.prod dx) := by
  have he (z : ST) : bw[s - (n : ℤ)] z.2 * (p z * v z) =
      (bw[-(n : ℤ)] z.2 * p z) * (bw[s] z.2 * v z) := by
    dsimp only
    rw [sub_eq_neg_add, zpow_add₀ (japaneseBracket_pos z.2).ne', Complex.ofReal_mul]
    ring
  simp_rw [he]
  apply ((hv.const_mul (C : ℂ)).norm).mono'
    ((((continuous_bw (-(n : ℤ))).comp continuous_snd).aestronglyMeasurable.mul hp).mul
      hv.aestronglyMeasurable)
  filter_upwards [hbound] with z hz
  simp only [Pi.mul_apply, Function.comp_apply, norm_mul, Complex.norm_real]
  rw [Real.norm_of_nonneg (zpow_pos (japaneseBracket_pos z.2) _).le, zpow_neg, zpow_natCast]
  have hpos : 0 < japaneseBracket z.2 ^ n := pow_pos (japaneseBracket_pos z.2) _
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc
    _ ≤ (japaneseBracket z.2 ^ n)⁻¹ * (C * japaneseBracket z.2 ^ n) :=
      mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hpos.le)
    _ = C := by rw [mul_left_comm, inv_mul_cancel₀ hpos.ne', mul_one]
    _ ≤ ‖C‖ := Real.le_norm_self C

private theorem memLp_weighted_convolution {ν : Measure ℝ} [SFinite ν] (s : ℤ)
    (a : ℝ → S) {v : ST → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (ha : AEStronglyMeasurable (fun z : ST ↦ a z.1 z.2) (ν.prod dx))
    (hm : ∀ᵐ t ∂ν, backwardBesselMoment s (a t) ≤ M)
    (hv : MemLp (fun z ↦ bw[s] z.2 * v z) 2 (ν.prod dx)) :
    MemLp (fun z ↦ bw[s] z.2 * complexConvolution (a z.1) (fun x ↦ v (z.1, x)) z.2)
      2 (ν.prod dx) := by
  apply (spacetime_memLp_two_of_slice_bound (C := 2 ^ s.natAbs * M)
    (mul_nonneg (pow_nonneg zero_le_two _) hM) hv
    (((continuous_bw s).comp continuous_snd).aestronglyMeasurable.mul
      (aestronglyMeasurable_temporal_convolution ha (measurable_input s hv))) ?_).1
  filter_upwards [hm] with t ht hvt
  have he (x : Space) :
      backwardBesselProductFourier s (a t) (fun y ↦ bw[s] y * v (t, y)) x =
        bw[s] x * complexConvolution (a t) (fun y ↦ v (t, y)) x :=
    backwardBesselProductFourier_weighted s (a t) (fun y ↦ v (t, y)) x
  obtain ⟨_, hi, hb⟩ := memLp_backwardBesselProductFourier s
    (a t).continuous.aestronglyMeasurable (integrable_backwardBesselMoment_schwartz s (a t)) hvt
  rw [funext he] at hi hb
  exact ⟨hi, hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (pow_nonneg zero_le_two _)) lpNorm_nonneg)⟩

private theorem input_slices {ν : Measure ℝ} [SFinite ν] {v : ST → ℂ}
    (hv : MemLp v 2 (ν.prod dx)) : ∀ᵐ t ∂ν, MemLp (fun x ↦ v (t, x)) 2 dx := by
  have hi := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv
  filter_upwards [hi.prod_right_ae, hv.aestronglyMeasurable.prodMk_left] with t ht hm
  exact (memLp_two_iff_integrable_sq_norm hm).2 ht

private theorem integrable_fourier_test {ν : Measure ℝ} [IsFiniteMeasureOnCompacts ν]
    (s : ℤ) {v : ST → ℂ} (hv : MemLp (fun z ↦ bw[s] z.2 * v z) 2 (ν.prod dx))
    (f : Tests) :
    Integrable (fun z ↦ joinSpacetimeFourierTest f z * v z) (ν.prod dx) := by
  refine ((memLp_joinSpacetimeFourierTest (-s) f).integrable_mul hv).congr
    (.of_forall fun z ↦ ?_)
  change (bw[-s] z.2 * joinSpacetimeFourierTest f z) * (bw[s] z.2 * v z) = _
  rw [mul_mul_mul_comm, mul_comm (bw[-s] z.2), bw_mul_neg, one_mul]

/-- The weak spacetime functional obtained by reconstructing a weighted
Fourier profile on almost every spatial slice and integrating in time. -/
@[expose] def joinRoughSpacetimePairing {ν : Measure ℝ} [IsFiniteMeasureOnCompacts ν]
    (s : ℤ) {v : ST → ℂ} (hv : MemLp (fun z ↦ bw[s] z.2 * v z) 2 (ν.prod dx)) :
    Tests →ₗ[ℂ] ℂ where
  toFun f := ∫ z, joinSpacetimeFourierTest f z * v z ∂(ν.prod dx)
  map_add' f g := by
    have hs (t : ℝ) : joinSpatialTestSlice (f + g) t =
        joinSpatialTestSlice f t + joinSpatialTestSlice g t := by ext x; rfl
    simp only [joinSpacetimeFourierTest, hs, fourierInv_add, add_apply, add_mul]
    exact integral_add (integrable_fourier_test s hv f) (integrable_fourier_test s hv g)
  map_smul' a f := by
    have hs (t : ℝ) : joinSpatialTestSlice (a • f) t = a • joinSpatialTestSlice f t := by ext x; rfl
    simp only [joinSpacetimeFourierTest, hs, fourierInv_smul, smul_apply,
      smul_mul_assoc, integral_smul, RingHom.id_apply]

/-- A kernel slice bundled as a Schwartz map using compact spatial support. -/
@[expose] def CompactTimeKernel.joinSchwartzSlice (K : CompactTimeKernel Space) (t : ℝ) : S :=
  (show HasCompactSupport (fun x ↦ K.toFun (t, x)) from by
    obtain ⟨A, hA, hz⟩ := K.compact_support {t} isCompact_singleton
    exact HasCompactSupport.of_support_subset_isCompact hA
      (fun x hx ↦ by_contra fun hn ↦ hx (hz t rfl x hn))).toSchwartzMap
    (K.contDiff.comp (contDiff_const.prodMk contDiff_id))

/-- A Schwartz kernel slice evaluates to the physical kernel. -/
@[simp] theorem CompactTimeKernel.joinSchwartzSlice_apply (K : CompactTimeKernel Space)
    (t : ℝ) (x : Space) : K.joinSchwartzSlice t x = K.toFun (t, x) := rfl

private theorem measurable_kernel_symbol (K : CompactTimeKernel Space) :
    Measurable (fun z : ST ↦ (𝓕 (K.joinSchwartzSlice z.1) : S) z.2) := by
  simp only [SchwartzMap.fourier_coe]
  convert measurable_fourier_spatial_slices (u := fun t x ↦ K.toFun (t, x))
    K.contDiff.continuous.measurable using 1
  rfl

private theorem continuous_monomial_symbol (d : JoinSpatialMonomial) : Continuous d.symbol := by
  have h (i : Fin 3) : Continuous (fun x : Space ↦ Complex.I * (x i : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i))
  cases d with
  | zero => exact continuous_const
  | first i => exact h i
  | second i j => exact (h i).mul (h j)

private theorem norm_monomial_symbol_le (d : JoinSpatialMonomial) (x : Space) :
    ‖d.symbol x‖ ≤ japaneseBracket x ^ d.order := by
  cases d with
  | zero => simp [JoinSpatialMonomial.symbol, JoinSpatialMonomial.order]
  | first i => simpa only [JoinSpatialMonomial.order, JoinSpatialMonomial.symbol, pow_one] using
      (norm_join_spatial_derivative_symbols_le x i i).1
  | second i j => exact (norm_join_spatial_derivative_symbols_le x i j).2

/-- Fourier density of the rough bracket with the time-dependent physical kernel. -/
@[expose] def joinRoughSpacetimeDensity (d : JoinSpatialMonomial)
    (K : CompactTimeKernel Space) (c : ℝ → S) (v : ST → ℂ) (z : ST) : ℂ :=
  joinRoughBracketDensity d (c z.1) (𝓕 (K.joinSchwartzSlice z.1) : S) (fun x ↦ v (z.1, x)) z.2

/-- The Fourier density loses at most the spatial order of the monomial.
Coefficient control is the absolute Fourier moment at the output order. -/
theorem memLp_joinRoughSpacetimeDensity {ν : Measure ℝ} [SFinite ν]
    (s : ℤ) (d : JoinSpatialMonomial) (K : CompactTimeKernel Space) (c : ℝ → S)
    {v : ST → ℂ} {M B : ℝ} (hM : 0 ≤ M)
    (hc : AEStronglyMeasurable (fun z : ST ↦ d.cyclesCoefficient (c z.1) z.2) (ν.prod dx))
    (hm : ∀ᵐ t ∂ν, backwardBesselMoment (s - (d.order : ℤ)) (d.cyclesCoefficient (c t)) ≤ M)
    (hk : ∀ᵐ t ∂ν, ∀ x, ‖(𝓕 (K.joinSchwartzSlice t) : S) x‖ ≤ B)
    (hv : MemLp (fun z ↦ bw[s] z.2 * v z) 2 (ν.prod dx)) :
    MemLp (fun z ↦ bw[s - (d.order : ℤ)] z.2 * joinRoughSpacetimeDensity d K c v z)
      2 (ν.prod dx) := by
  let m : ST → ℂ := fun z ↦ (𝓕 (K.joinSchwartzSlice z.1) : S) z.2
  let p : ST → ℂ := fun z ↦ d.symbol z.2
  let a (t : ℝ) : S := (2 * Real.pi : ℝ) ^ d.order • (𝓕 (c t) : S)
  let r : ℤ := s - (d.order : ℤ)
  have ha (t : ℝ) : (a t : Space → ℂ) = d.cyclesCoefficient (c t) := by
    funext x
    rfl
  have hma : AEStronglyMeasurable m (ν.prod dx) :=
    (measurable_kernel_symbol K).aestronglyMeasurable
  have hbound : ∀ᵐ z ∂(ν.prod dx), ‖m z‖ ≤ B * japaneseBracket z.2 ^ (0 : ℕ) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hk] with z hz
    simpa only [pow_zero, mul_one] using hz z.2
  have hpa : AEStronglyMeasurable p (ν.prod dx) :=
    ((continuous_monomial_symbol d).comp continuous_snd).aestronglyMeasurable
  have hp : ∀ᵐ z ∂(ν.prod dx), ‖p z‖ ≤ 1 * japaneseBracket z.2 ^ d.order := by
    exact .of_forall fun z ↦ by rw [one_mul]; exact norm_monomial_symbol_le d z.2
  have hvm : MemLp (fun z ↦ bw[s] z.2 * (m z * v z)) 2 (ν.prod dx) := by
    simpa only [Nat.cast_zero, sub_zero] using memLp_weighted_multiplier s 0 hma hbound hv
  have hameas : AEStronglyMeasurable (fun z : ST ↦ a z.1 z.2) (ν.prod dx) := by
    convert hc using 1
    funext z
    exact congrFun (ha z.1) z.2
  have ham : ∀ᵐ t ∂ν, backwardBesselMoment r (a t) ≤ M := by
    simpa only [ha, r] using hm
  have hout₁ := memLp_weighted_convolution r a hM hameas ham
    (memLp_weighted_multiplier s d.order hpa hp hvm)
  have hout₂ := memLp_weighted_convolution r a hM hameas ham
    (memLp_weighted_multiplier s d.order hpa hp hv)
  have hout₂' := memLp_weighted_multiplier r 0 hma hbound hout₂
  refine MemLp.ae_eq (.of_forall fun z ↦ ?_) (hout₁.sub hout₂')
  change bw[r] z.2 * complexConvolution (a z.1) (fun x ↦ p (z.1, x) * (m (z.1, x) * v (z.1, x))) z.2 -
    bw[r - (0 : ℕ)] z.2 * (m z * complexConvolution (a z.1) (fun x ↦ p (z.1, x) * v (z.1, x)) z.2) =
    bw[r] z.2 * joinRoughSpacetimeDensity d K c v z
  simp only [Nat.cast_zero, sub_zero, joinRoughSpacetimeDensity, joinRoughBracketDensity,
    ha, m, p, mul_sub]

/-- Fubini expresses the weak functional as the integral of the spatial Fourier pairings. -/
theorem joinRoughSpacetimePairing_apply {ν : Measure ℝ} [SFinite ν] [IsFiniteMeasureOnCompacts ν]
    (s : ℤ) {v : ST → ℂ} (hv : MemLp (fun z ↦ bw[s] z.2 * v z) 2 (ν.prod dx))
    (f : Tests) :
    joinRoughSpacetimePairing s hv f =
      ∫ t, (∫ x, joinSpacetimeFourierTest f (t, x) * v (t, x)) ∂ν :=
  integral_prod _ (integrable_fourier_test s hv f)

/-- Transport the spatial transpose identity through the Fourier pairings of two
Schwartz test representatives and the weighted input profile. -/
private theorem joinRoughBracket_slice_pairing
    (s : ℤ) (d : JoinSpatialMonomial) (K : CompactTimeKernel Space)
    (k c : S) (c₀ : ℂ) {b : ST → ℂ} (hb : ContDiff ℝ ∞ b) (f : Tests) (t : ℝ)
    (hk : ∀ x, K.toFun (t, x) = k x) (hc : ∀ x, b (t, x) = c₀ + c x)
    (u : L²) (v : Space → ℂ) (hu : ⇑u =ᵐ[dx] fun x ↦ bw[s] x * v x)
    (φ ψ m : S)
    (hφ : 𝓕 φ = joinSpatialTestSlice f t)
    (hψ : 𝓕 ψ = joinSpatialTestSlice (joinSpatialBracketTest d K hb f) t)
    (hm : (𝓕 k : S) = m) :
    (∫ x, ψ x * v x) = ∫ x, φ x * joinRoughBracketDensity d c m v x := by
  let w : D := backwardBesselReconstruct (s : ℝ) u
  calc
    (∫ x, ψ x * v x) = 𝓕 w ψ :=
      (temporal_fourier_reconstruct_pair s (u := u) (v := v) hu ψ).2.symm
    _ = w (joinSpatialTestSlice (joinSpatialBracketTest d K hb f) t) :=
      (TemperedDistribution.fourier_apply w ψ).trans (congrArg (fun g : S ↦ w g) hψ)
    _ = joinRoughBracket d k c c₀ w (joinSpatialTestSlice f t) :=
      (joinRoughBracket_spatialTestSlice d K k c c₀ w hb f t hk hc).symm
    _ = 𝓕 (joinRoughBracket d k c c₀ w) φ :=
      (congrArg (fun g : S ↦ joinRoughBracket d k c c₀ w g) hφ).symm.trans
        (TemperedDistribution.fourier_apply (joinRoughBracket d k c c₀ w) φ).symm
    _ = ∫ x, φ x * joinRoughBracketDensity d c (𝓕 k : S) v x :=
      (fourier_joinRoughBracket_cycles s d k c c₀ (u := u) (v := v) hu φ).2.2
    _ = ∫ x, φ x * joinRoughBracketDensity d c m v x :=
      congrArg (fun a : S ↦ ∫ x, φ x * joinRoughBracketDensity d c a v x) hm

/-- A spatial bracket on a compact spacetime test equals its absolutely
integrable Fourier density pairing. The distribution on the physical side
is the weak bracket built with the reflected kernel. -/
theorem weakJoinSpatialBracket_eq_joinRoughSpacetimeDensity
    {ν : Measure ℝ} [SFinite ν] [IsFiniteMeasureOnCompacts ν]
    (s : ℤ) (d : JoinSpatialMonomial) (K : CompactTimeKernel Space)
    (c : ℝ → S) (c₀ : ℝ → ℂ) {b : ST → ℂ} (hb : ContDiff ℝ ∞ b)
    (hbc : ∀ᵐ t ∂ν, ∀ x, b (t, x) = c₀ t + c t x)
    {v : ST → ℂ} {M B : ℝ} (hM : 0 ≤ M)
    (hc : AEStronglyMeasurable (fun z : ST ↦ d.cyclesCoefficient (c z.1) z.2) (ν.prod dx))
    (hm : ∀ᵐ t ∂ν, backwardBesselMoment (s - (d.order : ℤ)) (d.cyclesCoefficient (c t)) ≤ M)
    (hk : ∀ᵐ t ∂ν, ∀ x, ‖(𝓕 (K.joinSchwartzSlice t) : S) x‖ ≤ B)
    (hv : MemLp (fun z ↦ bw[s] z.2 * v z) 2 (ν.prod dx)) (f : Tests) :
    Integrable (fun z ↦ joinSpacetimeFourierTest f z * joinRoughSpacetimeDensity d K c v z)
      (ν.prod dx) ∧
    weakJoinSpatialBracket d K hb (joinRoughSpacetimePairing s hv) f =
      ∫ z, joinSpacetimeFourierTest f z * joinRoughSpacetimeDensity d K c v z ∂(ν.prod dx) := by
  have hi := integrable_fourier_test (s - (d.order : ℤ))
    (memLp_joinRoughSpacetimeDensity s d K c hM hc hm hk hv) f
  refine ⟨hi, ?_⟩
  rw [weakJoinSpatialBracket_apply, joinRoughSpacetimePairing_apply, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [input_slices hv, hbc] with t ht hbt
  let u : L² := ht.toLp _
  let k : S := K.joinSchwartzSlice t
  let φ : S := 𝓕⁻ (joinSpatialTestSlice f t)
  let ψ : S := 𝓕⁻ (joinSpatialTestSlice (joinSpatialBracketTest d K hb f) t)
  let m : S := 𝓕 k
  have hu : ⇑u =ᵐ[dx] fun x ↦ bw[s] x * v (t, x) := ht.coeFn_toLp
  have hφ : 𝓕 φ = joinSpatialTestSlice f t := fourier_fourierInv_eq _
  have hψ : 𝓕 ψ = joinSpatialTestSlice (joinSpatialBracketTest d K hb f) t :=
    fourier_fourierInv_eq _
  exact joinRoughBracket_slice_pairing s d K k (c t) (c₀ t) hb f t
    (K.joinSchwartzSlice_apply t) hbt u (fun x ↦ v (t, x)) hu φ ψ m hφ hψ rfl

private theorem exists_kernel_symbol_bound (K : CompactTimeKernel Space)
    {T : Set ℝ} (hT : IsCompact T) :
    ∃ B : ℝ, ∀ t ∈ T, ∀ x, ‖(𝓕 (K.joinSchwartzSlice t) : S) x‖ ≤ B := by
  obtain ⟨A, hA, hzero⟩ := K.compact_support T hT
  obtain ⟨C, hC⟩ := (hT.prod hA).exists_bound_of_continuousOn K.contDiff.continuous.continuousOn
  refine ⟨C * (dx A).toReal, fun t ht x ↦ ?_⟩
  apply (SchwartzMap.norm_fourier_apply_le_toLp_one (K.joinSchwartzSlice t) x).trans
  rw [SchwartzMap.norm_toLp_one]
  have he : (fun y ↦ ‖K.joinSchwartzSlice t y‖) =
      A.indicator (fun y ↦ ‖K.joinSchwartzSlice t y‖) := by
    funext y
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, K.joinSchwartzSlice_apply, hzero t ht y hy, norm_zero]
  conv_lhs => rw [he]
  rw [integral_indicator hA.isClosed.measurableSet, mul_comm, ← Measure.real_def]
  change (∫ y in A, ‖K.joinSchwartzSlice t y‖ ∂dx) ≤ (dx).real A • C
  rw [← setIntegral_const]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (integrableOn_const hA.measure_ne_top)
  filter_upwards [ae_restrict_mem hA.isClosed.measurableSet] with y hy
  exact hC (t, y) ⟨ht, hy⟩

/-- On compact admissible time sets, the varying truncated join has the
actual joining symbol plus its spatial truncation error. A cutoff equal to
one on that set yields the same Fourier pairing for every such cutoff. -/
theorem weakJoinSpatialBracket_eq_joinSymbol_on_compact_times
    {h δ : ℝ} (hh : 0 < h) (ρ : S) (hρ : HasCompactSupport (ρ : Space → ℂ))
    {T : Set ℝ} (hT : IsCompact T) (hTU : T ⊆ joinAdmissibleTimes h δ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ joinAdmissibleTimes h δ)
    (hone : ∀ t ∈ T, χ t = 1)
    (s : ℤ) (d : JoinSpatialMonomial) (c : ℝ → S) (c₀ : ℝ → ℂ)
    {b : ST → ℂ} (hb : ContDiff ℝ ∞ b) {v : ST → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hbc : ∀ t ∈ T, ∀ x, b (t, x) = c₀ t + c t x)
    (hc : AEStronglyMeasurable (fun z : ST ↦ d.cyclesCoefficient (c z.1) z.2)
      ((volume.restrict T).prod dx))
    (hm : ∀ t ∈ T, backwardBesselMoment (s - (d.order : ℤ)) (d.cyclesCoefficient (c t)) ≤ M)
    (hv : MemLp (fun z ↦ bw[s] z.2 * v z) 2 ((volume.restrict T).prod dx)) (f : Tests) :
    let F : ST → ℂ := fun z ↦ joinSpacetimeFourierTest f z *
      joinRoughBracketDensity d (c z.1)
        (fun x ↦ (joinSymbol h δ (z.1, x) : ℂ) + joinError ρ h δ z.1 x)
        (fun x ↦ v (z.1, x)) z.2
    Integrable F ((volume.restrict T).prod dx) ∧
      weakJoinSpatialBracket d (localizedJoinKernel ρ hρ hh hχ hχs) hb
        (joinRoughSpacetimePairing s hv) f = ∫ z, F z ∂((volume.restrict T).prod dx) := by
  intro F
  let K := localizedJoinKernel ρ hρ hh hχ hχs
  have hmem : ∀ᵐ t ∂(volume.restrict T : Measure ℝ), t ∈ T :=
    ae_restrict_mem hT.isClosed.measurableSet
  obtain ⟨B, hB⟩ := exists_kernel_symbol_bound K hT
  obtain ⟨hi, he⟩ := weakJoinSpatialBracket_eq_joinRoughSpacetimeDensity
    s d K c c₀ hb (hmem.mono hbc) hM hc (hmem.mono hm) (hmem.mono hB) hv f
  have hsym (t : ℝ) (ht : t ∈ T) :
      ((𝓕 (K.joinSchwartzSlice t) : S) : Space → ℂ) =
        fun x ↦ (joinSymbol h δ (t, x) : ℂ) + joinError ρ h δ t x := by
    have hs : K.joinSchwartzSlice t =
        joinPhysicalKernel ρ (joinSymbolSchwartz h δ t hh
          (log_inv_sourceScheduleScale_pos_of_admissible (hTU ht))) := by
      ext y
      rw [K.joinSchwartzSlice_apply]
      exact localizedJoinKernel_eq_joinPhysicalKernel ρ hρ hh hχ hχs (hTU ht) (hone t ht) y
    rw [hs]
    exact funext (fourier_joinPhysicalKernel_joinSymbol_cycles hh
      (log_inv_sourceScheduleScale_pos_of_admissible (hTU ht)) ρ)
  have hF : (fun z ↦ joinSpacetimeFourierTest f z * joinRoughSpacetimeDensity d K c v z) =ᵐ[
      (volume.restrict T).prod dx] F := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmem] with z hz
    exact congrArg (fun m : Space → ℂ ↦ joinSpacetimeFourierTest f z *
      joinRoughBracketDensity d (c z.1) m (fun x ↦ v (z.1, x)) z.2) (hsym z.1 hz)
  exact ⟨hi.congr hF, he.trans (integral_congr_ae hF)⟩

/-- The weak mixed calculus and the spatial monomial calculus use the same
transpose for each spatial bracket, including its sign and derivative order. -/
theorem JoinSpatialMonomial.weakBracket_coefficientOperator (d : JoinSpatialMonomial)
    (K : CompactTimeKernel Space) {b : ST → ℂ} (hb : ContDiff ℝ ∞ b)
    (U : Tests →ₗ[ℂ] ℂ) :
    (d.coefficientOperator hb).weakBracket K U = weakJoinSpatialBracket d K hb U := by
  have ht : (d.coefficientOperator hb).transpose.onTests =
      d.testTranspose.comp (joinTestMul hb) := by
    apply LinearMap.ext
    intro g
    exact d.coefficientOperator_transpose_onTests hb g
  ext f
  rw [JoinDifferentialOperator.weakBracket_apply, weakJoinSpatialBracket_apply]
  unfold JoinDifferentialOperator.bracketOnTests joinSpatialBracketTest
  rw [ht]

/-- The spacetime pairing agrees with integration of the physical
distributional slices supplied by the Bessel chart. This applies to the
order-minus-one velocity and the order-zero field. -/
theorem joinRoughSpacetimePairing_eq_integral_reconstruct
    {ν : Measure ℝ} [SFinite ν] [IsFiniteMeasureOnCompacts ν]
    (s : ℤ) {v : ST → ℂ} (hv : MemLp (fun z ↦ bw[s] z.2 * v z) 2 (ν.prod dx))
    {u : ℝ → L²} (hu : ∀ᵐ t ∂ν, ⇑(u t) =ᵐ[dx] fun x ↦ bw[s] x * v (t, x))
    (f : Tests) :
    Integrable (fun t ↦ backwardBesselReconstruct (s : ℝ) (u t) (joinSpatialTestSlice f t)) ν ∧
    joinRoughSpacetimePairing s hv f =
      ∫ t, backwardBesselReconstruct (s : ℝ) (u t) (joinSpatialTestSlice f t) ∂ν := by
  have he : (fun t ↦ ∫ x, joinSpacetimeFourierTest f (t, x) * v (t, x)) =ᵐ[ν]
      (fun t ↦ backwardBesselReconstruct (s : ℝ) (u t) (joinSpatialTestSlice f t)) := by
    filter_upwards [hu] with t ht
    have hp := (temporal_fourier_reconstruct_pair s ht (𝓕⁻ (joinSpatialTestSlice f t))).2
    rw [TemperedDistribution.fourier_apply, fourier_fourierInv_eq] at hp
    exact hp.symm
  exact ⟨(integrable_fourier_test s hv f).integral_prod_left.congr he,
    (joinRoughSpacetimePairing_apply s hv f).trans (integral_congr_ae he)⟩

/-- At order zero, a Fourier profile of a locally integrable field recovers
its ordinary physical weak pairing whenever its spatial slices are in L². -/
theorem joinRoughSpacetimePairing_zero_eq_field
    {ν : Measure ℝ} [SFinite ν] [IsFiniteMeasureOnCompacts ν]
    {w v : ST → ℂ} (hw : LocallyIntegrable w (ν.prod dx))
    (hv : MemLp (fun z ↦ bw[0] z.2 * v z) 2 (ν.prod dx)) {u : ℝ → L²}
    (hu : ∀ᵐ t ∂ν, ⇑(u t) =ᵐ[dx] fun x ↦ w (t, x))
    (hU : ∀ᵐ t ∂ν, ⇑(𝓕 (u t) : L²) =ᵐ[dx] fun x ↦ v (t, x)) :
    joinRoughSpacetimePairing 0 hv = spacetimeFieldPairing hw := by
  ext f
  have hU' : ∀ᵐ t ∂ν, ⇑(𝓕 (u t) : L²) =ᵐ[dx] fun x ↦ bw[0] x * v (t, x) := by
    simpa only [zpow_zero, Complex.ofReal_one, one_mul] using hU
  have hp := (joinRoughSpacetimePairing_eq_integral_reconstruct 0 hv hU' f).2
  rw [hp, spacetimeFieldPairing_apply, integral_prod]
  · apply integral_congr_ae
    filter_upwards [hu] with t ht
    have he := besselPotential_backwardBesselReconstruct 0 (𝓕 (u t) : L²)
    rw [besselPotential_zero, ContinuousLinearMap.id_apply, fourierInv_fourier_eq] at he
    simp only [Int.cast_zero, he, Lp.toTemperedDistribution_apply, smul_eq_mul]
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    rw [hx, joinSpatialTestSlice_apply, mul_comm]
  · exact hw.integrable_smul_right_of_hasCompactSupport f.property.1.continuous f.property.2

/-- Both spatial convolutions defining the bracket density converge
absolutely almost everywhere in spacetime. This conclusion only uses the
weighted input data and joint measurability of the coefficient profile. -/
theorem ae_integrable_joinRoughSpacetime_convolutions
    {ν : Measure ℝ} [SFinite ν] (s : ℤ) (d : JoinSpatialMonomial)
    (K : CompactTimeKernel Space) (c : ℝ → S) {v : ST → ℂ}
    (hc : AEStronglyMeasurable (fun z : ST ↦ d.cyclesCoefficient (c z.1) z.2) (ν.prod dx))
    (hv : MemLp (fun z ↦ bw[s] z.2 * v z) 2 (ν.prod dx)) :
    ∀ᵐ z ∂(ν.prod dx),
      Integrable (fun y ↦ d.cyclesCoefficient (c z.1) y *
        (d.symbol (z.2 - y) * ((𝓕 (K.joinSchwartzSlice z.1) : S) (z.2 - y) *
          v (z.1, z.2 - y)))) ∧
      Integrable (fun y ↦ d.cyclesCoefficient (c z.1) y *
        (d.symbol (z.2 - y) * v (z.1, z.2 - y))) := by
  let p : ST → ℂ := fun z ↦ d.symbol z.2
  let m : ST → ℂ := fun z ↦ (𝓕 (K.joinSchwartzSlice z.1) : S) z.2
  have hp : AEStronglyMeasurable p (ν.prod dx) :=
    ((continuous_monomial_symbol d).comp continuous_snd).aestronglyMeasurable
  have hmv : AEStronglyMeasurable (fun z ↦ m z * v z) (ν.prod dx) :=
    (measurable_kernel_symbol K).aestronglyMeasurable.mul (measurable_input s hv)
  have hs : ∀ᵐ t ∂ν, ∀ᵐ x ∂dx,
      Integrable (fun y ↦ d.cyclesCoefficient (c t) y *
        (p (t, x - y) * (m (t, x - y) * v (t, x - y)))) ∧
      Integrable (fun y ↦ d.cyclesCoefficient (c t) y *
        (p (t, x - y) * v (t, x - y))) := by
    filter_upwards [input_slices hv] with t ht
    exact (fourier_joinRoughBracket_cycles s d (K.joinSchwartzSlice t) (c t) 0
      ht.coeFn_toLp 0).1
  exact (ae_integrable_temporal_convolution hc (hp.mul hmv)
    (hs.mono fun _ h ↦ h.mono fun _ hh ↦ hh.1)).and
    (ae_integrable_temporal_convolution hc (hp.mul (measurable_input s hv))
      (hs.mono fun _ h ↦ h.mono fun _ hh ↦ hh.2))

end NLW
