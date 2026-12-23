module

public import NLW.Scalar.AdjointPair
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2
import all NLW.Scalar.AdjointPair
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Compact-test energy for the scalar adjoint

The real pairing removes the mixed term of the constant transport shift.
Spatial Plancherel identifies the first-order Fourier energy, and the
complementary-frequency estimate follows by comparison of symbols.
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators ContDiff FourierTransform SchwartzMap

namespace NLW

variable {n : ℕ}

local notation "CT" => ScalarCoordinates n

/-- The Lebesgue square-integral norm, used below on square-integrable fields. -/
@[expose] def scalarL2Norm {X : Type*} [MeasureSpace X] (f : X → ℂ) :
    ℝ :=
  Real.sqrt (∫ x, ‖f x‖ ^ 2)

private theorem scalarL2Norm_nonneg {X : Type*} [MeasureSpace X]
    (f : X → ℂ) : 0 ≤ scalarL2Norm f :=
  Real.sqrt_nonneg _

private theorem scalarL2Norm_sq {X : Type*} [MeasureSpace X]
    (f : X → ℂ) : scalarL2Norm f ^ 2 = ∫ x, ‖f x‖ ^ 2 :=
  Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

/-- The spatial derivative at fixed time in the indicated Cartesian coordinate. -/
@[expose] def scalarSpatialDeriv (i : Fin n) (w : CT → ℂ) : CT → ℂ :=
  fun x ↦ fderiv ℝ w x (scalarSpatialDirection i)

/-- The time derivative at fixed Cartesian position. -/
@[expose] def scalarTimeDeriv (w : CT → ℂ) : CT → ℂ :=
  fun x ↦ fderiv ℝ w x (1, 0)

/-- The real part of the Lebesgue pairing, linear in the first slot before
taking the real part. -/
@[expose] def scalarRealPairing (u w : CT → ℂ) : ℝ :=
  (∫ x, u x * star (w x)).re

private def realPair : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := (innerSL ℝ).flip

private theorem realPair_apply (u v : ℂ) :
    realPair u v = (u * star v).re := by
  rw [realPair, ContinuousLinearMap.flip_apply, innerSL_apply_apply,
    real_inner_eq_re_inner ℂ, RCLike.inner_apply, RCLike.re_eq_complex_re]
  rfl

private theorem realPair_comm (u v : ℂ) : realPair u v = realPair v u :=
  by simpa only [realPair, ContinuousLinearMap.flip_apply, innerSL_apply_apply] using
    (real_inner_comm u v)

private theorem realPair_self (u : ℂ) : realPair u u = ‖u‖ ^ 2 :=
  by simpa only [realPair, ContinuousLinearMap.flip_apply, innerSL_apply_apply] using
    (real_inner_self_eq_norm_sq u)

private theorem scalarRealPairing_eq_testPairing {u v : CT → ℂ}
    (hu : Continuous u) (hv : Continuous v) (hc : HasCompactSupport u) :
    scalarRealPairing u v = testPairing realPair u v := by
  have hi := integrable_pairing
    (((ContinuousLinearMap.mul ℝ ℂ).flip.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)).flip)
    hu hv hc
  change Integrable (fun x ↦ u x * star (v x)) at hi
  rw [scalarRealPairing, ← RCLike.re_eq_complex_re, ← integral_re hi]
  simp only [testPairing, realPair_apply, RCLike.re_eq_complex_re]

/-- The real energy identity for the shifted scalar adjoint on a compact smooth
test. The matrix term is displayed as the real part of each Hermitian product. -/
theorem scalarShiftedOperator_real_energy
    {B : Fin n → CT → ℝ} {b : Fin n → Fin n → CT → ℝ}
    {H V₀ : ℝ → ℝ} {W₀ : CT → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hb : ∀ i j, ContDiff ℝ ∞ (b i j))
    (hH : Continuous H) (hHpos : ∀ a, 0 < H a)
    (hV₀ : Continuous V₀) (hW₀ : Continuous W₀)
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (c : ℝ) :
    scalarRealPairing
        (scalarShiftedOperator B b (fun x ↦ (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x) c w) w =
      -(scalarL2Norm (scalarTransport B w)) ^ 2 +
        (∫ x, ∑ i, ∑ j, b i j x *
          (scalarSpatialDeriv j w x * star (scalarSpatialDeriv i w x)).re) +
        ∫ x, (c ^ 2 + (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x) * ‖w x‖ ^ 2 := by
  let V : CT → ℝ := fun x ↦ (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x
  let A (s : ℝ) (u : CT → ℂ) := scalarTransport B u + s • u
  have hV : Continuous V :=
    ((((hH.comp continuous_fst).inv₀ (fun x ↦ (hHpos x.1).ne')).pow 2).mul
      (hV₀.comp continuous_fst)).add hW₀
  have tw : IsTest w := ⟨hw, hwc⟩
  have td := isTest_transport hB tw
  have ta (s : ℝ) : IsTest (A s w) := td.add (tw.const_smul s)
  have taa : IsTest (A c (A c w)) :=
    (isTest_transport hB (ta c)).add ((ta c).const_smul c)
  have tm := isTest_divergence hb tw
  have hleft := taa.add tm
  have hpot : Continuous (V • w) := hV.smul hw.continuous
  change scalarRealPairing ((A c (A c w) + scalarDivergenceOperator b w) + V • w) w = _
  rw [scalarRealPairing_eq_testPairing (hleft.1.continuous.add hpot) hw.continuous
    (hleft.2.add hwc.smul_left)]
  have hadd : testPairing realPair ((A c (A c w) + scalarDivergenceOperator b w) + V • w) w =
      testPairing realPair (A c (A c w) + scalarDivergenceOperator b w) w +
        testPairing realPair (V • w) w := by
    simpa only [testPairing, Pi.add_apply, map_add, _root_.add_apply] using
      integral_add (integrable_pairing realPair hleft.1.continuous hw.continuous hleft.2)
        (integrable_pairing realPair hpot hw.continuous hwc.smul_left)
  rw [hadd, pair_add_left realPair taa tm tw]
  have htime : testPairing realPair (A c (A c w)) w =
      -testPairing realPair (scalarTransport B w) (scalarTransport B w) +
        c ^ 2 * testPairing realPair w w := by
    change testPairing realPair (scalarTransport B (A c w) + c • A c w) w = _
    rw [pair_shift realPair hB (ta c) tw c]
    change -testPairing realPair (scalarTransport B w + c • w)
      (scalarTransport B w + (-c) • w) = _
    rw [pair_add_left realPair td (tw.const_smul c) (ta (-c)),
      pair_add_right realPair td td (tw.const_smul (-c)),
      pair_add_right realPair (tw.const_smul c) td (tw.const_smul (-c)),
      pair_const_smul_left, pair_const_smul_left, pair_const_smul_right, pair_const_smul_right]
    have he : testPairing realPair (scalarTransport B w) w =
        testPairing realPair w (scalarTransport B w) :=
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ realPair_comm _ _)
    rw [he]
    simp only [smul_eq_mul]
    ring
  have hspace : testPairing realPair (scalarDivergenceOperator b w) w =
      ∫ x, ∑ i, ∑ j, b i j x *
        (scalarSpatialDeriv j w x * star (scalarSpatialDeriv i w x)).re := by
    let flux (i : Fin n) := ∑ j, b i j • scalarSpatialDeriv j w
    have ht (i j : Fin n) : IsTest (b i j • scalarSpatialDeriv j w) :=
      (tw.direction _).smul (hb i j)
    have hf (i : Fin n) : IsTest (flux i) := IsTest.sum _ _ fun j _ ↦ ht i j
    change testPairing realPair (-(∑ i, fun x ↦
      fderiv ℝ (flux i) x (scalarSpatialDirection i))) w = _
    rw [pair_neg_left, pair_sum_left realPair _ _ (fun i _ ↦ (hf i).direction _) tw]
    simp only [pair_direction realPair _ (hf _) tw, Finset.sum_neg_distrib, neg_neg]
    change (∑ i, testPairing realPair (flux i) (scalarSpatialDeriv i w)) = _
    unfold testPairing
    have hfi (i : Fin n) : Integrable (fun x ↦ realPair (flux i x) (scalarSpatialDeriv i w x)) :=
      integrable_pairing realPair (hf i).1.continuous (tw.direction _).1.continuous (hf i).2
    rw [← integral_finsetSum Finset.univ (fun i _ ↦ hfi i)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x ↦ by
      simp only [flux, Finset.sum_apply, map_sum, _root_.sum_apply, Pi.smul_apply',
        map_smul, _root_.smul_apply, realPair_apply, smul_eq_mul]
  have hsq : ∀ u : CT → ℂ, testPairing realPair u u = ∫ x, ‖u x‖ ^ 2 :=
    fun u ↦ integral_congr_ae (Filter.Eventually.of_forall fun x ↦ realPair_self (u x))
  have hweight : testPairing realPair (V • w) w = ∫ x, V x * ‖w x‖ ^ 2 := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x ↦ by
      simp only [Pi.smul_apply', map_smul, _root_.smul_apply, realPair_self, smul_eq_mul]
  rw [htime, hspace, hsq, hsq, hweight, scalarL2Norm_sq, ← integral_const_mul]
  have h1 : Integrable (fun x ↦ c ^ 2 * ‖w x‖ ^ 2) :=
    ((hw.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hwc.mono fun x hx hz ↦ hx (by simp [hz]))).const_mul _
  have h2 : Integrable (fun x ↦ V x * ‖w x‖ ^ 2) :=
    (hV.mul (hw.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (hwc.mono fun x hx hz ↦ hx (by simp [hz]))
  rw [show (fun x : CT ↦ (c ^ 2 + (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x) * ‖w x‖ ^ 2) =
    (fun x ↦ c ^ 2 * ‖w x‖ ^ 2 + V x * ‖w x‖ ^ 2) by
      funext x; dsimp [V]; ring, integral_add h1 h2]
  ring


/-- The full spatial quadratic form of a real symmetric matrix is real at
each point. This identifies its complex integral with the real energy term. -/
theorem scalarSpatialEnergy_integral_ofReal_eq {b : Fin n → Fin n → CT → ℝ}
    (hsym : ∀ i j x, b i j x = b j i x) (w : CT → ℂ) :
    ((∫ x, ∑ i, ∑ j, b i j x *
      (scalarSpatialDeriv j w x * star (scalarSpatialDeriv i w x)).re : ℝ) : ℂ) =
      ∫ x, ∑ i, ∑ j, (b i j x : ℂ) *
        (scalarSpatialDeriv j w x * star (scalarSpatialDeriv i w x)) := by
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x ↦ ?_
  let d (i : Fin n) := scalarSpatialDeriv i w x
  let q : ℂ := ∑ i, ∑ j, (b i j x : ℂ) * (d j * star (d i))
  have hq : star q = q := by
    unfold q
    simp only [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsym j i x]
    ring
  have hqi : q.im = 0 := by
    have he := congrArg Complex.im hq
    rw [Complex.star_def, Complex.conj_im] at he
    linarith only [he]
  apply Complex.ext
  · simp only [Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  · simpa only [Complex.ofReal_im] using hqi.symm

/-- The compact-test identity with the full Hermitian spatial integral. The
real scalars are included in the complex expression by the real embedding. -/
theorem scalarShiftedOperator_hermitian_energy
    {B : Fin n → CT → ℝ} {b : Fin n → Fin n → CT → ℝ}
    {H V₀ : ℝ → ℝ} {W₀ : CT → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hb : ∀ i j, ContDiff ℝ ∞ (b i j))
    (hsym : ∀ i j x, b i j x = b j i x)
    (hH : Continuous H) (hHpos : ∀ a, 0 < H a)
    (hV₀ : Continuous V₀) (hW₀ : Continuous W₀)
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (c : ℝ) :
    (scalarRealPairing
        (scalarShiftedOperator B b (fun x ↦ (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x) c w) w : ℂ) =
      (-(scalarL2Norm (scalarTransport B w)) ^ 2 : ℝ) +
        (∫ x, ∑ i, ∑ j, (b i j x : ℂ) *
          (scalarSpatialDeriv j w x * star (scalarSpatialDeriv i w x))) +
        ((∫ x, (c ^ 2 + (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x) * ‖w x‖ ^ 2 : ℝ) : ℂ) := by
  rw [scalarShiftedOperator_real_energy hB hb hH hHpos hV₀ hW₀ hw hwc c,
    Complex.ofReal_add, Complex.ofReal_add, scalarSpatialEnergy_integral_ofReal_eq hsym]

local notation "Y" => EuclideanSpace ℝ (Fin n)
local notation "FT" => ℝ × Y

/-- Embed a Euclidean spatial slice at a fixed time in Cartesian coordinates. -/
@[expose] def scalarSliceMap (a : ℝ) : Y → CT :=
  fun y ↦ (a, WithLp.ofLp y)

private theorem contDiff_scalarSliceMap (a : ℝ) : ContDiff ℝ ∞ (scalarSliceMap (n := n) a) :=
  contDiff_const.prodMk (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).contDiff

private theorem scalarSliceMap_measurePreserving_ofLp :
    MeasurePreserving (WithLp.ofLp : Y → (Fin n → ℝ)) volume volume :=
  PiLp.volume_preserving_ofLp (Fin n)

private theorem hasCompactSupport_scalarSlice (w : CT → ℂ) (hc : HasCompactSupport w) (a : ℝ) :
    HasCompactSupport (w ∘ scalarSliceMap a) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  apply HasCompactSupport.of_support_subset_isCompact
    (K := e ⁻¹' (Prod.snd '' tsupport w))
    (e.toHomeomorph.isCompact_preimage.mpr (hc.image continuous_snd))
  exact fun y hy ↦ ⟨(a, WithLp.ofLp y), subset_tsupport w hy, rfl⟩

/-- Spatial Fourier transform at fixed time in Mathlib's (2\pi) convention. -/
@[expose] def scalarSpatialFourier (w : CT → ℂ) (z : FT) : ℂ :=
  𝓕 (w ∘ scalarSliceMap z.1) z.2

/-- The physical bracket frequency in Mathlib's spatial Fourier coordinates.
The physical angular frequency associated with `ξ` is `2 * π • ξ`. -/
@[expose] def scalarBracketFrequency (ξ : Y) : ℝ :=
  Real.sqrt (1 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2)

private theorem scalarBracketFrequency_sq (ξ : Y) :
    scalarBracketFrequency ξ ^ 2 = 1 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem measurable_scalarSpatialFourier {w : CT → ℂ} (hw : Continuous w) :
    Measurable (scalarSpatialFourier w) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  have he (z : FT) : scalarSpatialFourier w z = ∫ y : Y,
      Complex.exp ((↑(-2 * Real.pi * inner ℝ y z.2) : ℂ) * Complex.I) •
        w (z.1, e y) := Real.fourier_eq' _ _
  rw [show scalarSpatialFourier w = _ from funext he]
  have h : Continuous (fun p : FT × Y ↦ Complex.exp
      ((↑(-2 * Real.pi * inner ℝ p.2 p.1.2) : ℂ) * Complex.I) • w (p.1.1, e p.2)) :=
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_snd.inner (continuous_snd.comp continuous_fst)))).mul
        continuous_const)).smul
      (hw.comp ((continuous_fst.comp continuous_fst).prodMk (e.continuous.comp continuous_snd)))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Y))).measurable

private theorem integral_slice_sq {u : CT → ℂ} (hc : HasCompactSupport u)
    (hu : ContDiff ℝ ∞ u) (a : ℝ) :
    (∫ ξ : Y, ‖scalarSpatialFourier u (a, ξ)‖ ^ 2) =
      ∫ y : Fin n → ℝ, ‖u (a, y)‖ ^ 2 := by
  let f := (hasCompactSupport_scalarSlice u hc a).toSchwartzMap
    (hu.comp (contDiff_scalarSliceMap a))
  have he := scalarSliceMap_measurePreserving_ofLp (n := n)
  rw [← he.integral_comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toHomeomorph.measurableEmbedding
    (fun y ↦ ‖u (a, y)‖ ^ 2)]
  change (∫ ξ : Y, ‖𝓕 (f : Y → ℂ) ξ‖ ^ 2) = ∫ y : Y, ‖f y‖ ^ 2
  rw [← SchwartzMap.fourier_coe]
  exact SchwartzMap.integral_norm_sq_fourier f

private theorem integrable_sq_of_continuous_compact {u : CT → ℂ}
    (hu : Continuous u) (hc : HasCompactSupport u) : Integrable (fun x ↦ ‖u x‖ ^ 2) :=
  (hu.norm.pow 2).integrable_of_hasCompactSupport
    (hc.mono fun _ hx hz ↦ hx (by simp [hz]))

private theorem integral_spatialFourier_sq {u : CT → ℂ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) :
    Integrable (fun z : FT ↦ ‖scalarSpatialFourier u z‖ ^ 2) ∧
      (∫ z : FT, ‖scalarSpatialFourier u z‖ ^ 2) = ∫ x : CT, ‖u x‖ ^ 2 := by
  have hp := integrable_sq_of_continuous_compact hu.continuous hc
  have hm : AEStronglyMeasurable (fun z : FT ↦ ‖scalarSpatialFourier u z‖ ^ 2) volume :=
    ((measurable_scalarSpatialFourier hu.continuous).norm.pow_const 2).aestronglyMeasurable
  have hf : Integrable (fun z : FT ↦ ‖scalarSpatialFourier u z‖ ^ 2) := by
    apply (integrable_prod_iff hm).2
    refine ⟨Filter.Eventually.of_forall fun a ↦ ?_, ?_⟩
    · let f := (hasCompactSupport_scalarSlice u hc a).toSchwartzMap
        (hu.comp (contDiff_scalarSliceMap a))
      have hi := (memLp_two_iff_integrable_sq_norm
        (𝓕 f).continuous.aestronglyMeasurable).mp ((𝓕 f).memLp 2 (by norm_num) (volume : Measure Y))
      change Integrable (fun ξ : Y ↦ ‖𝓕 (f : Y → ℂ) ξ‖ ^ 2) (volume : Measure Y)
      rw [← SchwartzMap.fourier_coe]
      exact hi
    · simp only [Real.norm_of_nonneg (sq_nonneg _), integral_slice_sq hc hu]
      exact hp.integral_prod_left
  refine ⟨hf, ?_⟩
  rw [Measure.volume_eq_prod ℝ Y, Measure.volume_eq_prod ℝ (Fin n → ℝ),
    integral_prod _ hf, integral_prod _ hp]
  simp only [integral_slice_sq hc hu]

private theorem scalarSpatialFourier_deriv_norm {w : CT → ℂ} (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) (i : Fin n) (a : ℝ) (ξ : Y) :
    ‖scalarSpatialFourier (scalarSpatialDeriv i w) (a, ξ)‖ =
      (2 * Real.pi * |ξ i|) * ‖scalarSpatialFourier w (a, ξ)‖ := by
  let f := (hasCompactSupport_scalarSlice w hc a).toSchwartzMap
    (hw.comp (contDiff_scalarSliceMap a))
  let d : Y := EuclideanSpace.single i 1
  let L := (0 : Y →L[ℝ] ℝ).prod
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap
  have hd : L d = scalarSpatialDirection i := by
    change (0, WithLp.ofLp (EuclideanSpace.single i 1)) = _
    rw [scalarSpatialDirection, EuclideanSpace.single, PiLp.ofLp_single]
  have hslice (y : Y) : HasFDerivAt (scalarSliceMap a) L y :=
    (hasFDerivAt_const a y).prodMk
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).hasFDerivAt
  have hderiv : ((LineDeriv.lineDerivOp d f : 𝓢(Y, ℂ)) : Y → ℂ) =
      scalarSpatialDeriv i w ∘ scalarSliceMap a := by
    funext y
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change fderiv ℝ (w ∘ scalarSliceMap a) y d =
      fderiv ℝ w (scalarSliceMap a y) (scalarSpatialDirection i)
    rw [((hw.differentiable (by simp) _).hasFDerivAt.comp y (hslice y)).fderiv,
      ContinuousLinearMap.comp_apply, hd]
  have ht : (inner ℝ · d).HasTemperateGrowth := ((innerSL ℝ).flip d).hasTemperateGrowth
  simp only [scalarSpatialFourier]
  rw [← hderiv,
    ← SchwartzMap.fourier_coe,
    show w ∘ scalarSliceMap a = (f : Y → ℂ) from rfl, ← SchwartzMap.fourier_coe,
    SchwartzMap.fourier_lineDerivOp_eq, _root_.smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply ht, norm_smul, norm_smul]
  simp only [d, EuclideanSpace.inner_single_right, one_mul,
    Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, starRingEnd_apply, star_trivial, mul_assoc]

private theorem bracket_norm_sq_pointwise {w : CT → ℂ} (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) (z : FT) :
    ‖scalarBracketFrequency z.2 • scalarSpatialFourier w z‖ ^ 2 =
      ‖scalarSpatialFourier w z‖ ^ 2 +
        ∑ i, ‖scalarSpatialFourier (scalarSpatialDeriv i w) z‖ ^ 2 := by
  obtain ⟨a, ξ⟩ := z
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, scalarBracketFrequency_sq,
    scalarSpatialFourier_deriv_norm hw hc, EuclideanSpace.real_norm_sq_eq,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Spatial Plancherel identifies the squared bracket norm with the sum of the
physical square norm and the Cartesian derivative square norms. -/
theorem scalarBracketFrequency_plancherel {w : CT → ℂ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    MemLp (fun z : FT ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z) 2 ∧
      scalarL2Norm (fun z : FT ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z) ^ 2 =
        scalarL2Norm w ^ 2 + ∑ i, scalarL2Norm (scalarSpatialDeriv i w) ^ 2 := by
  have ts (i : Fin n) : IsTest (scalarSpatialDeriv i w) :=
    IsTest.direction (show IsTest w from ⟨hw, hc⟩) _
  have h0 := integral_spatialFourier_sq hw hc
  have hi (i : Fin n) := integral_spatialFourier_sq (ts i).1 (ts i).2
  have hint := integrable_finsetSum Finset.univ (fun i _ ↦ (hi i).1)
  have hm : Continuous (fun z : FT ↦ scalarBracketFrequency z.2) := by
    unfold scalarBracketFrequency
    fun_prop
  refine ⟨(memLp_two_iff_integrable_sq_norm
    (hm.measurable.smul (measurable_scalarSpatialFourier hw.continuous)).aestronglyMeasurable).mpr
      (by
        change Integrable (fun z : FT ↦ ‖scalarBracketFrequency z.2 • scalarSpatialFourier w z‖ ^ 2)
        simp_rw [bracket_norm_sq_pointwise hw hc]
        exact h0.1.add hint), ?_⟩
  simp only [scalarL2Norm_sq, bracket_norm_sq_pointwise hw hc,
    integral_add h0.1 hint, integral_finsetSum _ (fun i _ ↦ (hi i).1), h0.2, (hi _).2]

/-- The sharp complementary multiplier on Fourier profiles, with the threshold
placed at the physical bracket frequency times the time scale. -/
@[expose] def scalarComplementaryFrequency (H : ℝ → ℝ) (F : FT → ℂ) : FT → ℂ :=
  {z : FT | 2 < H z.1 * scalarBracketFrequency z.2}.indicator
    (fun z ↦ (H z.1)⁻¹ • F z)

/-- Above the threshold the reciprocal time scale costs at most half of the
physical bracket frequency. This applies to arbitrary square-integrable
weighted Fourier profiles. -/
theorem scalarComplementaryFrequency_l2_le {H : ℝ → ℝ} {F : FT → ℂ}
    (hH : Measurable H) (hHpos : ∀ a, 0 < H a) (hF : Measurable F)
    (hweighted : MemLp (fun z ↦ scalarBracketFrequency z.2 • F z) 2) :
    MemLp (scalarComplementaryFrequency H F) 2 ∧
      scalarL2Norm (scalarComplementaryFrequency H F) ≤
        (1 / 2) * scalarL2Norm (fun z ↦ scalarBracketFrequency z.2 • F z) := by
  have hm : Measurable (fun z : FT ↦ scalarBracketFrequency z.2) := by
    apply Continuous.measurable
    unfold scalarBracketFrequency
    fun_prop
  have hs : MeasurableSet {z : FT | 2 < H z.1 * scalarBracketFrequency z.2} :=
    measurableSet_lt measurable_const ((hH.comp measurable_fst).mul hm)
  have hmF : Measurable (scalarComplementaryFrequency H F) :=
    ((hH.comp measurable_fst).inv.smul hF).indicator hs
  have hp (z : FT) : ‖scalarComplementaryFrequency H F z‖ ≤
      (1 / 2 : ℝ) * ‖scalarBracketFrequency z.2 • F z‖ := by
    by_cases hz : z ∈ {z : FT | 2 < H z.1 * scalarBracketFrequency z.2}
    · rw [scalarComplementaryFrequency, Set.indicator_of_mem hz, norm_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (hHpos _).le),
        Real.norm_of_nonneg (show 0 ≤ scalarBracketFrequency z.2 from Real.sqrt_nonneg _), ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [inv_eq_one_div, div_le_iff₀ (hHpos _)]
      change 2 < H z.1 * scalarBracketFrequency z.2 at hz
      linarith only [hz]
    · rw [scalarComplementaryFrequency, Set.indicator_of_notMem hz, norm_zero]
      positivity
  have hi : Integrable (fun z ↦ ‖scalarBracketFrequency z.2 • F z‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hweighted.aestronglyMeasurable).mp hweighted
  have hbound (z : FT) :
      ‖scalarComplementaryFrequency H F z‖ ^ 2 ≤
        (1 / 2 : ℝ) ^ 2 * ‖scalarBracketFrequency z.2 • F z‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hp z) _
  have hJ : Integrable (fun z ↦ ‖scalarComplementaryFrequency H F z‖ ^ 2) :=
    (hi.const_mul _).mono' ((hmF.norm.pow_const _).aestronglyMeasurable) (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hbound z)
  have hI := integral_mono hJ (hi.const_mul _) hbound
  rw [integral_const_mul, ← scalarL2Norm_sq, ← scalarL2Norm_sq] at hI
  refine ⟨(memLp_two_iff_integrable_sq_norm hmF.aestronglyMeasurable).mpr hJ, ?_⟩
  rw [← sq_le_sq₀ (scalarL2Norm_nonneg _) (mul_nonneg (by norm_num) (scalarL2Norm_nonneg _)), mul_pow]
  exact hI

/-- The complementary-frequency inequality on the spatial transform of a
compact smooth spacetime test. -/
theorem scalarComplementaryFrequency_l2_le_of_test {H : ℝ → ℝ} {w : CT → ℂ}
    (hH : Measurable H) (hHpos : ∀ a, 0 < H a)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    scalarL2Norm (scalarComplementaryFrequency H (scalarSpatialFourier w)) ≤
      (1 / 2) * scalarL2Norm (fun z : FT ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z) :=
  (scalarComplementaryFrequency_l2_le hH hHpos (measurable_scalarSpatialFourier hw.continuous)
    (scalarBracketFrequency_plancherel hw hwc).1).2

private theorem memLp_of_continuous_compact {u : CT → ℂ}
    (hu : Continuous u) (hc : HasCompactSupport u) : MemLp u 2 :=
  (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mpr
    (integrable_sq_of_continuous_compact hu hc)

private theorem abs_re_mul_star_le (u v : ℂ) :
    |(u * star v).re| ≤ ‖u‖ * ‖v‖ := by
  simpa only [Complex.norm_mul, norm_star] using Complex.abs_re_le_norm (u * star v)

private theorem neg_scalarRealPairing_le {u w : CT → ℂ}
    (hu : Continuous u) (huc : HasCompactSupport u)
    (hw : Continuous w) (hwc : HasCompactSupport w) :
    -scalarRealPairing u w ≤ scalarL2Norm u * scalarL2Norm w := by
  rw [scalarRealPairing_eq_testPairing hu hw huc, testPairing, ← integral_neg]
  have hi := integrable_pairing realPair hu hw huc
  have hp : Integrable (fun x ↦ ‖u x‖ * ‖w x‖) :=
    (hu.norm.mul hw.norm).integrable_of_hasCompactSupport
      (huc.mono fun x hx hz ↦ hx (by simp [hz]))
  refine (integral_mono hi.neg hp fun x ↦ ?_).trans ?_
  · rw [Pi.neg_apply, realPair_apply]
    exact (neg_le_abs _).trans (abs_re_mul_star_le _ _)
  · have he : ENNReal.ofReal 2 = 2 := by norm_num
    have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (he.symm ▸ memLp_of_continuous_compact hu huc)
      (he.symm ▸ memLp_of_continuous_compact hw hwc)
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, scalarL2Norm] using hh

private theorem integral_scalar_spatial_energy_le
    {b : Fin n → Fin n → CT → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ i j, Continuous (b i j)) (hbK : ∀ i j x, |b i j x| ≤ K)
    {w : CT → ℂ} (hw : IsTest w) :
    (∫ x, ∑ i, ∑ j, b i j x *
      (scalarSpatialDeriv j w x * star (scalarSpatialDeriv i w x)).re) ≤
        (n : ℝ) * K * ∑ i, scalarL2Norm (scalarSpatialDeriv i w) ^ 2 := by
  let d := fun i : Fin n ↦ scalarSpatialDeriv i w
  have hd (i : Fin n) : IsTest (d i) := hw.direction _
  have hl (i j : Fin n) : Integrable (fun x ↦ b i j x * (d j x * star (d i x)).re) := by
    have h := integrable_pairing realPair ((hb i j).smul (hd j).1.continuous)
      (hd i).1.continuous ((hd j).2.smul_left (f := b i j))
    simpa only [Pi.smul_apply', map_smul, _root_.smul_apply, realPair_apply, smul_eq_mul] using h
  have hr := integrable_finsetSum Finset.univ fun i _ ↦
    integrable_sq_of_continuous_compact (hd i).1.continuous (hd i).2
  simp only [scalarL2Norm_sq]
  rw [← integral_finsetSum Finset.univ (fun i _ ↦
    integrable_sq_of_continuous_compact (hd i).1.continuous (hd i).2), ← integral_const_mul]
  apply integral_mono (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hl i j)
    (hr.const_mul _)
  intro x
  calc
    _ ≤ ∑ i, ∑ j, K * ((‖d j x‖ ^ 2 + ‖d i x‖ ^ 2) / 2) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      calc
        _ ≤ |b i j x * (d j x * star (d i x)).re| := le_abs_self _
        _ ≤ K * (‖d j x‖ * ‖d i x‖) := by
          rw [abs_mul]
          exact mul_le_mul (hbK i j x) (abs_re_mul_star_le _ _) (abs_nonneg _) hK
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (by nlinarith only [sq_nonneg (‖d j x‖ - ‖d i x‖)]) hK
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring


private theorem scalar_time_sq_le {B : Fin n → CT → ℝ} {K : ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hBK : ∀ i x, |B i x| ≤ K)
    (hdivK : ∀ x, |(∑ i, fderiv ℝ (B i) x (scalarSpatialDirection i)) / 2| ≤ K)
    {w : CT → ℂ} (hw : IsTest w) :
    scalarL2Norm (scalarTimeDeriv w) ^ 2 ≤
      3 * scalarL2Norm (scalarTransport B w) ^ 2 +
        (3 * K ^ 2 * n) * (∑ i, scalarL2Norm (scalarSpatialDeriv i w) ^ 2) +
        3 * K ^ 2 * scalarL2Norm w ^ 2 := by
  let D := scalarTransport B w
  let d := fun i : Fin n ↦ scalarSpatialDeriv i w
  have td : IsTest D := isTest_transport hB hw
  have hs (i : Fin n) : IsTest (d i) := hw.direction _
  have ht : IsTest (scalarTimeDeriv w) := hw.direction _
  have hI (i : Fin n) := integrable_sq_of_continuous_compact (hs i).1.continuous (hs i).2
  have hD := (integrable_sq_of_continuous_compact td.1.continuous td.2).const_mul 3
  have hwI := (integrable_sq_of_continuous_compact hw.1.continuous hw.2).const_mul (3 * K ^ 2)
  have hS := (integrable_finsetSum Finset.univ fun i _ ↦ hI i).const_mul (3 * K ^ 2 * n)
  have hDS : Integrable (fun x ↦ 3 * ‖D x‖ ^ 2 + (3 * K ^ 2 * n) * ∑ i, ‖d i x‖ ^ 2) :=
    hD.add hS
  simp only [scalarL2Norm_sq]
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ hI i), ← integral_const_mul,
    ← integral_const_mul, ← integral_const_mul, ← integral_add hD hS, ← integral_add hDS hwI]
  apply integral_mono (integrable_sq_of_continuous_compact ht.1.continuous ht.2) (hDS.add hwI)
  intro x
  simp only [Pi.add_apply]
  let div := (∑ i, fderiv ℝ (B i) x (scalarSpatialDirection i)) / 2
  let drift := ∑ i, B i x • d i x
  have hform : scalarTimeDeriv w x = (D x - drift) - div • w x := by
    have he := scalarTransport_apply (fun i ↦ (hB i).differentiable (by simp) x)
      (hw.1.differentiable (by simp) x)
    change D x = scalarTimeDeriv w x + drift + div • w x at he
    rw [he]
    abel
  have hDrift : ‖drift‖ ≤ K * ∑ i, ‖d i x‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hBK i x) (norm_nonneg _)
  have hDiv : ‖div • w x‖ ≤ K * ‖w x‖ := by
    simpa only [norm_smul, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_right (hdivK x) (norm_nonneg (w x))
  have htriangle : ‖scalarTimeDeriv w x‖ ≤ ‖D x‖ + K * (∑ i, ‖d i x‖) + K * ‖w x‖ := by
    rw [hform]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add_right hDrift _)) hDiv)
  have hsum : (∑ i, ‖d i x‖) ^ 2 ≤ (n : ℝ) * ∑ i, ‖d i x‖ ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n ↦ (1 : ℝ)) (fun i ↦ ‖d i x‖))
  have hsquare (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
    nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
  calc
    _ ≤ (‖D x‖ + K * (∑ i, ‖d i x‖) + K * ‖w x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htriangle _
    _ ≤ 3 * ‖D x‖ ^ 2 + 3 * (K * (∑ i, ‖d i x‖)) ^ 2 + 3 * (K * ‖w x‖) ^ 2 :=
      hsquare _ _ _
    _ ≤ _ := by
      rw [mul_pow, mul_pow]
      have h := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 3 * K ^ 2 by positivity)
      linarith only [h]

/-- The compact-test estimate for the transport and time derivatives, with
one constant uniform over the full interval of constant shifts. The constant
uses only the dimension, the coefficient bound, and the upper shift endpoint. -/
theorem scalarShiftedOperator_transport_time_l2_le
    {B : Fin n → CT → ℝ} {b : Fin n → Fin n → CT → ℝ}
    {H V₀ : ℝ → ℝ} {W₀ : CT → ℝ} {K c₀ c₁ : ℝ}
    (hK : 0 ≤ K) (hc₀ : 0 ≤ c₀)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hb : ∀ i j, ContDiff ℝ ∞ (b i j))
    (hBK : ∀ i x, |B i x| ≤ K)
    (hdivK : ∀ x, |(∑ i, fderiv ℝ (B i) x (scalarSpatialDirection i)) / 2| ≤ K)
    (hbK : ∀ i j x, |b i j x| ≤ K)
    (hH : Continuous H) (hHpos : ∀ a, 0 < H a)
    (hV₀ : Continuous V₀) (hW₀ : Continuous W₀)
    (hVK : ∀ a, |V₀ a| ≤ K) (hWK : ∀ x, |W₀ x| ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ c ∈ Set.Icc c₀ c₁, ∀ w : CT → ℂ,
      ContDiff ℝ ∞ w → HasCompactSupport w →
      scalarL2Norm (scalarTransport B w) ^ 2 + scalarL2Norm (scalarTimeDeriv w) ^ 2 ≤
        C * (scalarL2Norm (fun z : FT ↦
          scalarBracketFrequency z.2 • scalarSpatialFourier w z) ^ 2 +
          scalarL2Norm (fun x ↦ (H x.1)⁻¹ • w x) ^ 2 +
          scalarL2Norm (scalarShiftedOperator B b
            (fun x ↦ (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x) c w) * scalarL2Norm w) := by
  let E : ℝ := 1 + n * K + c₁ ^ 2 + K
  let T : ℝ := 4 + 3 * K ^ 2 * (n + 1)
  have hE : 1 ≤ E := by dsimp [E]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hK, sq_nonneg c₁]
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨T * (E + 1), mul_pos hT (by linarith only [hE]), ?_⟩
  intro c hc w hw hwc
  let V : CT → ℝ := fun x ↦ (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x
  let P := scalarShiftedOperator B b V c w
  let D := scalarTransport B w
  let L := scalarL2Norm (fun z : FT ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z) ^ 2
  let J := scalarL2Norm (fun x ↦ (H x.1)⁻¹ • w x) ^ 2
  let S := scalarL2Norm P * scalarL2Norm w
  change scalarL2Norm D ^ 2 + scalarL2Norm (scalarTimeDeriv w) ^ 2 ≤ T * (E + 1) * (L + J + S)
  have hV : Continuous V :=
    ((((hH.comp continuous_fst).inv₀ (fun x ↦ (hHpos x.1).ne')).pow 2).mul
      (hV₀.comp continuous_fst)).add hW₀
  have tw : IsTest w := ⟨hw, hwc⟩
  have ht {u : CT → ℂ} (tu : IsTest u) :
      IsTest (scalarTransport B u + c • u) :=
    (isTest_transport hB tu).add (tu.const_smul c)
  have hPd := (ht (ht tw)).add (isTest_divergence hb tw)
  have hPc : Continuous P :=
    hPd.1.continuous.add (hV.smul hw.continuous)
  have hPs : HasCompactSupport P := hPd.2.add hwc.smul_left
  have hp := neg_scalarRealPairing_le hPc hPs hw.continuous hwc
  have hspace := integral_scalar_spatial_energy_le hK (fun i j ↦ (hb i j).continuous) hbK tw
  have hJ : J = ∫ x : CT, (H x.1)⁻¹ ^ 2 * ‖w x‖ ^ 2 := by
    simp only [J, scalarL2Norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hc2 : c ^ 2 ≤ c₁ ^ 2 := pow_le_pow_left₀ (hc₀.trans hc.1) hc.2 _
  have hv : (∫ x : CT, (c ^ 2 + (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x) * ‖w x‖ ^ 2) ≤
      (c₁ ^ 2 + K) * scalarL2Norm w ^ 2 + K * J := by
    have h0 := integrable_sq_of_continuous_compact hw.continuous hwc
    have hHn : Continuous (fun x : CT ↦ (H x.1)⁻¹) :=
      (hH.comp continuous_fst).inv₀ (fun x : CT ↦ (hHpos x.1).ne')
    have h1 := integrable_sq_of_continuous_compact (hHn.smul hw.continuous)
      (hwc.smul_left (f := fun x : CT ↦ (H x.1)⁻¹))
    have h1' : Integrable (fun x : CT ↦ (H x.1)⁻¹ ^ 2 * ‖w x‖ ^ 2) := by
      simpa only [Pi.smul_apply', norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using h1
    rw [scalarL2Norm_sq, hJ, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (h0.const_mul _) (h1'.const_mul _)]
    have hpot : Continuous (fun x : CT ↦
        (c ^ 2 + (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x) * ‖w x‖ ^ 2) :=
      ((continuous_const.add ((hHn.pow 2).mul (hV₀.comp continuous_fst))).add hW₀).mul
        (hw.continuous.norm.pow 2)
    have hpotI : Integrable _ (volume : Measure CT) := hpot.integrable_of_hasCompactSupport
      (hwc.mono fun _ hx hz ↦ hx (by simp [hz]))
    apply integral_mono hpotI ((h0.const_mul _).add (h1'.const_mul _))
    · intro x
      have h1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hVK x.1))
        (sq_nonneg (H x.1)⁻¹)
      have h2 := (le_abs_self _).trans (hWK x)
      have h3 : c ^ 2 + (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x ≤
          c₁ ^ 2 + K + K * (H x.1)⁻¹ ^ 2 := by linarith only [hc2, h1, h2]
      calc
        _ ≤ _ * ‖w x‖ ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
        _ = _ := by simp only [Pi.add_apply]; ring
  have henergy := scalarShiftedOperator_real_energy hB hb hH hHpos hV₀ hW₀ hw hwc c
  have hL : L = scalarL2Norm w ^ 2 + ∑ i, scalarL2Norm (scalarSpatialDeriv i w) ^ 2 :=
    (scalarBracketFrequency_plancherel hw hwc).2
  have hwL : scalarL2Norm w ^ 2 ≤ L := by
    rw [hL]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hdL : (∑ i, scalarL2Norm (scalarSpatialDeriv i w) ^ 2) ≤ L := by
    rw [hL]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hW := mul_le_mul_of_nonneg_left hwL (show 0 ≤ c₁ ^ 2 + K by positivity)
  have hG := mul_le_mul_of_nonneg_left hdL (show 0 ≤ (n : ℝ) * K by positivity)
  have hD : scalarL2Norm D ^ 2 ≤ E * (L + J + S) := by
    change -scalarRealPairing P w ≤ S at hp
    change scalarRealPairing P w =
      -scalarL2Norm D ^ 2 +
        (∫ x, ∑ i, ∑ j, b i j x *
          (scalarSpatialDeriv j w x * star (scalarSpatialDeriv i w x)).re) +
        (∫ x : CT, (c ^ 2 + (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x) * ‖w x‖ ^ 2) at henergy
    have hEL : (n * K + c₁ ^ 2 + K) * L ≤ E * L :=
      mul_le_mul_of_nonneg_right (by dsimp [E]; linarith) (sq_nonneg _)
    have hEJ : K * J ≤ E * J := mul_le_mul_of_nonneg_right
      (by dsimp [E]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hK, sq_nonneg c₁])
      (sq_nonneg _)
    have hES : S ≤ E * S := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hE
        (mul_nonneg (scalarL2Norm_nonneg P) (scalarL2Norm_nonneg w))
    linarith only [henergy, hp, hspace, hv, hW, hG, hEL, hEJ, hES]
  have ht0 := scalar_time_sq_le hB hBK hdivK tw
  have hG' := mul_le_mul_of_nonneg_left hdL (show 0 ≤ 3 * K ^ 2 * (n : ℝ) by positivity)
  have hW' := mul_le_mul_of_nonneg_left hwL (show 0 ≤ 3 * K ^ 2 by positivity)
  have hD' := mul_le_mul_of_nonneg_left hD (show 0 ≤ (4 : ℝ) by norm_num)
  have hsum : L ≤ L + J + S := by
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _))
      (le_add_of_nonneg_right (mul_nonneg (scalarL2Norm_nonneg P) (scalarL2Norm_nonneg w)))
  have hT₀ : 4 ≤ T := by dsimp [T]; linarith [show 0 ≤ 3 * K ^ 2 * ((n : ℝ) + 1) by positivity]
  have hA := mul_le_mul_of_nonneg_right hT₀
    (mul_nonneg (le_trans zero_le_one hE) (le_trans (sq_nonneg _) hsum))
  have hB' := mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ 3 * K ^ 2 * ((n : ℝ) + 1) by positivity)
  change scalarL2Norm (scalarTimeDeriv w) ^ 2 ≤
    3 * scalarL2Norm D ^ 2 + (3 * K ^ 2 * n) *
      (∑ i, scalarL2Norm (scalarSpatialDeriv i w) ^ 2) + 3 * K ^ 2 * scalarL2Norm w ^ 2 at ht0
  calc
    _ ≤ T * (E * (L + J + S)) + (3 * K ^ 2 * ((n : ℝ) + 1)) * (L + J + S) := by
      linarith only [ht0, hG', hW', hD', hA, hB']
    _ ≤ T * (E * (L + J + S)) + T * (L + J + S) :=
      add_le_add_right (mul_le_mul_of_nonneg_right
        (by dsimp [T]; linarith : 3 * K ^ 2 * ((n : ℝ) + 1) ≤ T)
        (le_trans (sq_nonneg _) hsum)) _
    _ = _ := by ring

end NLW
