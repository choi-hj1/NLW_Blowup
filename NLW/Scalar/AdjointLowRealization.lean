module

public import NLW.Scalar.AdjointLowSpacetime
import all NLW.Scalar.AdjointLowPair
import all NLW.Scalar.AdjointEnergy
import NLW.Scalar.AnnularSeparation
import NLW.Scalar.FourierField
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Tactic.Ring

/-! # Physical realization of the low adjoint carrier estimate -/

public section

open MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform SchwartzMap LineDeriv

namespace NLW

noncomputable section

local notation "Y" => EuclideanSpace ℝ (Fin 3)
local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Y
local notation "S" => 𝓢(Y, ℂ)
local notation "N" f:arg => lpNorm f 2 (volume : Measure FT)

private def phase (z y : Y) : ℂ :=
  Complex.exp ((↑(2 * Real.pi * inner ℝ y z) : ℂ) * Complex.I)

private theorem norm_phase (z y : Y) : ‖phase z y‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem continuous_phase : Continuous (fun p : Y × Y ↦ phase p.1 p.2) := by
  unfold phase
  fun_prop

private theorem phase_sub (z ξ y : Y) : phase (-ξ) y * phase z y = phase (-(ξ - z)) y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  simp only [inner_neg_right, inner_sub_right, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_sub]
  ring

private theorem fourier_mul_phase_integral {σ : Measure Y} [SFinite σ]
    {b : Y → ℂ} (hb : Integrable b σ) {f : Y → ℂ} (hf : Integrable f) (ξ : Y) :
    𝓕 (fun y ↦ (∫ z, phase z y * b z ∂σ) * f y) ξ =
      ∫ z, b z * 𝓕 f (ξ - z) ∂σ := by
  let K (y z : Y) := phase (-ξ) y * (phase z y * b z) * f y
  have hK : Integrable (Function.uncurry K) (volume.prod σ) := by
    refine (hf.norm.mul_prod hb.norm).mono' ?_ (.of_forall fun p ↦ ?_)
    · exact (((continuous_phase.comp (continuous_const.prodMk continuous_fst)).aestronglyMeasurable.mul
        ((continuous_phase.comp (continuous_snd.prodMk continuous_fst)).aestronglyMeasurable.mul
          hb.aestronglyMeasurable.comp_snd)).mul hf.aestronglyMeasurable.comp_fst)
    · simp [K, Function.uncurry, norm_phase, mul_comm]
  have hfour (g : Y → ℂ) (η : Y) : 𝓕 g η = ∫ y, phase (-η) y * g y := by
    simp only [Real.fourier_eq', phase, inner_neg_right, mul_neg, neg_mul, smul_eq_mul]
  calc
    _ = ∫ y, ∫ z, K y z ∂σ := by
      rw [hfour]
      apply integral_congr_ae
      exact .of_forall fun y ↦ by
        change phase (-ξ) y * ((∫ z, phase z y * b z ∂σ) * f y) = ∫ z, K y z ∂σ
        rw [← integral_mul_const, ← integral_const_mul]
        apply integral_congr_ae
        exact .of_forall fun z ↦ by simp only [K, mul_assoc]
    _ = ∫ z, ∫ y, K y z ∂(volume : Measure Y) ∂σ := integral_integral_swap hK
    _ = _ := by
      apply integral_congr_ae
      exact .of_forall fun z ↦ by
        change (∫ y, K y z) = b z * 𝓕 f (ξ - z)
        rw [hfour, ← integral_const_mul]
        apply integral_congr_ae
        exact .of_forall fun y ↦ by
          dsimp only [K]
          rw [← mul_assoc (phase (-ξ) y), phase_sub]
          ring

private def direction (i : Fin 3) : Y := EuclideanSpace.single i 1

/-- The spatial coordinate derivative symbol in cycles per unit length. -/
@[expose] def adjointSpatialDerivativeSymbol (i : Fin 3) (ξ : Y) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I * (ξ i : ℂ)

private theorem fourier_derivative (f : S) (i : Fin 3) (ξ : Y) :
    𝓕 ((∂_{direction i} f : S) : Y → ℂ) ξ =
      adjointSpatialDerivativeSymbol i ξ * 𝓕 (f : Y → ℂ) ξ := by
  rw [← SchwartzMap.fourier_coe, SchwartzMap.fourier_lineDerivOp_eq]
  have h : (inner ℝ · (direction i)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (direction i)).hasTemperateGrowth
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply h, SchwartzMap.fourier_coe]
  simp only [direction, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply,
    star_trivial, adjointSpatialDerivativeSymbol, smul_eq_mul, Complex.real_smul]
  ring

private theorem slice_direction {w : CT → ℂ} (hw : Differentiable ℝ w)
    (a : ℝ) (y : Y) (i : Fin 3) :
    fderiv ℝ (w ∘ scalarSliceMap a) y (direction i) = scalarSpatialDeriv i w (scalarSliceMap a y) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  let L := (0 : Y →L[ℝ] ℝ).prod e.toContinuousLinearMap
  have hd : L (direction i) = scalarSpatialDirection i := by
    change (0, WithLp.ofLp (EuclideanSpace.single i 1)) = _
    rw [scalarSpatialDirection, EuclideanSpace.single, PiLp.ofLp_single]
  have hs : HasFDerivAt (scalarSliceMap a) L y :=
    (hasFDerivAt_const a y).prodMk e.hasFDerivAt
  rw [((hw _).hasFDerivAt.comp y hs).fderiv, ContinuousLinearMap.comp_apply, hd]
  rfl

private theorem slice_smooth (a : ℝ) : ContDiff ℝ ∞ (scalarSliceMap (n := 3) a) :=
  contDiff_const.prodMk (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).contDiff

/-- The Weyl amplitude of the symmetrized spatial drift, evaluated at the midpoint
in Mathlib's frequency coordinates. -/
@[expose] def adjointTransportWeylAmplitude (b : Fin 3 → ℝ → Y → ℂ)
    (a : ℝ) (z ξ : Y) : ℂ :=
  ∑ i, b i a z * adjointSpatialDerivativeSymbol i ξ

private theorem integrable_mul_shift_fourier {σ : Measure Y} {b : Y → ℂ}
    (hb : Integrable b σ) (f : S) (ξ : Y) :
    Integrable (fun z ↦ b z * 𝓕 (f : Y → ℂ) (ξ - z)) σ := by
  refine (hb.norm.const_mul (∫ y, ‖f y‖)).mono' ?_ (.of_forall fun z ↦ ?_)
  · exact hb.aestronglyMeasurable.mul
      ((𝓕 f).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · rw [norm_mul, mul_comm (∫ y, ‖f y‖)]
    exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm _ _) (norm_nonneg _)

private theorem midpoint_symbol (i : Fin 3) (ξ z : Y) :
    adjointSpatialDerivativeSymbol i (ξ - (1 / 2 : ℝ) • z) =
      (1 / 2 : ℂ) * (adjointSpatialDerivativeSymbol i ξ + adjointSpatialDerivativeSymbol i (ξ - z)) := by
  simp only [adjointSpatialDerivativeSymbol, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  ring

private theorem fourier_scalarTransport_of_synthesis
    {σ : Measure Y} [SFinite σ] {b : Fin 3 → CT → ℝ} {k : Fin 3 → ℝ → Y → ℂ}
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hk : ∀ i a, Integrable (k i a) σ)
    (hs : ∀ i a y, (b i (scalarSliceMap a y) : ℂ) = ∫ z, phase z y * k i a z ∂σ)
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    scalarSpatialFourier (scalarTransport b w) =
      scalarSpatialFourier (scalarTimeDeriv w) +
        adjointCarrierSpatialDrift σ (adjointTransportWeylAmplitude k) (scalarSpatialFourier w) := by
  funext p
  obtain ⟨a, ξ⟩ := p
  let f : S := (isCompactSupport_scalarSlice hwc a).toSchwartzMap (hw.comp (slice_smooth a))
  let t : S := (isCompactSupport_scalarSlice (hwc.fderiv_apply ℝ (1, 0)) a).toSchwartzMap
    (((hw.fderiv_right (by simp)).clm_apply contDiff_const).comp (slice_smooth a))
  let g (i : Fin 3) : S :=
    (isCompactSupport_scalarSlice (hwc.smul_left (f := b i)) a).toSchwartzMap
      (((hb i).smul hw).comp (slice_smooth a))
  let d (i : Fin 3) : S :=
    (isCompactSupport_scalarSlice ((hwc.fderiv_apply ℝ (scalarSpatialDirection i)).smul_left
      (f := b i)) a).toSchwartzMap
      (((hb i).smul ((hw.fderiv_right (by simp)).clm_apply contDiff_const)).comp (slice_smooth a))
  have hg (i : Fin 3) (y : Y) : g i y = (b i (scalarSliceMap a y) : ℂ) * f y := by
    rfl
  have hd (i : Fin 3) (y : Y) :
      d i y = (b i (scalarSliceMap a y) : ℂ) * (∂_{direction i} f : S) y := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change b i (scalarSliceMap a y) • scalarSpatialDeriv i w (scalarSliceMap a y) =
      (b i (scalarSliceMap a y) : ℂ) * fderiv ℝ (w ∘ scalarSliceMap a) y (direction i)
    rw [slice_direction (hw.differentiable (by simp)), Complex.real_smul]
  have hphys : scalarTransport b w ∘ scalarSliceMap a =
      ((t + ∑ i, (1 / 2 : ℂ) • (d i + ∂_{direction i} (g i)) : S) : Y → ℂ) := by
    funext y
    simp only [Function.comp_apply, scalarTransport, Pi.add_apply, Finset.sum_apply,
      add_apply, sum_apply, smul_apply,
      SchwartzMap.lineDerivOp_apply_eq_fderiv, scalarSkewDirection, Pi.smul_apply]
    have hg' (i : Fin 3) :
        fderiv ℝ (g i : Y → ℂ) y (direction i) =
          scalarSpatialDeriv i (b i • w) (scalarSliceMap a y) :=
      slice_direction ((hb i).differentiable (by simp) |>.smul (hw.differentiable (by simp))) a y i
    rw [show t y = fderiv ℝ w (scalarSliceMap a y) (1, 0) from rfl]
    simp only [hg', scalarSpatialDeriv]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change (1 / 2 : ℝ) • (d i y + _) = (1 / 2 : ℂ) • (d i y + _)
    simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
  have hfg (i : Fin 3) :
      𝓕 (g i : Y → ℂ) ξ = ∫ z, k i a z * 𝓕 (f : Y → ℂ) (ξ - z) ∂σ := by
    have he : (g i : Y → ℂ) = fun y ↦ (∫ z, phase z y * k i a z ∂σ) * f y :=
      funext fun y ↦ by rw [hg, hs]
    rw [he, fourier_mul_phase_integral (hk i a) f.integrable]
  have hfd (i : Fin 3) :
      𝓕 (d i : Y → ℂ) ξ = ∫ z, k i a z *
        𝓕 ((∂_{direction i} f : S) : Y → ℂ) (ξ - z) ∂σ := by
    have he : (d i : Y → ℂ) = fun y ↦ (∫ z, phase z y * k i a z ∂σ) *
        (∂_{direction i} f : S) y := funext fun y ↦ by rw [hd, hs]
    rw [he, fourier_mul_phase_integral (hk i a) (∂_{direction i} f : S).integrable]
  let K (i : Fin 3) (z : Y) := k i a z *
    adjointSpatialDerivativeSymbol i (ξ - (1 / 2 : ℝ) • z) * 𝓕 (f : Y → ℂ) (ξ - z)
  have hK (i : Fin 3) :
      K i = fun z ↦ (1 / 2 : ℂ) *
        (k i a z * 𝓕 ((∂_{direction i} f : S) : Y → ℂ) (ξ - z) +
          adjointSpatialDerivativeSymbol i ξ * (k i a z * 𝓕 (f : Y → ℂ) (ξ - z))) := by
    funext z
    dsimp only [K]
    rw [midpoint_symbol, fourier_derivative]
    ring
  have hKin (i : Fin 3) : Integrable (K i) σ := by
    rw [hK]
    exact ((integrable_mul_shift_fourier (hk i a) (∂_{direction i} f) ξ).add
      ((integrable_mul_shift_fourier (hk i a) f ξ).const_mul _)).const_mul _
  have hsum (i : Fin 3) :
      (1 / 2 : ℂ) * (𝓕 (d i : Y → ℂ) ξ +
        𝓕 ((∂_{direction i} (g i) : S) : Y → ℂ) ξ) = ∫ z, K i z ∂σ := by
    rw [hfd, fourier_derivative, hfg, hK, integral_const_mul,
      integral_add (integrable_mul_shift_fourier (hk i a) (∂_{direction i} f) ξ)
        ((integrable_mul_shift_fourier (hk i a) f ξ).const_mul _), integral_const_mul]
  simp only [scalarSpatialFourier, Pi.add_apply, hphys, ← SchwartzMap.fourier_coe,
    FourierTransform.fourier_add, FourierTransform.fourier_sum, FourierTransform.fourier_smul,
    add_apply, sum_apply, smul_apply, smul_eq_mul]
  change (𝓕 t : S) ξ + _ = (𝓕 t : S) ξ +
    adjointCarrierSpatialDrift σ (adjointTransportWeylAmplitude k) (scalarSpatialFourier w) (a, ξ)
  congr 1
  simp only [SchwartzMap.fourier_coe, hsum, adjointCarrierSpatialDrift, weylFourierOp,
    adjointTransportWeylAmplitude, Finset.sum_mul]
  rw [← integral_finsetSum _ (fun i _ ↦ hKin i)]
  rfl

/-- The density for the continuous part of the transport shift measure. -/
@[expose] def adjointTransportShiftWeight (z : Y) : ℝ := japaneseBracket z ^ (-8 : ℤ)

private theorem adjointTransportShiftWeight_pos (z : Y) : 0 < adjointTransportShiftWeight z :=
  zpow_pos (japaneseBracket_pos z) _

private theorem measurable_adjointTransportShiftWeight : Measurable adjointTransportShiftWeight :=
  by
    unfold adjointTransportShiftWeight
    simp only [zpow_neg]
    exact (lipschitzWith_japaneseBracket.continuous.measurable.pow_const 8).inv

private theorem integrable_adjointTransportShiftWeight : Integrable adjointTransportShiftWeight := by
  refine integrable_japaneseBracket_neg_four.mono' measurable_adjointTransportShiftWeight.aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (adjointTransportShiftWeight_pos z).le]
  exact zpow_le_zpow_right₀ (one_le_japaneseBracket z) (by norm_num)

/-- The continuous part of the transport shift measure. -/
@[expose] def adjointTransportShiftVolume : Measure Y :=
  volume.withDensity (fun z ↦ ENNReal.ofReal (adjointTransportShiftWeight z))

private instance : IsFiniteMeasure adjointTransportShiftVolume :=
  isFiniteMeasure_withDensity_ofReal integrable_adjointTransportShiftWeight.hasFiniteIntegral

/-- A finite shift measure with the constant-coefficient atom at zero and density
⟨z⟩⁻⁸ on the continuous part. All shifts are in Mathlib's Fourier coordinates. -/
@[expose] def adjointTransportShiftMeasure : Measure Y :=
  Measure.dirac 0 + adjointTransportShiftVolume

instance : IsFiniteMeasure adjointTransportShiftMeasure := by
  unfold adjointTransportShiftMeasure
  infer_instance

private theorem adjointTransportShiftMeasure_neg :
    adjointTransportShiftMeasure.map (fun z ↦ -z) = adjointTransportShiftMeasure := by
  rw [adjointTransportShiftMeasure, Measure.map_add _ _ measurable_neg,
    Measure.map_dirac, neg_zero]
  congr 1
  ext s hs
  have hp := Measure.measurePreserving_neg (volume : Measure Y)
  let W (z : Y) := ENNReal.ofReal (adjointTransportShiftWeight z)
  have hW : Measurable W := measurable_adjointTransportShiftWeight.ennreal_ofReal
  rw [Measure.map_apply measurable_neg hs, adjointTransportShiftVolume,
    withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs,
    ← lintegral_indicator (measurable_neg hs), ← lintegral_indicator hs,
    ← hp.lintegral_comp (hW.indicator hs)]
  apply lintegral_congr
  intro z
  change (Neg.neg ⁻¹' s).indicator W z = s.indicator W (-z)
  by_cases hz : -z ∈ s
  · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ Neg.neg ⁻¹' s from hz)]
    simp only [W, adjointTransportShiftWeight, japaneseBracket_neg]
  · rw [indicator_of_notMem hz, indicator_of_notMem (show z ∉ Neg.neg ⁻¹' s from hz)]

/-- The coefficient of a spatially constant exterior and a compact remainder.
The remainder is transformed in cycles and divided by the density of the shift measure. -/
@[expose] def adjointTransportShiftDensity (b₀ : Fin 3 → ℝ → ℝ)
    (d : Fin 3 → CT → ℝ) (i : Fin 3) (a : ℝ) (z : Y) : ℂ :=
  if z = 0 then (b₀ i a : ℂ)
  else (adjointTransportShiftWeight z)⁻¹ • scalarSpatialFourier (fun x ↦ (d i x : ℂ)) (a, z)

private theorem measurable_shiftDensity {b₀ : Fin 3 → ℝ → ℝ} {d : Fin 3 → CT → ℝ}
    (hb₀ : ∀ i, Measurable (b₀ i)) (hd : ∀ i, Continuous (d i)) (i : Fin 3) :
    Measurable (fun p : FT ↦ adjointTransportShiftDensity b₀ d i p.1 p.2) := by
  unfold adjointTransportShiftDensity
  exact Measurable.ite (measurable_snd (measurableSet_singleton (0 : Y)))
    (Complex.continuous_ofReal.measurable.comp ((hb₀ i).comp measurable_fst))
    ((measurable_adjointTransportShiftWeight.inv.comp measurable_snd).smul
      (measurable_scalarSpatialFourier (Complex.continuous_ofReal.comp (hd i))))

private theorem ae_shiftDensity_weight_cancel (b₀ : Fin 3 → ℝ → ℝ)
    (d : Fin 3 → CT → ℝ) (i : Fin 3) (a : ℝ) :
    (fun z ↦ adjointTransportShiftWeight z • adjointTransportShiftDensity b₀ d i a z) =ᵐ[volume]
      (fun z ↦ scalarSpatialFourier (fun x ↦ (d i x : ℂ)) (a, z)) := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure Y)) 0)]
    with z hz
  simp only [adjointTransportShiftDensity, ite_eq_right (show z ≠ 0 from hz),
    smul_inv_smul₀ (adjointTransportShiftWeight_pos z).ne']

private theorem shiftDensity_inverse_fourier
    {b₀ : Fin 3 → ℝ → ℝ} {d : Fin 3 → CT → ℝ}
    (hd : ∀ i, ContDiff ℝ ∞ (d i))
    (hdc : ∀ i a, HasCompactSupport (d i ∘ scalarSliceMap a))
    (i : Fin 3) (a : ℝ) :
    Integrable (adjointTransportShiftDensity b₀ d i a) adjointTransportShiftMeasure ∧
      ∀ y, (∫ z, phase z y * adjointTransportShiftDensity b₀ d i a z ∂adjointTransportShiftMeasure) =
        (b₀ i a : ℂ) + d i (scalarSliceMap a y) := by
  have hcf : HasCompactSupport ((Complex.ofRealCLM ∘ d i) ∘ scalarSliceMap a) := by
    apply HasCompactSupport.of_support_subset_isCompact (hdc i a)
    intro y hy
    apply subset_tsupport
    intro hz
    exact hy (Complex.ofReal_eq_zero.mpr hz)
  let f : S := hcf.toSchwartzMap ((Complex.ofRealCLM.contDiff.comp (hd i)).comp (slice_smooth a))
  have hf (y : Y) : f y = (d i (scalarSliceMap a y) : ℂ) := rfl
  let k := adjointTransportShiftDensity b₀ d i a
  have hF : Integrable (𝓕 (f : Y → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 f).integrable
  have hcancel : (fun z ↦ adjointTransportShiftWeight z • k z) =ᵐ[volume] 𝓕 (f : Y → ℂ) :=
    ae_shiftDensity_weight_cancel b₀ d i a
  have htop : ∀ᵐ z ∂(volume : Measure Y), ENNReal.ofReal (adjointTransportShiftWeight z) < (∞ : ℝ≥0∞) :=
    .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hreal (z : Y) : (ENNReal.ofReal (adjointTransportShiftWeight z)).toReal = adjointTransportShiftWeight z :=
    ENNReal.toReal_ofReal (adjointTransportShiftWeight_pos z).le
  have hk : Integrable k adjointTransportShiftVolume := by
    apply (integrable_withDensity_iff_integrable_smul' measurable_adjointTransportShiftWeight.ennreal_ofReal htop).2
    simpa only [hreal] using hF.congr hcancel.symm
  have ha : Integrable k (Measure.dirac 0) := integrable_dirac (by simp)
  refine ⟨ha.add_measure hk, fun y ↦ ?_⟩
  have hbounded (μ : Measure Y) (hi : Integrable k μ) :
      Integrable (fun z ↦ phase z y * k z) μ :=
    hi.bdd_mul ((continuous_phase.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (.of_forall fun z ↦ (norm_phase z y).le)
  change (∫ z, phase z y * k z ∂adjointTransportShiftMeasure) = _
  rw [adjointTransportShiftMeasure, integral_add_measure (hbounded _ ha) (hbounded _ hk),
    integral_dirac, adjointTransportShiftVolume,
    integral_withDensity_eq_integral_toReal_smul measurable_adjointTransportShiftWeight.ennreal_ofReal htop]
  have hc : (∫ z, (ENNReal.ofReal (adjointTransportShiftWeight z)).toReal • (phase z y * k z)) =
      𝓕⁻ (𝓕 (f : Y → ℂ)) y := by
    rw [Real.fourierInv_eq']
    apply integral_congr_ae
    filter_upwards [hcancel] with z hz
    change adjointTransportShiftWeight z • k z = _ at hz
    rw [hreal, ← mul_smul_comm, hz, smul_eq_mul, phase, real_inner_comm]
  rw [hc, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
    FourierTransform.fourierInv_fourier_eq, hf]
  simp [phase, k, adjointTransportShiftDensity]

/-- The spatial Fourier transform of the physical drift, including its half-divergence,
is the Weyl shift with symbol evaluated at the exact arithmetic midpoint. -/
theorem scalarSpatialFourier_scalarTransport_eq_weyl
    {b₀ : Fin 3 → ℝ → ℝ} {d : Fin 3 → CT → ℝ}
    (hb₀ : ∀ i, ContDiff ℝ ∞ (b₀ i)) (hd : ∀ i, ContDiff ℝ ∞ (d i))
    (hdc : ∀ i a, HasCompactSupport (d i ∘ scalarSliceMap a))
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    scalarSpatialFourier (scalarTransport (fun i x ↦ b₀ i x.1 + d i x) w) =
      scalarSpatialFourier (scalarTimeDeriv w) +
        adjointCarrierSpatialDrift adjointTransportShiftMeasure
          (adjointTransportWeylAmplitude (adjointTransportShiftDensity b₀ d))
          (scalarSpatialFourier w) := by
  have h (i : Fin 3) (a : ℝ) := shiftDensity_inverse_fourier (b₀ := b₀) hd hdc i a
  exact fourier_scalarTransport_of_synthesis
    (fun i ↦ ((hb₀ i).comp contDiff_fst).add (hd i))
    (fun i a ↦ (h i a).1)
    (fun i a y ↦ by simpa only [scalarSliceMap, Function.comp_apply, Complex.ofReal_add] using ((h i a).2 y).symm)
    hw hwc

/-- The two physical carrier equations in spatial Fourier coordinates.
The moving scale and the two time-dependent residual multipliers pass through the
spatial transform, and the transport shifts are exactly c + δ / 2 and c − δ / 2. -/
theorem adjoint_carrier_equations_fourier_of_physical
    {b₀ : Fin 3 → ℝ → ℝ} {d : Fin 3 → CT → ℝ}
    (hb₀ : ∀ i, ContDiff ℝ ∞ (b₀ i)) (hd : ∀ i, ContDiff ℝ ∞ (d i))
    (hdc : ∀ i a, HasCompactSupport (d i ∘ scalarSliceMap a))
    {c h δ : ℝ} {α β : ℝ → ℝ} {u v r : CT → ℂ}
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    (hr : Continuous r) (hrc : HasCompactSupport r) (hα : Continuous α) :
    let H := carrierScale h δ
    let b : Fin 3 → CT → ℝ := fun i x ↦ b₀ i x.1 + d i x
    let U := scalarSpatialFourier u
    let V := scalarSpatialFourier v
    let R := scalarSpatialFourier r
    let W := adjointCarrierSpatialDrift adjointTransportShiftMeasure
      (adjointTransportWeylAmplitude (adjointTransportShiftDensity b₀ d))
    scalarTransport b u + (c + δ / 2) • u = v + (fun x ↦ (H x.1 * α x.1) • r x) →
    scalarTransport b v + (c - δ / 2) • v = (fun x ↦ (-β x.1) • r x) →
    (scalarSpatialFourier (scalarTimeDeriv u) + W U + (c + δ / 2) • U =
      V + (fun p ↦ (H p.1 * α p.1) • R p)) ∧
    (scalarSpatialFourier (scalarTimeDeriv v) + W V + (c - δ / 2) • V =
      (fun p ↦ (-β p.1) • R p)) := by
  intro H b U V R W he₁ he₂
  exact adjoint_carrier_equations_fourier (fun i ↦ ((hb₀ i).comp contDiff_fst).add (hd i))
    hu huc hv hvc hr hrc hα
    (scalarSpatialFourier_scalarTransport_eq_weyl hb₀ hd hdc hu huc)
    (scalarSpatialFourier_scalarTransport_eq_weyl hb₀ hd hdc hv hvc) he₁ he₂

private theorem shiftMeasure_bracket_cube :
    Integrable (fun z : Y ↦ japaneseBracket z ^ 3) adjointTransportShiftMeasure := by
  apply (integrable_dirac (by simp)).add_measure
  have htop : ∀ᵐ z ∂(volume : Measure Y), ENNReal.ofReal (adjointTransportShiftWeight z) < (∞ : ℝ≥0∞) :=
    .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  apply (integrable_withDensity_iff_integrable_smul' measurable_adjointTransportShiftWeight.ennreal_ofReal htop).2
  have hmeas : Measurable (fun z : Y ↦ japaneseBracket z ^ (-5 : ℤ)) := by
    simp only [zpow_neg]
    exact (lipschitzWith_japaneseBracket.continuous.measurable.pow_const 5).inv
  have hi : Integrable (fun z : Y ↦ japaneseBracket z ^ (-5 : ℤ)) :=
    integrable_japaneseBracket_neg_four.mono' hmeas.aestronglyMeasurable
      (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (zpow_nonneg (japaneseBracket_pos z).le _)]
        exact zpow_le_zpow_right₀ (one_le_japaneseBracket z) (by norm_num))
  refine hi.congr (.of_forall fun z ↦ ?_)
  change japaneseBracket z ^ (-5 : ℤ) =
    (ENNReal.ofReal (adjointTransportShiftWeight z)).toReal • japaneseBracket z ^ 3
  rw [ENNReal.toReal_ofReal (adjointTransportShiftWeight_pos z).le, smul_eq_mul, adjointTransportShiftWeight,
    ← zpow_natCast, ← zpow_add₀ (japaneseBracket_pos z).ne']
  norm_num

private theorem fourier_real_conj_neg (f : Y → ℝ) (z : Y) :
    star (𝓕 (fun y ↦ (f y : ℂ)) (-z)) = 𝓕 (fun y ↦ (f y : ℂ)) z := by
  change conj (𝓕 (fun y ↦ (f y : ℂ)) (-z)) = _
  simp only [Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  exact .of_forall fun y ↦ by
    simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      inner_neg_right, Complex.conj_I, mul_neg, neg_mul, neg_neg, Complex.ofReal_neg]

private theorem shiftDensity_conj_neg (b₀ : Fin 3 → ℝ → ℝ) (d : Fin 3 → CT → ℝ)
    (i : Fin 3) (a : ℝ) (z : Y) :
    star (adjointTransportShiftDensity b₀ d i a (-z)) =
      adjointTransportShiftDensity b₀ d i a z := by
  by_cases hz : z = 0
  · simp [hz, adjointTransportShiftDensity]
  simp only [adjointTransportShiftDensity, neg_eq_zero, ite_eq_right hz, adjointTransportShiftWeight,
    japaneseBracket_neg, star_smul, star_trivial, scalarSpatialFourier]
  exact congrArg (fun w : ℂ ↦ (japaneseBracket z ^ (-8 : ℤ))⁻¹ • w)
    (fourier_real_conj_neg (d i ∘ scalarSliceMap a) z)

private theorem transport_amplitude_skew (b₀ : Fin 3 → ℝ → ℝ) (d : Fin 3 → CT → ℝ)
    (a : ℝ) (z ξ : Y) :
    star (adjointTransportWeylAmplitude (adjointTransportShiftDensity b₀ d) a (-z) ξ) =
      -adjointTransportWeylAmplitude (adjointTransportShiftDensity b₀ d) a z ξ := by
  simp only [adjointTransportWeylAmplitude, star_sum, star_mul, mul_comm
    (star (adjointSpatialDerivativeSymbol _ _)), shiftDensity_conj_neg]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [adjointSpatialDerivativeSymbol]

private theorem norm_shiftDensity_le {K : Set Y} (hK : IsCompact K)
    {b₀ : Fin 3 → ℝ → ℝ} {d : Fin 3 → CT → ℝ} {L : ℝ}
    (hd : ∀ i, ContDiff ℝ ∞ (d i)) (hs : ∀ i a, tsupport (d i ∘ scalarSliceMap a) ⊆ K)
    (hb : ∀ i a, |b₀ i a| ≤ L)
    (hj : ∀ i a j, j ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ j (d i ∘ scalarSliceMap a) y‖ ≤ L)
    (i : Fin 3) (a : ℝ) (z : Y) :
    ‖adjointTransportShiftDensity b₀ d i a z‖ ≤ max L (compactFourierDecayConstant 4 K * L) := by
  by_cases hz : z = 0
  · rw [adjointTransportShiftDensity, ite_eq_left hz, Complex.norm_real, Real.norm_eq_abs]
    exact (hb i a).trans (le_max_left _ _)
  let f := d i ∘ scalarSliceMap a
  have hf : ContDiff ℝ ∞ f := (hd i).comp (slice_smooth a)
  have hfc : ContDiff ℝ (2 * 4 : ℕ) (Complex.ofRealCLM ∘ f) :=
    (Complex.ofRealCLM.contDiff.comp hf).of_le (by simp)
  have hsupp : Function.support (Complex.ofRealCLM ∘ f) ⊆ Function.support f := by
    intro y hy hz'
    exact hy (Complex.ofReal_eq_zero.mpr hz')
  have hfs : tsupport (Complex.ofRealCLM ∘ f) ⊆ K := (closure_mono hsupp).trans (hs i a)
  have hjets (j : ℕ) (hjn : j ≤ 2 * 4) (y : Y) :
      ‖iteratedFDeriv ℝ j (Complex.ofRealCLM ∘ f) y‖ ≤ L := by
    change ‖iteratedFDeriv ℝ j (Complex.ofRealLI ∘ f) y‖ ≤ L
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left hf.contDiffAt (by simp)]
    exact hj i a j hjn y
  have hdec := norm_fourier_le_compact_derivative_bound (n := 4) hK hfc hfs hjets z
  change ‖scalarSpatialFourier (fun x ↦ (d i x : ℂ)) (a, z)‖ ≤
    compactFourierDecayConstant 4 K * L * adjointTransportShiftWeight z at hdec
  rw [adjointTransportShiftDensity, ite_eq_right hz, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (adjointTransportShiftWeight_pos z).le)]
  refine (mul_le_mul_of_nonneg_left hdec (inv_nonneg.mpr (adjointTransportShiftWeight_pos z).le)).trans ?_
  rw [mul_comm _ (adjointTransportShiftWeight z), ← mul_assoc, inv_mul_cancel₀ (adjointTransportShiftWeight_pos z).ne', one_mul]
  exact le_max_right _ _

private theorem transport_amplitude_bound {k : Fin 3 → ℝ → Y → ℂ} {D : ℝ}
    (hD : 0 ≤ D) (hk : ∀ i a z, ‖k i a z‖ ≤ D) (a : ℝ) (z ξ : Y) :
    ‖adjointTransportWeylAmplitude k a z ξ‖ ≤ (3 * (2 * Real.pi) * D) * japaneseBracket ξ := by
  have hn (i : Fin 3) : ‖adjointSpatialDerivativeSymbol i ξ‖ ≤ (2 * Real.pi) * japaneseBracket ξ := by
    simp only [adjointSpatialDerivativeSymbol, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    exact mul_le_mul_of_nonneg_left
      ((PiLp.norm_apply_le ξ i).trans (norm_le_japaneseBracket ξ)) Real.two_pi_pos.le
  calc
    _ ≤ ∑ i, ‖k i a z * adjointSpatialDerivativeSymbol i ξ‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, D * ((2 * Real.pi) * japaneseBracket ξ) :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [norm_mul]
        exact mul_le_mul (hk i a z) (hn i) (norm_nonneg _) hD
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private theorem unweighted_carrier_bound {h δ : ℝ} {u : CT → ℂ}
    (hh : 0 ≤ h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) (hfwd : ∀ x : CT, x.1 < 0 → u x = 0)
    (hQ : MemLp (fun p : FT ↦ carrierQ (carrierScale h δ p.1)
      (adjointAngularFrequency p.2) • scalarSpatialFourier u p) 2 volume) :
    N (scalarSpatialFourier u) ≤ Real.sqrt 2 *
      N (fun p : FT ↦ carrierQ (carrierScale h δ p.1)
        (adjointAngularFrequency p.2) • scalarSpatialFourier u p) := by
  refine (memLp_adjointFourier_of_carrierQ_forward hh hh₁ hδ
    (memLp_scalarSpatialFourier_test hu huc).aestronglyMeasurable (fun p hp ↦ ?_) hQ).2
  by_contra! hn
  apply hp
  have hz (y : Y) : u (scalarSliceMap p.1 y) = 0 := hfwd (scalarSliceMap p.1 y) hn
  simp only [scalarSpatialFourier, Function.comp_apply, hz, Real.fourier_eq, smul_zero, integral_zero]

/-- The low carrier spacetime estimate for the physical two-equation system with
a constant exterior drift, uniform physical spatial jets and a residual in flux form.
The saturated bounds control the two input amplitudes and fix the size of the estimate. -/
theorem adjoint_low_spacetime_bound_of_physical
    {b₀ : Fin 3 → ℝ → ℝ} {d : Fin 3 → CT → ℝ} {S₀ : Set Y} {J : ℝ}
    (hS₀ : IsCompact S₀) (hJ : 0 ≤ J)
    (hb₀ : ∀ i, ContDiff ℝ ∞ (b₀ i)) (hd : ∀ i, ContDiff ℝ ∞ (d i))
    (hds : ∀ i a, tsupport (d i ∘ scalarSliceMap a) ⊆ S₀)
    (hbc : ∀ i a, |b₀ i a| ≤ J)
    (hdj : ∀ i a j, j ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ j (d i ∘ scalarSliceMap a) y‖ ≤ J)
    {χ : ℝ → ℝ} {K δ c L M : ℝ}
    (hK : 1 ≤ K) (hχ : ContDiff ℝ 2 χ) (hχb : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x, x ≤ K → χ x = 1) (hzero : ∀ x, 2 * K ≤ x → χ x = 0)
    (hL : 0 ≤ L) (hlog : ∀ x, |deriv χ x * x| ≤ L) (hM : 0 ≤ M) (hδ : 0 ≤ δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {h B : ℝ} {u v f : CT → ℂ} {G : Fin 3 → CT → ℂ} {α β : ℝ → ℝ},
      let H := carrierScale h δ
      let b : Fin 3 → CT → ℝ := fun i x ↦ b₀ i x.1 + d i x
      let r := f - ∑ i, scalarSpatialDeriv i (G i)
      let Uq : FT → ℂ := fun p ↦ carrierQ (H p.1) (adjointAngularFrequency p.2) •
        scalarSpatialFourier u p
      let Vr : FT → ℂ := fun p ↦ carrierR (H p.1) (adjointAngularFrequency p.2) •
        scalarSpatialFourier v p
      let Usp : FT → ℂ := fun p ↦ scalarBracketFrequency p.2 • adjointLowFourier χ H u p
      let Ut := adjointLowFourierTime χ h δ u
      0 < h → h ≤ 1 → 0 ≤ B →
      ContDiff ℝ ∞ u → HasCompactSupport u → (∀ x : CT, x.1 < 0 → u x = 0) →
      ContDiff ℝ ∞ v → HasCompactSupport v →
      ContDiff ℝ ∞ f → HasCompactSupport f →
      (∀ i, ContDiff ℝ ∞ (G i)) → (∀ i, HasCompactSupport (G i)) →
      Continuous α → Measurable β → (∀ a, |α a| ≤ M) → (∀ a, |β a| ≤ M) →
      MemLp Uq 2 volume → MemLp Vr 2 volume → N Uq ≤ B → N Vr ≤ B →
      scalarL2Norm f + (∑ i, scalarL2Norm (G i)) ≤ B →
      scalarTransport b u + (c + δ / 2) • u = v + (fun x ↦ (H x.1 * α x.1) • r x) →
      scalarTransport b v + (c - δ / 2) • v = (fun x ↦ (-β x.1) • r x) →
      MemLp Usp 2 volume ∧ MemLp Ut 2 volume ∧ scalarL2Norm v + N Usp + N Ut ≤ C * B := by
  let k := adjointTransportShiftDensity b₀ d
  let q := adjointTransportWeylAmplitude k
  let D := max J (compactFourierDecayConstant 4 S₀ * J)
  let A := 3 * (2 * Real.pi) * D
  have hD : 0 ≤ D := hJ.trans (le_max_left _ _)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hq : Measurable (fun p : ℝ × Y × Y ↦ q p.1 p.2.1 p.2.2) := by
    apply Finset.measurable_sum
    intro i _
    exact ((measurable_shiftDensity (fun j ↦ (hb₀ j).continuous.measurable)
      (fun j ↦ (hd j).continuous) i).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      ((show Continuous (adjointSpatialDerivativeSymbol i) from by
          unfold adjointSpatialDerivativeSymbol
          fun_prop).measurable.comp (measurable_snd.comp measurable_snd))
  have hqA : ∀ a z ξ, ‖q a z ξ‖ ≤ A * japaneseBracket ξ :=
    transport_amplitude_bound hD (norm_shiftDensity_le hS₀ hd hds hbc hdj)
  have hgrowth (a : ℝ) (z ξ : Y) : ‖q a z ξ‖ ≤ A * (1 + ‖z‖ + ‖ξ‖) ^ 1 := by
    rw [pow_one]
    refine (hqA a z ξ).trans (mul_le_mul_of_nonneg_left ?_ hA)
    have h := japaneseBracket_add_le (0 : Y) ξ
    simp [japaneseBracket] at h ⊢
    linarith [norm_nonneg z]
  have hb3 := shiftMeasure_bracket_cube
  have hbound (z : Y) : japaneseBracket z ≤ japaneseBracket z ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (one_le_japaneseBracket z) (by norm_num : 1 ≤ 3)
  have hbr := (lipschitzWith_japaneseBracket (E := Y)).continuous.measurable
  have hm : Integrable (fun z : Y ↦ (1 + ‖z‖) ^ 1) adjointTransportShiftMeasure := by
    refine (hb3.const_mul 2).mono' (by fun_prop) (.of_forall fun z ↦ ?_)
    rw [pow_one, Real.norm_of_nonneg (by positivity)]
    linarith [one_le_japaneseBracket z, norm_le_japaneseBracket z, hbound z]
  have hi₁ : Integrable (fun z : Y ↦ A * (2 * japaneseBracket z)) adjointTransportShiftMeasure := by
    refine (hb3.const_mul (2 * A)).mono' ((measurable_const.mul (hbr.const_mul 2)).aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg hA (mul_nonneg zero_le_two (japaneseBracket_pos z).le)),
      ← mul_assoc, mul_comm A 2]
    exact mul_le_mul_of_nonneg_left (hbound z) (mul_nonneg zero_le_two hA)
  have hi₃ : Integrable (fun z : Y ↦ A * (2 * japaneseBracket z) ^ 3) adjointTransportShiftMeasure := by
    simpa only [mul_pow, ← mul_assoc] using hb3.const_mul (A * 2 ^ 3)
  obtain ⟨C, hC, hest⟩ := adjoint_low_spacetime_bound hK hχ hχb hone hzero hL hlog hA
    adjointTransportShiftMeasure_neg (transport_amplitude_skew b₀ d) hq hgrowth hm
    (fun _ ↦ hA) hqA hi₁ hi₃ hM
  refine ⟨C * Real.sqrt 2, by positivity, ?_⟩
  intro h B u v f G α β H b r Uq Vr Usp Ut hh hh₁ hB hu huc hfwd hv hvc hf hfc
    hG hGc hα hβ hαM hβM hUq hVr hUqB hVrB hflux he₁ he₂
  have hdc i a : HasCompactSupport (d i ∘ scalarSliceMap a) :=
    hS₀.of_isClosed_subset isClosed_closure (hds i a)
  have hGc' i : HasCompactSupport (scalarSpatialDeriv i (G i)) :=
    (hGc i).fderiv_apply ℝ (scalarSpatialDirection i)
  have hG' i : Continuous (scalarSpatialDeriv i (G i)) :=
    ((hG i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hsum (s : Finset (Fin 3)) : HasCompactSupport (∑ i ∈ s, scalarSpatialDeriv i (G i)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (HasCompactSupport.zero : HasCompactSupport (0 : CT → ℂ))
    | insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact (hGc' i).add ih
  have hrc : HasCompactSupport r := hfc.sub (hsum Finset.univ)
  have hsum_cont : Continuous (∑ i, scalarSpatialDeriv i (G i)) := by
    rw [show (∑ i, scalarSpatialDeriv i (G i)) = fun x ↦ ∑ i, scalarSpatialDeriv i (G i) x by
      funext x
      simp only [Finset.sum_apply]]
    exact continuous_finsetSum Finset.univ fun i _ ↦ hG' i
  have hr : Continuous r := hf.continuous.sub hsum_cont
  have he := adjoint_carrier_equations_fourier_of_physical hb₀ hd hdc hu huc hv hvc hr hrc hα he₁ he₂
  have hR := memLp_adjoint_carrier_residual_of_flux hf hfc hG hGc
  have hnorm {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
      N (scalarSpatialFourier w) = scalarL2Norm w := by
    rw [← scalarL2Norm_eq_lpNorm (memLp_scalarSpatialFourier_test hw hwc).aestronglyMeasurable]
    unfold scalarL2Norm
    rw [(integral_spatialFourier_sq hw hwc).2]
  have hRn := hR.2
  rw [hnorm hf hfc] at hRn
  simp_rw [fun i ↦ hnorm (hG i) (hGc i)] at hRn
  have hs : 1 ≤ Real.sqrt 2 := by norm_num
  have hBB : B ≤ Real.sqrt 2 * B := le_mul_of_one_le_left hB hs
  have huB := (unweighted_carrier_bound hh.le hh₁ hδ hu huc hfwd hUq).trans
    (mul_le_mul_of_nonneg_left hUqB (Real.sqrt_nonneg _))
  obtain ⟨hsp, ht, hn⟩ := hest hh (mul_nonneg (Real.sqrt_nonneg _) hB) hu huc hv hvc
    hα.measurable hβ hαM hβM hUq hVr hR.1 huB (hUqB.trans hBB) (hVrB.trans hBB)
    ((hRn.trans hflux).trans hBB) he.1 he.2
  rw [hnorm hv hvc, ← mul_assoc] at hn
  exact ⟨hsp, ht, hn⟩

end

end NLW
