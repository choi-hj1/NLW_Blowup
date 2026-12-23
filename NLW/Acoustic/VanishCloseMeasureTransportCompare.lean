module

public import NLW.Acoustic.VanishCloseMeasureTransportSlow
public import NLW.Acoustic.VanishClosePositiveBasic
public import NLW.Acoustic.VanishCloseRowsEvolution
public import NLW.Acoustic.VanishCloseRowsSlices

import all NLW.Acoustic.VanishCloseRowsEvolution
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.AdjointPair
import all NLW.Scalar.WeylPolynomialTests
import NLW.Acoustic.VanishCloseAssembleFaceMember
import NLW.Acoustic.VanishCloseFixedRowsDrift
import NLW.Acoustic.VanishCloseFixedRowsLinear
import NLW.Scalar.AdjointCarrierCycles
import NLW.Scalar.LevelAdjointNormComparison
import NLW.Scalar.PositiveVelocityTightness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The limits of the displacement and the velocity from the limits of an extraction

Lemma 8.10. The fields of the extraction are `Λ ŵ` and the velocity with a cutoff at `H ⟨ξ⟩ ≈ η`.
For tests with covectors longer than `4 η` the pairings of the displacement `H⁻¹ ŵ` with itself and
with the velocity, without a cutoff, have the limits given by the measures of the extraction.

* `tendsto_measureTransport_of_close`: comparison of time integrals.
* `measureTransportLimits_of_forms`: the limits of the displacement and the velocity.
* `MeasureTransportSlow.transportLimits`: the same from the slow limits of an extraction.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "PS" => ℝ × WeylPhaseAmbient × Space
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- Functions of the time close to integrable ones, in the mean, have the same limits of their integrals. -/
theorem tendsto_measureTransport_of_close {φ ψ g : ℕ → ℝ → ℝ} {ε : ℕ → ℝ} {K ℓ : ℝ}
    (hφ : ∀ n, AEStronglyMeasurable (φ n) volume) (hψ : ∀ n, Integrable (ψ n)) (hg : ∀ n, Integrable (g n))
    (h : ∀ n t, |φ n t - ψ n t| ≤ ε n * g n t) (hε : ∀ n, 0 ≤ ε n) (hK : ∀ n, ∫ t, g n t ≤ K)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hl : Tendsto (fun n ↦ ∫ t, ψ n t) atTop (𝓝 ℓ)) :
    (∀ n, Integrable (φ n)) ∧ Tendsto (fun n ↦ ∫ t, φ n t) atTop (𝓝 ℓ) := by
  have hd (n : ℕ) : Integrable fun t ↦ φ n t - ψ n t :=
    ((hg n).const_mul (ε n)).mono' ((hφ n).sub (hψ n).aestronglyMeasurable) (.of_forall (h n))
  have hi (n : ℕ) : Integrable (φ n) :=
    ((hd n).add (hψ n)).congr (.of_forall fun t ↦ sub_add_cancel (φ n t) (ψ n t))
  refine ⟨hi, ?_⟩
  have h₀ : Tendsto (fun n ↦ (∫ t, φ n t) - ∫ t, ψ n t) atTop (𝓝 0) := by
    have hεK : Tendsto (fun n ↦ ε n * K) atTop (𝓝 0) := by
      have h := hε₀.mul_const K
      rwa [zero_mul] at h
    refine squeeze_zero_norm (fun n ↦ ?_) hεK
    rw [← integral_sub (hi n) (hψ n)]
    refine (norm_integral_le_of_norm_le ((hg n).const_mul (ε n)) (.of_forall (h n))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hK n) (hε n)
  have h₁ := h₀.add hl
  rw [zero_add] at h₁
  exact h₁.congr fun n ↦ sub_add_cancel _ _

section Fields

variable {outer : ℝ}

/-- The transport of a test of the ball of the sources. -/
theorem isAdjointTest_transport {v : CT → ℂ} (hv : IsAdjointTest (graphJoinTestBall outer) v)
    {D : Fin 3 → CT → ℝ} (hD : ∀ i, ContDiff ℝ ∞ (D i)) :
    IsAdjointTest (graphJoinTestBall outer) (scalarTransport D v) := by
  have hd := isTest_transport hD (show IsTest v from ⟨hv.1, hv.2.1⟩)
  exact ⟨hd.1, hd.2, fun x hx ↦ hv.2.2 x (tsupport_scalarTransport_subset D v hx)⟩

/-- A multiplier of order one of the Fourier transform of a test gives a square integrable field. -/
theorem measureTransportField_weighted {m : ℝ → Space → ℝ} (hm : Measurable (uncurry m)) {C : ℝ}
    (hb : ∀ t x, |m t x| ≤ C * japaneseBracket x) {v : CT → ℂ}
    (hv : IsAdjointTest (graphJoinTestBall outer) v) : MeasureTransportField (rowsWeighted m v) := by
  have hmv := measurable_rowsWeighted hm hv.1 hv.2.1
  refine ⟨hmv, ?_, fun t ↦ memLp_rowsWeighted_slice hm (hb t) hv.1 hv.2.1, fun t ht x ↦ ?_⟩
  · refine (memLp_assemble_bracket hv.1 hv.2.1).2.2.of_le_mul (c := C) hmv.aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hb z.1 z.2)) (japaneseBracket_pos z.2)
    change ‖m z.1 z.2 • scalarSpatialFourier v z‖ ≤ C * ‖Λ z.2 • scalarSpatialFourier v z‖
    rw [norm_smul, norm_smul, ← mul_assoc, Real.norm_eq_abs,
      Real.norm_of_nonneg (fixedRows_bracket_pos z.2).le]
    exact mul_le_mul_of_nonneg_right ((hb z.1 z.2).trans (mul_le_mul_of_nonneg_left
      (japaneseBracket_le_scalarBracketFrequency z.2) hC)) (norm_nonneg _)
  · have h (y : Space) : v (scalarSliceMap t y) = 0 := by
      by_contra hc
      exact (not_lt_of_ge ht.le) ((hv.2.2 _ (subset_tsupport v hc)).1)
    have h₀ : scalarSpatialFourier v (t, x) = 0 := by
      simp only [scalarSpatialFourier, Real.fourier_eq', Function.comp_apply, h, smul_zero, integral_zero]
    change m t x • scalarSpatialFourier v (t, x) = 0
    rw [h₀, smul_zero]

/-- The saturated weight is continuous in time and frequency. -/
theorem continuous_carrierR_time (h δ : ℝ) :
    Continuous fun z : ℝ × Space ↦ carrierR (carrierScale h δ z.1) (adjointAngularFrequency z.2) := by
  have hJ : Continuous fun z : ℝ × Space ↦ japaneseBracket (adjointAngularFrequency z.2) := by
    simp only [japaneseBracket, adjointAngularFrequency_apply]
    fun_prop
  have hH : Continuous fun z : ℝ × Space ↦ carrierScale h δ z.1 := (scale_continuous h δ).comp continuous_fst
  exact hH.mul (hJ.div (continuous_const.add ((hH.mul hJ).pow 2)).sqrt
    fun z ↦ (Real.sqrt_pos.mpr (by positivity)).ne')

/-- The saturated velocity on the time slices. -/
theorem field_saturated {h δ : ℝ} (hh : 0 < h) {v : CT → ℂ}
    (hv : IsAdjointTest (graphJoinTestBall outer) v) {D : Fin 3 → CT → ℝ} (hD : ∀ i, ContDiff ℝ ∞ (D i)) :
    MeasureTransportField fun z : ST ↦ (√2 * carrierR (carrierScale h δ z.1) (adjointAngularFrequency z.2) : ℝ) •
      scalarSpatialFourier (scalarTransport D v) z := by
  have hc : Continuous fun z : ℝ × Space ↦ carrierR (carrierScale h δ z.1) (adjointAngularFrequency z.2) :=
    continuous_carrierR_time h δ
  refine measureTransportField_weighted (m := fun t x ↦ √2 * carrierR (carrierScale h δ t)
    (adjointAngularFrequency x)) (C := √2) (continuous_const.mul hc).measurable (fun t x ↦ ?_)
      (isAdjointTest_transport hv hD)
  have h₁ := carrierR_compare (scale_pos hh δ t).le (adjointAngularFrequency x)
  have h₂ : 0 ≤ √2 * carrierR (carrierScale h δ t) (adjointAngularFrequency x) :=
    (le_min zero_le_one (mul_nonneg (scale_pos hh δ t).le (japaneseBracket_pos _).le)).trans h₁.1
  rw [abs_of_nonneg h₂]
  exact mul_le_mul_of_nonneg_left ((h₁.2.trans (min_le_left _ _)).trans (one_le_japaneseBracket x))
    (Real.sqrt_nonneg 2)

/-- The first field of the basic pair. -/
theorem field_bracket {v : CT → ℂ} (hv : IsAdjointTest (graphJoinTestBall outer) v) :
    MeasureTransportField (rowsBracketField v) :=
  measureTransportField_weighted (m := fun _ x ↦ scalarBracketFrequency x) (C := 2 * Real.pi)
    rowsMultiplier_bracket.measurable (fun t x ↦ by
      rw [abs_of_nonneg (fixedRows_bracket_pos x).le]
      exact fixedRows_bracket_le_two_pi x) hv

/-- The velocity with a cutoff at `H ⟨ξ⟩ ≈ η`. -/
theorem field_positiveTransport (η h δ : ℝ) {v : CT → ℂ} (hv : IsAdjointTest (graphJoinTestBall outer) v)
    {D : Fin 3 → CT → ℝ} (hD : ∀ i, ContDiff ℝ ∞ (D i)) :
    MeasureTransportField (vanishClosePositiveTransport η (carrierScale h δ) D v) := by
  refine measureTransportField_weighted (m := fun t x ↦ carrierP (fun t ↦ Real.smoothTransition (t - 1))
    (carrierScale h δ t / η) x) (C := 1) ?_ (fun t x ↦ ?_) (isAdjointTest_transport hv hD)
  · have hJ : Continuous fun z : ST ↦ japaneseBracket z.2 := by
      unfold japaneseBracket
      fun_prop
    exact (Real.smoothTransition.continuous.comp (((((scale_continuous h δ).comp continuous_fst).div_const
      η).mul hJ).sub continuous_const)).measurable
  · obtain ⟨h₁, h₂⟩ := fixedRows_cutoff_mem (carrierScale h δ t) η x
    rw [abs_of_nonneg h₁, one_mul]
    exact h₂.trans (one_le_japaneseBracket x)

end Fields

section Face

variable {outer : ℝ} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}

/-- The divided test at scale zero gives the powers of `2 π |ζ|`. -/
theorem measureTransportIntegral_weighted (k : ℕ) (F : PS × Space → ℝ) (ν : Measure (Carrier outer)) :
    measureTransportIntegral B 0 (measureTransportWeighted k F) ν = measureTransportIntegral B k F ν := by
  unfold measureTransportIntegral
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have h : measureTransportLength (measureTransportPoint B x.val) =
      2 * Real.pi * ‖measureTransportCovector B x.val‖ := by
    change √((0 : ℝ) ^ 2 + (2 * Real.pi) ^ 2 * ‖measureTransportCovector B x.val‖ ^ 2) = _
    rw [zero_pow two_ne_zero, zero_add, ← mul_pow, Real.sqrt_sq (by positivity)]
  simp only [measureTransportDensity, measureTransportWeighted, h, pow_zero, div_one]
  rw [inv_mul_eq_div]

/-- The sign relation of the measures of an extraction for the integrals of a test. -/
theorem measureTransportIntegral_signs (hB : Continuous B) {β : ℝ} (hβ : 0 < β) (k : ℕ)
    {F : PS × Space → ℝ} (hF : AssembleTest F) (hFβ : ∀ x ∈ tsupport F, β < ‖x.1.2.2‖)
    {μ : Fin 4 → Measure (Carrier outer)} (hμ : ∀ j, IsFiniteMeasure (μ j)) {p m : Measure (Carrier outer)}
    [IsFiniteMeasure p] [IsFiniteMeasure m]
    (hs : p + (1 / 2 : ℝ≥0) • (μ 0 + μ 1) = m + (1 / 2 : ℝ≥0) • μ 3) :
    (measureTransportIntegral B k F (μ 0) + measureTransportIntegral B k F (μ 1) -
      measureTransportIntegral B k F (μ 3)) / 2 =
        -(measureTransportIntegral B k F p - measureTransportIntegral B k F m) := by
  obtain ⟨M, hM⟩ := hF.compact.exists_bound_of_continuous hF.smooth.continuous
  have h₀ (x : PS × Space) (hx : ‖x.1.2.2‖ ≤ β) : F x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ (hFβ x h).not_ge hx
  have hi (ν : Measure (Carrier outer)) [IsFiniteMeasure ν] :
      Integrable (fun x : Carrier outer ↦ measureTransportDensity B k F x.val)
        (ν.restrict (graphJoinFiniteLogFace outer)) :=
    integrable_measureTransport_face hB hβ k hF.smooth.continuous h₀ hM
  have hadd (ν ν' : Measure (Carrier outer)) [IsFiniteMeasure ν] [IsFiniteMeasure ν'] :
      measureTransportIntegral B k F (ν + ν') =
        measureTransportIntegral B k F ν + measureTransportIntegral B k F ν' := by
    unfold measureTransportIntegral
    rw [Measure.restrict_add]
    exact integral_add_measure (hi ν) (hi ν')
  have hsmul (c : ℝ≥0) (ν : Measure (Carrier outer)) :
      measureTransportIntegral B k F (c • ν) = c * measureTransportIntegral B k F ν := by
    unfold measureTransportIntegral
    rw [Measure.restrict_smul, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  have := hμ 0
  have := hμ 1
  have := hμ 3
  have h := congrArg (measureTransportIntegral B k F) hs
  rw [hadd, hadd, hsmul, hsmul, hadd] at h
  push_cast at h
  linarith only [h]

end Face

section Limits

variable {outer : ℝ} {ho : 0 < outer} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ δ η β K : ℝ}
  {k : ℕ → ℝ} {θ : ℕ → ℝ → WeylPhaseAmbient} {v : ℕ → CT → ℂ} {D : ℕ → Fin 3 → CT → ℝ}

/-- Lemma 8.10: the limits of the pairings of the displacement with itself and with the velocity
without a cutoff, from the limits for `Λ ŵ` and the velocity with a cutoff at `H ⟨ξ⟩ ≈ η`. The
number `η`, with `4 η ≤ β` for the lower bound `β` of the covectors, may depend on the test. The
velocity is bounded in the saturated weight. -/
theorem measureTransportLimits_of_forms (hβ : 0 < β) (hδ : 0 ≤ δ) (hk : ∀ n, k n ∈ Ioc (0 : ℝ) 1)
    (hk₀ : Tendsto k atTop (𝓝 0)) (hθ : ∀ n, Measurable (θ n))
    (hv : ∀ n, IsAdjointTest (graphJoinTestBall outer) (v n)) (hD : ∀ n i, ContDiff ℝ ∞ (D n i))
    (hbr : ∀ n, lpNorm (rowsBracketField (v n)) 2 MST ≤ K)
    (hsat : ∃ M, ∀ n, lpNorm (fun z : ST ↦ carrierR (carrierScale (k n) δ z.1)
      (adjointAngularFrequency z.2) • scalarSpatialFourier (scalarTransport (D n) (v n)) z) 2 MST ≤ M)
    {ν₀ νP νM : Measure (Carrier outer)}
    (hforms : ∀ {F : PS × Space → ℝ}, AssembleTest F → tsupport F ⊆ measureTransportRegion ho β →
      Tendsto (fun n ↦ ∫ t, (measureTransportForm F (carrierScale (k n) δ) (θ n) (rowsBracketField (v n))
        (rowsBracketField (v n)) t).re) atTop (𝓝 (measureTransportIntegral B 0 F ν₀)) ∧
      ∃ η > (0 : ℝ), 4 * η ≤ β ∧ Tendsto (fun n ↦ ∫ t, (measureTransportForm F (carrierScale (k n) δ) (θ n)
        (rowsBracketField (v n)) (vanishClosePositiveTransport η (carrierScale (k n) δ) (D n) (v n)) t).im) atTop
          (𝓝 (-(measureTransportIntegral B 0 F νP - measureTransportIntegral B 0 F νM)))) :
    VanishCloseMeasureTransportLimits ho B β (fun n ↦ carrierScale (k n) δ) θ
      (fun n ↦ assembleDisplacement (carrierScale (k n) δ) (v n))
      (fun n ↦ scalarSpatialFourier (scalarTransport (D n) (v n))) ν₀ νP νM := by
  obtain ⟨M, hM⟩ := hsat
  let H (n : ℕ) : ℝ → ℝ := carrierScale (k n) δ
  let Z (n : ℕ) : ST → ℂ := rowsBracketField (v n)
  let U (n : ℕ) : ST → ℂ := assembleDisplacement (H n) (v n)
  let Y (n : ℕ) : ST → ℂ := scalarSpatialFourier (scalarTransport (D n) (v n))
  let Y' (η : ℝ) (n : ℕ) : ST → ℂ := vanishClosePositiveTransport η (H n) (D n) (v n)
  let W (n : ℕ) (z : ST) : ℂ := (√2 * carrierR (H n z.1) (adjointAngularFrequency z.2) : ℝ) • Y n z
  have hH (n : ℕ) (t : ℝ) : 0 < H n t := scale_pos (hk n).1 δ t
  have hH₁ (n : ℕ) (t : ℝ) (ht : 0 ≤ t) : H n t ≤ k n := (carrierScale_mem_Icc (hk n).1.le hδ ht).2
  have hW (n : ℕ) : MeasureTransportField (W n) := field_saturated (hk n).1 (hv n) (hD n)
  have hYm (n : ℕ) : Measurable (Y n) := by
    have hd := isTest_transport (hD n) (show IsTest (v n) from ⟨(hv n).1, (hv n).2.1⟩)
    exact measurable_scalarSpatialFourier hd.1.continuous
  have hHm (n : ℕ) : Measurable (H n) := (scale_continuous (k n) δ).measurable
  have hZ (n : ℕ) : MeasureTransportField (Z n) := field_bracket (hv n)
  have hY' (η : ℝ) (n : ℕ) : MeasureTransportField (Y' η n) := field_positiveTransport η (k n) δ (hv n) (hD n)
  have hUm (n : ℕ) : Measurable (U n) :=
    ((Complex.measurable_ofReal.comp (((hHm n).comp measurable_fst).inv)).mul
      (measurable_scalarSpatialFourier (hv n).1.continuous))
  -- the displacement and the velocity in terms of the extracted fields
  have hZU (n : ℕ) (t : ℝ) : (fun ξ ↦ ((H n t * Λ ξ : ℝ) : ℂ) * U n (t, ξ)) = fun ξ ↦ Z n (t, ξ) := by
    funext ξ
    have hne : ((H n t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hH n t).ne'
    change ((H n t * Λ ξ : ℝ) : ℂ) * ((((H n t)⁻¹ : ℝ) : ℂ) * scalarSpatialFourier (v n) (t, ξ)) =
      Λ ξ • scalarSpatialFourier (v n) (t, ξ)
    rw [Complex.real_smul]
    push_cast
    field_simp
  have hslice (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
      AssembleSlice (H n t) (assembleGradientNorm (v n) t) fun ξ ↦ U n (t, ξ) :=
    assembleSlice_member (hv n).1 (hv n).2.1 (hH n t) ((hH₁ n t ht).trans (hk n).2)
  have hneg (n : ℕ) (t : ℝ) (ht : t < 0) (ξ : Space) : U n (t, ξ) = 0 ∧ Y n (t, ξ) = 0 := by
    have h₁ := (hZ n).forward t ht ξ
    constructor
    · have hΛ := fixedRows_bracket_pos ξ
      have h₂ : scalarSpatialFourier (v n) (t, ξ) = 0 :=
        (smul_eq_zero.mp h₁).resolve_left hΛ.ne'
      change (((H n t)⁻¹ : ℝ) : ℂ) * scalarSpatialFourier (v n) (t, ξ) = 0
      rw [h₂, mul_zero]
    · have h₂ := (hW n).forward t ht ξ
      have hJ := japaneseBracket_pos ξ
      have h₃ := (carrierR_compare (hH n t).le (adjointAngularFrequency ξ)).1
      rw [← fixedRows_bracket_eq] at h₃
      have hR : 0 < √2 * carrierR (H n t) (adjointAngularFrequency ξ) :=
        (lt_min one_pos (mul_pos (hH n t) (fixedRows_bracket_pos ξ))).trans_le h₃
      exact (smul_eq_zero.mp h₂).resolve_left hR.ne'
  have hform₀ {F : PS × Space → ℝ} {u w : ST → ℂ} {n : ℕ} {t : ℝ} (hw : ∀ ξ, w (t, ξ) = 0) :
      measureTransportForm F (H n) (θ n) u w t = 0 := by
    unfold measureTransportForm
    simp only [hw, map_zero, mul_zero, integral_zero]
  -- the position
  have hpos {F : PS × Space → ℝ} (hF : AssembleTest F) (hFr : tsupport F ⊆ measureTransportRegion ho β) :
      (∀ n, Integrable fun t ↦ (measureTransportForm F (H n) (θ n) (U n) (U n) t).re) ∧
      Tendsto (fun n ↦ ∫ t, (measureTransportForm F (H n) (θ n) (U n) (U n) t).re) atTop
        (𝓝 (measureTransportIntegral B 2 F ν₀)) := by
    obtain ⟨C, hC, h⟩ := exists_measureTransport_position hF
    have hFw := hF.weighted 2
    have hFwr : tsupport (measureTransportWeighted 2 F) ⊆ measureTransportRegion ho β :=
      (tsupport_mul_subset_right (f := fun x ↦ (measureTransportLength x ^ 2)⁻¹)).trans hFr
    have hl := (hforms hFw hFwr).1
    rw [measureTransportIntegral_weighted] at hl
    refine tendsto_measureTransport_of_close
      (φ := fun n t ↦ (measureTransportForm F (H n) (θ n) (U n) (U n) t).re)
      (ψ := fun n t ↦ (measureTransportForm (measureTransportWeighted 2 F) (H n) (θ n) (Z n) (Z n) t).re)
      (g := fun n t ↦ lpNorm (fun x ↦ Z n (t, x)) 2 volume ^ 2)
      (ε := fun n ↦ C * k n) (K := K ^ 2)
      (fun n ↦ (Complex.measurable_re.comp (stronglyMeasurable_form hF.toAssembleSmooth (hHm n)
        (hθ n) (hUm n) (hUm n)).measurable).aestronglyMeasurable)
      (fun n ↦ (integrable_form hFw.toAssembleSmooth (hHm n) (hθ n) (hZ n)
        (hZ n)).1.re) (fun n ↦ (hZ n).integrable_sq.1) (fun n t ↦ ?_)
      (fun n ↦ mul_nonneg hC (hk n).1.le) (fun n ↦ ?_) ?_ hl
    · have hg : 0 ≤ lpNorm (fun x ↦ Z n (t, x)) 2 volume ^ 2 := sq_nonneg _
      rcases lt_or_ge t 0 with ht | ht
      · rw [hform₀ fun ξ ↦ (hneg n t ht ξ).1, hform₀ ((hZ n).forward t ht), sub_self, abs_zero]
        exact mul_nonneg (mul_nonneg hC (hk n).1.le) hg
      · have h₁ := h (hslice n t ht) (θ n t)
        rw [← Complex.sub_re]
        refine (Complex.abs_re_le_norm _).trans (le_trans (le_of_eq ?_) (h₁.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hH₁ n t ht) hC) (sq_nonneg _))))
        rw [hZU n t]
        have e (x : Space) : ((H n t * Λ x : ℝ) : ℂ) * U n (t, x) = Z n (t, x) := congrFun (hZU n t) x
        simp only [e]
        rfl
    · rw [(hZ n).integrable_sq.2]
      exact pow_le_pow_left₀ lpNorm_nonneg (hbr n) 2
    · have h := hk₀.const_mul C
      rwa [mul_zero] at h
  -- the current
  have hcur {F : PS × Space → ℝ} (hF : AssembleTest F) (hFr : tsupport F ⊆ measureTransportRegion ho β) :
      (∀ n, Integrable fun t ↦ (measureTransportForm F (H n) (θ n) (U n) (Y n) t).im) ∧
      Tendsto (fun n ↦ ∫ t, (measureTransportForm F (H n) (θ n) (U n) (Y n) t).im) atTop
        (𝓝 (-(measureTransportIntegral B 1 F νP - measureTransportIntegral B 1 F νM))) := by
    obtain ⟨C, hC, h⟩ := exists_measureTransport_current hF hβ fun x hx ↦ (hFr hx).1
    have hFw := hF.weighted 1
    have hFwr : tsupport (measureTransportWeighted 1 F) ⊆ measureTransportRegion ho β :=
      (tsupport_mul_subset_right (f := fun x ↦ (measureTransportLength x ^ 1)⁻¹)).trans hFr
    obtain ⟨-, η, hη, hηβ, hl⟩ := hforms hFw hFwr
    rw [measureTransportIntegral_weighted, measureTransportIntegral_weighted] at hl
    refine tendsto_measureTransport_of_close
      (φ := fun n t ↦ (measureTransportForm F (H n) (θ n) (U n) (Y n) t).im)
      (ψ := fun n t ↦ (measureTransportForm (measureTransportWeighted 1 F) (H n) (θ n) (Z n) (Y' η n) t).im)
      (g := fun n t ↦ lpNorm (fun x ↦ Z n (t, x)) 2 volume ^ 2 +
        lpNorm (fun x ↦ W n (t, x)) 2 volume ^ 2)
      (ε := fun n ↦ C * k n) (K := K ^ 2 + (√2 * M) ^ 2)
      (fun n ↦ (Complex.measurable_im.comp (stronglyMeasurable_form hF.toAssembleSmooth (hHm n)
        (hθ n) (hUm n) (hYm n)).measurable).aestronglyMeasurable)
      (fun n ↦ (integrable_form hFw.toAssembleSmooth (hHm n) (hθ n) (hZ n)
        (hY' η n)).1.im) (fun n ↦ (hZ n).integrable_sq.1.add (hW n).integrable_sq.1) (fun n t ↦ ?_)
      (fun n ↦ mul_nonneg hC (hk n).1.le) (fun n ↦ ?_) ?_ hl
    · let a := lpNorm (fun x ↦ Z n (t, x)) 2 volume
      let b := lpNorm (fun x ↦ W n (t, x)) 2 volume
      have ha : 0 ≤ a := lpNorm_nonneg
      have hb : 0 ≤ b := lpNorm_nonneg
      change _ ≤ C * k n * (a ^ 2 + b ^ 2)
      rcases lt_or_ge t 0 with ht | ht
      · rw [hform₀ fun ξ ↦ (hneg n t ht ξ).2, hform₀ ((hY' η n).forward t ht), sub_self, abs_zero]
        exact mul_nonneg (mul_nonneg hC (hk n).1.le) (by positivity)
      · have h₁ := (h η hη hηβ (hslice n t ht) ((hYm n).comp (measurable_const.prodMk measurable_id))
          (fun x ↦ assemble_velocity_weight (hH n t) x (Y n (t, x))) ((hW n).slice_le t) (θ n t)).2.2
        have hab : a * b ≤ a ^ 2 + b ^ 2 := by
          nlinarith only [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]
        rw [← Complex.sub_im]
        refine (Complex.abs_im_le_norm _).trans (le_trans (le_of_eq ?_) (h₁.trans ?_))
        · rw [hZU n t]
          rfl
        · calc C * H n t * a * b = C * H n t * (a * b) := by ring
            _ ≤ C * k n * (a ^ 2 + b ^ 2) := mul_le_mul (mul_le_mul_of_nonneg_left (hH₁ n t ht) hC) hab
                (mul_nonneg ha hb) (mul_nonneg hC (hk n).1.le)
    · rw [integral_add (hZ n).integrable_sq.1 (hW n).integrable_sq.1, (hZ n).integrable_sq.2,
        (hW n).integrable_sq.2]
      refine add_le_add (pow_le_pow_left₀ lpNorm_nonneg (hbr n) 2)
        (pow_le_pow_left₀ lpNorm_nonneg ?_ 2)
      have e : W n = √2 • fun z : ST ↦ carrierR (H n z.1) (adjointAngularFrequency z.2) • Y n z := by
        funext z
        simp only [W, Pi.smul_apply, smul_smul]
      rw [e, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      exact mul_le_mul_of_nonneg_left (hM n) (Real.sqrt_nonneg 2)
    · have h := hk₀.const_mul C
      rwa [mul_zero] at h
  exact ⟨fun hF hFr ↦ .of_forall fun n ↦ ⟨(hcur hF hFr).1 n, (hpos hF hFr).1 n⟩,
    fun hF hFr ↦ (hpos hF hFr).2, fun hF hFr ↦ (hcur hF hFr).2⟩

/-- The limits of the displacement and the velocity from the slow limits of the extraction of `Λ ŵ` and the velocity with a
cutoff at `H ⟨ξ⟩ ≈ η`, for tests with covectors longer than `β ≥ 4 η`. -/
theorem MeasureTransportSlow.transportLimits {μ : Fin 4 → Measure (Carrier outer)}
    {p m : Measure (Carrier outer)} (hκ : 0 < κ) (hB : ContDiff ℝ ∞ B)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x)) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hηβ : 4 * η ≤ β) (hk : ∀ n, k n ∈ Ioc (0 : ℝ) 1)
    (hv : ∀ n, IsAdjointTest (graphJoinTestBall outer) (v n)) (hD : ∀ n i, ContDiff ℝ ∞ (D n i))
    (hsat : ∃ M, ∀ n, lpNorm (fun z : ST ↦ carrierR (carrierScale (k n) δ z.1)
      (adjointAngularFrequency z.2) • scalarSpatialFourier (scalarTransport (D n) (v n)) z) 2 MST ≤ M)
    (S : MeasureTransportSlow ho B (fun n ↦ carrierScale (k n) δ) θ k K (fun n ↦ rowsBracketField (v n))
      (fun n ↦ vanishClosePositiveTransport η (carrierScale (k n) δ) (D n) (v n)) μ)
    (hp : IsFiniteMeasure p) (hm : IsFiniteMeasure m)
    (hs : p + (1 / 2 : ℝ≥0) • (μ 0 + μ 1) = m + (1 / 2 : ℝ≥0) • μ 3) :
    VanishCloseMeasureTransportLimits ho B β (fun n ↦ carrierScale (k n) δ) θ
      (fun n ↦ assembleDisplacement (carrierScale (k n) δ) (v n))
      (fun n ↦ scalarSpatialFourier (scalarTransport (D n) (v n))) (μ 0) p m := by
  have hβ : 0 < β := by linarith only [hη, hηβ]
  refine measureTransportLimits_of_forms hβ hδ hk S.small S.phase_measurable hv hD S.first_le hsat
    fun {F} hF hFr ↦ ?_
  obtain ⟨h₁, h₂⟩ := S.tendsto_forms hκ hB hell hβ hF hFr
  rw [measureTransportIntegral_signs hB.continuous hβ 0 hF (fun x hx ↦ (hFr hx).1) S.finite hs] at h₂
  exact ⟨h₁, η, hη, hηβ, h₂⟩

end Limits

end NLW
