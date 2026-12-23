module

public import NLW.Acoustic.GraphJoinSignedDiagonalBalance
public import NLW.Scalar.LogBandPhysicalDrift
public import NLW.Scalar.LevelGapTruncation
public import NLW.Scalar.LogBandRadialCancellation

import all NLW.Scalar.LevelGapTruncation

import all NLW.Acoustic.GraphJoinSignedMixedDecay
import all NLW.Scalar.HighCrossEvolution
import all NLW.Scalar.FreeFrequency

/-! # Quantitative remainders in the signed logarithmic-band current -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate ContDiff InnerProductSpace

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "ν" => highSignedShiftMeasure
local notation "ν.prod" => highSignedShiftMeasure.prod

/-- Third shift moment for the two ordered rapid products. -/
@[expose] def logBandRapidMoment : ℝ :=
  ∫ z : Space × Space, (graphSignedShiftSize z.1 * graphSignedShiftSize z.2) ^ (3 : ℕ)
    ∂(ν.prod ν)

private theorem rapidMoment_integrable : Integrable
    (fun z : Space × Space ↦ (graphSignedShiftSize z.1 * graphSignedShiftSize z.2) ^ (3 : ℕ))
    (ν.prod ν) := by
  have h₃ : Integrable (fun z : Space ↦ graphSignedShiftSize z ^ (3 : ℕ)) ν := by
    refine graph_join_signedShift_weight_six.mono' ?_ (.of_forall fun z ↦ ?_)
    · exact ((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.const_mul 2
        |>.pow_const 3).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (pow_nonneg (graphSignedShiftSize_nonneg z) _)]
      exact pow_le_pow_right₀ (one_le_graphSignedShiftSize z) (by decide)
  simpa only [mul_pow] using h₃.mul_prod h₃

private theorem rapid_ordering_scale (r : Bool) (q p : Space → Space → ℂ) (g : ℝ)
    (z : Space × Space) (ξ : Space) :
    highCrossCompositionError r q (g • p) z ξ = g • highCrossCompositionError r q p z ξ := by
  cases r <;>
    simp only [highCrossCompositionError, Bool.false_eq_true, ite_false, ite_true,
      weylComposeAmplitude, Pi.smul_apply, Complex.real_smul] <;> ring

/-- For the proof of (8.14): after subtraction of the signed rows, the rapid generator pairs with
the displacement in both slots. Its common real principal product cancels before estimation. The
resulting bound is quantitative, with a constant independent of the scale and of the time slab. -/
theorem abs_graph_join_logBand_rapid_difference_le
    {q p : ℝ → Space → Space → ℂ} {H : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hH : ∀ t, 0 < H t) (hHm : Measurable H)
    (hq : ∀ t, WeylAmplitudeBounds (q t) 0) (hp : ∀ t, WeylAmplitudeBounds (p t) (-1))
    {A B N D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hN : 0 < N) (hD : 0 ≤ D)
    (hqB : ∀ t, (hq t).C₀ ≤ A ∧ (hq t).C₁ ≤ A)
    (hpB : ∀ t, (hp t).C₀ ≤ B ∧ (hp t).C₁ ≤ B)
    (hq₀ : ∀ t ∉ s, q t = 0) (hHD : ∀ t ∈ s, (H t ^ 2)⁻¹ ≤ D)
    (hband : ∀ t z ξ, H t * japaneseBracket ξ < N → q t z ξ = 0)
    (hqm : Measurable (fun w : ℝ × Space × Space ↦ q w.1 w.2.1 w.2.2))
    (hpm : Measurable (fun w : ℝ × Space × Space ↦ p w.1 w.2.1 w.2.2))
    (hqr : ∀ t z ξ, conj (q t (-z) ξ) = q t z ξ)
    (hpr : ∀ t z ξ, conj (p t (-z) ξ) = p t z ξ)
    {u : FT → ℂ} (hum : Measurable u) (hu : MemLp u 2 MFT) :
    let V (w : FT) := weylFourierOp ν ((H w.1 ^ 2)⁻¹ • p w.1) (fun ξ ↦ u (w.1, ξ)) w.2
    |2 * (graphJoinMidpointPairing ν q V u).im| ≤
      (4 * A * B * logBandRapidMoment) / N ^ 2 * lpNorm u 2 MFT ^ 2 := by
  intro V
  let P (t : ℝ) := (H t ^ 2)⁻¹ • p t
  let Q (w : FT) := weylFourierOp ν (q w.1) (fun ξ ↦ u (w.1, ξ)) w.2
  let sh (z : Space × Space) := z.1 + z.2
  let e (r : Bool) (t : ℝ) := highCrossCompositionError r (q t) (P t)
  let K (r : Bool) := highPhysicalMidpointKernel sh (e r) u u
  let O (r : Bool) := highPhysicalMidpointKernel sh
    (fun t z ξ ↦ if r then weylComposeAmplitude (P t) (q t) z.2 z.1 ξ
      else weylComposeAmplitude (q t) (P t) z.1 z.2 ξ) u u
  let c := (N ^ 2)⁻¹ * (2 * A * B)
  let W (z : Space × Space) := c * (graphSignedShiftSize z.1 * graphSignedShiftSize z.2) ^ (3 : ℕ)
  have hPm : Measurable (fun w : ℝ × Space × Space ↦ P w.1 w.2.1 w.2.2) :=
    ((((hHm.pow_const 2).inv).comp measurable_fst).smul hpm)
  have hPr (t z ξ) : conj (P t (-z) ξ) = P t z ξ := by
    simp only [P, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, hpr]
  have hqA (t z ξ) : ‖q t z ξ‖ ≤ A := by
    simpa only [Real.rpow_zero, mul_one] using ((hq t).norm_le z ξ).trans
      (mul_le_mul_of_nonneg_right (hqB t).1 (Real.rpow_nonneg (japaneseBracket_pos ξ).le 0))
  have hPB (t : ℝ) (ht : t ∈ s) (z ξ : Space) : ‖P t z ξ‖ ≤ D * B := by
    have hp₀ : ‖p t z ξ‖ ≤ B := calc
      _ ≤ B * (japaneseBracket ξ)⁻¹ := by
        refine ((hp t).norm_le z ξ).trans ?_
        rw [Real.rpow_neg_one]
        exact mul_le_mul_of_nonneg_right (hpB t).1 (inv_nonneg.mpr (japaneseBracket_pos ξ).le)
      _ ≤ B := mul_le_of_le_one_right hB (inv_le_one_of_one_le₀ (one_le_japaneseBracket ξ))
    change ‖(H t ^ 2)⁻¹ • p t z ξ‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    exact mul_le_mul (hHD t ht) hp₀ (norm_nonneg _) hD
  obtain ⟨hi, ho, ht, hO₁, hO₂⟩ :=
    integrable_graph_join_rapid_difference_on_slab hs hq₀ hqm hPm (mul_nonneg hD hB) hqA hPB hum hu
  have hm (r : Bool) : Measurable (fun w : ℝ × (Space × Space) × Space ↦ e r w.1 w.2.1 w.2.2) :=
    high_cross_comp_error_measurable r hqm hPm
  have hb (r : Bool) (t : ℝ) (z : Space × Space) (ξ : Space) : ‖e r t z ξ‖ ≤ W z := by
    rw [show e r t z ξ = (H t ^ 2)⁻¹ • highCrossCompositionError r (q t) (p t) z ξ from
      rapid_ordering_scale _ _ _ _ _ _]
    simpa only [W, c, mul_assoc] using
      norm_graph_join_diagonal_rapid_ordered_error (hq t) (hp t) (hH t) hN hA hB
        (hqB t) (hpB t) (hband t) r z ξ
  have hW : Integrable W (ν.prod ν) := rapidMoment_integrable.const_mul c
  have hK (r : Bool) : Integrable (K r) ((ν.prod ν).prod MFT) :=
    integrable_high_separated_shift_kernel (measurable_fst.add measurable_snd) (hm r) hW (hb r) hum hum hu hu
  have hconj := integral_high_physical_midpoint_conj_swap high_signed_shift_measure_map_neg hqr hi ho
  have h₁ := integral_high_physical_input_ordered (q := q) (F := P) hi hO₁
  have h₂ := integral_high_physical_output_ordered (q := q) (F := P)
    high_signed_shift_measure_map_neg hPr ho ht hO₂
  change (∫ p, highPhysicalMidpointKernel id q V u p ∂(ν.prod MFT)) =
    (∫ p, O false p ∂((ν.prod ν).prod MFT)) at h₁
  change (∫ p, highPhysicalMidpointKernel id q u V p ∂(ν.prod MFT)) =
    (∫ p, O true p ∂((ν.prod ν).prod MFT)) at h₂
  have hcancel : (∫ p, O false p ∂((ν.prod ν).prod MFT)) - (∫ p, O true p ∂((ν.prod ν).prod MFT)) =
      (∫ p, K false p ∂((ν.prod ν).prod MFT)) - (∫ p, K true p ∂((ν.prod ν).prod MFT)) := by
    rw [← integral_sub hO₁ hO₂, ← integral_sub (hK false) (hK true)]
    apply integral_congr_ae
    exact .of_forall fun p ↦ by
      simp only [K, e, sh, highCrossCompositionError, highPhysicalMidpointKernel,
        Bool.false_eq_true, ite_false, ite_true, sub_mul]
      ring
  have he := congrArg Complex.im hcancel
  rw [← h₁, ← h₂, ← hconj, Complex.sub_im, Complex.conj_im] at he
  change (graphJoinMidpointPairing ν q V u).im - (-(graphJoinMidpointPairing ν q V u).im) = _ at he
  have hbound (r : Bool) := norm_integral_high_physical_midpoint_le
    (measurable_fst.add measurable_snd) (hm r) hW (hb r) hum hum hu hu
  rw [sub_neg_eq_add, ← two_mul] at he
  rw [he]
  calc
    _ ≤ ‖(∫ p, K false p ∂((ν.prod ν).prod MFT)) - (∫ p, K true p ∂((ν.prod ν).prod MFT))‖ :=
      Complex.abs_im_le_norm _
    _ ≤ _ := (norm_sub_le _ _).trans ((add_le_add (hbound false) (hbound true)).trans_eq (by
      rw [show (∫ z, W z ∂(ν.prod ν)) = c * logBandRapidMoment from integral_const_mul _ _]
      dsimp only [c]
      ring))

/-- The sum of the signed modes is the physical displacement. Its spacetime
Fourier norm is controlled by the adjoint bracket alone, without a velocity
or residual estimate. -/
theorem exists_graph_join_logBand_displacement_bound {A : ℝ} (hA : 0 ≤ A) :
    ∃ C ≥ (0 : ℝ), ∀ (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space)
      (w : ScalarCoordinates 3 → ℂ) (h δ : ℝ),
      (∀ i j, Measurable (b i j)) →
      (∀ t z ξ, ‖graphJoinMetricSignedAmplitude (fun i j x ↦ b i j (t, x)) false z ξ‖ ≤
        A * japaneseBracket ξ) →
      ContDiff ℝ ∞ w → HasCompactSupport w →
      let u := graphJoinPhysicalMixedMode b B w h δ true + graphJoinPhysicalMixedMode b B w h δ false
      Measurable u ∧ MemLp u 2 MFT ∧ lpNorm u 2 MFT ≤ C * adjointBracketNorm w := by
  let W (z : Space) := A * (2 * japaneseBracket z)
  let C := ∫ z, W z ∂ν
  have hC : 0 ≤ C := integral_nonneg fun z ↦ mul_nonneg hA (by positivity [japaneseBracket_pos z])
  refine ⟨C, hC, ?_⟩
  intro b B w h δ hb hbA hw hwc u
  let g := physicalCarrierAngularProfile w
  let H := carrierScale h δ
  let χ (r : ℝ) := Real.smoothTransition (r - 1)
  let v (p : FT) := carrierP χ (H p.1) p.2 • g p
  let a (t : ℝ) := graphJoinMetricSignedAmplitude (fun i j x ↦ b i j (t, x)) false
  have hHm : Measurable H :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _).measurable
  have hχm : Measurable (fun p : FT ↦ carrierP χ (H p.1) p.2) :=
    Real.smoothTransition.continuous.measurable.comp (((hHm.comp measurable_fst).mul
      ((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd)).sub_const _)
  have hgm : Measurable g := ((measurable_scalarSpatialFourier hw.continuous).comp
    adjointAngularCoordinates.symm.measurable).const_smul _
  have hvm : Measurable v := hχm.smul hgm
  have hJm : Measurable (fun p : FT ↦ japaneseBracket p.2) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
  have hνv : (volume : Measure FT) = MFT := Measure.volume_eq_prod ℝ Space
  have hg := physicalCarrierAngularProfile_weight w (fun _ x ↦ japaneseBracket x)
  simp only [japaneseBracket_adjointAngularFrequency, hνv] at hg
  have hpl := scalarBracketFrequency_plancherel hw hwc
  have hnorm : lpNorm (fun p : FT ↦ scalarBracketFrequency p.2 • scalarSpatialFourier w p) 2 MFT =
      adjointBracketNorm w := by
    rw [← hνv, ← scalarL2Norm_eq_lpNorm hpl.1.aestronglyMeasurable]
    rfl
  have hcut := memLp_and_lpNorm_le_of_bound (C := 1) (μ := MFT)
    (hJm.smul hvm).aestronglyMeasurable (hg.1.mpr (hνv ▸ hpl.1)) zero_le_one
    (fun p ↦ by
      change ‖japaneseBracket p.2 • (carrierP χ (H p.1) p.2 • g p)‖ ≤
        1 * ‖japaneseBracket p.2 • g p‖
      rw [smul_comm (japaneseBracket p.2), norm_smul]
      change ‖Real.smoothTransition _‖ * _ ≤ _
      rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (norm_nonneg _))
  change MemLp (fun p : FT ↦ japaneseBracket p.2 • v p) 2 MFT ∧
    lpNorm (fun p : FT ↦ japaneseBracket p.2 • v p) 2 MFT ≤
      1 * lpNorm (fun p : FT ↦ japaneseBracket p.2 • g p) 2 MFT at hcut
  have hv : spatialFourierWeight 1 v = fun p : FT ↦ japaneseBracket p.2 • v p := by
    funext p
    rw [spatialFourierWeight, Real.rpow_one]
  have ham := measurable_graph_join_metric_signed_amplitude_family
    (fun t i j x ↦ b i j (t, x)) hb false
  have hW : Integrable W ν := graph_join_integrable_const_shift_bracket A hA
  have hh := memLp_timeWeylShiftIntegral (τ := volume) (C := C) 1 1 ham hvm
    (.of_forall fun t ↦ .of_forall fun z ξ ↦ by simpa only [Real.rpow_one] using hbA t z ξ)
    (by simpa only [sub_self, abs_zero, abs_one, zero_add, Real.rpow_one] using hW) hC
    (by simp only [sub_self, abs_zero, abs_one, zero_add, Real.rpow_one, C, W, le_refl])
    (hv.symm ▸ hcut.1)
  have heu : u = fun p : FT ↦ weylFourierOp ν (a p.1) (fun x ↦ v (p.1, x)) p.2 := by
    funext p
    simp only [u, Pi.add_apply, graphJoinPhysicalMixedMode, ite_true, Bool.false_eq_true,
      ite_false, highSignPlus, highSignMinus, positiveFrequencyState, smul_eq_mul]
    ring
  have hFourier : spatialFourierWeight (1 - 1) (timeWeylShiftIntegral ν
      (fun p : ℝ × Space × Space ↦ a p.1 p.2.1 p.2.2) v) = u := by
    rw [sub_self, spatialFourierWeight_zero, heu]
    rfl
  rw [hFourier, hv] at hh
  refine ⟨heu ▸ measurable_positive_joint_weyl ham hvm, hh.1, hh.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left ((by simpa only [one_mul, Pi.smul_apply] using hcut.2 :
    lpNorm (fun p : FT ↦ japaneseBracket p.2 • v p) 2 MFT ≤
      lpNorm (fun p : FT ↦ japaneseBracket p.2 • g p) 2 MFT).trans (hg.2.trans_le hnorm.le)) hC

/-- The actual rapid reciprocal term in the difference of the physical signed
laws, at a positive logarithmic threshold. This estimate is quadratic because
it bounds the current pairing, rather than a norm of the second-order residual. -/
theorem exists_abs_graph_join_physical_logBand_rapid_le
    {A R S : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    ∃ C ≥ (0 : ℝ), ∀ (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space)
      (w : ScalarCoordinates 3 → ℂ) {h : ℝ} (_hh : 0 < h) (δ : ℝ) (V : ℝ → ℝ),
      ContDiff ℝ ∞ w → HasCompactSupport w → Measurable V →
      (∀ i j, Measurable (b i j)) →
      (∀ t z ξ, ‖graphJoinMetricSignedAmplitude (fun i j x ↦ b i j (t, x)) false z ξ‖ ≤
        A * japaneseBracket ξ) →
      ∀ {s : Set ℝ}, MeasurableSet s → ∀ {N D : ℝ}, 1 ≤ N → 0 ≤ D →
      (∀ t ∈ s, (carrierScale h δ t ^ 2)⁻¹ ≤ D) →
      ∀ {q : ℝ → Space → Space → ℂ},
      (∀ t ∉ s, q t = 0) →
      (∀ t z ξ, carrierScale h δ t * japaneseBracket ξ < N → q t z ξ = 0) →
      Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2) →
      (∀ t z ξ, conj (q t (-z) ξ) = q t z ξ) →
      ∀ (hq : ∀ t, WeylAmplitudeBounds (q t) 0),
      (∀ t, (hq t).C₀ ≤ R ∧ (hq t).C₁ ≤ R) →
      let p (t : ℝ) (z ξ : Space) := ((V t / 2 : ℝ) : ℂ) *
        graphJoinMetricSignedAmplitude (fun i j x ↦ b i j (t, x)) true z ξ
      ∀ (hp : ∀ t, WeylAmplitudeBounds (p t) (-1)),
      (∀ t, (hp t).C₀ ≤ S ∧ (hp t).C₁ ≤ S) →
      let u := graphJoinPhysicalMixedMode b B w h δ true + graphJoinPhysicalMixedMode b B w h δ false
      let F (x : FT) := weylFourierOp ν
        (graphJoinRapidReciprocalAmplitude (fun i j y ↦ b i j (x.1, y)) (carrierScale h δ x.1) (V x.1))
        (fun ξ ↦ u (x.1, ξ)) x.2
      |2 * (graphJoinMidpointPairing ν q F u).im| ≤ C / N * adjointBracketNorm w ^ 2 := by
  obtain ⟨E, hE, hdisp⟩ := exists_graph_join_logBand_displacement_bound hA
  have hM : 0 ≤ logBandRapidMoment := integral_nonneg fun z ↦ pow_nonneg
    (mul_nonneg (graphSignedShiftSize_nonneg z.1) (graphSignedShiftSize_nonneg z.2)) _
  refine ⟨4 * R * S * logBandRapidMoment * E ^ 2, by positivity, ?_⟩
  intro b B w h hh δ V hw hwc hVm hb hbA s hs N D hN hD hHD q hqs hband hqm hqr hq hqB
    p hp hpB u F
  obtain ⟨hum, hu, huB⟩ := hdisp b B w h δ hb hbA hw hwc
  have hH (t : ℝ) : 0 < carrierScale h δ t := mul_pos hh (Real.exp_pos _)
  have hHm : Measurable (carrierScale h δ) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _).measurable
  have hpm : Measurable (fun x : ℝ × Space × Space ↦ p x.1 x.2.1 x.2.2) :=
    (((hVm.div_const 2).comp measurable_fst).complex_ofReal).mul
      (measurable_graph_join_metric_signed_amplitude_family (fun t i j x ↦ b i j (t, x)) hb true)
  have hpr (t z ξ) : conj (p t (-z) ξ) = p t z ξ := by
    have hr := graph_join_real_symbol_hermitian
      (fun ξ ↦ (graphMetricExteriorRoot ((2 * Real.pi : ℝ)⁻¹ • ξ))⁻¹)
      (fun y ξ ↦ (graphMetricRoot (fun i j x ↦ b i j (t, x)) y ((2 * Real.pi : ℝ)⁻¹ • ξ))⁻¹ -
        (graphMetricExteriorRoot ((2 * Real.pi : ℝ)⁻¹ • ξ))⁻¹) z ξ
    simpa only [p, map_mul, Complex.conj_ofReal, graphJoinMetricSignedAmplitude, ite_true,
      Complex.ofReal_sub, Complex.ofReal_inv] using congrArg (fun c : ℂ ↦ ((V t / 2 : ℝ) : ℂ) * c) hr
  have hF (t : ℝ) : (carrierScale h δ t ^ 2)⁻¹ • p t =
      graphJoinRapidReciprocalAmplitude (fun i j x ↦ b i j (t, x)) (carrierScale h δ t) (V t) := by
    funext z ξ
    simp only [p, Pi.smul_apply, Complex.real_smul, graphJoinRapidReciprocalAmplitude, ← mul_assoc,
      ← Complex.ofReal_mul]
    congr 2
    ring
  have hn : 0 < N := zero_lt_one.trans_le hN
  have hr := abs_graph_join_logBand_rapid_difference_le hs hH hHm hq hp hR hS hn hD
    hqB hpB hqs hHD hband hqm hpm hqr hpr hum hu
  dsimp only at hr
  simp only [hF] at hr
  refine hr.trans ?_
  calc
    _ ≤ (4 * R * S * logBandRapidMoment) / N ^ 2 * (E * adjointBracketNorm w) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg huB _) (by positivity)
    _ ≤ (4 * R * S * logBandRapidMoment) / N * (E * adjointBracketNorm w) ^ 2 := by
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hn ?_) (sq_nonneg _)
      simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hN hn.le
    _ = _ := by ring

/-- At the scalar level a spatial kernel cutoff commutes exactly with the
purely temporal potential. In particular the full potential need not be
replaced by an approximation when expanding the physical commutator. -/
theorem physicalLevelKernelTest_potential_commutator_add_temporal
    {k : (FT × Space) → ℝ} {w W : FT → ℝ} {v : ℝ → ℝ}
    (hk : Continuous k) (hw : Continuous w) (hwc : HasCompactSupport w)
    (hW : Continuous W) (hv : Continuous v) (z : FT) :
    let V : FT → ℝ := fun p ↦ W p + v p.1
    V z * physicalLevelKernelTest k w z - physicalLevelKernelTest k (V * w) z =
      W z * physicalLevelKernelTest k w z - physicalLevelKernelTest k (W * w) z := by
  intro V
  have hV : Continuous V := hW.add (hv.comp continuous_fst)
  rw [physicalLevelKernelTest_potential_commutator hk hw hwc hV,
    physicalLevelKernelTest_potential_commutator hk hw hwc hW]
  apply integral_congr_ae
  exact .of_forall fun y ↦ by
    dsimp only [V]
    rw [add_sub_add_right_eq_sub]

/-- The commutator of the actual shifted level operator with a spatial
cutoff kernel is invariant under adding a purely temporal rapid potential.
The spatial dependence of `W` is unrestricted and is retained on both sides. -/
theorem physicalLevelOperator_kernel_commutator_add_temporal
    {B : Fin 3 → FT → ℝ} {g : Fin 3 → Fin 3 → FT → ℝ} {k : FT × Space → ℝ}
    {w W : FT → ℝ} {v : ℝ → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hk : ContDiff ℝ ∞ k) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hW : ContDiff ℝ ∞ W) (hv : ContDiff ℝ ∞ v) (b a : ℝ) (x : Space) :
    let V : FT → ℝ := fun z ↦ W z + v z.1
    let K := physicalLevelKernelTest k
    let P := physicalLevelOperator B g V b
    let P₀ := physicalLevelOperator B g W b
    P (K w) (a, x) - K (P w) (a, x) = P₀ (K w) (a, x) - K (P₀ w) (a, x) := by
  intro V K P P₀
  have hV : ContDiff ℝ ∞ V := hW.add (hv.comp contDiff_fst)
  change physicalLevelOperator B g V b (K w) (a, x) - K (physicalLevelOperator B g V b w) (a, x) =
    physicalLevelOperator B g W b (K w) (a, x) - K (physicalLevelOperator B g W b w) (a, x)
  rw [show K = physicalLevelKernelTest k from rfl,
    physicalLevelOperator_kernel_commutator_expand hB hg hV hw hwc hk,
    physicalLevelOperator_kernel_commutator_expand hB hg hW hw hwc hk]
  let d := fun i (f : FT → ℝ) z ↦ fderiv ℝ f z (0, levelGapSpatialDirection i)
  let c := fun z ↦ (∑ i, d i (B i) z) / 2 + b
  let W₀ := fun z ↦ physicalLevelTimeDerivative c z + (∑ i, B i z * d i c z) + (c z) ^ 2 + W z
  have hc : ContDiff ℝ ∞ c :=
    ((ContDiff.sum fun i _ ↦ gapDirectional_contDiff (hB i) _).div_const 2).add contDiff_const
  have hW₀ : ContDiff ℝ ∞ W₀ :=
    (((gapDirectional_contDiff hc _).add (ContDiff.sum fun i _ ↦
      (hB i).mul (gapDirectional_contDiff hc _))).add (hc.pow 2)).add hW
  let W₁ := fun z ↦ physicalLevelTimeDerivative c z + (∑ i, B i z * d i c z) + (c z) ^ 2 + V z
  have he : W₁ = fun z ↦ W₀ z + v z.1 := by
    funext z
    simp only [W₁, W₀, V, add_assoc]
  have hpot := physicalLevelKernelTest_potential_commutator_add_temporal
    hk.continuous hw.continuous hwc hW₀.continuous hv.continuous (a, x)
  change _ + (W₁ (a, x) * K w (a, x) - K (W₁ * w) (a, x)) =
    _ + (W₀ (a, x) * K w (a, x) - K (W₀ * w) (a, x))
  rw [he]
  exact congrArg (_ + ·) hpot

/-- Radial band edges do not contribute to the principal rapid bracket.
In a band whose lower edge is bounded below by its length, the bracket
costs at most the inverse length, regardless of the widths of the edges. -/
theorem abs_logBand_rapid_radial_bracket_le_inv_length
    {ι : Type*} (s : Finset ι) {k : Space × Space → ℝ} {weight : ι → ℝ → ℝ}
    {q : ι → Space × Space → ℝ} {p : Space × Space} {V L C : ℝ}
    (hk : DifferentiableAt ℝ k p) (hL : 1 ≤ L) (hLk : L ≤ k p)
    (hweight : ∀ i ∈ s, DifferentiableAt ℝ (weight i) (k p))
    (hq : ∀ i ∈ s, DifferentiableAt ℝ (q i) p)
    (hw : ∀ i ∈ s, 0 ≤ weight i (k p)) (hm : (∑ i ∈ s, weight i (k p)) ≤ 1)
    (hC : 0 ≤ C) (hQ : ∀ i ∈ s, |logBandRadialBracket k (q i) p| ≤ C) :
    |logBandRadialBracket (fun x ↦ V / k x) (fun x ↦ ∑ i ∈ s, weight i (k x) * q i x) p| ≤
      C * |V| / L := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  refine (abs_logBandRadialBracket_sum_windows_le s hk hL₀ hLk hweight hq hw hm hC hQ).trans ?_
  exact div_le_div_of_nonneg_left (mul_nonneg hC (abs_nonneg _)) hL₀
    (by simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hL hL₀.le)

/-- The slow derivative on the logarithmic top cutoff, summed over the
active bands, costs one inverse band length. Narrow widths enter only in
the nonnegative partition weights. -/
theorem abs_sum_logBand_center_deriv_le {F φ : ℝ → ℝ} {n w Q : ℕ → ℝ}
    (s : Finset ℕ) {a H δ b D M k : ℝ}
    (ha : 0 < a) (hH : 0 < H) (hH₁ : H < 1) (hn : ∀ j ∈ s, 0 ≤ n j)
    (hb : 0 ≤ b) (hD : 0 ≤ D) (hM : 0 ≤ M) (hQ : ∀ j ∈ s, |Q j| ≤ M)
    (hφ₀ : ∀ u ≥ b, φ u = 0) (hφ' : ∀ u, |deriv φ u| ≤ D)
    (hF₀ : ∀ u, 0 ≤ F u) (hF₁ : ∀ u, F u ≤ 1)
    (hl : ∀ u ≤ -1, F u = 0) (hr : ∀ u ≥ 1, F u = 1)
    (hw : ∀ j, 0 < w j) (horder : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1)) :
    let N := Real.log (1 / H) / a
    |∑ j ∈ s, deriv φ (n j / N) * (-(n j * (δ / a)) / N ^ 2) *
      (logBandWeight F n w j k * Q j)| ≤ D * (b * |δ / a|) / N * M := by
  intro N
  have hN : 0 < N := div_pos (Real.log_pos ((lt_div_iff₀ hH).2 (by simpa))) ha
  let C := D * (b * |δ / a|) / N
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hp (j : ℕ) : 0 ≤ logBandWeight F n w j k := by
    unfold logBandWeight
    by_cases hj : n j + w j ≤ k
    · rw [hr _ ((le_div_iff₀ (hw j)).2 (by linarith only [hj]))]
      exact sub_nonneg.mpr (hF₁ _)
    · rw [hl _ ((div_le_iff₀ (hw (j + 1))).2 (by linarith only [horder j, lt_of_not_ge hj])), sub_zero]
      exact hF₀ _
  calc
    _ ≤ ∑ j ∈ s, |deriv φ (n j / N) * (-(n j * (δ / a)) / N ^ 2) *
        (logBandWeight F n w j k * Q j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, (C * M) * logBandWeight F n w j k := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [abs_mul, abs_mul (logBandWeight F n w j k), abs_of_nonneg (hp j),
        mul_comm (logBandWeight F n w j k), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (abs_logBand_center_deriv_le ha hH hH₁ (hn j hj) hb hD hφ₀ hφ')
          (hQ j hj) (abs_nonneg _) hC) (hp j)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (mul_nonneg hC hM)
        (sum_logBandWeight_le_one s hF₀ hF₁ hl hr hw horder)

private theorem log_mul_rpow_le {h α : ℝ} (hh : 0 < h) (hα : 0 < α) :
    Real.log (1 / h) * h ^ α ≤ α⁻¹ := by
  have hp := Real.rpow_pos_of_pos hh α
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv, Real.log_rpow hh] at hi
  have hh' := mul_le_mul_of_nonneg_right hi hp.le
  rw [sub_mul, inv_mul_cancel₀ hp.ne', one_mul] at hh'
  apply (mul_le_mul_iff_right₀ hα).mp
  rw [mul_inv_cancel₀ hα.ne', one_div, Real.log_inv]
  calc
    _ = (-(α * Real.log h)) * h ^ α := by ring
    _ ≤ 1 - h ^ α := hh'
    _ ≤ 1 := sub_le_self _ hp.le

/-- A retained physical drift remainder with the spatial calculus power gain
of the logarithmic bands has an inverse-log bound in the integrated current. -/
theorem norm_integral_logBand_drift_remainder_le_inv_log
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {τ : Measure ℝ} {u : ℝ → E} {D : ℝ → E →L[ℂ] E} {H : ℝ → ℝ} {h C : ℝ}
    (hC : 0 ≤ C) (hh : 0 < h) (hh₁ : h < 1)
    (hH : ∀ᵐ t ∂τ, 0 < H t ∧ H t ≤ h)
    (hD : ∀ᵐ t ∂τ, ‖D t‖ ≤ C * H t ^ (1 - 2 / 100 : ℝ))
    (hu : Integrable (fun t ↦ ‖u t‖ ^ 2) τ)
    (hm : AEStronglyMeasurable (fun t ↦ (⟪u t, D t (u t)⟫_ℂ).re) τ) :
    ‖∫ t, (⟪u t, D t (u t)⟫_ℂ).re ∂τ‖ ≤
      (C * (1 - 2 / 100 : ℝ)⁻¹) / Real.log (1 / h) * ∫ t, ‖u t‖ ^ 2 ∂τ := by
  have hlog : 0 < Real.log (1 / h) := Real.log_pos ((lt_div_iff₀ hh).2 (by simpa))
  have hp : h ^ (1 - 2 / 100 : ℝ) ≤ (1 - 2 / 100 : ℝ)⁻¹ / Real.log (1 / h) :=
    (le_div_iff₀ hlog).2 (by
      rw [mul_comm]
      exact log_mul_rpow_le hh (by norm_num))
  refine (norm_integral_logBand_weighted_drift_le hC hH hD hu hm).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC)
    (integral_nonneg fun _ ↦ sq_nonneg _)

end NLW
