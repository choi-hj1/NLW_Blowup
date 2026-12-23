module

public import NLW.Acoustic.GraphJoinSignedMixedSynthesis

import all NLW.Acoustic.GraphJoinSignedMixedDecay
import all NLW.Acoustic.GraphJoinSignedComposition
import all NLW.Acoustic.GraphJoinSignedWeakBalance
import all NLW.Scalar.PositiveMetricProduct
import all NLW.Scalar.LowCarrierTransition
import all NLW.Scalar.CarrierResidualClosure

/-! # The physical forcing in the mixed signed balance -/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology NNReal ENNReal FourierTransform ComplexConjugate SchwartzMap RealInnerProductSpace

namespace NLW

local notation "FT" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "S" => 𝓢(Space, ℂ)
local notation "U" => unitaryAngularFourier

private theorem graph_join_metric_correction_fourier (b : Fin 3 → Fin 3 → S) (z : Space) :
    U (positiveMetricCorrectionCoefficient b) z =
      ∑ i : Fin 3, ∑ j : Fin 3, -(1 / 4 : ℂ) * (z i : ℂ) * (z j : ℂ) * U (b i j) z := by
  simp only [positiveMetricCorrectionCoefficient, metric_fourier_sum, metric_fourier_smul,
    fourier_metricCoordDeriv]
  congr 1
  funext i
  apply Finset.sum_congr rfl
  intro j _
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem measurable_graph_join_metric_correction_fourier
    (b : ℝ → Fin 3 → Fin 3 → S)
    (hb : ∀ i j, Measurable (fun w : FT ↦ U (b w.1 i j) w.2)) :
    Measurable (fun w : FT ↦ U (positiveMetricCorrectionCoefficient (b w.1)) w.2) := by
  simp_rw [graph_join_metric_correction_fourier]
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  let P (i : Fin 3) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i
  have h (i : Fin 3) : Measurable (fun w : FT ↦ (w.2 i : ℂ)) :=
    ((P i).continuous.measurable.comp measurable_snd).complex_ofReal
  exact (((h i).const_mul _).mul (h j)).mul (hb i j)

private theorem norm_graph_join_metric_correction_fourier
    (b : Fin 3 → Fin 3 → S) {D : ℝ} (_hD : 0 ≤ D) (z : Space)
    (hb : ∀ i j, ‖U (b i j) z‖ ≤ D * (J z ^ (12 : ℕ))⁻¹) :
    ‖U (positiveMetricCorrectionCoefficient b) z‖ ≤ (9 * D) * (J z ^ (10 : ℕ))⁻¹ := by
  rw [graph_join_metric_correction_fourier]
  have hJ := japaneseBracket_pos z
  have hz (i : Fin 3) : ‖(z i : ℂ)‖ ≤ J z := by
    rw [Complex.norm_real]
    exact (PiLp.norm_apply_le z i).trans (norm_le_japaneseBracket z)
  have hterm (i j : Fin 3) :
      ‖-(1 / 4 : ℂ) * (z i : ℂ) * (z j : ℂ) * U (b i j) z‖ ≤ D * (J z ^ (10 : ℕ))⁻¹ := by
    simp only [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
    calc
      _ ≤ 1 * J z * J z * (D * (J z ^ (12 : ℕ))⁻¹) :=
        mul_le_mul (mul_le_mul (mul_le_mul (by norm_num) (hz i) (norm_nonneg _) (by norm_num))
          (hz j) (norm_nonneg _) (by positivity)) (hb i j) (norm_nonneg _) (by positivity)
      _ = _ := by field_simp [hJ.ne']
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm i j)).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The symmetric elliptic composition error and its physical divergence
correction are jointly measurable and uniformly bounded by the unweighted
cutoff input. Two powers of shift frequency are paid out of the physical
metric's twelve spatial Fourier derivatives. -/
theorem memLp_graph_join_physical_metric_square_error
    (b : ℝ → Fin 3 → Fin 3 → S)
    (hb : ∀ i j, Measurable (fun w : FT ↦ U (b w.1 i j) w.2))
    {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hbD : ∀ t i j, ∀ᵐ z ∂(volume : Measure Space), ‖U (b t i j) z‖ ≤ D * (J z ^ (12 : ℕ))⁻¹)
    {q : ℝ → Space → Space → ℂ}
    (hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hq : ∀ t, WeylAmplitudeBounds (q t) 1)
    (hqE : ∀ t, (hq t).C₀ ≤ E ∧ (hq t).C₁ ≤ E ∧ (hq t).C₂ ≤ E)
    {u : FT → ℂ} (hum : Measurable u) (hu : MemLp u 2 MFT) :
    let ν := highSignedShiftMeasure
    let R (z : FT) := weylPairIntegral ν ν (weylSquareRemainderAmplitude (q z.1))
        (fun y ↦ u (z.1, y)) z.2 - positiveMetricFourierCorrection (b z.1) (fun y ↦ u (z.1, y)) z.2
    let C :=
      1 + Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹) *
          (∫ z : Space, (9 * D) * (J z ^ (10 : ℕ))⁻¹) +
        (E ^ 2 / 2) * (∫ z, (2 * J z) ^ (6 : ℕ) ∂ν) ^ 2
    Measurable R ∧ MemLp R 2 MFT ∧ lpNorm R 2 MFT ≤ C * lpNorm u 2 MFT := by
  intro ν R C
  have hW : Integrable (fun z : Space ↦ (9 * D) * (J z ^ (10 : ℕ))⁻¹) :=
    (graph_join_inv_bracket_pow_integrable (by decide : 4 ≤ 10)).const_mul _
  have hC : 0 ≤ C := by
    have hi : 0 ≤ ∫ z : Space, (9 * D) * (J z ^ (10 : ℕ))⁻¹ :=
      integral_nonneg (fun z ↦ mul_nonneg (by positivity)
        (inv_nonneg.mpr (pow_nonneg (japaneseBracket_pos z).le _)))
    dsimp only [C]
    positivity
  have hsq : Measurable (fun w : ℝ × (Space × Space) × Space ↦
      weylSquareRemainderAmplitude (q w.1) w.2.1 w.2.2) := by
    unfold weylSquareRemainderAmplitude weylComposeAmplitude
    let A := ℝ × (Space × Space) × Space
    have hm (f : A → ℝ × Space × Space) (hf : Measurable f) : Measurable
        (fun p ↦ q (f p).1 (f p).2.1 (f p).2.2) := hqm.comp hf
    exact (((hm (fun p ↦ (p.1, p.2.1.1, p.2.2 + (1 / 2 : ℝ) • p.2.1.2)) (by fun_prop)).mul
      (hm (fun p ↦ (p.1, p.2.1.2, p.2.2 - (1 / 2 : ℝ) • p.2.1.1)) (by fun_prop))).add
      ((hm (fun p ↦ (p.1, p.2.1.2, p.2.2 + (1 / 2 : ℝ) • p.2.1.1)) (by fun_prop)).mul
      (hm (fun p ↦ (p.1, p.2.1.1, p.2.2 - (1 / 2 : ℝ) • p.2.1.2)) (by fun_prop)))).div_const 2 |>.sub
      ((hm (fun p ↦ (p.1, p.2.1.1, p.2.2)) (by fun_prop)).mul
      (hm (fun p ↦ (p.1, p.2.1.2, p.2.2)) (by fun_prop)))
  have hcorr : Measurable (fun p : FT ↦ positiveMetricFourierCorrection (b p.1) (fun y ↦ u (p.1, y)) p.2) := by
    let g (w : FT × Space) := U (positiveMetricCorrectionCoefficient (b w.1.1)) w.2 *
      u (w.1.1, w.1.2 - w.2)
    have hg : Measurable g := ((measurable_graph_join_metric_correction_fourier b hb).comp
      (show Measurable (fun w : FT × Space ↦ (w.1.1, w.2)) by fun_prop)).mul
      (hum.comp (show Measurable (fun w : FT × Space ↦ (w.1.1, w.1.2 - w.2)) by fun_prop))
    exact (hg.stronglyMeasurable.integral_prod_right'.measurable.const_mul _).sub hum
  have hRm : Measurable R :=
    (measurable_graph_join_weyl_pair_action (μ := ν) (ν := ν)
      (a := fun t ↦ weylSquareRemainderAmplitude (q t)) hsq hum).sub hcorr
  refine ⟨hRm, memLp_metric_remainder_of_slice_bound hC hu hRm ?_⟩
  filter_upwards [(memLp_slice_two_and_lpNorm_eq_of_prod hum hu).1] with t ht
  have hdom : ∀ z, ‖U (positiveMetricCorrectionCoefficient (b t)) z‖ ≤ (9 * D) * (J z ^ (10 : ℕ))⁻¹ :=
    fun z ↦ norm_graph_join_metric_correction_fourier (b t) hD z
      (fun i j ↦ graph_join_velocity_metric_fourier_bound_everywhere (b t i j) (hbD t i j) z)
  have hc := integral_mono (U (positiveMetricCorrectionCoefficient (b t))).integrable.norm hW hdom
  have hq₀ := nonneg_of_le_bracket ((hq t).norm_le 0 0) (norm_nonneg _)
  have hq₁ := nonneg_of_le_bracket ((hq t).norm_fderiv_le 0 0) (norm_nonneg _)
  have hq₂ := nonneg_of_le_bracket ((hq t).norm_second_fderiv_le 0 0) (norm_nonneg (fderiv ℝ (fderiv ℝ (q t 0)) 0))
  obtain ⟨h₀, h₁, h₂⟩ := hqE t
  have hcoef : weylSquareRemainderConstant (hq t) ≤ E ^ 2 / 2 := by
    unfold weylSquareRemainderConstant
    calc
      _ ≤ (E * E + E * E) / 8 + E * E / 4 :=
        add_le_add (div_le_div_of_nonneg_right (add_le_add (mul_le_mul h₂ h₀ hq₀ hE)
          (mul_le_mul h₀ h₂ hq₂ hE)) (by norm_num))
          (div_le_div_of_nonneg_right (mul_le_mul h₁ h₁ hq₁ hE) (by norm_num))
      _ = _ := by ring
  have hbound : positiveMetricErrorConstant ν (b t) (hq t) ≤ C := by
    exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _)) _)
      (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))
  have h := memLp_positive_metric_remainder_of_measurable (b t) (hq t)
    graph_join_signedShift_weight_six (hum.comp measurable_prodMk_left) ht
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right hbound lpNorm_nonneg)⟩

private theorem measurable_graph_join_cutoff_drift
    {σ : Measure Space} [SFinite σ] {H χ : ℝ → ℝ} (hH : Measurable H) (hχ : Measurable χ) (δ : ℝ)
    {d : ℝ → Space → Space → ℂ}
    (hd : Measurable (fun p : ℝ × Space × Space ↦ d p.1 p.2.1 p.2.2))
    {u : FT → ℂ} (hu : Measurable u) :
    Measurable (fun p : FT ↦ positiveCutoffDrift σ (H p.1) δ χ (d p.1) (fun ξ ↦ u (p.1, ξ)) p.2) := by
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have hf : Measurable (fun p : FT ↦ H p.1 * J p.2) :=
    (hH.comp measurable_fst).mul (hJ.comp measurable_snd)
  have hT := ((((measurable_deriv χ).comp hf).mul (hf.const_mul (-δ))).complex_ofReal).mul hu
  let Z := FT × Space
  have ht : Measurable (fun p : Z ↦ H p.1.1) := hH.comp measurable_fst.fst
  have hx : Measurable (fun p : Z ↦ p.1.2 - p.2) := measurable_fst.snd.sub measurable_snd
  have hη : Measurable (fun p : Z ↦ (p.1.1, p.2, p.1.2 - (1 / 2 : ℝ) • p.2)) := by fun_prop
  have hχx := hχ.comp (ht.mul (hJ.comp hx))
  have hχy := hχ.comp (ht.mul (hJ.comp measurable_fst.snd))
  have hK : Measurable (fun p : Z ↦ highCutoffCommutatorKernel (H p.1.1) χ (fun _ ↦ 1)
      (d p.1.1) (fun ξ ↦ u (p.1.1, ξ)) p.1.2 p.2) := by
    simp only [highCutoffCommutatorKernel, carrierP, Complex.ofReal_one, one_mul]
    exact (((hd.comp hη).mul ((hχx.sub hχy).complex_ofReal)).mul (hu.comp (measurable_fst.fst.prodMk hx)))
  exact hT.add (hK.stronglyMeasurable.integral_prod_right'.measurable.const_mul Complex.I)

/-- The moving displacement cutoff error retains one full bracket on the
output. The input costs one bracket and the conjugated shift costs one
extra moment. The subsequent order-one dispersion therefore maps this
forcing to unweighted joint square integrability. -/
theorem memLp_graph_join_weighted_displacement_cutoff
    {H χ : ℝ → ℝ} (hHm : Measurable H) (hH₀ : ∀ t, 0 ≤ H t)
    {b A : ℝ} (hb : 0 ≤ b) (hA : 0 ≤ A) {L : ℝ≥0}
    (hχ : LipschitzWith L χ) (hplateau : ∀ t, b ≤ t → χ t = 1)
    {d : ℝ → Space → Space → ℂ}
    (hdm : Measurable (fun p : ℝ × Space × Space ↦ d p.1 p.2.1 p.2.2))
    (hdA : ∀ t z x, ‖d t z x‖ ≤ A * J x)
    {u : FT → ℂ} (hum : Measurable u)
    (hu : MemLp (fun p : FT ↦ J p.2 • u p) 2 MFT)
    (hH : ∀ᵐ t ∂(volume : Measure ℝ), H t ≤ 1 ∨ ∀ x, u (t, x) = 0)
    (δ : ℝ) :
    let ν := highSignedShiftMeasure
    let R (p : FT) := positiveCutoffDrift ν (H p.1) δ χ (d p.1) (fun x ↦ u (p.1, x)) p.2
    let C := (L : ℝ) * |δ| * b + 4 * A * ((L : ℝ) * (2 + b) * Real.sqrt 2) * (∫ z, J z ^ (4 : ℕ) ∂ν)
    Measurable R ∧ MemLp (fun p : FT ↦ J p.2 • R p) 2 MFT ∧
      lpNorm (fun p : FT ↦ J p.2 • R p) 2 MFT ≤ C * lpNorm (fun p : FT ↦ J p.2 • u p) 2 MFT := by
  intro ν R C
  let ψ (t : ℝ) := 1 - χ t
  let Cχ := (L : ℝ) * (2 + b) * Real.sqrt 2
  let W (z : Space) := (4 * A * Cχ) * J z ^ (4 : ℕ)
  have hψ := low_lipschitz_complement hχ
  have hψ₀ (t : ℝ) (ht : b ≤ t) : ψ t = 0 := by simp only [ψ, hplateau t ht, sub_self]
  have hCχ : 0 ≤ Cχ := by dsimp only [Cχ]; positivity
  have hW (z : Space) : 0 ≤ W z := by dsimp only [W]; positivity [japaneseBracket_pos z]
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have hWm : Measurable W := (hJ.pow_const 4).const_mul _
  have hWi : Integrable W ν := by
    refine (graph_join_signedShift_weight_six.const_mul (4 * A * Cχ)).mono' hWm.aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hW z)]
    refine mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ (one_le_japaneseBracket z) (by decide : 4 ≤ 6)).trans ?_) (by positivity)
    exact pow_le_pow_left₀ (japaneseBracket_pos z).le (le_mul_of_one_le_left (japaneseBracket_pos z).le (by norm_num)) _
  have hT : 0 ≤ (L : ℝ) * |δ| * b := by positivity
  have hInt : 0 ≤ ∫ z, W z ∂ν := integral_nonneg (fun z ↦ hW z)
  have hC : 0 ≤ C := by
    have he : C = (L : ℝ) * |δ| * b + ∫ z, W z ∂ν := by
      simp only [W, Cχ, integral_const_mul, C]
    rw [he]
    exact add_nonneg hT hInt
  have hRm : Measurable R := measurable_graph_join_cutoff_drift hHm hχ.continuous.measurable δ hdm hum
  have hUm := (hJ.comp (measurable_snd : Measurable (Prod.snd : FT → Space))).smul hum
  refine ⟨hRm, memLp_metric_remainder_of_slice_bound hC hu ((hJ.comp measurable_snd).smul hRm) ?_⟩
  filter_upwards [(memLp_slice_two_and_lpNorm_eq_of_prod hUm hu).1, hH] with t ht hsmall
  rcases hsmall with hsmall | hzero
  · let v (x : Space) := u (t, x)
    let g (x : Space) := J x • v x
    let F (x z : Space) := J x • highCutoffCommutatorKernel (H t) ψ (fun _ ↦ 1) (d t) v x z
    have hvm : Measurable v := hum.comp measurable_prodMk_left
    have hgm : Measurable g := hJ.smul hvm
    have hFm : Measurable (Function.uncurry F) := (hJ.comp measurable_fst).smul
      (measurable_lowCarrierKernel hψ.continuous.measurable (hdm.comp (measurable_const.prodMk measurable_id)) hvm)
    have hdom (x z : Space) : ‖F x z‖ ≤ W z * ‖g (x - z)‖ := by
      have hdom₀ := lowCarrier_weighted_kernel_le (n := 0) (m := 2)
        (A := A) (q := d t) (v := v) (w := fun _ ↦ 1) (e := fun _ ↦ 1) hA
        (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
        (fun a η ↦ by simpa only [zero_add, pow_one] using hdA t a η)
        (fun x z ↦ by simpa only [one_mul, mul_one, Cχ] using
          (low_carrier_increment_weighted_le (hH₀ t) hsmall hb hψ hψ₀ x z).1) x z
      simp only [one_smul, Nat.zero_add, pow_one, pow_zero, one_mul] at hdom₀
      have hJx : J x ≤ (2 * J z) * J (x - z) := by
        have hx : x = (x - z) + z := by abel
        nth_rw 1 [hx]
        exact (japaneseBracket_add_le_mul _ _).trans_eq (by ring)
      rw [norm_smul, Real.norm_of_nonneg (japaneseBracket_pos x).le, show g (x - z) = J (x - z) • v (x - z) from rfl,
        norm_smul, Real.norm_of_nonneg (japaneseBracket_pos (x - z)).le]
      exact (mul_le_mul hJx hdom₀ (norm_nonneg _) (by positivity [japaneseBracket_pos z, japaneseBracket_pos (x - z)])).trans_eq
        (by dsimp only [W]; ring)
    obtain ⟨_, hF, hFn⟩ := memLp_integral_of_norm_le_parametric_shift
      (s := id) measurable_id hFm hWm hWi hW hgm ht hdom
    let T (x : Space) := (((deriv χ (H t * J x) * (-δ * (H t * J x))) : ℝ) : ℂ) * g x
    have hTm : Measurable T :=
      (((measurable_deriv χ).comp (hJ.const_mul (H t))).mul ((hJ.const_mul (H t)).const_mul (-δ)))
        |>.complex_ofReal |>.mul hgm
    have hTb (x : Space) : ‖T x‖ ≤ ((L : ℝ) * |δ| * b) * ‖g x‖ := by
      let a := H t * J x
      have ha : 0 ≤ a := mul_nonneg (hH₀ t) (japaneseBracket_pos x).le
      by_cases hba : b < a
      · have h0 : deriv χ a = 0 :=
          ((hasDerivAt_const a (1 : ℝ)).congr_of_eventuallyEq
            (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi b, Ioi_mem_nhds hba, fun y hy ↦ hplateau y (le_of_lt hy)⟩)).deriv
        change ‖(((deriv χ a * (-δ * a) : ℝ) : ℂ)) * g x‖ ≤ _
        rw [h0, zero_mul, Complex.ofReal_zero, zero_mul, norm_zero]
        exact mul_nonneg hT (norm_nonneg _)
      · have hde : |deriv χ a| ≤ (L : ℝ) := by
          simpa only [Real.norm_eq_abs] using (norm_deriv_le_of_lipschitz (x₀ := a) hχ)
        change ‖(((deriv χ a * (-δ * a) : ℝ) : ℂ)) * g x‖ ≤ _
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg ha]
        rw [← mul_assoc |deriv χ a|]
        exact mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_right hde (abs_nonneg _)) (not_lt.mp hba) ha (by positivity)) (norm_nonneg _)
    have hs (x : Space) : ‖T x‖ ≤ ‖(((L : ℝ) * |δ| * b) • g) x‖ := by
      simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hT] using hTb x
    have hscaled := ht.const_smul ((L : ℝ) * |δ| * b)
    have hT₂ : MemLp T 2 volume ∧ lpNorm T 2 volume ≤ ((L : ℝ) * |δ| * b) * lpNorm g 2 volume := by
      refine ⟨hscaled.mono hTm.aestronglyMeasurable (.of_forall hs), ?_⟩
      have h := lpNorm_mono_real hscaled.norm hs
      rwa [lpNorm_norm hscaled.aestronglyMeasurable, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hT] at h
    have he : (fun x : Space ↦ J x • R (t, x)) =
        T + (-Complex.I) • (fun x ↦ ∫ z, F x z ∂ν) := by
      funext x
      change J x • (↑(deriv χ (H t * J x) * (-δ * (H t * J x))) * v x +
        Complex.I * lowCarrierCommutator ν (H t) χ (d t) v x) = _
      rw [lowCarrierCommutator_eq_neg_complement]
      simp only [T, F, ψ, g, Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul, integral_const_mul]
      ring
    rw [he]
    have hIF := hF.const_smul (-Complex.I)
    refine ⟨hT₂.1.add hIF, (lpNorm_add_le hT₂.1 (by norm_num)).trans ?_⟩
    rw [lpNorm_const_smul, coe_nnNorm, norm_neg, Complex.norm_I, one_mul]
    refine (add_le_add hT₂.2 hFn).trans_eq ?_
    rw [← add_mul, integral_const_mul]
  · have he : (fun x : Space ↦ J x • R (t, x)) = 0 := by
      funext x
      simp only [R, positiveCutoffDrift, positiveVelocityCommutator, highCutoffCommutatorKernel,
        hzero, mul_zero, integral_zero, add_zero, smul_zero, Pi.zero_apply]
    rw [he, lpNorm_zero]
    exact ⟨MemLp.zero, mul_nonneg hC lpNorm_nonneg⟩

private def UniformMixedL2 (u : ℕ → FT → ℂ) : Prop :=
  ∃ C ≥ (0 : ℝ), ∀ n, Measurable (u n) ∧ MemLp (u n) 2 MFT ∧ lpNorm (u n) 2 MFT ≤ C

private theorem UniformMixedL2.add {u v : ℕ → FT → ℂ}
    (hu : UniformMixedL2 u) (hv : UniformMixedL2 v) : UniformMixedL2 (fun n ↦ u n + v n) := by
  obtain ⟨C, hC, hu⟩ := hu
  obtain ⟨D, hD, hv⟩ := hv
  refine ⟨C + D, add_nonneg hC hD, fun n ↦ ⟨(hu n).1.add (hv n).1, (hu n).2.1.add (hv n).2.1, ?_⟩⟩
  exact (lpNorm_add_le (hu n).2.1 (by norm_num)).trans (add_le_add (hu n).2.2 (hv n).2.2)

private theorem UniformMixedL2.smul {u : ℕ → FT → ℂ} (hu : UniformMixedL2 u)
    {a : ℕ → ℂ} {A : ℝ} (hA : 0 ≤ A) (ha : ∀ n, ‖a n‖ ≤ A) :
    UniformMixedL2 (fun n ↦ a n • u n) := by
  obtain ⟨C, hC, hu⟩ := hu
  refine ⟨A * C, mul_nonneg hA hC, fun n ↦ ⟨(hu n).1.const_smul _, (hu n).2.1.const_smul _, ?_⟩⟩
  rw [lpNorm_const_smul, coe_nnNorm]
  exact mul_le_mul (ha n) (hu n).2.2 lpNorm_nonneg hA

private theorem UniformMixedL2.neg {u : ℕ → FT → ℂ} (hu : UniformMixedL2 u) :
    UniformMixedL2 (fun n ↦ -u n) := by
  obtain ⟨C, hC, hu⟩ := hu
  exact ⟨C, hC, fun n ↦ ⟨(hu n).1.neg, (hu n).2.1.neg, by simpa only [lpNorm_neg] using (hu n).2.2⟩⟩

private theorem UniformMixedL2.sub {u v : ℕ → FT → ℂ}
    (hu : UniformMixedL2 u) (hv : UniformMixedL2 v) :
    UniformMixedL2 (fun n ↦ u n - v n) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

private theorem UniformMixedL2.sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → FT → ℂ)
    (hf : ∀ i ∈ s, UniformMixedL2 (f i)) : UniformMixedL2 (fun n ↦ ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, le_rfl, fun n ↦ ?_⟩
    simp only [Finset.sum_empty, lpNorm_zero, le_refl, and_true]
    exact ⟨measurable_const, MemLp.zero⟩
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (hf i (Finset.mem_insert_self ..)).add
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

private theorem uniform_mixed_weyl {u : ℕ → FT → ℂ}
    {q : ℕ → ℝ → Space → Space → ℂ} {j : ℝ} {A : ℝ}
    (hqm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2))
    (hA : 0 ≤ A) (hb : ∀ n t z ξ, ‖q n t z ξ‖ ≤ A * J ξ ^ j)
    (hM : Integrable (fun z : Space ↦ (2 * J z) ^ |j|) highSignedShiftMeasure)
    (hum : ∀ n, Measurable (u n))
    (hu : UniformMixedL2 (fun n ↦ spatialFourierWeight j (u n))) :
    UniformMixedL2 (fun n (p : FT) ↦ weylFourierOp highSignedShiftMeasure (q n p.1) (fun y ↦ u n (p.1, y)) p.2) := by
  obtain ⟨B, hB, hu⟩ := hu
  let C := ∫ z : Space, A * (2 * J z) ^ |j| ∂highSignedShiftMeasure
  have hC : 0 ≤ C := integral_nonneg fun z ↦ mul_nonneg hA (Real.rpow_nonneg (by positivity [japaneseBracket_pos z]) _)
  refine ⟨C * B, mul_nonneg hC hB, fun n ↦ ⟨measurable_positive_joint_weyl (hqm n) (hum n), ?_⟩⟩
  have he : (fun p : FT ↦ weylFourierOp highSignedShiftMeasure (q n p.1) (fun y ↦ u n (p.1, y)) p.2) =
      spatialFourierWeight (j - j) (timeWeylShiftIntegral highSignedShiftMeasure
        (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2) (u n)) := by
    funext p
    rw [sub_self, spatialFourierWeight_zero]
    rfl
  dsimp only
  rw [he]
  have h := memLp_timeWeylShiftIntegral (ν := highSignedShiftMeasure) (τ := volume) (C := C)
    j j (hqm n) (hum n) (.of_forall fun t ↦ .of_forall (hb n t))
    (by simpa only [sub_self, abs_zero, zero_add] using hM.const_mul A)
    hC (by simp only [sub_self, abs_zero, zero_add, C, le_refl]) (hu n).2.1
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left (hu n).2.2 hC)⟩

private theorem forcing_shift_moment {k : ℕ} (hk : k ≤ 6) :
    Integrable (fun z : Space ↦ J z ^ k) highSignedShiftMeasure := by
  refine graph_join_signedShift_weight_six.mono'
    ((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.pow_const k).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos z).le _)]
  exact (pow_le_pow_right₀ (one_le_japaneseBracket z) hk).trans
    (pow_le_pow_left₀ (japaneseBracket_pos z).le (le_mul_of_one_le_left (japaneseBracket_pos z).le (by norm_num)) _)

private theorem UniformMixedL2.cutoff {w : ℕ → FT → ℂ} (hw : UniformMixedL2 w)
    {H : ℕ → ℝ → ℝ} (hH : ∀ n, Measurable (H n)) :
    UniformMixedL2 (fun n (p : FT) ↦ carrierP (fun a ↦ Real.smoothTransition (a - 1))
      (H n p.1) p.2 • w n p) := by
  obtain ⟨C, hC, hw⟩ := hw
  have hm (n : ℕ) : Measurable (fun p : FT ↦ Real.smoothTransition (H n p.1 * J p.2 - 1)) :=
    Real.smoothTransition.continuous.measurable.comp
      (((hH n).comp measurable_fst).mul
        ((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd) |>.sub_const 1)
  refine ⟨C, hC, fun n ↦ ⟨(hm n).smul (hw n).1, ?_⟩⟩
  have h := memLp_and_lpNorm_le_of_bound (C := 1) ((hm n).smul (hw n).1).aestronglyMeasurable
    (hw n).2.1 zero_le_one (fun p ↦ by
      change ‖Real.smoothTransition (H n p.1 * J p.2 - 1) • w n p‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _), one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _))
  have he : (fun p : FT ↦ carrierP (fun a ↦ Real.smoothTransition (a - 1)) (H n p.1) p.2 • w n p) =
      (fun p : FT ↦ Real.smoothTransition (H n p.1 * J p.2 - 1)) • w n := by funext p; rfl
  dsimp only
  rw [he]
  exact ⟨h.1, (by simpa only [one_mul] using h.2 : _ ≤ lpNorm (w n) 2 MFT).trans (hw n).2.2⟩

private theorem UniformMixedL2.angular {w : ℕ → CT → ℂ}
    (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hwc : ∀ n, HasCompactSupport (w n))
    {C : ℝ} (hC : 0 ≤ C) (hW : ∀ n, scalarL2Norm (w n) ≤ C) :
    UniformMixedL2 (fun n ↦ physicalCarrierAngularProfile (w n)) := by
  have hν : (volume : Measure FT) = MFT := Measure.volume_eq_prod ℝ Space
  refine ⟨C, hC, fun n ↦ ⟨?_, ?_, ?_⟩⟩
  · exact ((measurable_scalarSpatialFourier (hw n).continuous).comp
      adjointAngularCoordinates.symm.measurable).const_smul _
  · have h := physicalCarrierAngularProfile_weight (w n) (fun _ _ ↦ 1)
    simp only [one_smul, hν] at h
    exact h.1.mpr (hν ▸ memLp_scalarSpatialFourier_test (hw n) (hwc n))
  · have h := physicalCarrierAngularProfile_weight (w n) (fun _ _ ↦ 1)
    simp only [one_smul, hν] at h
    exact h.2.trans_le ((hν ▸ carrier_plancherel_lpNorm (hw n) (hwc n)).trans_le (hW n))

private theorem measurable_graph_join_perturbation_fourier
    (b : ℝ → S) (hb : Measurable (fun p : FT ↦ b p.1 p.2)) :
    Measurable (fun p : FT ↦ U (b p.1) p.2) := by
  let c := (2 * Real.pi : ℝ)⁻¹
  have hK : Continuous (fun w : Space × Space ↦
      Complex.exp (↑(-2 * Real.pi * (inner ℝ w.1 w.2)) * Complex.I)) := by fun_prop
  have hr : Measurable (fun w : FT × Space ↦ (w.2, c • w.1.2)) := by fun_prop
  have hx : Measurable (fun w : FT × Space ↦ (w.1.1, w.2)) := by fun_prop
  have h : Measurable (fun p : FT ↦ ∫ x : Space,
      Complex.exp (↑(-2 * Real.pi * inner ℝ x (c • p.2)) * Complex.I) • b p.1 x) :=
    ((hK.measurable.comp hr).smul (hb.comp hx)).stronglyMeasurable.integral_prod_right'.measurable
  simp only [unitaryAngularFourier_apply, angularFourier, Real.fourier_eq']
  exact h.const_mul _

/-- The full lower terms of the signed physical equations have bounded joint
square norm from the displacement bracket, the unprojected transport
velocity, and the original scalar residual. The metric square and reciprocal
terms use the actual Taylor cancellations. -/
theorem exists_graph_join_physical_mixed_lower_budget
    (b : ℕ → Fin 3 → Fin 3 → FT → ℝ) (B : ℕ → FT → Space) (w : ℕ → CT → ℂ)
    {K : Set Space} (hK : IsCompact K)
    (hb : ∀ n i j, ContDiff ℝ ∞ (b n i j)) (hB : ∀ n, ContDiff ℝ ∞ (B n))
    (hbE : ∀ n i j p, p.2 ∉ K → b n i j p = if i = j then 1 else 0)
    (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hwc : ∀ n, HasCompactSupport (w n))
    (V : ℕ → ℝ → ℝ) (W : ℕ → CT → ℝ)
    (hV : ∀ n, ContDiff ℝ ∞ (V n)) (hW : ∀ n, ContDiff ℝ ∞ (W n))
    (k c : ℕ → ℝ) (hk : ∀ n, 0 < k n) (δ : ℝ)
    (b₁ : ℕ → ℝ → Fin 3 → Fin 3 → S)
    (hb₁ : ∀ n t i j y, ↑(if i = j then (1 : ℝ) else 0) + b₁ n t i j y = (b n i j (t, y) : ℂ)) :
    let H n := carrierScale (k n) δ
    let β (n : ℕ) (t : ℝ) (i j : Fin 3) (y : Space) := b n i j (t, y)
    let B₁ (n : ℕ) (i : Fin 3) (p : CT) := B n (levelPhysicalCoordinates p) i
    let d (n : ℕ) := graphJoinCommonDriftAmplitude (B₁ n)
    let r (n : ℕ) := graphJoinMaterialRateAmplitude (b n) (B n)
    let m (n : ℕ) (i j : Fin 3) (p : CT) := b n i j (levelPhysicalCoordinates p)
    let Vfull (n : ℕ) (p : CT) := V n p.1 / H n p.1 ^ 2 + W n p
    let e (n : ℕ) := scalarShiftedOperator (B₁ n) (m n) (Vfull n) (c n) (w n)
    let v (n : ℕ) := scalarTransport (B₁ n) (w n)
    (∀ n, ∀ p ∈ tsupport (w n), H n p.1 ≤ 1) →
    (∃ C ≥ (0 : ℝ), ∀ n, adjointBracketNorm (w n) ≤ C ∧ scalarL2Norm (v n) ≤ C ∧ scalarL2Norm (e n) ≤ C) →
    (∃ D ≥ (0 : ℝ), ∀ n t i j i', i' ≤ 12 → ∀ y, ‖iteratedFDeriv ℝ i' (β n t i j) y‖ ≤ D) →
    (∃ D ≥ (0 : ℝ), ∀ n t, ∃ hb : WeylAmplitudeBounds (d n t) 1, hb.C₀ ≤ D ∧ hb.C₁ ≤ D ∧ hb.C₂ ≤ D) →
    (∃ D ≥ (0 : ℝ), ∀ n t, ∃ hb : WeylAmplitudeBounds (r n t) 0, hb.C₀ ≤ D ∧ hb.C₁ ≤ D) →
    (∀ inv : Bool, ∃ D ≥ (0 : ℝ), ∀ n t,
      ∃ hb : WeylAmplitudeBounds (graphJoinMetricSignedAmplitude (β n t) inv) (if inv then -1 else 1),
        hb.C₀ = D ∧ hb.C₁ = D ∧ hb.C₂ = D) →
    (∃ C ≥ (0 : ℝ), (∀ n t, |V n t| ≤ C) ∧ (∀ n p, |W n p| ≤ C) ∧ (∀ n, |c n| ≤ C)) →
    ∃ C : ℝ, ∀ plus n,
      let L (p : FT) := graphJoinPhysicalMixedLower (b n) (B n) (w n) (V n) (W n) (k n) δ (c n) (b₁ n) plus p.1 p.2
      Measurable L ∧ MemLp L 2 MFT ∧ lpNorm L 2 MFT ≤ C := by
  intro H β B₁ d r m Vfull e v htime
    ⟨C, hC, hbase⟩ ⟨D, hD, hbD⟩ ⟨A, hA, hdA⟩ ⟨R, hR, hrA⟩ hamp ⟨P, hP, hVb, hWb, hcb⟩
  let ν := highSignedShiftMeasure
  let q (n : ℕ) (t : ℝ) := graphJoinMetricSignedAmplitude (β n t) false
  let χ (s : ℝ) := Real.smoothTransition (s - 1)
  let w₀ (n : ℕ) := physicalCarrierAngularProfile (w n)
  let v₀ (n : ℕ) := physicalCarrierAngularProfile (v n)
  let cut (f : ℕ → FT → ℂ) (n : ℕ) (p : FT) := carrierP χ (H n p.1) p.2 • f n p
  let U₁ := cut w₀
  let X (n : ℕ) (p : FT) := weylFourierOp ν (q n p.1) (fun y ↦ U₁ n (p.1, y)) p.2
  let Y := cut v₀
  let Rc (f : ℕ → FT → ℂ) (n : ℕ) (p : FT) :=
    positiveCutoffDrift ν (H n p.1) δ χ (d n p.1) (fun y ↦ f n (p.1, y)) p.2
  let Z (plus : Bool) (n : ℕ) (p : FT) :=
    (if plus then highSignPlus else highSignMinus) (X n p) (Y n p)
  have hH (n : ℕ) : ContDiff ℝ ∞ (H n) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (n : ℕ) (t : ℝ) : 0 < H n t := mul_pos (hk n) (Real.exp_pos _)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hχb (s : ℝ) : χ s ∈ Icc (0 : ℝ) 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ₀ (s : ℝ) (hs : s ≤ 1) : χ s = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs)
  have hχ₁ (s : ℝ) (hs : 2 ≤ s) : χ s = 1 := Real.smoothTransition.one_of_one_le (by linarith only [hs])
  obtain ⟨_, L, hL⟩ := hasTemperateGrowth_and_exists_lipschitzWith_highCutoff hχ hχb hχ₀ hχ₁
  have hbₘ (n : ℕ) (i j : Fin 3) : Measurable (fun p : FT ↦ β n p.1 i j p.2) := (hb n i j).continuous.measurable
  have hBs (n : ℕ) (i : Fin 3) : ContDiff ℝ ∞ (B₁ n i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp
      ((hB n).comp levelPhysicalCoordinates.contDiff)
  have hVs (n : ℕ) : ContDiff ℝ ∞ (Vfull n) :=
    (((hV n).comp contDiff_fst).div (((hH n).comp contDiff_fst).pow 2)
      (fun x ↦ pow_ne_zero _ (hHp n x.1).ne')).add (hW n)
  have htestv (n : ℕ) : IsTest (v n) := isTest_transport (hBs n) ⟨hw n, hwc n⟩
  have hteste (n : ℕ) : IsTest (e n) :=
    isTest_shifted (hBs n) (fun i j ↦ (hb n i j).comp levelPhysicalCoordinates.contDiff) (hVs n) (c n) ⟨hw n, hwc n⟩
  have hv₀ : UniformMixedL2 v₀ := UniformMixedL2.angular
    (fun n ↦ (htestv n).1) (fun n ↦ (htestv n).2) hC (fun n ↦ (hbase n).2.1)
  have he₀ : UniformMixedL2 (fun n ↦ physicalCarrierAngularProfile (e n)) := UniformMixedL2.angular
    (fun n ↦ (hteste n).1) (fun n ↦ (hteste n).2) hC (fun n ↦ (hbase n).2.2)
  have hwₘ (n : ℕ) : Measurable (w₀ n) :=
    ((measurable_scalarSpatialFourier (hw n).continuous).comp adjointAngularCoordinates.symm.measurable).const_smul _
  have hνv : (volume : Measure FT) = MFT := Measure.volume_eq_prod ℝ Space
  have hw₁ : UniformMixedL2 (fun n (p : FT) ↦ J p.2 • w₀ n p) := by
    refine ⟨C, hC, fun n ↦ ⟨((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp
      measurable_snd).smul (hwₘ n), ?_⟩⟩
    have h := physicalCarrierAngularProfile_weight (w n) (fun _ x ↦ J x)
    simp only [japaneseBracket_adjointAngularFrequency, hνv] at h
    have ht := scalarBracketFrequency_plancherel (hw n) (hwc n)
    have hn : lpNorm (fun p : FT ↦ scalarBracketFrequency p.2 • scalarSpatialFourier (w n) p) 2 MFT =
        adjointBracketNorm (w n) := by
      rw [← hνv, ← scalarL2Norm_eq_lpNorm ht.1.aestronglyMeasurable]
      rfl
    exact ⟨h.1.mpr (hνv ▸ ht.1), h.2.trans_le (hn.trans_le (hbase n).1)⟩
  have hw₀ : UniformMixedL2 w₀ := UniformMixedL2.angular hw hwc hC
    (fun n ↦ ((bracket_bounds (hw n) (hwc n)).1).trans (hbase n).1)
  have hU : UniformMixedL2 U₁ := hw₀.cutoff (fun n ↦ (hH n).continuous.measurable)
  have hU₁ : UniformMixedL2 (fun n ↦ spatialFourierWeight 1 (U₁ n)) := by
    have he : (fun n ↦ spatialFourierWeight 1 (U₁ n)) = cut (fun n (p : FT) ↦ J p.2 • w₀ n p) := by
      funext n p
      simp only [U₁, cut, spatialFourierWeight, Real.rpow_one, smul_comm (J p.2)]
    rw [he]
    exact hw₁.cutoff (fun n ↦ (hH n).continuous.measurable)
  have hqm (n : ℕ) := measurable_graph_join_metric_signed_amplitude_family (β n) (hbₘ n) false
  obtain ⟨Q, hQ, Hq⟩ := hamp false
  choose hq hq₀ hq₁ hq₂ using Hq
  choose hd hd₀ hd₁ hd₂ using hdA
  choose hr hr₀ hr₁ using hrA
  have hdM (n : ℕ) : Measurable (fun p : ℝ × Space × Space ↦ d n p.1 p.2.1 p.2.2) :=
    measurable_graph_join_common_drift_family B₁ (fun n i ↦
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).continuous.comp (hB n).continuous).measurable) n
  have hrM (n : ℕ) : Measurable (fun p : ℝ × Space × Space ↦ r n p.1 p.2.1 p.2.2) :=
    measurable_graph_join_material_rate_amplitude (b n) (B n) (hb n) (hB n)
  have hm₁ : Integrable (fun z : Space ↦ (2 * J z) ^ |(1 : ℝ)|) ν := by
    simp only [abs_one, Real.rpow_one]
    exact graph_join_integrable_const_shift_bracket 1 zero_le_one |>.congr (.of_forall fun _ ↦ one_mul _)
  have hqb (n : ℕ) (t : ℝ) (z ξ : Space) : ‖q n t z ξ‖ ≤ Q * J ξ ^ (1 : ℝ) := by
    simpa only [hq₀ n t, Bool.false_eq_true, ite_false] using (hq n t).norm_le z ξ
  obtain ⟨Cu, hCu, hU⟩ := hU
  have hX : UniformMixedL2 X := uniform_mixed_weyl hqm hQ hqb hm₁ (fun n ↦ (hU n).1) hU₁
  have hY : UniformMixedL2 Y := hv₀.cutoff (fun n ↦ (hH n).continuous.measurable)
  have hZ (r : Bool) : UniformMixedL2 (Z r) := by
    cases r
    · exact (hX.add (hY.smul zero_le_one (fun _ ↦ Complex.norm_I.le))).smul
        zero_le_one (fun _ ↦ by norm_num [norm_div, Complex.norm_ofNat])
    · exact (hX.sub (hY.smul zero_le_one (fun _ ↦ Complex.norm_I.le))).smul
        zero_le_one (fun _ ↦ by norm_num [norm_div, Complex.norm_ofNat])
  obtain ⟨Cx, hCx, hX⟩ := hX
  have hrate : UniformMixedL2 (fun n (p : FT) ↦ weylFourierOp ν (r n p.1) (fun y ↦ X n (p.1, y)) p.2) :=
    uniform_mixed_weyl hrM hR
      (fun n t z ξ ↦ ((hr n t).norm_le z ξ).trans
        (mul_le_mul_of_nonneg_right (hr₀ n t) (Real.rpow_nonneg (japaneseBracket_pos ξ).le _)))
      (by simpa only [abs_zero, Real.rpow_zero] using (integrable_const (1 : ℝ) (μ := ν)))
      (fun n ↦ (hX n).1) (by simpa only [spatialFourierWeight_zero] using
        (show UniformMixedL2 X from ⟨Cx, hCx, hX⟩))
  have hBdom (n : ℕ) (t : ℝ) (z ξ : Space) : ‖d n t z ξ‖ ≤ A * J ξ := by
    rw [← Real.rpow_one (J ξ)]
    exact ((hd n t).norm_le z ξ).trans
      (mul_le_mul_of_nonneg_right (hd₀ n t) (Real.rpow_nonneg (japaneseBracket_pos ξ).le _))
  have htimew (n : ℕ) (t : ℝ) : H n t ≤ 1 ∨ ∀ y, w₀ n (t, y) = 0 := by
    by_cases ht : H n t ≤ 1
    · exact Or.inl ht
    · exact Or.inr (fun y ↦ by
        unfold w₀ physicalCarrierAngularProfile adjointAngularProfile scalarSpatialFourier
        have he (x : Space) : w n (scalarSliceMap t x) = 0 := by
          by_contra hn
          exact ht (htime n _ (subset_tsupport _ hn))
        change Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹) •
          𝓕 ((w n) ∘ scalarSliceMap t) ((2 * Real.pi : ℝ)⁻¹ • y) = 0
        rw [show (w n) ∘ scalarSliceMap t = 0 from funext he]
        simp only [Real.fourier_eq', Pi.zero_apply, smul_zero, integral_zero])
  have htimev (n : ℕ) : ∀ᵐ t ∂(volume : Measure ℝ), (0 < H n t ∧ H n t ≤ 1) ∨ ∀ y, v₀ n (t, y) = 0 := by
    refine .of_forall fun t ↦ ?_
    by_cases ht : H n t ≤ 1
    · exact Or.inl ⟨hHp n t, ht⟩
    · exact Or.inr (fun y ↦ by
        unfold v₀ physicalCarrierAngularProfile adjointAngularProfile scalarSpatialFourier
        have he (x : Space) : v n (scalarSliceMap t x) = 0 := by
          by_contra hn
          exact ht (htime n _ (tsupport_scalarTransport_subset (B₁ n) (w n) (subset_tsupport _ hn)))
        change Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹) •
          𝓕 ((v n) ∘ scalarSliceMap t) ((2 * Real.pi : ℝ)⁻¹ • y) = 0
        rw [show (v n) ∘ scalarSliceMap t = 0 from funext he]
        simp only [Real.fourier_eq', Pi.zero_apply, smul_zero, integral_zero])
  obtain ⟨Cw, hCw, hw₁⟩ := hw₁
  have hdw (n : ℕ) := memLp_graph_join_weighted_displacement_cutoff (H := H n) (χ := χ)
    ((hH n).continuous.measurable) (fun t ↦ (hHp n t).le) (show (0 : ℝ) ≤ 2 by norm_num) hA hL hχ₁
    (hdM n) (hBdom n) (hwₘ n) (hw₁ n).2.1 (.of_forall (htimew n)) δ
  have hRc : UniformMixedL2 (fun n ↦ spatialFourierWeight 1 (Rc w₀ n)) := by
    let C₁ := (L : ℝ) * |δ| * 2 + 4 * A * ((L : ℝ) * (2 + 2) * Real.sqrt 2) *
      (∫ z, J z ^ (4 : ℕ) ∂ν)
    have hC₁ : 0 ≤ C₁ := by
      have hI : 0 ≤ ∫ z, J z ^ (4 : ℕ) ∂ν := integral_nonneg fun z ↦ pow_nonneg (japaneseBracket_pos z).le _
      dsimp only [C₁]
      positivity
    refine ⟨C₁ * Cw, mul_nonneg hC₁ hCw, fun n ↦ ?_⟩
    have he : spatialFourierWeight 1 (Rc w₀ n) = fun p : FT ↦ J p.2 • Rc w₀ n p := by
      funext p
      rw [spatialFourierWeight, Real.rpow_one]
    dsimp only
    rw [he]
    exact ⟨((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp
      measurable_snd).smul (hdw n).1, (hdw n).2.1,
      (hdw n).2.2.trans (mul_le_mul_of_nonneg_left (hw₁ n).2.2 hC₁)⟩
  have hdisp := uniform_mixed_weyl hqm hQ hqb hm₁ (fun n ↦ (hdw n).1) hRc
  obtain ⟨Cv, hCv, hv₀⟩ := hv₀
  have hvel : UniformMixedL2 (Rc v₀) := by
    let C₁ := ((L : ℝ) * |δ| * max 1 2 * Real.sqrt 2) +
      A * 2 * ((L : ℝ) * (2 + 2) * Real.sqrt 2) * (∫ z, J z ^ (3 : ℕ) ∂ν)
    have hC₁ : 0 ≤ C₁ := by
      have hi : 0 ≤ ∫ z, J z ^ (3 : ℕ) ∂ν := integral_nonneg fun z ↦ pow_nonneg (japaneseBracket_pos z).le _
      dsimp only [C₁]
      positivity
    refine ⟨C₁ * Cv, mul_nonneg hC₁ hCv, fun n ↦ ?_⟩
    have hm := measurable_graph_join_cutoff_drift (σ := ν) ((hH n).continuous.measurable)
      hχ.continuous.measurable δ (hdM n) (hv₀ n).1
    have hsat := memLp_carrierR_of_memLp ((hH n).continuous.measurable)
      (.of_forall fun p : FT ↦ (hHp n p.1).le) (hv₀ n).2.1
    have h := memLp_graph_join_weak_velocity_cutoff (μ := ν) (δ := δ) ((hH n).continuous.measurable)
      (show (0 : ℝ) ≤ 2 by norm_num) hA hL hχ₁ (fun t ↦ (hd n t).measurable) (hBdom n)
      (forcing_shift_moment (by decide : 3 ≤ 6)) (hv₀ n).1 (htimev n) hm hsat.1
    exact ⟨hm, h.1, h.2.trans (mul_le_mul_of_nonneg_left (hsat.2.trans (hv₀ n).2.2) hC₁)⟩
  have hmoment : Integrable (weylPairMoment 0 0) ν := by
    have he : weylPairMoment 0 0 = fun z : Space ↦ (2 * J z) ^ (6 : ℕ) := by
      funext z
      have he : (6 : ℝ) + |(0 : ℝ) - 0| + |(0 : ℝ)| = (6 : ℕ) := by norm_num
      rw [weylPairMoment, he, Real.rpow_natCast]
    rw [he]
    exact graph_join_signedShift_weight_six
  let A₁ (n : ℕ) (p : FT) := metricDriftFactorRemainder ν ν ν (d n p.1) (r n p.1) (q n p.1)
    (fun y ↦ U₁ n (p.1, y)) p.2
  have hA₁ : UniformMixedL2 A₁ := by
    let J₆ := ∫ z, weylPairMoment 0 0 z ∂ν
    let C₁ := A * Q * (J₆ * J₆) + 2 * R * Q * (J₆ * J₆)
    have hJ₆ : 0 ≤ J₆ := integral_nonneg (weylPairMoment_nonneg _ _)
    have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
    refine ⟨C₁ * Cu, mul_nonneg hC₁ hCu, fun n ↦ ?_⟩
    have h := memLp_graph_join_metric_factor_remainder (μ := ν) (ρ := ν) (ν := ν)
      (hdM n) (hrM n) (hqm n) (hd n) (hr n) (hq n) hmoment hmoment hmoment hA hR hQ
      (fun t ↦ ⟨hd₀ n t, hd₁ n t, hd₂ n t⟩) (fun t ↦ ⟨hr₀ n t, hr₁ n t⟩)
      (fun t ↦ ⟨(hq₀ n t).le, (hq₁ n t).le, (hq₂ n t).le⟩) (hU n).1 (hU n).2.1
    exact ⟨h.1, h.2.1, h.2.2.trans (mul_le_mul_of_nonneg_left (hU n).2.2 hC₁)⟩
  have hb₁' (n : ℕ) (t : ℝ) (i j : Fin 3) (y : Space) :
      b₁ n t i j y = ((β n t i j y - (if i = j then 1 else 0) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, eq_sub_iff_add_eq, add_comm]
    exact hb₁ n t i j y
  have hb₁m (n : ℕ) (i j : Fin 3) : Measurable (fun p : FT ↦ U (b₁ n p.1 i j) p.2) := by
    have he : (fun p : FT ↦ b₁ n p.1 i j p.2) =
        fun p : FT ↦ ((β n p.1 i j p.2 - (if i = j then 1 else 0) : ℝ) : ℂ) :=
      funext fun p ↦ hb₁' n p.1 i j p.2
    exact measurable_graph_join_perturbation_fourier (fun t ↦ b₁ n t i j)
      (he.symm ▸ ((hbₘ n i j).sub_const _).complex_ofReal)
  obtain ⟨Db, hDb, hbdecay⟩ := exists_graph_join_velocity_metric_fourier_decay
    (fun p : ℕ × ℝ ↦ β p.1 p.2) (fun p : ℕ × ℝ ↦ b₁ p.1 p.2) hK
    (fun p ↦ hb₁' p.1 p.2)
    (fun p i j ↦ (hb p.1 i j).comp (contDiff_const.prodMk contDiff_id))
    (fun p i j y ↦ hbE p.1 i j (p.2, y)) hD (fun p ↦ hbD p.1 p.2)
  let E₁ (n : ℕ) (p : FT) := weylPairIntegral ν ν (weylSquareRemainderAmplitude (q n p.1))
      (fun y ↦ U₁ n (p.1, y)) p.2 -
    positiveMetricFourierCorrection (b₁ n p.1) (fun y ↦ U₁ n (p.1, y)) p.2
  have hE₁ : UniformMixedL2 E₁ := by
    let C₁ := 1 + Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹) *
      (∫ z : Space, (9 * Db) * (J z ^ (10 : ℕ))⁻¹) +
      (Q ^ 2 / 2) * (∫ z, (2 * J z) ^ (6 : ℕ) ∂ν) ^ 2
    refine ⟨max 0 C₁ * Cu, mul_nonneg (le_max_left _ _) hCu, fun n ↦ ?_⟩
    have h := memLp_graph_join_physical_metric_square_error (b₁ n) (hb₁m n) hDb hQ
      (fun t ↦ hbdecay (n, t)) (hqm n) (hq n) (fun t ↦ ⟨(hq₀ n t).le, (hq₁ n t).le, (hq₂ n t).le⟩)
      (hU n).1 (hU n).2.1
    exact ⟨h.1, h.2.1, h.2.2.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) lpNorm_nonneg).trans
      (mul_le_mul_of_nonneg_left (hU n).2.2 (le_max_left _ _)))⟩
  obtain ⟨Dr, hDr, hrB⟩ := exists_graph_join_uniform_reciprocal_remainder β hbₘ hamp
    (fun n ↦ (hH n).continuous.measurable) hHp (fun n ↦ (hV n).continuous.measurable) hP hVb hwₘ
    (fun n ↦ hw₀.choose_spec.2 n |>.2.1)
  let P₀ (n : ℕ) (t : ℝ) := graphJoinMetricSignedAmplitude (β n t) true
  let E₂ (n : ℕ) (p : FT) := (V n p.1 : ℂ) • ((H n p.1 ^ 2)⁻¹ •
    weylPairIntegral ν ν (weylPairRemainderAmplitude (P₀ n p.1) (q n p.1)) (fun y ↦ U₁ n (p.1, y)) p.2)
  obtain ⟨Cw₀, hCw₀, hw₀⟩ := hw₀
  have hE₂ : UniformMixedL2 E₂ := ⟨Dr * Cw₀, mul_nonneg hDr hCw₀, fun n ↦
    ⟨(hrB n).1, (hrB n).2.1, (hrB n).2.2.trans (mul_le_mul_of_nonneg_left (hw₀ n).2.2 hDr)⟩⟩
  let A₂ (i j : Fin 3) (n : ℕ) (p : FT) := lowCarrierCommutator volume (H n p.1) χ
    (lowCarrierMetricAmplitude (b₁ n p.1 i j) i j) (fun y ↦ w₀ n (p.1, y)) p.2
  have hA₂ (i j : Fin 3) : UniformMixedL2 (A₂ i j) := by
    let C₁ := ∫ z : Space, (4 * ((L : ℝ) * (2 + 2) * Real.sqrt 2) *
      (2 * Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹) * Db)) * (J z ^ (6 : ℕ))⁻¹
    have hC₁ : 0 ≤ C₁ := integral_nonneg fun z ↦ by positivity [japaneseBracket_pos z]
    refine ⟨C₁ * Cw, mul_nonneg hC₁ hCw, fun n ↦ ?_⟩
    have h := memLp_graph_join_velocity_physical_metric_cutoff (fun t ↦ b₁ n t i j) i j
      ((hH n).continuous.measurable) (fun t ↦ (hHp n t).le) (show (0 : ℝ) ≤ 2 by norm_num) hDb
      hL hχ₁ (hb₁m n i j) (fun t ↦ hbdecay (n, t) i j) (hwₘ n) (hw₁ n).2.1 (.of_forall (htimew n))
    exact ⟨h.1, h.2.1, h.2.2.trans (mul_le_mul_of_nonneg_left (hw₁ n).2.2 hC₁)⟩
  let f (n : ℕ) (p : CT) := (W n p + c n ^ 2) • w n p
  have hf (n : ℕ) : ContDiff ℝ ∞ (f n) := ((hW n).add contDiff_const).smul (hw n)
  have hfc (n : ℕ) : HasCompactSupport (f n) := by
    change HasCompactSupport ((fun p : CT ↦ W n p + c n ^ 2) • w n)
    exact (hwc n).smul_left
  have hfn (n : ℕ) : scalarL2Norm (f n) ≤ (P + P ^ 2) * C := by
    have hu : MemLp (w n) 2 (volume : Measure CT) := (hw n).continuous.memLp_of_hasCompactSupport (hwc n)
    rw [scalarL2Norm_eq_lpNorm (hf n).continuous.aestronglyMeasurable]
    have hce : c n ^ 2 ≤ P ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcb n) _
    have hF := lpNorm_mono_real (f := f n) (hu.norm.const_smul (P + P ^ 2)) (fun p ↦ by
      change ‖(W n p + c n ^ 2) • w n p‖ ≤ (P + P ^ 2) * ‖w n p‖
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by
        rw [abs_of_nonneg (sq_nonneg (c n))]
        exact add_le_add (hWb n p) hce)) (norm_nonneg _))
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (by positivity : 0 ≤ P + P ^ 2),
      lpNorm_norm hu.aestronglyMeasurable, ← scalarL2Norm_eq_lpNorm hu.aestronglyMeasurable] at hF
    exact hF.trans (mul_le_mul_of_nonneg_left (((bracket_bounds (hw n) (hwc n)).1).trans (hbase n).1) (by positivity))
  have hslow := (UniformMixedL2.angular hf hfc (by positivity : 0 ≤ (P + P ^ 2) * C) hfn).cutoff
    (fun n ↦ (hH n).continuous.measurable)
  have hres := he₀.cutoff (fun n ↦ (hH n).continuous.measurable)
  have hA₂sum := UniformMixedL2.sum Finset.univ (fun i ↦ ∑ j : Fin 3, A₂ i j)
    (fun i _ ↦ UniformMixedL2.sum Finset.univ (A₂ i) (fun j _ ↦ hA₂ i j))
  have hF₁ := hdisp.add hA₁
  have hF₂ := (((((hE₁.add hE₂).add hres).sub hslow).add hvel).add hA₂sum)
  have hL (plus : Bool) : UniformMixedL2 (fun n (p : FT) ↦ graphJoinPhysicalMixedLower (b n) (B n) (w n)
      (V n) (W n) (k n) δ (c n) (b₁ n) plus p.1 p.2) := by
    have hR₀ := hrate.smul (a := fun _ ↦ (1 / 2 : ℂ)) zero_le_one (fun _ ↦ by norm_num [norm_div, Complex.norm_ofNat])
    have hDz := ((hZ plus).sub (hZ (!plus))).smul (a := fun n ↦ (c n : ℂ)) hP
      (fun n ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact hcb n)
    have hI := hF₂.smul (a := fun _ ↦ Complex.I) zero_le_one (fun _ ↦ Complex.norm_I.le)
    cases plus
    · exact (hR₀.sub hDz).add ((hF₁.add hI).smul (a := fun _ ↦ (1 / 2 : ℂ)) zero_le_one
        (fun _ ↦ by norm_num [norm_div, Complex.norm_ofNat]))
    · exact (hR₀.sub hDz).add ((hF₁.sub hI).smul (a := fun _ ↦ (1 / 2 : ℂ)) zero_le_one
        (fun _ ↦ by norm_num [norm_div, Complex.norm_ofNat]))
  obtain ⟨Cm, _, hm⟩ := hL false
  obtain ⟨Cp, _, hp⟩ := hL true
  refine ⟨max Cm Cp, fun p n ↦ ?_⟩
  cases p
  · exact ⟨(hm n).1, (hm n).2.1, (hm n).2.2.trans (le_max_left _ _)⟩
  · exact ⟨(hp n).1, (hp n).2.1, (hp n).2.2.trans (le_max_right _ _)⟩

/-- The three physical input norms in the lower budget follow from the
normalized adjoint test, its original residual, and the uniform physical
energy constants. In particular the unprojected transport norm is derived
before applying the moving cutoff. -/
theorem exists_graph_join_normalized_mixed_carrier_budget
    (F : ℕ → AdjointProfiles 3 (2 * Real.pi)) {δ K c₁ : ℝ} (hδ : 0 < δ)
    (hF : ∀ n, (F n).EnergyBounds δ 0 1 K)
    (k c : ℕ → ℝ) (hk : ∀ n, 0 < k n) (hc : ∀ n, c n ∈ Icc (0 : ℝ) c₁)
    (w : ℕ → CT → ℂ) (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hwc : ∀ n, HasCompactSupport (w n))
    (hn : ∀ n, adjointLargeNorm (carrierScale (k n) δ) (w n) = 1)
    (he : ∀ n, scalarL2Norm ((F n).operator δ 0 1 (k n) 0 (c n) (w n)) ≤ 1) :
    ∃ C ≥ (0 : ℝ), ∀ n, adjointBracketNorm (w n) ≤ C ∧
      scalarL2Norm (scalarTransport ((F n).B δ 0 1 (k n) 0) (w n)) ≤ C ∧
      scalarL2Norm ((F n).operator δ 0 1 (k n) 0 (c n) (w n)) ≤ C := by
  let M := Real.sqrt (3 * (4 * (1 + (3 : ℝ) * K + c₁ ^ 2 + K) + 3 * K ^ 2 * ((3 : ℝ) + 1)))
  refine ⟨max 1 M, zero_le_one.trans (le_max_left _ _), fun n ↦ ⟨?_, ?_, (he n).trans (le_max_left _ _)⟩⟩
  · have h := hn n
    unfold adjointLargeNorm at h
    exact (show adjointBracketNorm (w n) ≤ 1 by
      linarith only [h, scalarL2Norm_nonneg (scalarTimeDeriv (w n)),
        (show 0 ≤ adjointInverseScaleNorm (carrierScale (k n) δ) (w n) from scalarL2Norm_nonneg _)]).trans (le_max_left _ _)
  · let v := scalarTransport ((F n).B δ 0 1 (k n) 0) (w n)
    have htest : IsTest v := isTest_transport ((hF n).smooth_drift (k n) (hk n) 0) ⟨hw n, hwc n⟩
    have hν : (volume : Measure FT) = MFT := Measure.volume_eq_prod ℝ Space
    have h := physicalCarrierAngularProfile_weight v (fun _ _ ↦ 1)
    simp only [one_smul, hν] at h
    have hn₀ : lpNorm (physicalCarrierAngularProfile v) 2 MFT = scalarL2Norm v :=
      h.2.trans (hν ▸ carrier_plancherel_lpNorm htest.1 htest.2)
    have he₀ := graph_join_realized_weak_velocity_budget (F n) hδ (hk n) (hF n) (le_refl (0 : ℝ))
      (hc n) (hw n) (hwc n) (hn n) (he n)
    rw [← hn₀]
    exact he₀.2.1.trans (le_max_right _ _)

/-- For normalized failure profiles, the physical energy budget supplies
the exact lower forcing bounds. The symbol premises concern only the
evaluated physical coefficients and their Fourier moments. -/
theorem exists_graph_join_normalized_mixed_lower_budget
    (b : ℕ → Fin 3 → Fin 3 → FT → ℝ) (B : ℕ → FT → Space)
    {K : Set Space} (hK : IsCompact K)
    (hb : ∀ n i j, ContDiff ℝ ∞ (b n i j)) (hB : ∀ n, ContDiff ℝ ∞ (B n))
    (hbE : ∀ n i j p, p.2 ∉ K → b n i j p = if i = j then 1 else 0)
    (F : ℕ → AdjointProfiles 3 (2 * Real.pi)) {δ K₀ c₁ : ℝ} (hδ : 0 < δ)
    (hF : ∀ n, (F n).EnergyBounds δ 0 1 K₀)
    (k c : ℕ → ℝ) (hk : ∀ n, 0 < k n) (hc : ∀ n, c n ∈ Icc (0 : ℝ) c₁)
    (hB₀ : ∀ n i p, B n (levelPhysicalCoordinates p) i = (F n).B δ 0 1 (k n) 0 i p)
    (hb₀ : ∀ n i j p, b n i j (levelPhysicalCoordinates p) = (F n).b δ 0 1 (k n) 0 i j p)
    (w : ℕ → CT → ℂ) (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hwc : ∀ n, HasCompactSupport (w n))
    (hn : ∀ n, adjointLargeNorm (carrierScale (k n) δ) (w n) = 1)
    (he : ∀ n, scalarL2Norm ((F n).operator δ 0 1 (k n) 0 (c n) (w n)) ≤ 1)
    (hV : ∀ n, ContDiff ℝ ∞ ((F n).V₀ δ (k n)))
    (hW : ∀ n, ContDiff ℝ ∞ ((F n).W₀ δ 0 1 (k n) 0))
    (b₁ : ℕ → ℝ → Fin 3 → Fin 3 → S)
    (hb₁ : ∀ n t i j y, ↑(if i = j then (1 : ℝ) else 0) + b₁ n t i j y = (b n i j (t, y) : ℂ)) :
    let H n := carrierScale (k n) δ
    let β (n : ℕ) (t : ℝ) (i j : Fin 3) (y : Space) := b n i j (t, y)
    let B₁ (n : ℕ) (i : Fin 3) (p : CT) := B n (levelPhysicalCoordinates p) i
    let d (n : ℕ) := graphJoinCommonDriftAmplitude (B₁ n)
    let r (n : ℕ) := graphJoinMaterialRateAmplitude (b n) (B n)
    (∀ n, ∀ p ∈ tsupport (w n), H n p.1 ≤ 1) →
    (∃ D ≥ (0 : ℝ), ∀ n t i j i', i' ≤ 12 → ∀ y, ‖iteratedFDeriv ℝ i' (β n t i j) y‖ ≤ D) →
    (∃ D ≥ (0 : ℝ), ∀ n t, ∃ hb : WeylAmplitudeBounds (d n t) 1, hb.C₀ ≤ D ∧ hb.C₁ ≤ D ∧ hb.C₂ ≤ D) →
    (∃ D ≥ (0 : ℝ), ∀ n t, ∃ hb : WeylAmplitudeBounds (r n t) 0, hb.C₀ ≤ D ∧ hb.C₁ ≤ D) →
    (∀ inv : Bool, ∃ D ≥ (0 : ℝ), ∀ n t,
      ∃ hb : WeylAmplitudeBounds (graphJoinMetricSignedAmplitude (β n t) inv) (if inv then -1 else 1),
        hb.C₀ = D ∧ hb.C₁ = D ∧ hb.C₂ = D) →
    ∃ C : ℝ, ∀ plus n,
      let L (p : FT) := graphJoinPhysicalMixedLower (b n) (B n) (w n) ((F n).V₀ δ (k n))
        ((F n).W₀ δ 0 1 (k n) 0) (k n) δ (c n) (b₁ n) plus p.1 p.2
      Measurable L ∧ MemLp L 2 MFT ∧ lpNorm L 2 MFT ≤ C := by
  intro H β B₁ d r htime hjet hd hr hamp
  let V (n : ℕ) := (F n).V₀ δ (k n)
  let W (n : ℕ) := (F n).W₀ δ 0 1 (k n) 0
  have hB' (n : ℕ) : B₁ n = (F n).B δ 0 1 (k n) 0 :=
    funext fun i ↦ funext (hB₀ n i)
  have hb' (n : ℕ) : (fun i j p ↦ b n i j (levelPhysicalCoordinates p)) = (F n).b δ 0 1 (k n) 0 :=
    funext fun i ↦ funext fun j ↦ funext (hb₀ n i j)
  have heq (n : ℕ) :
      scalarShiftedOperator (B₁ n) (fun i j p ↦ b n i j (levelPhysicalCoordinates p))
        (fun p ↦ V n p.1 / H n p.1 ^ 2 + W n p) (c n) (w n) =
      (F n).operator δ 0 1 (k n) 0 (c n) (w n) := by
    rw [hB' n, hb' n]
    congr 1
    funext p
    change V n p.1 / H n p.1 ^ 2 + W n p = (H n p.1)⁻¹ ^ 2 * V n p.1 + W n p
    rw [div_eq_mul_inv, inv_pow, mul_comm (V n p.1)]
  obtain ⟨C, hC, hbudget⟩ := exists_graph_join_normalized_mixed_carrier_budget F hδ hF
    k c hk hc w hw hwc hn he
  exact exists_graph_join_physical_mixed_lower_budget b B w hK hb hB hbE hw hwc V W hV hW k c hk δ b₁ hb₁
    htime ⟨C, hC, fun n ↦ by
      change adjointBracketNorm (w n) ≤ C ∧ scalarL2Norm (scalarTransport (B₁ n) (w n)) ≤ C ∧
        scalarL2Norm (scalarShiftedOperator (B₁ n) (fun i j p ↦ b n i j (levelPhysicalCoordinates p))
          (fun p ↦ V n p.1 / H n p.1 ^ 2 + W n p) (c n) (w n)) ≤ C
      rw [heq n, hB' n]
      exact hbudget n⟩ hjet hd hr hamp
    ⟨max K₀ c₁, (hF 0).nonneg.trans (le_max_left _ _),
      (fun n t ↦ ((hF n).rapid_bound _).trans (le_max_left _ _)),
      (fun n p ↦ ((hF n).slow_bound (k n) (hk n) 0 p).trans (le_max_left _ _)),
      fun n ↦ by rw [abs_of_nonneg (hc n).1]; exact (hc n).2.trans (le_max_right _ _)⟩

/-- The mixed current on a positive logarithmic band for normalized physical
failure profiles. The signed forcing is supplied by the original residual,
the physical bracket, and the elliptic and drift composition estimates. -/
theorem tendsto_graph_join_normalized_physical_mixed_on_band
    (b : ℕ → Fin 3 → Fin 3 → FT → ℝ) (B : ℕ → FT → Space) (w : ℕ → CT → ℂ)
    {K : Set Space} (hK : IsCompact K)
    (hb : ∀ n i j, ContDiff ℝ ∞ (b n i j)) (hB : ∀ n, ContDiff ℝ ∞ (B n))
    (hsym : ∀ n p i j, b n i j p = b n j i p)
    (hbE : ∀ n i j p, p.2 ∉ K → b n i j p = if i = j then 1 else 0)
    (hBE : ∀ n p, p.2 ∉ K → B n p = 0)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hell : ∀ n p (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b n i j p * (ξ i * ξ j))
    (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hwc : ∀ n, HasCompactSupport (w n))
    (F : ℕ → AdjointProfiles 3 (2 * Real.pi)) {δ K₀ c₁ : ℝ} (hδ : 0 < δ)
    (hF : ∀ n, (F n).EnergyBounds δ 0 1 K₀)
    (k c : ℕ → ℝ) (hk : ∀ n, 0 < k n) (hk₀ : Tendsto k atTop (𝓝 0))
    (hc : ∀ n, c n ∈ Icc (0 : ℝ) c₁) {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1)
    (hB₀ : ∀ n i p, B n (levelPhysicalCoordinates p) i = (F n).B δ 0 1 (k n) 0 i p)
    (hb₀ : ∀ n i j p, b n i j (levelPhysicalCoordinates p) = (F n).b δ 0 1 (k n) 0 i j p)
    (hn : ∀ n, adjointLargeNorm (carrierScale (k n) δ) (w n) = 1)
    (he : ∀ n, scalarL2Norm ((F n).operator δ 0 1 (k n) 0 (c n) (w n)) ≤ 1)
    (hV : ∀ n, ContDiff ℝ ∞ ((F n).V₀ δ (k n)))
    (hW : ∀ n, ContDiff ℝ ∞ ((F n).W₀ δ 0 1 (k n) 0))
    (b₁ : ℕ → ℝ → Fin 3 → Fin 3 → S)
    (hb₁ : ∀ n t i j y, ↑(if i = j then (1 : ℝ) else 0) + b₁ n t i j y = (b n i j (t, y) : ℂ))
    {Q : ℕ → ℝ × Space × Space → ℂ} (hQ : ∀ n, ContDiff ℝ ∞ (Q n))
    {KQ : Set Space} (hKQ : IsCompact KQ) (hQk : ∀ n t y ξ, y ∉ KQ → Q n (t, y, ξ) = 0)
    (a₀ a₁ a₂ a₃ : ℕ → ℝ) (ha₁ : ∀ n, a₁ n ≤ a₂ n) (ha₀ : ∀ n, a₀ n < a₁ n)
    (ha₃ : ∀ n, a₂ n < a₃ n) (s : ℕ → Set ℝ) (hs : ∀ n, IsClosed (s n))
    (hsa : ∀ n, s n ⊆ Ioo (a₁ n) (a₂ n)) (hspos : ∀ n, s n ⊆ Ioi (0 : ℝ))
    (hQs : ∀ n t y ξ, t ∉ s n → Q n (t, y, ξ) = 0) :
    let V (n : ℕ) := (F n).V₀ δ (k n)
    let ν := highSignedShiftMeasure
    let H n := carrierScale (k n) δ
    let β (n : ℕ) (t : ℝ) (i j : Fin 3) (y : Space) := b n i j (t, y)
    let d (n : ℕ) := graphJoinCommonDriftAmplitude (fun i p ↦ B n (levelPhysicalCoordinates p) i)
    let G₀ (n : ℕ) (t : ℝ) := graphJoinMetricSignedAmplitude (β n t) false
    let P₀ (n : ℕ) (t : ℝ) := graphJoinMetricSignedAmplitude (β n t) true
    let M (n : ℕ) := graphJoinMaterialRateAmplitude (b n) (B n)
    let lam (n : ℕ) (p : ℝ × Space × Space) :=
      graphMetricRoot (β n p.1) p.2.1 ((2 * Real.pi : ℝ)⁻¹ • p.2.2)
    let φ (n : ℕ) (p : ℝ × Space × Space) := Q n p / (2 * (lam n p : ℂ))
    let q n t := highSignedShiftAmplitude 0 (fun y ξ ↦ φ n (t, y, ξ))
    let qt n t := highSignedShiftAmplitude 0 (fun y ξ ↦ graphJoinFixedCovectorTimeDerivative (φ n) (t, y, ξ))
    let A₀ n t := highSignedShiftAmplitude 0 (fun y ξ ↦ Q n (t, y, ξ))
    let A₁ n t := highCrossPotentialAmplitude (fun y ξ ↦ H n t * lam n (t, y, ξ))
      (fun y ξ ↦ Q n (t, y, ξ) / 2) (V n t)
    let U₁ (n : ℕ) (p : FT) := carrierP (fun m ↦ Real.smoothTransition (m - 1)) (H n p.1) p.2 •
      physicalCarrierAngularProfile (w n) p
    let Z (plus : Bool) (n : ℕ) := graphJoinPhysicalMixedMode (b n) (B n) (w n) (k n) δ plus
    (∀ n, ∀ p ∈ tsupport (w n), H n p.1 ≤ 1) →
    (∃ D ≥ (0 : ℝ), ∀ n t i j i', i' ≤ 12 → ∀ y, ‖iteratedFDeriv ℝ i' (β n t i j) y‖ ≤ D) →
    (∃ D ≥ (0 : ℝ), ∀ n t, ∃ hm : WeylAmplitudeBounds (M n t) 0, hm.C₀ ≤ D ∧ hm.C₁ ≤ D) →
    (∀ inv : Bool, ∃ D ≥ (0 : ℝ), ∀ n t,
      ∃ hm : WeylAmplitudeBounds (graphJoinMetricSignedAmplitude (β n t) inv) (if inv then -1 else 1),
        hm.C₀ = D ∧ hm.C₁ = D ∧ hm.C₂ = D) →
    (∀ n t, WeylAmplitudeBounds (graphJoinMetricTimeAmplitude (b n) t) 1) →
    (∀ n, ∃ C ≥ (0 : ℝ), ∀ t z ξ,
      ‖G₀ n t z ξ‖ ≤ C * J ξ ∧ ‖graphJoinMetricTimeAmplitude (b n) t z ξ‖ ≤ C * J ξ) →
    (∃ C ≥ (0 : ℝ), ∀ n, ∀ l ≤ 3, ∀ t ξ m, m ≤ 12 → ∀ y,
      ‖iteratedFDeriv ℝ m (fun x ↦
        (graphJoinFixedCovectorTimeDerivative^[l] (φ n)) (t, x, ξ)) y‖ ≤
          C * (J ξ)⁻¹) →
    (hq : ∀ n t, WeylAmplitudeBounds (q n t) (-1)) →
    (hg : ∀ n t, WeylAmplitudeBounds (G₀ n t) 1) →
    (hd : ∀ n t, WeylAmplitudeBounds (d n t) 1) →
    (hp : ∀ n t, WeylAmplitudeBounds (P₀ n t) (-1)) →
    (∃ D E : ℝ, 0 ≤ D ∧ 0 ≤ E ∧
      (∀ n t, (hq n t).C₀ ≤ D ∧ (hq n t).C₁ ≤ D ∧ (hq n t).C₂ ≤ D) ∧
      (∀ n t z ξ, ‖qt n t z ξ‖ ≤ D * J ξ ^ (-1 : ℝ)) ∧
      (∀ n t, (hg n t).C₀ ≤ E ∧ (hg n t).C₁ ≤ E ∧ (hg n t).C₂ ≤ E) ∧
      (∀ n t, (hd n t).C₀ ≤ E ∧ (hd n t).C₁ ≤ E ∧ (hd n t).C₂ ≤ E) ∧
      (∀ n t, (hp n t).C₀ ≤ E ∧ (hp n t).C₁ ≤ E)) →
    (∀ n, Measurable (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2) ∧
      Measurable (fun p : ℝ × Space × Space ↦ qt n p.1 p.2.1 p.2.2) ∧
      Measurable (fun p : ℝ × Space × Space ↦ d n p.1 p.2.1 p.2.2) ∧
      Measurable (fun p : ℝ × Space × Space ↦ A₀ n p.1 p.2.1 p.2.2) ∧
      Measurable (fun p : ℝ × Space × Space ↦ A₁ n p.1 p.2.1 p.2.2)) →
    (∃ C ≥ (0 : ℝ), ∀ n t ξ m, m ≤ 12 → ∀ y, ‖iteratedFDeriv ℝ m (fun x ↦ Q n (t, x, ξ)) y‖ ≤ C) →
    (∃ D ≥ (1 : ℝ), ∀ n t ξ i, 1 ≤ i → i ≤ 8 → ∀ y ∈ tsupport (fun x ↦ Q n (t, x, ξ) / 2),
      ‖iteratedFDeriv ℝ i (fun x ↦ H n t * lam n (t, x, ξ)) y‖ ≤ D * (H n t * lam n (t, y, ξ))) →
    (∀ᶠ n in atTop, ∀ t > 0, ∀ ξ, ∀ y ∈ tsupport (fun x ↦ Q n (t, x, ξ) / 2),
      η < (twoScaleCoordinates (H n t * lam n (t, y, ξ)) (max 1 (Real.log (1 / H n t)))).2) →
    (∀ n, Measurable (U₁ n) ∧ MemLp (U₁ n) 2 MFT) →
    Tendsto (fun n ↦ lpNorm (U₁ n) 2 MFT) atTop (𝓝 0) →
    (∀ plus, free_of_bounded_frequencies MFT (Z plus) ∧ ∀ n, Measurable (Z plus n)) →
    Tendsto (fun n ↦ ∫ p, highPhysicalMidpointKernel id (A₀ n) (Z true n) (Z false n) p ∂(ν.prod MFT))
      atTop (𝓝 0) := by
  intro V ν H β d G₀ P₀ M lam φ q qt A₀ A₁ U₁ Z htime hmetric hRate hamp hbt hroot hJ
    hq hg hd hp hCoe hm hQbound hrel hband hU₁ hU₀ hz
  let W (n : ℕ) := (F n).W₀ δ 0 1 (k n) 0
  obtain ⟨R, hR, hr⟩ := hRate
  have hRate' : ∃ D ≥ (0 : ℝ), ∀ n t, ∃ hs : WeylAmplitudeBounds (M n t) 0, hs.C₀ ≤ D ∧ hs.C₁ ≤ D :=
    ⟨R, hR, hr⟩
  choose hM hM₀ hM₁ using hr
  have hCoe' := hCoe
  obtain ⟨D, E, hD, hE, hqb, hqtb, hgb, hdb, hpb⟩ := hCoe'
  have hL := exists_graph_join_normalized_mixed_lower_budget b B hK hb hB hbE F hδ hF
    k c hk hc hB₀ hb₀ w hw hwc hn he hV hW b₁ hb₁ htime hmetric
    ⟨E, hE, fun n t ↦ ⟨hd n t, hdb n t⟩⟩ hRate' hamp
  exact tendsto_graph_join_physical_mixed_of_probe_bounds b B w hK hb hB hsym hbE hBE hκ hell hw hwc
    V W (fun n ↦ (hV n).continuous) (fun n ↦ (hW n).continuous) k c hk hk₀ δ hδ.le hη b₁ hb₁
    hQ hKQ hQk a₀ a₁ a₂ a₃ ha₁ ha₀ ha₃ s hs hsa hspos hQs
    hM hbt hroot hJ hq hg hd hp hCoe hm
    ⟨K₀, (hF 0).nonneg, fun n t ↦ (hF n).rapid_bound _⟩
    hQbound hrel hband hU₁ hU₀ hz hL

end NLW
