module

public import NLW.Scalar.WeylGradientMeasure

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Pairings for the spatial Weyl metric

Fourier shifts use Mathlib's spatial Fourier transform. A physical derivative
therefore contributes 2πi times its frequency coordinate.
-/

public section

namespace NLW

open MeasureTheory Filter FourierTransform
open scoped ENNReal ComplexConjugate RealInnerProductSpace SchwartzMap LineDeriv

/-- The physical character corresponding to a Fourier shift. -/
@[expose] noncomputable def shiftPhase (z y : Space) : ℂ :=
  Complex.exp (↑(2 * Real.pi * ⟪z, y⟫) * Complex.I)

private theorem norm_shiftPhase (z y : Space) : ‖shiftPhase z y‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem continuous_shiftPhase : Continuous (fun p : Space × Space ↦ shiftPhase p.1 p.2) := by
  unfold shiftPhase
  fun_prop

/-- A Weyl kernel with Hermitian shift amplitudes is symmetric under the complex
integral pairing when its two-variable pairing kernel is absolutely integrable. -/
theorem integral_weylFourierOp_mul_conj_eq_of_hermitian
    {μ : Measure Space} [SFinite μ] {q : Space → Space → ℂ} {v w : Space → ℂ}
    (hμ : Measure.map (fun z : Space ↦ -z) μ = μ)
    (hq : ∀ z ξ, conj (q (-z) ξ) = q z ξ)
    (hK : Integrable (fun p : Space × Space ↦
      q p.1 (p.2 - (1 / 2 : ℝ) • p.1) * v (p.2 - p.1) * conj (w p.2)) (μ.prod volume)) :
    (∫ ξ, weylFourierOp μ q v ξ * conj (w ξ)) =
      ∫ ξ, v ξ * conj (weylFourierOp μ q w ξ) := by
  let K (p : Space × Space) :=
    q p.1 (p.2 - (1 / 2 : ℝ) • p.1) * v (p.2 - p.1) * conj (w p.2)
  let e := MeasurableEquiv.shearAddRight Space
  have he : MeasurePreserving e (μ.prod (volume : Measure Space)) (μ.prod volume) :=
    measurePreserving_prod_add μ volume
  have hshift (z η : Space) :
      K (e (z, η)) = q z (η + (1 / 2 : ℝ) • z) * v η * conj (w (η + z)) := by
    change K (z, z + η) = _
    have hz : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z = z := by rw [← add_smul]; norm_num
    have hhalf : z + η - (1 / 2 : ℝ) • z = η + (1 / 2 : ℝ) • z := by
      conv_lhs => arg 1; arg 1; rw [← hz]
      abel
    dsimp only [K]; rw [hhalf, add_sub_cancel_left, add_comm z η]
  have hreflect (η : Space) :
      weylFourierOp μ q w η =
        ∫ z, conj (q z (η + (1 / 2 : ℝ) • z)) * w (η + z) ∂μ := by
    unfold weylFourierOp
    nth_rw 1 [← hμ]
    change (∫ z, q z (η - (1 / 2 : ℝ) • z) * w (η - z)
      ∂(μ.map (MeasurableEquiv.neg Space))) = _
    rw [integral_map_equiv (MeasurableEquiv.neg Space)]
    apply integral_congr_ae
    filter_upwards with z
    simp only [MeasurableEquiv.neg_apply, smul_neg, sub_neg_eq_add]
    rw [← hq (-z), neg_neg]
  calc
    _ = ∫ p, K p ∂(μ.prod volume) := by
      rw [integral_prod_symm _ hK]
      simp only [weylFourierOp, ← integral_mul_const]
    _ = ∫ p, (K ∘ e) p ∂(μ.prod volume) := (he.integral_comp' K).symm
    _ = _ := by
      rw [integral_prod_symm _ (he.integrable_comp_of_integrable hK)]
      simp only [Function.comp_apply, hreflect, ← integral_conj, ← integral_const_mul,
        map_mul, Complex.conj_conj]
      congr 1
      funext η
      congr 1
      funext z
      change K (e (z, η)) = _
      rw [hshift]
      ring

/-- The compact Fourier realization of a real symbol has Hermitian shift amplitudes.
This includes the exterior atom at the zero shift. -/
theorem conj_compactWeylShiftAmplitude_neg {T : Type*}
    (c : T × Space → ℂ) (q : T × Space × Space → ℂ)
    (hc : ∀ t ξ, conj (c (t, ξ)) = c (t, ξ))
    (hq : ∀ t y ξ, conj (q (t, y, ξ)) = q (t, y, ξ))
    (t : T) (z ξ : Space) :
    conj (compactWeylShiftAmplitude c q (t, -z, ξ)) =
      compactWeylShiftAmplitude c q (t, z, ξ) := by
  by_cases hz : z = 0
  · subst z
    simpa only [neg_zero, compactWeylShiftAmplitude, ite_true] using hc t ξ
  · simp only [compactWeylShiftAmplitude, neg_eq_zero, ite_eq_right hz, Real.fourier_eq',
      ← integral_conj, smul_eq_mul, map_mul, ← Complex.exp_conj,
      Complex.conj_ofReal, Complex.conj_I, inner_neg_right, hq, mul_neg, Complex.ofReal_neg, neg_mul, neg_neg]

/-- The pairing of a Fourier translate is the physical pairing modulated by its
character, with the usual factor 2π. -/
theorem integral_fourier_sub_mul_conj_fourier_eq
    (f g : SchwartzMap Space ℂ) (z : Space) :
    (∫ ξ, 𝓕 (f : Space → ℂ) (ξ - z) * conj (𝓕 (g : Space → ℂ) ξ)) =
      ∫ y, shiftPhase z y * f y * conj (g y) := by
  let G (ξ : Space) := 𝓕 (g : Space → ℂ) ξ
  let K (p : Space × Space) :=
    Complex.exp (↑(-2 * Real.pi * ⟪p.2, p.1 - z⟫) * Complex.I) * f p.2 * conj (G p.1)
  have hG : Integrable G := by
    simpa only [G, ← SchwartzMap.fourier_coe] using (𝓕 g).integrable
  have hK : Integrable K := by
    refine (hG.norm.mul_prod f.integrable.norm).mono' ?_ (.of_forall fun p ↦ ?_)
    · have hp : Continuous (fun p : Space × Space ↦
          Complex.exp (↑(-2 * Real.pi * ⟪p.2, p.1 - z⟫) * Complex.I)) := by fun_prop
      exact ((hp.mul (f.continuous.comp continuous_snd)).mul
        (Complex.continuous_conj.comp ((SchwartzMap.continuous (𝓕 g)).comp
          continuous_fst))).aestronglyMeasurable
    · simp only [K, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj]
      exact (mul_comm _ _).le
  have hInv : 𝓕⁻ G = g := by
    simpa only [G, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe] using
      congrArg (fun a : SchwartzMap Space ℂ ↦ (a : Space → ℂ)) (fourierInv_fourier_eq g)
  calc
    _ = ∫ ξ, ∫ y, K (ξ, y) := by
      apply integral_congr_ae
      filter_upwards with ξ
      change 𝓕 (f : Space → ℂ) (ξ - z) * conj (G ξ) = _
      rw [Real.fourier_eq', ← integral_mul_const]
      rfl
    _ = ∫ y, ∫ ξ, K (ξ, y) := integral_integral_swap hK
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      have hp (ξ : Space) :
          K (ξ, y) = (shiftPhase z y * f y) *
            conj (Complex.exp (↑(2 * Real.pi * ⟪ξ, y⟫) * Complex.I) * G ξ) := by
        simp only [K, shiftPhase, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
          Complex.conj_I, inner_sub_right, real_inner_comm y z, real_inner_comm y ξ]
        have he : ↑(-2 * Real.pi * (⟪y, ξ⟫ - ⟪y, z⟫)) * Complex.I =
            ↑(2 * Real.pi * ⟪y, z⟫) * Complex.I +
              ↑(2 * Real.pi * ⟪y, ξ⟫) * -Complex.I := by push_cast; ring
        rw [he, Complex.exp_add]
        ring
      simp_rw [hp]
      rw [integral_const_mul, integral_conj]
      congr 2
      simpa only [Real.fourierInv_eq', smul_eq_mul] using congrFun hInv y

/-- Superposing Fourier translates gives the physical pairing with the inverse
Fourier integral of the shift coefficient. The shift parameter can retain
several component shifts before their sum is taken. -/
theorem integral_shift_mul_conj_eq {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} [SFinite μ] {a : Z → ℂ} {s : Z → Space}
    (ha : Integrable a μ) (hs : Measurable s) (f g : SchwartzMap Space ℂ) :
    (∫ ξ, (∫ z, a z * 𝓕 (f : Space → ℂ) (ξ - s z) ∂μ) *
      conj (𝓕 (g : Space → ℂ) ξ)) =
      ∫ y, (∫ z, shiftPhase (s z) y * a z ∂μ) * f y * conj (g y) := by
  let F := 𝓕 (f : Space → ℂ)
  let G := 𝓕 (g : Space → ℂ)
  let K (p : Z × Space) := a p.1 * F (p.2 - s p.1) * conj (G p.2)
  let L (p : Z × Space) := a p.1 * (shiftPhase (s p.1) p.2 * f p.2 * conj (g p.2))
  have hF : Continuous F := by dsimp only [F]; rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).continuous
  have hG : Continuous G := by dsimp only [G]; rw [← SchwartzMap.fourier_coe]; exact (𝓕 g).continuous
  have hGi : Integrable G := by dsimp only [G]; rw [← SchwartzMap.fourier_coe]; exact (𝓕 g).integrable
  have hK : Integrable K (μ.prod volume) := by
    refine ((ha.norm.mul_prod hGi.norm).const_mul (∫ y, ‖f y‖)).mono' ?_ (.of_forall fun p ↦ ?_)
    · exact ((ha.aestronglyMeasurable.comp_fst.mul
        (hF.measurable.comp (measurable_snd.sub (hs.comp measurable_fst))).aestronglyMeasurable).mul
        (Complex.continuous_conj.measurable.comp (hG.measurable.comp measurable_snd)
          ).aestronglyMeasurable)
    · simp only [K, norm_mul, Complex.norm_conj]
      calc
        _ ≤ ‖a p.1‖ * (∫ y, ‖f y‖) * ‖G p.2‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.norm_fourier_le_integral_norm _ _) (norm_nonneg _)) (norm_nonneg _)
        _ = _ := by ring
  have hfg : Integrable (fun y ↦ f y * conj (g y)) := by
    have hg : MemLp (fun y ↦ conj (g y)) 2 volume :=
      (g.memLp 2 (by norm_num) volume).mono
        (Complex.continuous_conj.comp g.continuous).aestronglyMeasurable
        (.of_forall fun y ↦ (Complex.norm_conj _).le)
    exact (f.memLp 2 (by norm_num) volume).integrable_mul hg
  have hL : Integrable L (μ.prod volume) := by
    refine (ha.norm.mul_prod hfg.norm).mono' ?_ (.of_forall fun p ↦ ?_)
    · have hp := continuous_shiftPhase.measurable.comp ((hs.comp measurable_fst).prodMk
        (measurable_snd : Measurable (Prod.snd : Z × Space → Space)))
      exact ha.aestronglyMeasurable.comp_fst.mul
        (((hp.mul (f.continuous.measurable.comp measurable_snd)).mul
          (Complex.continuous_conj.measurable.comp (g.continuous.measurable.comp measurable_snd))
          ).aestronglyMeasurable)
    · simp only [L, norm_mul, norm_shiftPhase, one_mul, le_refl]
  calc
    _ = ∫ p, K p ∂(μ.prod volume) := by
      rw [integral_prod_symm _ hK]
      simp only [K, ← integral_mul_const, F, G]
    _ = ∫ p, L p ∂(μ.prod volume) := by
      rw [integral_prod _ hK, integral_prod _ hL]
      apply integral_congr_ae
      filter_upwards with z
      simp only [K, L, mul_assoc, integral_const_mul]
      congr 1
      simpa only [F, G, mul_assoc] using integral_fourier_sub_mul_conj_fourier_eq f g (s z)
    _ = _ := by
      rw [integral_prod_symm _ hL]
      apply integral_congr_ae
      filter_upwards with y
      simp only [L, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with z
      ring

private theorem fourier_lineDeriv_apply (b : SchwartzMap Space ℂ) (d x : Space) :
    𝓕 ((∂_{d} b : SchwartzMap Space ℂ) : Space → ℂ) x =
      ((2 * Real.pi : ℝ) * ⟪x, d⟫ : ℝ) * Complex.I * 𝓕 (b : Space → ℂ) x := by
  rw [← SchwartzMap.fourier_coe, SchwartzMap.fourier_lineDerivOp_eq]
  have ht : (inner ℝ · d).HasTemperateGrowth := ((innerSL ℝ).flip d).hasTemperateGrowth
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply ht, Complex.real_smul,
    smul_eq_mul, SchwartzMap.fourier_coe]
  push_cast
  ring

/-- The mixed input–output frequency kernel is exactly the pairing of
physical directional derivatives against the inverse shift coefficient.
The factor (2π)² converts the two Fourier frequencies to physical derivatives. -/
theorem integral_mixed_frequency_eq_physical_derivatives
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
    {a : Z → ℂ} {s : Z → Space} (ha : Integrable a μ) (hs : Measurable s)
    (f g : SchwartzMap Space ℂ) (u v : Space) :
    (∫ ξ, (∫ z, a z * ((2 * Real.pi : ℝ) ^ 2 * ⟪ξ - s z, u⟫ * ⟪ξ, v⟫ : ℝ) *
      𝓕 (f : Space → ℂ) (ξ - s z) ∂μ) * conj (𝓕 (g : Space → ℂ) ξ)) =
      ∫ y, (∫ z, shiftPhase (s z) y * a z ∂μ) *
        fderiv ℝ f y u * conj (fderiv ℝ g y v) := by
  have h := integral_shift_mul_conj_eq ha hs (∂_{u} f) (∂_{v} g)
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [fourier_lineDeriv_apply, map_mul, Complex.conj_ofReal, Complex.conj_I, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with z
  push_cast
  linear_combination (a z * (2 * (Real.pi : ℂ)) ^ 2 * (↑⟪ξ - s z, u⟫) *
    (↑⟪ξ, v⟫) * 𝓕 (f : Space → ℂ) (ξ - s z) * conj (𝓕 (g : Space → ℂ) ξ)) *
      Complex.I_sq

/-- The compact Fourier realization of a real symbol is symmetric on tests
with integrable frequency moments. The input can grow polynomially, which
allows it to be the result of a preceding Weyl action. -/
theorem integral_compactWeylShiftAmplitude_mul_conj_eq {T : Type*}
    (c : T × Space → ℂ) (q : T × Space × Space → ℂ) (t : T)
    (hc : ∀ t ξ, conj (c (t, ξ)) = c (t, ξ))
    (hq : ∀ t y ξ, conj (q (t, y, ξ)) = q (t, y, ξ))
    {v w : Space → ℂ} {A : Space → ℝ} {m n : ℕ} {D : ℝ}
    (hDm : 0 ≤ D) (hv : Measurable v) (hw : Measurable w)
    (hAmp : Measurable (fun p : Space × Space ↦ compactWeylShiftAmplitude c q (t, p.1, p.2)))
    (hA : ∀ z η, ‖compactWeylShiftAmplitude c q (t, z, η)‖ ≤ A z * (1 + ‖η‖) ^ m)
    (hvD : ∀ η, ‖v η‖ ≤ D * (1 + ‖η‖) ^ n)
    (hAi : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (m + n)) (volume + Measure.dirac 0))
    (hwi : Integrable (fun ξ ↦ (1 + ‖ξ‖) ^ (m + n) * ‖w ξ‖)) :
    let a := fun z ξ ↦ compactWeylShiftAmplitude c q (t, z, ξ)
    let μ : Measure Space := volume + Measure.dirac 0
    (∫ ξ, weylFourierOp μ a v ξ * conj (w ξ)) =
      ∫ ξ, v ξ * conj (weylFourierOp μ a w ξ) := by
  dsimp only
  let μ : Measure Space := volume + Measure.dirac 0
  let a := fun z ξ ↦ compactWeylShiftAmplitude c q (t, z, ξ)
  have hμ : Measure.map (fun z : Space ↦ -z) μ = μ := by
    rw [show μ = volume + Measure.dirac 0 from rfl, Measure.map_add _ _ measurable_neg,
      (Measure.measurePreserving_neg (volume : Measure Space)).map_eq,
      Measure.map_dirac (0 : Space), neg_zero]
  apply integral_weylFourierOp_mul_conj_eq_of_hermitian hμ
    (conj_compactWeylShiftAmplitude_neg c q hc hq t)
  have hA₀ (z : Space) : 0 ≤ A z := by
    simpa only [norm_zero, add_zero, one_pow, mul_one] using
      (norm_nonneg _).trans (hA z 0)
  refine ((hAi.mul_prod hwi).const_mul D).mono' ?_ (.of_forall fun p ↦ ?_)
  · have harg : Measurable (fun p : Space × Space ↦
        (p.1, p.2 - (1 / 2 : ℝ) • p.1)) := by fun_prop
    have hvarg : Measurable (fun p : Space × Space ↦ p.2 - p.1) := by fun_prop
    exact (((hAmp.comp harg).mul (hv.comp hvarg)).mul
      (Complex.continuous_conj.measurable.comp (hw.comp measurable_snd))).aestronglyMeasurable
  · obtain ⟨z, ξ⟩ := p
    have hs (r : ℝ) (hr : |r| ≤ 1) :
        1 + ‖ξ - r • z‖ ≤ (1 + ‖z‖) * (1 + ‖ξ‖) := by
      have hn : ‖ξ - r • z‖ ≤ ‖ξ‖ + ‖z‖ := by
        refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) hr
      calc
        _ ≤ 1 + (‖ξ‖ + ‖z‖) := add_le_add_right hn _
        _ ≤ _ := by nlinarith only [mul_nonneg (norm_nonneg z) (norm_nonneg ξ)]
    let P := (1 + ‖z‖) * (1 + ‖ξ‖)
    have hq' : ‖a z (ξ - (1 / 2 : ℝ) • z)‖ ≤ A z * P ^ m :=
      (hA _ _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (hs (1 / 2) (by norm_num)) _) (hA₀ _))
    have hv' : ‖v (ξ - z)‖ ≤ D * P ^ n := (hvD _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by simpa only [one_smul] using hs 1 (by norm_num)) _) hDm)
    simp only [norm_mul, Complex.norm_conj]
    calc
      _ ≤ (A z * P ^ m) * (D * P ^ n) * ‖w ξ‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hq' hv' (norm_nonneg _) (mul_nonneg (hA₀ _) (by dsimp [P]; positivity))) (norm_nonneg _)
      _ = _ := by
        dsimp only [P]
        rw [mul_pow, mul_pow, pow_add, pow_add]
        ring

/-- The midpoint metric correction is bounded on spatial Fourier L² by the
second absolute moment of the metric amplitude in Fourier coordinates. -/
theorem memLp_weylShiftIntegral_metric_correction
    {μ : Measure Space} [SFinite μ]
    {B : Space → Space →L[ℝ] Space →L[ℝ] ℂ} {A : Space → ℝ} {v : Space → ℂ}
    (hB : Measurable B) (hs : ∀ z ξ η, B z ξ η = B z η ξ)
    (hA : ∀ᵐ z ∂μ, ‖B z‖ ≤ A z)
    (hm : Integrable (fun z ↦ (1 / 4 : ℝ) * (A z * ‖z‖ ^ 2)) μ)
    (hvi : MemLp v 2 volume) :
    let e := fun ξ ↦ ∫ z, (B z (ξ - (1 / 2 : ℝ) • z) (ξ - (1 / 2 : ℝ) • z) -
      B z ξ (ξ - z)) * v (ξ - z) ∂μ
    (∀ᵐ ξ ∂(volume : Measure Space), Integrable (fun z ↦ (B z (ξ - (1 / 2 : ℝ) • z)
      (ξ - (1 / 2 : ℝ) • z) - B z ξ (ξ - z)) * v (ξ - z)) μ) ∧
    MemLp e 2 volume ∧ lpNorm e 2 volume ≤
      (∫ z, (1 / 4 : ℝ) * (A z * ‖z‖ ^ 2) ∂μ) * lpNorm v 2 volume := by
  have h := memLp_weylShiftIntegral (μ := μ) 0 0
    (q := fun z (_ : Space) ↦ (1 / 4 : ℝ) • B z z z)
    (A := fun z ↦ (1 / 4 : ℝ) * (A z * ‖z‖ ^ 2))
    (v := v) ?_ ?_ ?_ ?_
  · simpa only [sub_zero, Real.rpow_zero, one_smul, weylShiftIntegral, abs_zero, add_zero, mul_one,
      weyl_midpoint_metric_sub_gradient _ (hs _)] using h
  · have he : Continuous (fun p : (Space →L[ℝ] Space →L[ℝ] ℂ) × Space ↦ p.1 p.2 p.2) :=
      (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
    exact ((he.measurable.comp (hB.prodMk measurable_id)).comp measurable_fst).const_smul (1 / 4 : ℝ)
  · filter_upwards [hA] with z hz x
    simp only [Real.rpow_zero, mul_one, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), sq]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [← mul_assoc]
    exact (ContinuousLinearMap.le_opNorm (B z z) z).trans <|
      mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.le_opNorm (B z) z).trans <|
          mul_le_mul_of_nonneg_right hz (norm_nonneg z)) (norm_nonneg z)
  · simpa only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one] using hm
  · simpa only [Real.rpow_zero, one_smul] using hvi

/-- For a metric entry with spatially constant exterior, the mixed-frequency
gradient kernel pairs exactly to that entry of the physical gradient form. -/
theorem integral_compact_metric_entry_eq_physical_derivatives
    (b₀ : ℂ) (b : Space → ℂ) (hb : ContDiff ℝ 8 b) (hbc : HasCompactSupport b)
    (f g : SchwartzMap Space ℂ) (u v : Space)
    (ha : Integrable (fun z ↦ compactWeylShiftAmplitude
      (fun _ : Unit × Space ↦ b₀) (fun p : Unit × Space × Space ↦ b p.2.1) ((), z, 0))
      (volume + Measure.dirac 0)) :
    let a := fun z ↦ compactWeylShiftAmplitude
      (fun _ : Unit × Space ↦ b₀) (fun p : Unit × Space × Space ↦ b p.2.1) ((), z, 0)
    (∫ ξ, (∫ z, a z * ((2 * Real.pi : ℝ) ^ 2 * ⟪ξ - z, u⟫ * ⟪ξ, v⟫ : ℝ) *
      𝓕 (f : Space → ℂ) (ξ - z) ∂(volume + Measure.dirac 0)) *
      conj (𝓕 (g : Space → ℂ) ξ)) =
      ∫ y, (b₀ + b y) * fderiv ℝ f y u * conj (fderiv ℝ g y v) := by
  dsimp only
  have hpair := integral_mixed_frequency_eq_physical_derivatives ha measurable_id f g u v
  simp only [id_eq] at hpair
  rw [hpair]
  apply integral_congr_ae
  filter_upwards with y
  have h := integral_compactWeylShiftAmplitude (fun _ : Unit × Space ↦ b₀)
    (fun p : Unit × Space × Space ↦ b p.2.1) () y 0 hb hbc
  have he : (∫ z, shiftPhase z y * compactWeylShiftAmplitude
      (fun _ : Unit × Space ↦ b₀) (fun p : Unit × Space × Space ↦ b p.2.1) ((), z, 0)
      ∂(volume + Measure.dirac 0)) = b₀ + b y := by
    simpa only [shiftPhase, smul_eq_mul] using h
  simp only [he]

private theorem exists_schwartz_midpoint_test (f g : SchwartzMap Space ℂ) (η : Space) :
    ∃ k : SchwartzMap Space ℂ, ∀ z,
      k z = f (η - (1 / 2 : ℝ) • z) * conj (g (η + (1 / 2 : ℝ) • z)) := by
  have hanti (r : ℝ) (hr : |r| = 1 / 2) :
      AntilipschitzWith 2 (fun z : Space ↦ η + r • z) := by
    intro x y
    simp only [edist_dist, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_eq_abs, hr]
    rw [ENNReal.ofReal_mul (by norm_num)]
    rw [← mul_assoc, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
    change _ ≤ (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ * _
    rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have ht (r : ℝ) : (fun z : Space ↦ η + r • z).HasTemperateGrowth := by fun_prop
  let F := SchwartzMap.compCLMOfAntilipschitz ℝ (ht (-(1 / 2))) (hanti (-(1 / 2)) (by norm_num)) f
  let G := (SchwartzMap.compCLMOfAntilipschitz ℝ (ht (1 / 2)) (hanti (1 / 2) (by norm_num)) g
    ).postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  refine ⟨SchwartzMap.smulLeftCLM ℂ (G : Space → ℂ) F, fun z ↦ ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply G.hasTemperateGrowth]
  simp only [F, G, SchwartzMap.compCLMOfAntilipschitz_apply, Function.comp_apply,
    SchwartzMap.postcompCLM_apply, smul_eq_mul, neg_smul, ← sub_eq_add_neg]
  exact mul_comm _ _

private theorem integral_shift_test_eq_inverse_symbol
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
    {a : Z → ℂ} {s : Z → Space} (ha : Integrable a μ) (hs : Measurable s)
    (k : SchwartzMap Space ℂ) :
    (∫ z, a z * k (s z) ∂μ) =
      ∫ y, (∫ z, shiftPhase (s z) y * a z ∂μ) * 𝓕 (k : Space → ℂ) y := by
  let K (p : Z × Space) := a p.1 * (shiftPhase (s p.1) p.2 * 𝓕 (k : Space → ℂ) p.2)
  have hp := continuous_shiftPhase.measurable.comp ((hs.comp measurable_fst).prodMk
    (measurable_snd : Measurable (Prod.snd : Z × Space → Space)))
  have hKi : Integrable K (μ.prod volume) := by
    have hk : Integrable (𝓕 k : SchwartzMap Space ℂ) volume := (𝓕 k).integrable
    have h := ha.norm.mul_prod hk.norm
    refine h.mono' (ha.aestronglyMeasurable.comp_fst.mul
      ((hp.mul ((𝓕 k).continuous.measurable.comp measurable_snd)).aestronglyMeasurable))
      (.of_forall fun p ↦ ?_)
    dsimp only [K]
    simp only [norm_mul, norm_shiftPhase, one_mul, ← SchwartzMap.fourier_coe, le_refl]
  have hi (z : Z) : (∫ y, shiftPhase (s z) y * 𝓕 (k : Space → ℂ) y) = k (s z) := by
    have hkInv : (𝓕⁻ (𝓕 k : SchwartzMap Space ℂ) : SchwartzMap Space ℂ) = k := fourierInv_fourier_eq k
    have h := congrArg (fun a : SchwartzMap Space ℂ ↦ a (s z)) hkInv
    simpa only [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq',
      shiftPhase, smul_eq_mul, real_inner_comm (s z)] using h
  calc
    _ = ∫ p, K p ∂(μ.prod volume) := by
      rw [integral_prod _ hKi]
      simp only [K, integral_const_mul, hi]
    _ = _ := by
      rw [integral_prod_symm _ hKi]
      apply integral_congr_ae
      filter_upwards with y
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with z
      dsimp only [K]
      ring

/-- Two shift realizations of the same symbol have identical Weyl pairings.
The shift measures can be different and can retain several shifts as separate
parameters. The hypothesis compares the physical symbols by their inverse
Fourier integrals at every midpoint frequency. -/
theorem integral_weyl_pairing_eq_of_shift_symbols_eq
    {Z Z' : Type*} [MeasurableSpace Z] [MeasurableSpace Z']
    {μ : Measure Z} {ν : Measure Z'} [SFinite μ] [SFinite ν]
    {a : Z → Space → ℂ} {b : Z' → Space → ℂ} {s : Z → Space} {r : Z' → Space}
    (hs : Measurable s) (hr : Measurable r)
    (ha : ∀ η, Integrable (fun z ↦ a z η) μ) (hb : ∀ η, Integrable (fun z ↦ b z η) ν)
    (heq : ∀ η y, (∫ z, shiftPhase (s z) y * a z η ∂μ) =
      ∫ z, shiftPhase (r z) y * b z η ∂ν)
    (f g : SchwartzMap Space ℂ) :
    (∫ η, ∫ z, a z η * (f (η - (1 / 2 : ℝ) • s z) * conj (g (η + (1 / 2 : ℝ) • s z))) ∂μ) =
      ∫ η, ∫ z, b z η * (f (η - (1 / 2 : ℝ) • r z) * conj (g (η + (1 / 2 : ℝ) • r z))) ∂ν := by
  apply integral_congr_ae
  filter_upwards with η
  obtain ⟨k, hk⟩ := exists_schwartz_midpoint_test f g η
  simp_rw [← hk, integral_shift_test_eq_inverse_symbol (ha η) hs,
    integral_shift_test_eq_inverse_symbol (hb η) hr, heq]

private theorem integral_weyl_pairing_eq_midpoint
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
    (a : Z → Space → ℂ) (s : Z → Space) (hs : Measurable s) (f g : Space → ℂ)
    (hK : Integrable (fun p : Z × Space ↦ a p.1 (p.2 - (1 / 2 : ℝ) • s p.1) *
      (f (p.2 - s p.1) * conj (g p.2))) (μ.prod volume)) :
    (∫ ξ, (∫ z, a z (ξ - (1 / 2 : ℝ) • s z) * f (ξ - s z) ∂μ) * conj (g ξ)) =
      ∫ η : Space, (∫ z, a z η * (f (η - (1 / 2 : ℝ) • s z) * conj (g (η + (1 / 2 : ℝ) • s z))) ∂μ) := by
  let M (p : Z × Space) := (p.1, p.2 + (1 / 2 : ℝ) • s p.1)
  have hMP : MeasurePreserving M (μ.prod (volume : Measure Space)) (μ.prod volume) :=
    MeasurePreserving.skew_product (g := fun z ξ ↦ ξ + (1 / 2 : ℝ) • s z)
      (MeasurePreserving.id μ)
      (measurable_snd.add ((hs.comp measurable_fst).const_smul (1 / 2 : ℝ)))
      (.of_forall fun z ↦ map_add_right_eq_self volume _)
  have hM : Integrable (fun p : Z × Space ↦ a p.1 p.2 *
      (f (p.2 - (1 / 2 : ℝ) • s p.1) * conj (g (p.2 + (1 / 2 : ℝ) • s p.1))))
      (μ.prod volume) := (hMP.integrable_comp_of_integrable hK).congr (.of_forall fun p ↦ by
    obtain ⟨z, η⟩ := p
    dsimp only [M, Function.comp_apply]
    have hd : (1 / 2 : ℝ) • s z + (1 / 2 : ℝ) • s z = s z := by
      rw [← add_smul]
      norm_num
    have he : η + (1 / 2 : ℝ) • s z - s z = η - (1 / 2 : ℝ) • s z := by
      calc
        _ = η + (1 / 2 : ℝ) • s z - ((1 / 2 : ℝ) • s z + (1 / 2 : ℝ) • s z) :=
          congrArg (fun d ↦ η + (1 / 2 : ℝ) • s z - d) hd.symm
        _ = _ := by abel
    rw [add_sub_cancel_right, he])
  calc
    _ = ∫ z, (∫ ξ : Space, a z (ξ - (1 / 2 : ℝ) • s z) *
        (f (ξ - s z) * conj (g ξ))) ∂μ := by
      simp_rw [← integral_mul_const, mul_assoc]
      exact (integral_integral_swap hK).symm
    _ = ∫ z, (∫ η : Space, a z η * (f (η - (1 / 2 : ℝ) • s z) *
        conj (g (η + (1 / 2 : ℝ) • s z)))) ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      let d := (1 / 2 : ℝ) • s z
      let k (ξ : Space) := a z (ξ - d) * (f (ξ - s z) * conj (g ξ))
      change (∫ ξ, k ξ) = _
      rw [← integral_add_right_eq_self k d]
      apply integral_congr_ae
      filter_upwards with η
      have hd : d + d = s z := by dsimp only [d]; rw [← add_smul]; norm_num
      have he : η + d - s z = η - d := by rw [← hd]; abel
      simp only [k, add_sub_cancel_right, he, d]
    _ = _ := integral_integral_swap hM

/-- The Weyl pairing depends only on the inverse spatial Fourier symbol. This
compares the two-shift product representation with a one-shift realization
without invoking a choice of a density for the sum of the shifts. -/
theorem integral_weyl_pairing_eq_of_inverse_symbol_eq
    {Z Z' : Type*} [MeasurableSpace Z] [MeasurableSpace Z']
    {μ : Measure Z} {ν : Measure Z'} [SFinite μ] [SFinite ν]
    {a : Z → Space → ℂ} {b : Z' → Space → ℂ} {s : Z → Space} {r : Z' → Space}
    (hs : Measurable s) (hr : Measurable r)
    (ha : ∀ η, Integrable (fun z ↦ a z η) μ) (hb : ∀ η, Integrable (fun z ↦ b z η) ν)
    (heq : ∀ η y, (∫ z, shiftPhase (s z) y * a z η ∂μ) =
      ∫ z, shiftPhase (r z) y * b z η ∂ν)
    (f g : SchwartzMap Space ℂ)
    (hA : Integrable (fun p : Z × Space ↦ a p.1 (p.2 - (1 / 2 : ℝ) • s p.1) *
      (f (p.2 - s p.1) * conj (g p.2))) (μ.prod volume))
    (hB : Integrable (fun p : Z' × Space ↦ b p.1 (p.2 - (1 / 2 : ℝ) • r p.1) *
      (f (p.2 - r p.1) * conj (g p.2))) (ν.prod volume)) :
    (∫ ξ, (∫ z, a z (ξ - (1 / 2 : ℝ) • s z) * f (ξ - s z) ∂μ) * conj (g ξ)) =
      ∫ ξ, (∫ z, b z (ξ - (1 / 2 : ℝ) • r z) * f (ξ - r z) ∂ν) * conj (g ξ) := by
  rw [integral_weyl_pairing_eq_midpoint a s hs f g hA,
    integral_weyl_pairing_eq_midpoint b r hr f g hB]
  exact integral_weyl_pairing_eq_of_shift_symbols_eq hs hr ha hb heq f g

/-- The inverse symbol of the principal Weyl square is the pointwise square
of the original inverse symbol. The total Fourier shift is the sum of the
two component shifts in Mathlib's normalization. -/
theorem integral_shiftPhase_principal_square
    {μ : Measure Space} [SFinite μ] (a : Space → ℂ) (y : Space) :
    (∫ p : Space × Space, shiftPhase (p.1 + p.2) y * (a p.1 * a p.2) ∂(μ.prod μ)) =
      (∫ z, shiftPhase z y * a z ∂μ) ^ 2 := by
  have hphase (z w : Space) : shiftPhase (z + w) y = shiftPhase z y * shiftPhase w y := by
    simp only [shiftPhase, inner_add_left]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hphase, mul_mul_mul_comm]
  rw [integral_prod_mul (f := fun z ↦ shiftPhase z y * a z)
    (g := fun z ↦ shiftPhase z y * a z), pow_two]

/-- Identification of the principal Weyl square against a realization of the
squared physical symbol, including the exterior atom when present. -/
theorem integral_weylPairIntegral_square_eq_of_inverse_symbol
    {μ ν : Measure Space} [SFinite μ] [SFinite ν] {a b : Space → Space → ℂ}
    (ha : ∀ η, Integrable (fun z ↦ a z η) μ) (hb : ∀ η, Integrable (fun z ↦ b z η) ν)
    (hSymbol : ∀ η y, (∫ z, shiftPhase z y * a z η ∂μ) ^ 2 =
      ∫ z, shiftPhase z y * b z η ∂ν)
    (f g : SchwartzMap Space ℂ)
    (hK : Integrable (fun p : (Space × Space) × Space ↦
      a p.1.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
        a p.1.2 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
        (f (p.2 - (p.1.1 + p.1.2)) * conj (g p.2))) ((μ.prod μ).prod volume))
    (hL : Integrable (fun p : Space × Space ↦ b p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      (f (p.2 - p.1) * conj (g p.2))) (ν.prod volume)) :
    (∫ ξ, weylPairIntegral μ μ (fun p η ↦ a p.1 η * a p.2 η) f ξ * conj (g ξ)) =
      ∫ ξ, weylFourierOp ν b f ξ * conj (g ξ) := by
  have hEq (η y : Space) :
      (∫ p : Space × Space, shiftPhase (p.1 + p.2) y * (a p.1 η * a p.2 η) ∂(μ.prod μ)) =
        ∫ z, shiftPhase z y * b z η ∂ν :=
    (integral_shiftPhase_principal_square (fun z ↦ a z η) y).trans (hSymbol η y)
  exact integral_weyl_pairing_eq_of_inverse_symbol_eq (measurable_fst.add measurable_snd)
    measurable_id (fun η ↦ (ha η).mul_prod (ha η)) hb hEq f g hK hL

private theorem norm_integral_mul_conj_le {v w : Space → ℂ}
    (hv : MemLp v 2 volume) (hw : MemLp w 2 volume) :
    ‖∫ ξ, v ξ * conj (w ξ)‖ ≤ lpNorm v 2 volume * lpNorm w 2 volume := by
  have hm := hv.aestronglyMeasurable.mul
    (Complex.continuous_conj.comp_aestronglyMeasurable hw.aestronglyMeasurable)
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
    (p := 2) (q := 2) (r := 1) (fun v w : ℂ ↦ v * conj w) 1
    (continuous_fst.mul (Complex.continuous_conj.comp continuous_snd))
    hv.aestronglyMeasurable hw.aestronglyMeasurable
    (.of_forall fun _ ↦ by rw [norm_mul, Complex.norm_conj, NNReal.coe_one, one_mul])
  have hn := ENNReal.toReal_mono (by simpa using (ENNReal.mul_ne_top hv.eLpNorm_ne_top
    hw.eLpNorm_ne_top)) h
  calc
    _ ≤ ∫ ξ, ‖v ξ * conj (w ξ)‖ := norm_integral_le_integral_norm _
    _ = lpNorm (fun ξ ↦ v ξ * conj (w ξ)) 1 volume := (lpNorm_one_eq_integral_norm hm).symm
    _ ≤ _ := by
      simpa only [← toReal_eLpNorm, ENNReal.toReal_mul, ENNReal.coe_one, one_mul] using hn

/-- The order-zero Weyl square remainder controls the difference between
the squared Weyl norm and the pairing of the principal product. The
self-adjoint pairing is justified by absolute integrability of the
composition's outer pairing kernel. -/
theorem norm_weyl_square_sub_principal_pairing_le
    {μ : Measure Space} [IsFiniteMeasure μ] {a : Space → Space → ℂ} {v : Space → ℂ}
    (ha : WeylAmplitudeBounds a 1) (hμ : Measure.map (fun z : Space ↦ -z) μ = μ)
    (hreal : ∀ z η, conj (a (-z) η) = a z η)
    (hm : Integrable (weylPairMoment 0 0) μ)
    (hv : Measurable v) (hv₂ : MemLp v 2 volume) {D : ℝ} (hvD : ∀ ξ, ‖v ξ‖ ≤ D)
    (hK : Integrable (fun p : Space × Space ↦ a p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      weylFourierOp μ a v (p.2 - p.1) * conj (v p.2)) (μ.prod volume)) :
    let P := weylPairIntegral μ μ (fun p η ↦ a p.1 η * a p.2 η) v
    ‖(lpNorm (weylFourierOp μ a v) 2 volume ^ 2 : ℝ) -
      ∫ ξ, P ξ * conj (v ξ)‖ ≤
      (((ha.C₂ * ha.C₀ + ha.C₀ * ha.C₂) / 8 + ha.C₁ * ha.C₁ / 4) *
        (∫ z, weylPairMoment 0 0 z ∂μ) ^ 2) * lpNorm v 2 volume ^ 2 := by
  let W := weylFourierOp μ a v
  let P := weylPairIntegral μ μ (fun p η ↦ a p.1 η * a p.2 η) v
  let E := fun ξ ↦ weylFourierOp μ a W ξ - P ξ
  have hE := lpNorm_weylFourierOp_sq_sub_pointwise_product_le ha hm hv hv₂ hvD
  have hI : Integrable (fun ξ ↦ weylFourierOp μ a W ξ * conj (v ξ)) := by
    simpa only [W, weylFourierOp, integral_mul_const] using hK.integral_prod_right
  have hWm : AEStronglyMeasurable W volume := by
    have ha' : Measurable (fun p : Space × Space ↦ a p.2 (p.1 - (1 / 2 : ℝ) • p.2)) :=
      ha.measurable.comp (show Measurable (fun p : Space × Space ↦
        (p.2, p.1 - (1 / 2 : ℝ) • p.2)) by fun_prop)
    exact ((ha'.mul (hv.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable
      |>.integral_prod_right' (ν := μ)).aestronglyMeasurable
  have hWsq : (↑(lpNorm W 2 volume ^ 2) : ℂ) = ∫ ξ, W ξ * conj (W ξ) := by
    have he (ξ : Space) : W ξ * conj (W ξ) = (↑(‖W ξ‖ ^ 2) : ℂ) :=
      (Complex.mul_conj (W ξ)).trans (congrArg Complex.ofReal (Complex.sq_norm (W ξ)).symm)
    simp_rw [he]
    rw [integral_complex_ofReal (f := fun ξ : Space ↦ ‖W ξ‖ ^ 2) (μ := volume)]
    congr 1
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top hWm]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hvconj : MemLp (fun ξ ↦ conj (v ξ)) 2 volume :=
    hv₂.mono (Complex.continuous_conj.comp_aestronglyMeasurable hv₂.aestronglyMeasurable)
      (.of_forall fun _ ↦ (Complex.norm_conj _).le)
  have hEi : Integrable (fun ξ ↦ E ξ * conj (v ξ)) := hE.1.integrable_mul hvconj
  have hPi : Integrable (fun ξ ↦ P ξ * conj (v ξ)) :=
    (hI.sub hEi).congr (.of_forall fun _ ↦ by dsimp only [E, Pi.sub_apply]; ring)
  change ‖(↑(lpNorm W 2 volume ^ 2) : ℂ) - _‖ ≤ _
  rw [hWsq, ← integral_weylFourierOp_mul_conj_eq_of_hermitian hμ hreal hK,
    ← integral_sub hI hPi]
  simp_rw [← sub_mul]
  calc
    _ ≤ lpNorm E 2 volume * lpNorm v 2 volume := norm_integral_mul_conj_le hE.1 hv₂
    _ ≤ _ := by simpa only [sq, ← mul_assoc] using
      mul_le_mul_of_nonneg_right hE.2 (lpNorm_nonneg (f := v) (μ := volume) (p := 2))

/-- Summing the exact per-entry Fourier pairings gives the physical gradient
form of the matrix coefficient field with spatially constant exterior. -/
theorem sum_integral_compact_metric_eq_physical_gradient
    (b₀ : Fin 3 → Fin 3 → ℂ) (b : Fin 3 → Fin 3 → Space → ℂ)
    (hb : ∀ i j, ContDiff ℝ 8 (b i j)) (hbc : ∀ i j, HasCompactSupport (b i j))
    (f g : SchwartzMap Space ℂ)
    (ha : ∀ i j, Integrable (fun z ↦ compactWeylShiftAmplitude
      (fun _ : Unit × Space ↦ b₀ i j) (fun p : Unit × Space × Space ↦ b i j p.2.1) ((), z, 0))
      (volume + Measure.dirac 0)) :
    let a := fun i j z ↦ compactWeylShiftAmplitude
      (fun _ : Unit × Space ↦ b₀ i j) (fun p : Unit × Space × Space ↦ b i j p.2.1) ((), z, 0)
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    (∑ i, ∑ j, ∫ ξ, (∫ z, a i j z *
      ((2 * Real.pi : ℝ) ^ 2 * ⟪ξ - z, e i⟫ * ⟪ξ, e j⟫ : ℝ) *
      𝓕 (f : Space → ℂ) (ξ - z) ∂(volume + Measure.dirac 0)) *
      conj (𝓕 (g : Space → ℂ) ξ)) =
      ∫ y, ∑ i, ∑ j, (b₀ i j + b i j y) * fderiv ℝ f y (e i) * conj (fderiv ℝ g y (e j)) := by
  dsimp only
  simp_rw [integral_compact_metric_entry_eq_physical_derivatives _ _ (hb _ _) (hbc _ _) _ _ _ _
    (ha _ _)]
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have h (i j : Fin 3) : Integrable (fun y ↦
      (b₀ i j + b i j y) * fderiv ℝ f y (e i) * conj (fderiv ℝ g y (e j))) := by
    let d := ∂_{e i} f
    let d' := ∂_{e j} g
    have hi : MemLp (fun y ↦ conj (d' y)) 2 volume :=
      (d'.memLp 2 (by norm_num) volume).mono
        (Complex.continuous_conj.comp d'.continuous).aestronglyMeasurable
        (.of_forall fun _ ↦ (Complex.norm_conj _).le)
    have hpair : Integrable (fun y ↦ d y * conj (d' y)) :=
      (d.memLp 2 (by norm_num) volume).integrable_mul hi
    let a (z : Space) := compactWeylShiftAmplitude
      (fun _ : Unit × Space ↦ b₀ i j) (fun p : Unit × Space × Space ↦ b i j p.2.1) ((), z, 0)
    let ν : Measure Space := volume + Measure.dirac 0
    have hBound (y : Space) : ‖b₀ i j + b i j y‖ ≤ ∫ z, ‖a z‖ ∂ν := by
      have hInv : (∫ z, shiftPhase z y * a z ∂ν) = b₀ i j + b i j y := by
        simpa only [a, ν, shiftPhase, smul_eq_mul] using
          integral_compactWeylShiftAmplitude (fun _ : Unit × Space ↦ b₀ i j)
            (fun p : Unit × Space × Space ↦ b i j p.2.1) () y 0 (hb i j) (hbc i j)
      rw [← hInv]
      simpa only [norm_mul, norm_shiftPhase, one_mul] using
        norm_integral_le_integral_norm (μ := ν) (fun z ↦ shiftPhase z y * a z)
    simpa only [Pi.add_apply, d, d', SchwartzMap.lineDerivOp_apply_eq_fderiv, ← mul_assoc] using
      hpair.bdd_mul ((continuous_const.add (hb i j).continuous).aestronglyMeasurable)
        (.of_forall hBound)
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ h i j))]
  exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ (fun j _ ↦ h i j)).symm

private theorem integrable_mixed_metric_pairing_kernel
    {μ : Measure Space} {a : Space → ℂ} (ha : Integrable a μ)
    (f g : SchwartzMap Space ℂ) (u v : Space) :
    Integrable (fun p : Space × Space ↦ a p.1 *
      ((2 * Real.pi : ℝ) ^ 2 * ⟪p.2 - p.1, u⟫ * ⟪p.2, v⟫ : ℝ) *
      𝓕 (f : Space → ℂ) (p.2 - p.1) * conj (𝓕 (g : Space → ℂ) p.2)) (μ.prod volume) := by
  let F := 𝓕 (∂_{u} f : SchwartzMap Space ℂ)
  let G := 𝓕 (∂_{v} g : SchwartzMap Space ℂ)
  have hg : Integrable G volume := G.integrable
  have h : Integrable (fun p : Space × Space ↦ a p.1 * F (p.2 - p.1) * conj (G p.2))
      (μ.prod volume) := by
    refine ((ha.norm.mul_prod hg.norm).const_mul (SchwartzMap.seminorm ℝ 0 0 F)).mono'
      ?_ (.of_forall fun p ↦ ?_)
    · exact (ha.aestronglyMeasurable.comp_fst.mul
        (F.continuous.measurable.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable
        ).mul (Complex.continuous_conj.comp (G.continuous.comp continuous_snd)).aestronglyMeasurable
    · simp only [norm_mul, Complex.norm_conj]
      calc
        _ ≤ ‖a p.1‖ * SchwartzMap.seminorm ℝ 0 0 F * ‖G p.2‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (F.norm_le_seminorm ℝ _) (norm_nonneg _)) (norm_nonneg _)
        _ = _ := by ring
  refine h.congr (.of_forall fun p ↦ ?_)
  simp only [F, G, SchwartzMap.fourier_coe, fourier_lineDeriv_apply, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  push_cast
  linear_combination -(a p.1 * (2 * (Real.pi : ℂ)) ^ 2 * (↑⟪p.2 - p.1, u⟫) *
    (↑⟪p.2, v⟫) * 𝓕 (f : Space → ℂ) (p.2 - p.1) * conj (𝓕 (g : Space → ℂ) p.2)) *
    Complex.I_sq

/-- The Fourier kernel obtained by contracting the shifted metric matrix
with the output and input frequencies gives the physical gradient form.
Each coordinate derivative contributes its own factor of 2π. -/
theorem integral_compact_metric_mixed_eq_physical_gradient
    (b₀ : Fin 3 → Fin 3 → ℂ) (b : Fin 3 → Fin 3 → Space → ℂ)
    (hb : ∀ i j, ContDiff ℝ 8 (b i j)) (hbc : ∀ i j, HasCompactSupport (b i j))
    (f g : SchwartzMap Space ℂ)
    (ha : ∀ i j, Integrable (fun z ↦ compactWeylShiftAmplitude
      (fun _ : Unit × Space ↦ b₀ i j) (fun p : Unit × Space × Space ↦ b i j p.2.1) ((), z, 0))
      (volume + Measure.dirac 0)) :
    let a := fun i j z ↦ compactWeylShiftAmplitude
      (fun _ : Unit × Space ↦ b₀ i j) (fun p : Unit × Space × Space ↦ b i j p.2.1) ((), z, 0)
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    (∫ ξ, (∫ z, (∑ i, ∑ j, a i j z *
      ((2 * Real.pi : ℝ) ^ 2 * ⟪ξ - z, e i⟫ * ⟪ξ, e j⟫ : ℝ)) *
      𝓕 (f : Space → ℂ) (ξ - z) ∂(volume + Measure.dirac 0)) *
      conj (𝓕 (g : Space → ℂ) ξ)) =
      ∫ y, ∑ i, ∑ j, (b₀ i j + b i j y) * fderiv ℝ f y (e i) * conj (fderiv ℝ g y (e j)) := by
  let a := fun i j z ↦ compactWeylShiftAmplitude
    (fun _ : Unit × Space ↦ b₀ i j) (fun p : Unit × Space × Space ↦ b i j p.2.1) ((), z, 0)
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let μ : Measure Space := volume + Measure.dirac 0
  let K (i j : Fin 3) (p : Space × Space) := a i j p.1 *
    ((2 * Real.pi : ℝ) ^ 2 * ⟪p.2 - p.1, e i⟫ * ⟪p.2, e j⟫ : ℝ) *
    𝓕 (f : Space → ℂ) (p.2 - p.1) * conj (𝓕 (g : Space → ℂ) p.2)
  have hK (i j : Fin 3) : Integrable (K i j) (μ.prod volume) :=
    integrable_mixed_metric_pairing_kernel (ha i j) f g (e i) (e j)
  have hKs : Integrable (fun p ↦ ∑ i, ∑ j, K i j p) (μ.prod volume) :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hK i j
  dsimp only
  have h := sum_integral_compact_metric_eq_physical_gradient b₀ b hb hbc f g ha
  rw [← h]
  change _ = ∑ i, ∑ j, ∫ ξ, (∫ z, a i j z *
    ((2 * Real.pi : ℝ) ^ 2 * ⟪ξ - z, e i⟫ * ⟪ξ, e j⟫ : ℝ) *
    𝓕 (f : Space → ℂ) (ξ - z) ∂μ) * conj (𝓕 (g : Space → ℂ) ξ)
  simp_rw [← integral_mul_const]
  calc
    _ = ∫ p, (∑ i, ∑ j, K i j p) ∂(μ.prod volume) := by
      rw [integral_prod_symm _ hKs]
      simp only [K, a, e, μ, Finset.sum_mul]
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hK i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ ↦ hK i j)]
      exact Finset.sum_congr rfl fun j _ ↦ integral_prod_symm _ (hK i j)

/-- The Weyl realization of the metric quadratic symbol pairs to the physical
gradient form up to a bounded correction. The basis relation uses the
physical metric coefficients evaluated at 2π times Fourier frequency. -/
theorem norm_compact_metric_midpoint_sub_physical_gradient_le
    (b₀ : Fin 3 → Fin 3 → ℂ) (b : Fin 3 → Fin 3 → Space → ℂ)
    (hb : ∀ i j, ContDiff ℝ 8 (b i j)) (hbc : ∀ i j, HasCompactSupport (b i j))
    (f g : SchwartzMap Space ℂ)
    (ha : ∀ i j, Integrable (fun z ↦ compactWeylShiftAmplitude
      (fun _ : Unit × Space ↦ b₀ i j) (fun p : Unit × Space × Space ↦ b i j p.2.1) ((), z, 0))
      (volume + Measure.dirac 0))
    {B : Space → Space →L[ℝ] Space →L[ℝ] ℂ} {A : Space → ℝ}
    (hB : Measurable B) (hs : ∀ z ξ η, B z ξ η = B z η ξ)
    (hCoeff : ∀ z i j, B z (EuclideanSpace.basisFun (Fin 3) ℝ j)
      (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      ((2 * Real.pi : ℝ) ^ 2 : ℝ) • compactWeylShiftAmplitude
        (fun _ : Unit × Space ↦ b₀ i j) (fun p : Unit × Space × Space ↦ b i j p.2.1) ((), z, 0))
    (hA : ∀ᵐ z ∂(volume + Measure.dirac 0), ‖B z‖ ≤ A z)
    (hm : Integrable (fun z ↦ (1 / 4 : ℝ) * (A z * ‖z‖ ^ 2)) (volume + Measure.dirac 0)) :
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    let μ : Measure Space := volume + Measure.dirac 0
    let F := 𝓕 (f : Space → ℂ)
    let G := 𝓕 (g : Space → ℂ)
    ‖(∫ ξ, weylFourierOp μ (fun z η ↦ B z η η) F ξ * conj (G ξ)) -
      ∫ y, ∑ i, ∑ j, (b₀ i j + b i j y) * fderiv ℝ f y (e i) * conj (fderiv ℝ g y (e j))‖ ≤
      ((∫ z, (1 / 4 : ℝ) * (A z * ‖z‖ ^ 2) ∂μ) * lpNorm F 2 volume) * lpNorm G 2 volume := by
  let a := fun i j z ↦ compactWeylShiftAmplitude
    (fun _ : Unit × Space ↦ b₀ i j) (fun p : Unit × Space × Space ↦ b i j p.2.1) ((), z, 0)
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let μ : Measure Space := volume + Measure.dirac 0
  let F := 𝓕 (f : Space → ℂ)
  let G := 𝓕 (g : Space → ℂ)
  let K (p : Space × Space) := B p.1 p.2 (p.2 - p.1) * F (p.2 - p.1) * conj (G p.2)
  let E (ξ z : Space) :=
    (B z (ξ - (1 / 2 : ℝ) • z) (ξ - (1 / 2 : ℝ) • z) - B z ξ (ξ - z)) * F (ξ - z)
  have hF : MemLp F 2 volume := by
    simpa only [F, SchwartzMap.fourier_coe] using (𝓕 f).memLp 2 (by norm_num) volume
  have hG : MemLp G 2 volume := by
    simpa only [G, SchwartzMap.fourier_coe] using (𝓕 g).memLp 2 (by norm_num) volume
  have hGconj : MemLp (fun ξ ↦ conj (G ξ)) 2 volume :=
    hG.mono (Complex.continuous_conj.comp_aestronglyMeasurable hG.aestronglyMeasurable)
      (.of_forall fun _ ↦ (Complex.norm_conj _).le)
  have hExpand (z x y : Space) : B z x y = ∑ i, ∑ j, a i j z *
      ((2 * Real.pi : ℝ) ^ 2 * ⟪y, e i⟫ * ⟪x, e j⟫ : ℝ) := by
    have hX (w : Space) : B z x w = ∑ j, ⟪e j, x⟫ • B z (e j) w := by
      calc
        _ = (ContinuousLinearMap.apply ℝ ℂ w) (B z (∑ j, ⟪e j, x⟫ • e j)) := by
          rw [e.sum_repr']
          rfl
        _ = _ := by simp only [map_sum, map_smul, ContinuousLinearMap.apply_apply]
    conv_lhs => rw [← e.sum_repr' y]
    simp only [map_sum, map_smul, hX, Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [show B z (e j) (e i) = ((2 * Real.pi : ℝ) ^ 2 : ℝ) • a i j z from hCoeff z i j]
    simp only [Complex.real_smul, real_inner_comm (e i) y, real_inner_comm (e j) x]
    push_cast
    ring
  have hK : Integrable K (μ.prod volume) := by
    have h i j := integrable_mixed_metric_pairing_kernel (ha i j) f g (e i) (e j)
    refine (integrable_finsetSum Finset.univ (fun i _ ↦ integrable_finsetSum Finset.univ (fun j _ ↦ h i j))).congr
      (.of_forall fun p ↦ ?_)
    simp only [K, hExpand, Finset.sum_mul, a, F, G]
  have hphys :
      (∫ ξ, ∫ z, K (z, ξ) ∂μ) =
        ∫ y, ∑ i, ∑ j, (b₀ i j + b i j y) * fderiv ℝ f y (e i) * conj (fderiv ℝ g y (e j)) := by
    simpa only [K, hExpand, e, a, μ, F, G, ← integral_mul_const] using
      integral_compact_metric_mixed_eq_physical_gradient b₀ b hb hbc f g ha
  have hR := memLp_weylShiftIntegral_metric_correction hB hs hA hm hF
  have hRi : Integrable (fun ξ ↦ (∫ z, E ξ z ∂μ) * conj (G ξ)) :=
    hR.2.1.integrable_mul hGconj
  have hPart :
      (∫ ξ, weylFourierOp μ (fun z η ↦ B z η η) F ξ * conj (G ξ)) =
        (∫ ξ, ∫ z, K (z, ξ) ∂μ) + ∫ ξ, (∫ z, E ξ z ∂μ) * conj (G ξ) := by
    rw [← integral_add hK.integral_prod_right hRi]
    apply integral_congr_ae
    filter_upwards [hK.prod_left_ae, hR.1] with ξ hξ hE
    rw [weylFourierOp, ← integral_mul_const, ← integral_mul_const,
      ← integral_add hξ (hE.mul_const _)]
    apply integral_congr_ae
    filter_upwards with z
    dsimp only [K, E]
    ring
  dsimp only
  rw [hPart, ← hphys, add_sub_cancel_left]
  exact (norm_integral_mul_conj_le hR.2.1 hG).trans
    (mul_le_mul_of_nonneg_right hR.2.2 lpNorm_nonneg)

private theorem integral_weylFourierOp_add_unit_atom
    {B : Space → Space →L[ℝ] Space →L[ℝ] ℂ} {v : Space → ℂ}
    (hv : MemLp v 2 volume)
    (hK : Integrable (fun p : Space × Space ↦
      B p.1 (p.2 - (1 / 2 : ℝ) • p.1) (p.2 - (1 / 2 : ℝ) • p.1) *
      (v (p.2 - p.1) * conj (v p.2))) ((volume + Measure.dirac (0 : Space)).prod volume)) :
    let μ : Measure Space := volume + Measure.dirac 0
    let δ (z : Space) : ℂ := Set.indicator ({(0 : Space)} : Set Space) (fun _ ↦ 1) z
    (∫ ξ, weylFourierOp μ (fun z η ↦ δ z + B z η η) v ξ * conj (v ξ)) =
      (lpNorm v 2 volume ^ 2 : ℝ) + ∫ ξ, weylFourierOp μ (fun z η ↦ B z η η) v ξ * conj (v ξ) := by
  classical
  let μ : Measure Space := volume + Measure.dirac 0
  let δ (z : Space) : ℂ := Set.indicator ({(0 : Space)} : Set Space) (fun _ ↦ 1) z
  let K (ξ z : Space) :=
    B z (ξ - (1 / 2 : ℝ) • z) (ξ - (1 / 2 : ℝ) • z) * (v (ξ - z) * conj (v ξ))
  have hμ₀ : μ.restrict {0} = Measure.dirac 0 := by
    simp [μ, Measure.restrict_singleton]
  have hsq : (↑(lpNorm v 2 volume ^ 2) : ℂ) = ∫ ξ, v ξ * conj (v ξ) := by
    simp_rw [Complex.mul_conj, ← Complex.sq_norm]
    rw [integral_complex_ofReal (f := fun ξ : Space ↦ ‖v ξ‖ ^ 2) (μ := volume)]
    congr 1
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top hv.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hi : Integrable (fun ξ ↦ v ξ * conj (v ξ)) := by
    apply hv.integrable_mul (q := 2)
    exact hv.mono (Complex.continuous_conj.comp_aestronglyMeasurable hv.aestronglyMeasurable)
      (.of_forall fun _ ↦ (Complex.norm_conj _).le)
  change (∫ ξ, weylFourierOp μ (fun z η ↦ δ z + B z η η) v ξ * conj (v ξ)) = _
  rw [hsq]
  simp only [weylFourierOp, ← integral_mul_const, mul_assoc]
  rw [← integral_add hi hK.integral_prod_right]
  apply integral_congr_ae
  filter_upwards [hK.prod_left_ae] with ξ hξ
  let J (z : Space) := Set.indicator ({(0 : Space)} : Set Space) (fun z ↦ v (ξ - z) * conj (v ξ)) z
  have hJ : Integrable J μ := (integrable_indicator_iff (measurableSet_singleton 0)).2
    (by change Integrable _ (μ.restrict {0}); rw [hμ₀]; exact integrable_dirac eNorm_lt_top)
  have hJint : (∫ z, J z ∂μ) = v ξ * conj (v ξ) := by
    rw [integral_indicator (measurableSet_singleton 0), hμ₀, integral_dirac, sub_zero]
  rw [← hJint, ← integral_add hJ hξ]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z = 0
  · subst z
    simp only [J, δ, Set.indicator_of_mem, Set.mem_singleton_iff, add_mul, one_mul]
  · have hn : z ∉ ({0} : Set Space) := hz
    simp only [J, δ, Set.indicator_of_notMem hn, zero_add]

/-- The metric Weyl norm equals the physical gradient energy plus the mass
term up to the sum of the scalar square error and the metric midpoint error.
The inverse-symbol equality is the pointwise identity for the prescribed
metric square root. The shift measure of the metric entries retains the
exterior atom. -/
theorem norm_weyl_metric_square_sub_physical_energy_le
    {μ : Measure Space} [IsFiniteMeasure μ] {q : Space → Space → ℂ}
    (hq : WeylAmplitudeBounds q 1) (hμ : Measure.map (fun z : Space ↦ -z) μ = μ)
    (hreal : ∀ z η, conj (q (-z) η) = q z η) (hm : Integrable (weylPairMoment 0 0) μ)
    (b₀ : Fin 3 → Fin 3 → ℂ) (b : Fin 3 → Fin 3 → Space → ℂ)
    (hb : ∀ i j, ContDiff ℝ 8 (b i j)) (hbc : ∀ i j, HasCompactSupport (b i j))
    (f : SchwartzMap Space ℂ)
    (ha : ∀ i j, Integrable (fun z ↦ compactWeylShiftAmplitude
      (fun _ : Unit × Space ↦ b₀ i j) (fun p : Unit × Space × Space ↦ b i j p.2.1) ((), z, 0))
      (volume + Measure.dirac 0))
    {B : Space → Space →L[ℝ] Space →L[ℝ] ℂ} {A : Space → ℝ}
    (hB : Measurable B) (hs : ∀ z ξ η, B z ξ η = B z η ξ)
    (hCoeff : ∀ z i j, B z (EuclideanSpace.basisFun (Fin 3) ℝ j)
      (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      ((2 * Real.pi : ℝ) ^ 2 : ℝ) • compactWeylShiftAmplitude
        (fun _ : Unit × Space ↦ b₀ i j) (fun p : Unit × Space × Space ↦ b i j p.2.1) ((), z, 0))
    (hA : ∀ᵐ z ∂(volume + Measure.dirac 0), ‖B z‖ ≤ A z)
    (hM : Integrable (fun z ↦ (1 / 4 : ℝ) * (A z * ‖z‖ ^ 2)) (volume + Measure.dirac 0))
    (hqI : ∀ η, Integrable (fun z ↦ q z η) μ)
    (hBI : ∀ η, Integrable (fun z ↦ Set.indicator ({(0 : Space)} : Set Space) (fun _ ↦ (1 : ℂ)) z + B z η η)
      (volume + Measure.dirac 0))
    (hSymbol : ∀ η y, (∫ z, shiftPhase z y * q z η ∂μ) ^ 2 =
      ∫ z, shiftPhase z y * (Set.indicator ({(0 : Space)} : Set Space) (fun _ ↦ (1 : ℂ)) z + B z η η)
        ∂(volume + Measure.dirac 0))
    (hK : Integrable (fun p : Space × Space ↦ q p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      weylFourierOp μ q (⇑(𝓕 f : SchwartzMap Space ℂ)) (p.2 - p.1) * conj ((𝓕 f) p.2)) (μ.prod volume))
    (hP : Integrable (fun p : (Space × Space) × Space ↦
      q p.1.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
        q p.1.2 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
        ((𝓕 f) (p.2 - (p.1.1 + p.1.2)) * conj ((𝓕 f) p.2))) ((μ.prod μ).prod volume))
    (hL : Integrable (fun p : Space × Space ↦
      (Set.indicator ({(0 : Space)} : Set Space) (fun _ ↦ (1 : ℂ)) p.1 +
        B p.1 (p.2 - (1 / 2 : ℝ) • p.1) (p.2 - (1 / 2 : ℝ) • p.1)) *
        ((𝓕 f) (p.2 - p.1) * conj ((𝓕 f) p.2))) ((volume + Measure.dirac (0 : Space)).prod volume))
    (hL₀ : Integrable (fun p : Space × Space ↦
      B p.1 (p.2 - (1 / 2 : ℝ) • p.1) (p.2 - (1 / 2 : ℝ) • p.1) *
        ((𝓕 f) (p.2 - p.1) * conj ((𝓕 f) p.2))) ((volume + Measure.dirac (0 : Space)).prod volume)) :
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    let ν : Measure Space := volume + Measure.dirac 0
    let F : Space → ℂ := (𝓕 f : SchwartzMap Space ℂ)
    ‖(lpNorm (weylFourierOp μ q F) 2 volume ^ 2 : ℝ) -
      ((lpNorm F 2 volume ^ 2 : ℝ) + ∫ y, ∑ i, ∑ j,
        (b₀ i j + b i j y) * fderiv ℝ f y (e i) * conj (fderiv ℝ f y (e j)))‖ ≤
      ((((hq.C₂ * hq.C₀ + hq.C₀ * hq.C₂) / 8 + hq.C₁ * hq.C₁ / 4) *
        (∫ z, weylPairMoment 0 0 z ∂μ) ^ 2) +
        (∫ z, (1 / 4 : ℝ) * (A z * ‖z‖ ^ 2) ∂ν)) * lpNorm F 2 volume ^ 2 := by
  have hF : MemLp (𝓕 f : SchwartzMap Space ℂ) 2 volume := (𝓕 f).memLp 2 (by norm_num) volume
  have h := norm_weyl_square_sub_principal_pairing_le hq hμ hreal hm (𝓕 f).continuous.measurable
    hF ((𝓕 f).norm_le_seminorm ℝ) hK
  have heq := integral_weylPairIntegral_square_eq_of_inverse_symbol hqI hBI hSymbol
    (𝓕 f) (𝓕 f) hP hL
  have hδ := integral_weylFourierOp_add_unit_atom hF hL₀
  dsimp only at h hδ ⊢
  rw [heq, hδ] at h
  have hMetric := norm_compact_metric_midpoint_sub_physical_gradient_le b₀ b hb hbc f f ha
    hB hs hCoeff hA hM
  simp only [← SchwartzMap.fourier_coe] at hMetric
  nth_rw 1 [← add_sub_add_left_eq_sub _ _
    (↑(lpNorm (⇑(𝓕 f : SchwartzMap Space ℂ)) 2 volume ^ 2) : ℂ)] at hMetric
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h hMetric).trans_eq ?_)
  ring

/-- Moving a positive Fourier shift envelope into the measure preserves
the realized Weyl action, including any atom in the original measure. -/
theorem weylFourierOp_withDensity_div
    {σ : Measure Space} [SFinite σ] {W : Space → ℝ} (hW : Measurable W)
    (hWpos : ∀ z, 0 < W z) (q : Space → Space → ℂ) (v : Space → ℂ) :
    weylFourierOp (σ.withDensity (fun z ↦ ENNReal.ofReal (W z)))
        (fun z η ↦ q z η / (W z : ℂ)) v =
      weylFourierOp σ q v := by
  funext ξ
  rw [weylFourierOp, weylFourierOp,
    integral_withDensity_eq_integral_toReal_smul hW.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with z
  have hz : (W z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hWpos z).ne'
  rw [ENNReal.toReal_ofReal (hWpos z).le, Complex.real_smul, ← mul_assoc, mul_comm (W z : ℂ),
    div_mul_cancel₀ _ hz]

end NLW
