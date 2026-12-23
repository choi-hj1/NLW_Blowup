module

public import NLW.Scalar.WindowForms
public import NLW.Scalar.WindowWeylError

import all NLW.Scalar.WindowForms
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Absolute integrability of the scalar window pairing

The normalized square window and translation invariance give an integrable
majorant before interchanging the center, output-frequency, and shift integrals.
-/

public section

namespace NLW

open MeasureTheory Filter
open scoped ENNReal ComplexConjugate

local notation "V" => (volume : Measure Space)

/-- The scalar pairing density, in shift, output frequency, and center order. -/
@[expose] noncomputable def windowPairingIntegrand
    (q : Space → Space → ℂ) (H : ℝ) (u v : Space → ℂ) (l ξ z : Space) : ℂ :=
  conj (v ξ) * fourierWindowSymbol H (Real.sqrt H) z ξ * q l z *
    fourierWindowSymbol H (Real.sqrt H) z (ξ - l) * u (ξ - l)

private instance (δ : ℝ) : SigmaFinite (windowCenterMeasure δ) := by
  change SigmaFinite (((δ ^ (3 : ℕ))⁻¹).toNNReal • V)
  infer_instance

private theorem measurable_window_symbol (H δ : ℝ) :
    Measurable (fun p : Space × Space ↦ fourierWindowSymbol H δ p.1 p.2) := by
  exact (continuous_fourierWindowSymbol H δ).measurable

private noncomputable def windowSquare (H δ : ℝ) (f : Space → ℂ) (s : Space)
    (p : Space × Space) : ℝ :=
  ‖fourierWindowSymbol H δ p.2 (p.1 - s)‖ ^ 2 * ‖f (p.1 - s)‖ ^ 2

private theorem windowSquare_nonneg (H δ : ℝ) (f : Space → ℂ) (s : Space)
    (p : Space × Space) : 0 ≤ windowSquare H δ f s p :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem windowSquare_mass (H : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {f : Space → ℂ} (hf : MemLp f 2 V) (s : Space) :
    Integrable (windowSquare H δ f s) ((volume : Measure Space).prod (windowCenterMeasure δ)) ∧
      (∫ p, windowSquare H δ f s p ∂(volume : Measure Space).prod (windowCenterMeasure δ)) =
        ∫ ξ, ‖f ξ‖ ^ 2 := by
  have hfshift : MemLp (fun ξ ↦ f (ξ - s)) 2 V :=
    hf.comp_measurePreserving (measurePreserving_sub_right V s)
  have hmeas : AEStronglyMeasurable (windowSquare H δ f s)
      ((volume : Measure Space).prod (windowCenterMeasure δ)) := by
    have hm : Measurable (fun p : Space × Space ↦ (p.2, p.1 - s)) :=
      measurable_snd.prodMk (measurable_fst.sub_const s)
    exact (((measurable_window_symbol H δ).comp hm).aestronglyMeasurable.norm.pow 2).mul
      ((hfshift.aestronglyMeasurable.comp_fst (ν := windowCenterMeasure δ)).norm.pow 2)
  have hmass (ξ : Space) : (∫ z, windowSquare H δ f s (ξ, z) ∂windowCenterMeasure δ) =
      ‖f (ξ - s)‖ ^ 2 := by
    simp only [windowSquare, integral_mul_const, integral_fourierWindowSymbol_sq H hδ, one_mul]
  have hi : Integrable (windowSquare H δ f s) ((volume : Measure Space).prod (windowCenterMeasure δ)) := by
    refine (integrable_prod_iff hmeas).2 ⟨Eventually.of_forall fun ξ ↦ ?_, ?_⟩
    · have hw : Integrable (fun z ↦ ‖fourierWindowSymbol H δ z (ξ - s)‖ ^ 2)
          (windowCenterMeasure δ) := by
        by_contra hn
        exact one_ne_zero ((integral_fourierWindowSymbol_sq H hδ (ξ - s)).symm.trans
          (integral_undef hn))
      exact hw.mul_const (‖f (ξ - s)‖ ^ 2)
    · simp_rw [Real.norm_of_nonneg (windowSquare_nonneg H δ f s _), hmass]
      exact (memLp_two_iff_integrable_sq_norm hfshift.aestronglyMeasurable).1 hfshift
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  simp_rw [hmass]
  exact integral_sub_right_eq_self (fun ξ ↦ ‖f ξ‖ ^ 2) s

private theorem norm_windowPairingIntegrand_le {q : Space → Space → ℂ} {H : ℝ}
    {u v : Space → ℂ} {l ξ z : Space} {a : ℝ} (hq : ‖q l z‖ ≤ a) :
    ‖windowPairingIntegrand q H u v l ξ z‖ ≤
      (a / 2) * (windowSquare H (Real.sqrt H) v 0 (ξ, z) +
        windowSquare H (Real.sqrt H) u l (ξ, z)) := by
  let b := ‖fourierWindowSymbol H (Real.sqrt H) z ξ‖ * ‖v ξ‖
  let c := ‖fourierWindowSymbol H (Real.sqrt H) z (ξ - l)‖ * ‖u (ξ - l)‖
  have hbc : b * c ≤ (b ^ 2 + c ^ 2) / 2 := by
    nlinarith only [sq_nonneg (b - c)]
  calc
    _ = ‖q l z‖ * (b * c) := by
      simp only [windowPairingIntegrand, norm_mul, Complex.norm_conj, b, c]
      ring
    _ ≤ a * (b * c) := mul_le_mul_of_nonneg_right hq
      (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    _ ≤ a * ((b ^ 2 + c ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left hbc ((norm_nonneg _).trans hq)
    _ = _ := by simp only [windowSquare, b, c, sub_zero, mul_pow]; ring

variable {μ : Measure Space} [SFinite μ] {q : Space → Space → ℂ}
  {A : Space → ℝ} {H : ℝ} {u v : Space → ℂ}

private theorem aestronglyMeasurable_windowPairingIntegrand
    (hq : Measurable (Function.uncurry q)) (hu : MemLp u 2 V) (hv : MemLp v 2 V) :
    AEStronglyMeasurable (fun p : Space × Space × Space ↦
      windowPairingIntegrand q H u v p.1 p.2.1 p.2.2)
      (μ.prod ((volume : Measure Space).prod (windowCenterMeasure (Real.sqrt H)))) := by
  let ν := windowCenterMeasure (Real.sqrt H)
  have hs : Measurable (fun p : Space × Space × Space ↦ p.2.1 - p.1) :=
    (measurable_fst.comp measurable_snd).sub measurable_fst
  have hshift : QuasiMeasurePreserving (fun p : Space × Space × Space ↦ p.2.1 - p.1)
      (μ.prod ((volume : Measure Space).prod ν)) V := by
    have hpair : QuasiMeasurePreserving (fun p : Space × Space ↦ p.2 - p.1)
        (μ.prod V) V :=
      (Measure.quasiMeasurePreserving_fst.comp
        (measurePreserving_sub_prod V μ).quasiMeasurePreserving).comp
        (Measure.measurePreserving_swap (μ := μ) (ν := V)).quasiMeasurePreserving
    exact (hpair.comp (Measure.quasiMeasurePreserving_fst (μ := μ.prod V) (ν := ν))).comp
      (measurePreserving_prodAssoc μ V ν).symm.quasiMeasurePreserving
  have hz := measurable_snd.comp (measurable_snd : Measurable
    (Prod.snd : Space × Space × Space → Space × Space))
  have hξ := measurable_fst.comp (measurable_snd : Measurable
    (Prod.snd : Space × Space × Space → Space × Space))
  have hv' := (hv.aestronglyMeasurable.comp_fst (ν := ν)).comp_snd (μ := μ)
  have hc := Complex.continuous_conj.comp_aestronglyMeasurable hv'
  have hw := measurable_window_symbol H (Real.sqrt H)
  exact (((hc.mul (hw.comp (hz.prodMk hξ)).aestronglyMeasurable).mul
    (hq.comp (measurable_fst.prodMk hz)).aestronglyMeasurable).mul
    (hw.comp (hz.prodMk hs)).aestronglyMeasurable).mul
    (hu.aestronglyMeasurable.comp_quasiMeasurePreserving hshift)

/-- The window pairing is absolutely integrable on the product of the shift,
output-frequency, and center measures. An integrable shift envelope and the
two square-integrable profiles suffice. -/
theorem integrable_windowPairingIntegrand (hH : 0 < H)
    (hq : Measurable (Function.uncurry q))
    (hA : Integrable A μ) (hbound : ∀ᵐ l ∂μ, ∀ z, ‖q l z‖ ≤ A l)
    (hu : MemLp u 2 V) (hv : MemLp v 2 V) :
    Integrable (fun p : Space × Space × Space ↦ windowPairingIntegrand q H u v p.1 p.2.1 p.2.2)
      (μ.prod ((volume : Measure Space).prod (windowCenterMeasure (Real.sqrt H)))) := by
  let δ := Real.sqrt H
  let ν := windowCenterMeasure δ
  let F (l : Space) (p : Space × Space) := windowPairingIntegrand q H u v l p.1 p.2
  have hm : AEStronglyMeasurable (Function.uncurry F) (μ.prod ((volume : Measure Space).prod ν)) :=
    aestronglyMeasurable_windowPairingIntegrand hq hu hv
  obtain ⟨hvs, hvMass⟩ := windowSquare_mass H (Real.sqrt_pos.2 hH) hv 0
  have hus (l : Space) := windowSquare_mass H (Real.sqrt_pos.2 hH) hu l
  let G (l : Space) (p : Space × Space) :=
    (A l / 2) * (windowSquare H δ v 0 p + windowSquare H δ u l p)
  have hG (l : Space) : Integrable (G l) ((volume : Measure Space).prod ν) :=
    (hvs.add (hus l).1).const_mul _
  have hdom : ∀ᵐ l ∂μ, ∀ p, ‖F l p‖ ≤ G l p := hbound.mono fun l hl p ↦
    norm_windowPairingIntegrand_le (hl p.2)
  have hF : ∀ᵐ l ∂μ, Integrable (F l) ((volume : Measure Space).prod ν) := by
    filter_upwards [hm.prodMk_left, hdom] with l hl hb
    exact (hG l).mono' hl (Eventually.of_forall hb)
  refine (integrable_prod_iff hm).2 ⟨hF, ?_⟩
  let M := ((∫ ξ, ‖v ξ‖ ^ 2) + ∫ ξ, ‖u ξ‖ ^ 2) / 2
  refine (hA.mul_const M).mono' hm.norm.integral_prod_right' ?_
  filter_upwards [hF, hdom] with l hl hb
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  calc
    _ ≤ ∫ p, G l p ∂(volume : Measure Space).prod ν := integral_mono hl.norm (hG l) hb
    _ = A l * M := by
      dsimp only [G, M]
      rw [integral_const_mul, integral_add hvs (hus l).1, hvMass, (hus l).2]
      ring

/-- Center integration of the pairing density gives the existing compression
kernel, multiplied by the two Fourier profiles. -/
theorem integral_center_windowPairingIntegrand
    (q : Space → Space → ℂ) (H : ℝ) (u v : Space → ℂ) (l ξ : Space) :
    (∫ z, windowPairingIntegrand q H u v l ξ z ∂windowCenterMeasure (Real.sqrt H)) =
      conj (v ξ) * windowCompressionKernel q H ξ (ξ - l) * u (ξ - l) := by
  have h (z : Space) : windowPairingIntegrand q H u v l ξ z =
      conj (v ξ) *
        ((windowChoice ((Real.sqrt H)⁻¹ • (H • ξ - z)) *
          windowChoice ((Real.sqrt H)⁻¹ • (H • (ξ - l) - z))) • q l z) * u (ξ - l) := by
    simp only [windowPairingIntegrand, fourierWindowSymbol, Complex.real_smul, Complex.ofReal_mul]
    ring
  simp_rw [h, integral_mul_const, integral_const_mul]
  rw [windowCompressionKernel, sub_sub_cancel, windowCenterMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.2 (pow_nonneg (Real.sqrt_nonneg H) _))]

/-- The center average of localized pairings equals the pairing with the
compressed shift kernel. Fubini is justified by absolute product integrability. -/
theorem integral_windowPairing_eq_compressionKernel (hH : 0 < H)
    (hq : Measurable (Function.uncurry q))
    (hA : Integrable A μ) (hbound : ∀ᵐ l ∂μ, ∀ z, ‖q l z‖ ≤ A l)
    (hu : MemLp u 2 V) (hv : MemLp v 2 V) :
    (∫ z, (∫ ξ, (∫ l, windowPairingIntegrand q H u v l ξ z ∂μ))
      ∂windowCenterMeasure (Real.sqrt H)) =
      ∫ ξ, ∫ l, conj (v ξ) * windowCompressionKernel q H ξ (ξ - l) * u (ξ - l) ∂μ := by
  let ν := windowCenterMeasure (Real.sqrt H)
  let F (p : Space × Space) (z : Space) := windowPairingIntegrand q H u v p.1 p.2 z
  have hi : Integrable (Function.uncurry F) ((μ.prod V).prod ν) := by
    have h := integrable_windowPairingIntegrand hH hq hA hbound hu hv
    exact (measurePreserving_prodAssoc μ V ν).integrable_comp_of_integrable h
  calc
    _ = ∫ z, (∫ p, F p z ∂μ.prod V) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hi.prod_left_ae] with z hz
      exact (integral_prod_symm _ hz).symm
    _ = ∫ p, (∫ z, F p z ∂ν) ∂μ.prod V := (integral_integral_swap hi).symm
    _ = ∫ ξ, ∫ l, (∫ z, F (l, ξ) z ∂ν) ∂μ :=
      integral_prod_symm _ hi.integral_prod_left
    _ = _ := by simp only [F, ν, integral_center_windowPairingIntegrand]

end NLW
