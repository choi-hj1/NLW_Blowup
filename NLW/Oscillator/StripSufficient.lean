module

public import NLW.Oscillator.GlobalStrip
public import NLW.Oscillator.RationalMode
public import NLW.Oscillator.ShiftedReflectionless
public import NLW.Oscillator.StripRescaling
public import NLW.Oscillator.StripWidth
public import Mathlib.Analysis.Analytic.Basic

import NLW.Oscillator.ShiftedPoint
import NLW.Oscillator.StripDiscrete
import NLW.Oscillator.StripIntegrated
import NLW.Oscillator.TailLimiting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rescaled strip estimates for the oscillator -/

public section

open Complex (I)
open MeasureTheory Set
open scoped ComplexConjugate

namespace NLW

private theorem neg_conj_horizontal (t y : ℝ) :
    -conj ((t : ℂ) + (y : ℂ) * I) = ((-t : ℝ) : ℂ) + (y : ℂ) * I := by
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

private theorem limiting_potential_neg_conj (z : ℂ) :
    (2 : ℂ) / Complex.cosh (-conj z) ^ 2 = conj (2 / Complex.cosh z ^ 2) := by
  rw [Complex.cosh_neg, Complex.cosh_conj, map_div₀, map_pow, map_ofNat]

private theorem norm_limiting_potential_le_of_cutoff_lt {s T t y : ℝ}
    (hs : 0 < s) (hT : 1 / (2 * s) ≤ T) (ht : 64 ≤ t) (hcut : T < t) :
    ‖(0 : ℂ) - 2 / Complex.cosh ((t : ℂ) + (y : ℂ) * I) ^ 2‖ ≤
      800 * s * (1 + t) ^ 2 * Real.exp (-t / 8) := by
  have hst := (div_lt_iff₀ (mul_pos zero_lt_two hs)).mp (hT.trans_lt hcut)
  have ht₁ : t ≤ (1 + t) ^ 2 := by nlinarith only [ht, sq_nonneg t]
  have hweight : 2 ≤ 800 * s * (1 + t) ^ 2 := by
    calc
      2 ≤ 800 * s * t := by linarith only [hst]
      _ ≤ _ := mul_le_mul_of_nonneg_left ht₁ (mul_nonneg (by norm_num) hs.le)
  rw [zero_sub, norm_neg]
  calc
    _ ≤ 2 * Real.exp (-2 * (t - 1)) := norm_tail_limiting_potential_le ht
    _ ≤ 2 * Real.exp (-t / 8) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [ht])) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right hweight (Real.exp_pos _).le

private theorem stripRescale_limiting_potential (u : ℝ) :
    stripRescale u (fun t => (2 : ℂ) / Complex.cosh
      ((t : ℂ) + ((Real.pi / 2 - 1 / u : ℝ) : ℂ) * I) ^ 2) =
      shiftedReflectionlessPotential u := by
  funext x
  have harg : ((x / u : ℝ) : ℂ) + ((Real.pi / 2 - 1 / u : ℝ) : ℂ) * I =
      shiftedReflectionlessArgument u x := by
    unfold shiftedReflectionlessArgument
    push_cast
    simp only [div_eq_mul_inv]
    ring
  rw [stripRescale, shiftedReflectionlessPotential, harg]
  simp only [div_eq_mul_inv]
  ring

/-- The uniform central comparison and lower half-disk expansions, together
with the positive-tail comparison and reflection on the tails, imply both
rescaled strip estimates. The threshold and bound depend only on the radius and
comparison constant. The finite slice is cut off at the two endpoints, and the
limiting slice is the exact shifted reflectionless potential. -/
theorem strip_rescaling_l1_estimates_of_pointwise
    {ρ C : ℝ} (hρ : 0 < ρ) (hρ₈ : ρ ≤ 1 / 8) (hC : 0 < C) :
    ∃ u₀ M : ℝ, 1 ≤ u₀ ∧ 0 < M ∧
      ∀ {s T : ℝ} {W E E₀ : ℂ → ℂ}, 0 < s → s ≤ 1 / 1024 → 1 / (2 * s) ≤ T →
        let K := stripWidth s
        let a := I * (K : ℂ)
        let a₀ := I * (Real.pi / 2 : ℂ)
        AnalyticOnNhd ℂ W {z : ℂ | |z.im| < K} →
        (∀ z : ℂ, |z.re| ≤ 64 → z.im ∈ Ico 0 K → ρ / 4 ≤ ‖z - a‖ →
          ‖W z - 2 / Complex.cosh (z - (a - a₀)) ^ 2‖ ≤ C * s) →
        (∀ z : ℂ, z.im < 0 → ‖z‖ < ρ →
          W (a + z) = -(stripPoleCoefficient s : ℂ) / z ^ 2 + E z ∧
          2 / Complex.cosh (a₀ + z) ^ 2 = -(2 : ℂ) / z ^ 2 + E₀ z ∧
          ‖E z‖ ≤ C ∧ ‖E₀ z‖ ≤ C ∧
          ‖E z - E₀ z‖ ≤ C * s * (1 + |Real.log ‖z‖|)) →
        (∀ t ∈ Icc 64 T, ∀ y ∈ Ico 0 K,
          ‖W ((t : ℂ) + (y : ℂ) * I) -
            2 / Complex.cosh ((t : ℂ) + ((y - (K - Real.pi / 2) : ℝ) : ℂ) * I) ^ 2‖ ≤
            800 * s * (1 + t) ^ 2 * Real.exp (-t / 8)) →
        (∀ t ∈ Icc 64 T, ∀ y ∈ Ico 0 K,
          W (-conj ((t : ℂ) + (y : ℂ) * I)) = conj (W ((t : ℂ) + (y : ℂ) * I))) →
        ∀ u : ℝ, u₀ ≤ u →
          let h := K - 1 / u
          let V := stripRescale u (fun t : ℝ =>
            if |t| ≤ T then W ((t : ℂ) + (h : ℂ) * I) else 0)
          let err₀ := fun x => shiftedReflectionlessPotential u x - rationalPotential x
          let err := fun x => (V x - shiftedReflectionlessPotential u x) / (s : ℂ) -
            3 * rationalPotential x
          (Integrable err₀ ∧ (∫ x : ℝ, ‖err₀ x‖) ≤ M / u) ∧
          (Integrable err ∧ (∫ x : ℝ, ‖err x‖) ≤ M * (s + 1 / u)) := by
  let r := ρ / 4
  have hr : 0 < r := by dsimp [r]; linarith only [hρ]
  have hr₁ : r ≤ 1 := by dsimp [r]; linarith only [hρ₈]
  let B := max (128 * (2 / r ^ 2) + 32) (128 * C + 69030400 * Real.exp (-8))
  have hB : 0 ≤ B :=
    (add_nonneg (mul_nonneg (by norm_num) (div_nonneg (by norm_num) (sq_nonneg r)))
      (by norm_num)).trans (le_max_left _ _)
  obtain ⟨M, hM, hrescale⟩ :=
    strip_rescaling_l1_estimates_single (s₀ := 1 / 1024) hr hr₁ (by norm_num) hC.le hB
  have hu₀ : 1 ≤ 1 / r := by
    rw [le_div_iff₀ hr, one_mul]
    exact hr₁
  refine ⟨1 / r, M, hu₀, hM, ?_⟩
  intro s T W E E₀ hs hsmax hT K a a₀ hW hcompact hpole htail hreflect u hu h V err₀ err
  have hu_pos : 0 < u := zero_lt_one.trans_le (hu₀.trans hu)
  have hd : 0 < 1 / u := one_div_pos.mpr hu_pos
  have hdr : 1 / u ≤ r := (one_div_le hu_pos hr).mpr hu
  have h64 : 64 ≤ T := by
    refine le_trans ((le_div_iff₀ (mul_pos zero_lt_two hs)).mpr ?_) hT
    linarith only [hsmax]
  have hrT : r ≤ T := hr₁.trans ((by norm_num : (1 : ℝ) ≤ 64).trans h64)
  have hK : Real.pi / 2 ≤ K :=
    pi_div_two_le_stripWidth hs.le (hsmax.trans_lt (by norm_num))
  have hh : h ∈ Ico 0 K := by
    change 0 ≤ K - 1 / u ∧ K - 1 / u < K
    exact ⟨sub_nonneg.mpr (hdr.trans (hr₁.trans (Real.one_le_pi_div_two.trans hK))),
      sub_lt_self _ hd⟩
  let z := fun t : ℝ => (t : ℂ) - I * ((1 / u : ℝ) : ℂ)
  let y := Real.pi / 2 - 1 / u
  let W₀ := fun w : ℂ => (2 : ℂ) / Complex.cosh w ^ 2
  let F₀ := fun t : ℝ => W₀ ((t : ℂ) + (y : ℂ) * I)
  let Fs := fun t : ℝ => if |t| ≤ T then W ((t : ℂ) + (h : ℂ) * I) else 0
  have hsline (t : ℝ) :
      I * (K : ℂ) + ((t : ℂ) - I * ((1 / u : ℝ) : ℂ)) = (t : ℂ) + (h : ℂ) * I := by
    simp only [h, Complex.ofReal_sub]
    ring
  have h₀line (t : ℝ) :
      I * ((Real.pi / 2 : ℝ) : ℂ) + ((t : ℂ) - I * ((1 / u : ℝ) : ℂ)) =
      (t : ℂ) + (y : ℂ) * I := by
    simp only [y, Complex.ofReal_sub]
    ring
  have ha₀ : I * ((Real.pi / 2 : ℝ) : ℂ) = a₀ := by
    simp only [a₀, Complex.ofReal_div, Complex.ofReal_ofNat]
  have hy : h - (K - Real.pi / 2) = y := by dsimp [h, y]; ring
  have hm₀ : Measurable F₀ := by
    dsimp only [F₀, W₀]
    exact measurable_const.div ((Complex.continuous_cosh.measurable.comp
      (Complex.continuous_ofReal.measurable.add_const _)).pow_const 2)
  have hm : Measurable Fs := by
    have hc : Continuous (fun t : ℝ => (t : ℂ) + (h : ℂ) * I) :=
      Complex.continuous_ofReal.add continuous_const
    have hslice : Continuous (fun t : ℝ => W ((t : ℂ) + (h : ℂ) * I)) := by
      refine continuous_iff_continuousAt.mpr fun t => ?_
      apply (hW _ ?_).continuousAt.comp hc.continuousAt
      change |((t : ℂ) + (h : ℂ) * I).im| < K
      simpa only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add, abs_of_nonneg hh.1]
        using hh.2
    exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      hslice.measurable measurable_const
  have hD (t : ℝ) (ht : |t| ≤ r) : (z t).im < 0 ∧ ‖z t‖ < ρ := by
    constructor
    · simpa only [z, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, zero_sub, neg_lt_zero] using hd
    · calc
        ‖z t‖ ≤ |t| + 1 / u := by
          simpa only [z, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hd] using norm_sub_le (t : ℂ) (I * ((1 / u : ℝ) : ℂ))
        _ < ρ := by dsimp [r] at ht hdr; linarith only [ht, hdr, hρ]
  have hFcompact (t : ℝ) (hrt : r ≤ |t|) (ht : |t| ≤ 64) : ‖Fs t - F₀ t‖ ≤ C * s := by
    dsimp only [Fs]
    rw [ite_eq_left (ht.trans h64)]
    have hre : |((t : ℂ) + (h : ℂ) * I).re| = |t| := by
      simp [Complex.add_re, Complex.mul_re]
    have him : ((t : ℂ) + (h : ℂ) * I).im = h := by
      simp [Complex.add_im, Complex.mul_im]
    have hdist : ρ / 4 ≤ ‖((t : ℂ) + (h : ℂ) * I) - a‖ := by
      rw [← show a + z t = _ from hsline t, add_sub_cancel_left]
      exact hrt.trans (by simpa only [z, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero] using
        Complex.abs_re_le_norm (z t))
    have hshift : (t : ℂ) + (h : ℂ) * I - (a - a₀) = (t : ℂ) + (y : ℂ) * I := by
      rw [← show a + z t = _ from hsline t, ← h₀line, ha₀]
      ring
    simpa only [hshift, F₀, W₀] using
      hcompact ((t : ℂ) + (h : ℂ) * I) (hre.symm ▸ ht) (him.symm ▸ hh) hdist
  have hFpos (t : ℝ) (ht : 64 ≤ t) :
      ‖Fs t - F₀ t‖ ≤ 800 * s * (1 + t) ^ 2 * Real.exp (-t / 8) := by
    have ht₀ : 0 ≤ t := (by norm_num : (0 : ℝ) ≤ 64).trans ht
    by_cases htT : t ≤ T
    · dsimp only [Fs]
      rw [abs_of_nonneg ht₀, ite_eq_left htT]
      simpa only [hy, F₀, W₀] using htail t ⟨ht, htT⟩ h hh
    · dsimp only [Fs]
      rw [abs_of_nonneg ht₀, ite_eq_right htT]
      exact norm_limiting_potential_le_of_cutoff_lt hs hT ht (lt_of_not_ge htT)
  have hFouter (t : ℝ) (ht : 64 ≤ |t|) :
      ‖Fs t - F₀ t‖ ≤ 800 * s * (1 + |t|) ^ 2 * Real.exp (-|t| / 8) := by
    rcases le_or_gt 0 t with ht₀ | ht₀
    · rw [abs_of_nonneg ht₀] at ht ⊢
      exact hFpos t ht
    · rw [abs_of_neg ht₀] at ht ⊢
      have hF₀neg : F₀ t = conj (F₀ (-t)) := by
        dsimp only [F₀, W₀]
        rw [← limiting_potential_neg_conj, neg_conj_horizontal, neg_neg]
      have hFsneg : Fs t = conj (Fs (-t)) := by
        dsimp only [Fs]
        rw [abs_neg]
        split_ifs with htT
        · rw [abs_of_neg ht₀] at htT
          simpa only [neg_conj_horizontal, neg_neg] using hreflect (-t) ⟨ht, htT⟩ h hh
        · rw [map_zero]
      rw [hFsneg, hF₀neg, ← map_sub, Complex.norm_conj]
      exact hFpos (-t) ht
  have hi₀ := strip_limiting_potential_integral_bounds hr hr₁ y
  have hi := strip_tail_sub_div_integral_bounds (hr₁.trans (by norm_num)) hs hm hm₀ hFcompact hFouter
  have hshifted : stripRescale u (fun t => W₀ ((t : ℂ) + (y : ℂ) * I)) =
      shiftedReflectionlessPotential u :=
    stripRescale_limiting_potential u
  have hrat (x : ℝ) : (-2 : ℂ) * stripPoleKernel 1 x = rationalPotential x := by
    simp only [stripPoleKernel, Complex.ofReal_one, mul_one, rationalPotential, div_eq_mul_inv]
  have hrat₃ (x : ℝ) : (-6 : ℂ) * stripPoleKernel 1 x = 3 * rationalPotential x := by
    rw [← hrat]
    ring
  have hlog (t : ℝ) : C ≤ C * (1 + |Real.log ‖z t‖|) := by
    nth_rw 1 [← mul_one C]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hC.le
  have H := hrescale s hs hsmax W₀ W E₀ E (Real.pi / 2) K T hrT u hu_pos hdr
  dsimp only at H
  simp only [hsline, h₀line] at H
  have H' := H
    hm₀.aestronglyMeasurable hm.aestronglyMeasurable
    (fun t ht => by
      have he : a₀ + z t = (t : ℂ) + (y : ℂ) * I := by
        rw [← ha₀]
        exact h₀line t
      simpa only [he, W₀] using (hpole (z t) (hD t ht).1 (hD t ht).2).2.1)
    (fun t ht => by
      rw [← hsline]
      exact (hpole (z t) (hD t ht).1 (hD t ht).2).1)
    (fun t ht => ((hpole (z t) (hD t ht).1 (hD t ht).2).2.2.2.1).trans (hlog t))
    (fun t ht => (hpole (z t) (hD t ht).1 (hD t ht).2).2.2.2.2)
    ⟨hi₀.1, hi₀.2.trans (le_max_left _ _)⟩
    (integrableOn_compl_Icc_and_integral_norm_le hi.1 (hi.2.trans (le_max_right _ _)))
  simpa only [err₀, err, V, hshifted, hrat, hrat₃, add_comm s (1 / u)]
    using H'

/-- The oscillator has one periodic analytic continuation whose shifted slices
satisfy both rescaled integral estimates at every sufficiently large frequency.
The constants are uniform in the oscillator parameters. Each cutoff is continuous
on its closed interval and vanishes outside it, as required for shifted reflection. -/
theorem exists_oscillator_strip_rescaling_l1_estimates :
    ∃ ε u₀ M : ℝ, 0 < ε ∧ ε ≤ 1 / 1024 ∧ 1 ≤ u₀ ∧ 0 < M ∧
      ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}, Odd p → 1 < p →
        pulseExponent p ≤ ε → 0 < η →
        η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1) →
        (∀ t, HasDerivAt P (v t) t) → (∀ t, HasDerivAt v (-(P t ^ p)) t) →
        0 < P 0 → v 0 = 0 →
        IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) →
        let s := pulseExponent p
        let T := pulseEnd s
        let K := stripWidth s
        ∃ W : ℂ → ℂ,
          AnalyticOnNhd ℂ W (horizontalStrip K) ∧
          Function.Periodic W (↑(2 * T) : ℂ) ∧
          (∀ t : ℝ, W (t : ℂ) = (oscillatorDensity p P η t : ℂ)) ∧
          (∀ t : ℝ, |t| ≤ T → W (t : ℂ) = (truncatedScaledPotential p P η t : ℂ)) ∧
          (∀ y : ℝ, |y| < K →
            ‖W ((T : ℂ) + (y : ℂ) * I)‖ ≤ 2 ∧
            ‖W (-(T : ℂ) + (y : ℂ) * I)‖ ≤ 2) ∧
          ∀ u : ℝ, u₀ ≤ u →
            let h := K - 1 / u
            let R := u * T
            let V := stripRescale u (fun t : ℝ =>
              if |t| ≤ T then W ((t : ℂ) + (h : ℂ) * I) else 0)
            let err₀ := fun x => shiftedReflectionlessPotential u x - rationalPotential x
            let err := fun x => (V x - shiftedReflectionlessPotential u x) / (s : ℂ) -
              3 * rationalPotential x
            h ∈ Ico 0 K ∧ 0 ≤ R ∧ ContinuousOn V (Icc (-R) R) ∧
            (∀ x ∉ Icc (-R) R, V x = 0) ∧
            (Integrable err₀ ∧ (∫ x : ℝ, ‖err₀ x‖) ≤ M / u) ∧
            (Integrable err ∧ (∫ x : ℝ, ‖err x‖) ≤ M * (s + 1 / u)) := by
  obtain ⟨ρ, C, ε, hρ, hρmax, hC, hε, hεmax, hglobal⟩ :=
    exists_analyticOnNhd_oscillator_globalStrip
  obtain ⟨u₀, M, hu₀, hM, hest⟩ := strip_rescaling_l1_estimates_of_pointwise hρ hρmax hC
  refine ⟨ε, max u₀ 2, M, hε, hεmax, hu₀.trans (le_max_left _ _), hM, ?_⟩
  intro p P v η hp hp₁ hsmall hη hscale hP hv hP₀ hv₀ hleast s T K
  obtain ⟨W, E, E₀, hW, hperiod, htrace, htruncated, hreflect, hsides, hcompact, htail,
    _, _, _, hpole⟩ := hglobal hp hp₁ hsmall hη hscale hP hv hP₀ hv₀ hleast
  have hs : 0 < s := by unfold s pulseExponent; positivity
  have hsmax : s ≤ 1 / 1024 := hsmall.trans hεmax
  have hT : 1 / (2 * s) ≤ T := inv_two_mul_le_pulseEnd hs
  have hK : Real.pi / 2 ≤ K :=
    pi_div_two_le_stripWidth hs.le (hsmax.trans_lt (by norm_num))
  refine ⟨W, hW, hperiod, htrace, htruncated, hsides, ?_⟩
  intro u hu h R V err₀ err
  have hu' : u₀ ≤ u := (le_max_left _ _).trans hu
  have hu₂ : 2 ≤ u := (le_max_right _ _).trans hu
  have hu_pos : 0 < u := zero_lt_two.trans_le hu₂
  have hh₀ : 0 < h := by
    have hd : 1 / u ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hu₂
    dsimp only [h]
    linarith only [hd, hK, Real.one_le_pi_div_two]
  have hhK : h < K := sub_lt_self _ (one_div_pos.mpr hu_pos)
  have hV : stripRescale u (stripTranslatedPotential (fun _ => W) stripWidth pulseEnd s u) = V := by
    unfold V
    congr 1
    funext t
    simp only [stripTranslatedPotential, hs.ne', false_or, h, T, K, mul_comm I]
  refine ⟨⟨hh₀.le, hhK⟩, mul_nonneg hu_pos.le ((one_div_pos.mpr (mul_pos two_pos hs)).le.trans hT),
    ?_, ?_, ?_⟩
  · rw [← hV]
    exact continuousOn_stripRescale_translated hu_pos hW hh₀ hhK
  · intro x hx
    rw [← hV]
    exact stripRescale_translated_eq_zero_of_notMem hs.ne' hu_pos hx
  · exact hest hs hsmax hT (E := E) (E₀ := E₀) hW
      (fun z hz hy hd => hcompact z hz hy.1 hy.2 hd)
      (fun z hz hd => hpole z ⟨hz, hd⟩)
      (fun t ht y hy => htail t ht y hy.1 hy.2)
      (fun t _ y hy => hreflect _ (by
        simpa only [horizontalStrip, mem_ofPred_eq, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul,
          add_zero, zero_add, abs_of_nonneg hy.1] using hy.2)) u hu'

end NLW
