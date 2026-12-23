module

public import NLW.Oscillator.PeriodicAnalytic
public import NLW.Oscillator.PoleJoined
public import NLW.Oscillator.TailEndpoint

import NLW.Oscillator.QuarterPulse
import NLW.Oscillator.StripReflection
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The periodic analytic continuation of the scaled oscillator density -/

public section

open Set
open scoped ComplexConjugate

namespace NLW

/-- An analytic continuation to a horizontal strip of an even real trace respects
reflection across the imaginary axis, with conjugation in the value. -/
theorem eq_conj_of_neg_conj_of_analyticOnNhd_horizontalStrip
    {H : ℝ} (hH : 0 < H) {W : ℂ → ℂ} {f : ℝ → ℝ}
    (hW : AnalyticOnNhd ℂ W (horizontalStrip H))
    (hreal : ∀ t : ℝ, W (t : ℂ) = (f t : ℂ)) (heven : Function.Even f) :
    ∀ z ∈ horizontalStrip H, W (-conj z) = conj (W z) := by
  have hconv : Convex ℝ (horizontalStrip H) := by
    change Convex ℝ {z : ℂ | |z.im| < H}
    simp only [abs_lt]
    exact (convex_Ioo (-H) H).linear_preimage Complex.imLm
  have hreflect : AnalyticOnNhd ℂ (fun z => conj (W (-conj z))) (horizontalStrip H) := by
    intro z hz
    apply analyticAt_conj_comp_conj (F := fun w => W (-w))
    have hz' : -conj z ∈ horizontalStrip H := by
      simpa only [horizontalStrip, mem_ofPred_eq, Complex.neg_im, Complex.conj_im, neg_neg]
        using hz
    exact (hW _ hz').comp analyticAt_id.neg
  have heq : EqOn (fun z => conj (W (-conj z))) W (horizontalStrip H) := by
    apply eqOn_of_analyticOnNhd_of_eqOn_real_Ioo hconv.isPreconnected hreflect hW
      (show (0 : ℝ) < 1 by norm_num)
    · intro t _
      simpa only [horizontalStrip, mem_ofPred_eq, Complex.ofReal_im, abs_zero] using hH
    · intro t _
      change conj (W (-conj (t : ℂ))) = W (t : ℂ)
      rw [Complex.conj_ofReal, ← Complex.ofReal_neg, hreal (-t), heven t, Complex.conj_ofReal,
        hreal t]
  intro z hz
  simpa only [Complex.conj_conj] using congrArg (fun w : ℂ => conj w) (heq hz)

private theorem complex_point_re (t y : ℝ) : ((t : ℂ) + (y : ℂ) * Complex.I).re = t := by
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

private theorem complex_point_im (t y : ℝ) : ((t : ℂ) + (y : ℂ) * Complex.I).im = y := by
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]

/-- For small reciprocal odd-power parameters, the scaled density has a periodic
analytic continuation to the open strip. On the central region it retains the
translated compact estimate and the full lower half-disk pole expansion. The
positive tail satisfies the translated exponential comparison, and both vertical
sides have norm at most two. -/
theorem exists_analyticOnNhd_oscillator_globalStrip :
    ∃ ρ C ε : ℝ, 0 < ρ ∧ ρ ≤ 1 / 8 ∧ 0 < C ∧ 0 < ε ∧ ε ≤ 1 / 1024 ∧
      ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}, Odd p → 1 < p →
        pulseExponent p ≤ ε → 0 < η →
        η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1) →
        (∀ t, HasDerivAt P (v t) t) → (∀ t, HasDerivAt v (-(P t ^ p)) t) →
        0 < P 0 → v 0 = 0 →
        IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) →
        let s := pulseExponent p
        let T := pulseEnd s
        let H := stripWidth s
        let a := Complex.I * (H : ℂ)
        let a₀ := Complex.I * (Real.pi / 2 : ℂ)
        let D := {z : ℂ | z.im < 0 ∧ ‖z‖ < ρ}
        ∃ W E E₀ : ℂ → ℂ,
          AnalyticOnNhd ℂ W (horizontalStrip H) ∧
          Function.Periodic W (↑(2 * T) : ℂ) ∧
          (∀ t : ℝ, W (t : ℂ) = (oscillatorDensity p P η t : ℂ)) ∧
          (∀ t : ℝ, |t| ≤ T → W (t : ℂ) = (truncatedScaledPotential p P η t : ℂ)) ∧
          (∀ z ∈ horizontalStrip H, W (-conj z) = conj (W z)) ∧
          (∀ y : ℝ, |y| < H →
            ‖W ((T : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 2 ∧
            ‖W (-(T : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 2) ∧
          (∀ z : ℂ, |z.re| ≤ 64 → 0 ≤ z.im → z.im < H → ρ / 4 ≤ ‖z - a‖ →
            ‖W z - 2 / Complex.cosh (z - (a - a₀)) ^ 2‖ ≤ C * s) ∧
          (∀ t ∈ Icc 64 T, ∀ y : ℝ, 0 ≤ y → y < H →
            ‖W ((t : ℂ) + (y : ℂ) * Complex.I) - 2 / Complex.cosh
              ((t : ℂ) + ((y - (H - Real.pi / 2) : ℝ) : ℂ) * Complex.I) ^ 2‖ ≤
              800 * s * (1 + t) ^ 2 * Real.exp (-t / 8)) ∧
          (∀ t ∈ Icc 64 T, ∀ y : ℝ, |y| < H →
            ‖W ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 2 * Real.exp (-t / 8)) ∧
          AnalyticOnNhd ℂ E D ∧ AnalyticOnNhd ℂ E₀ D ∧
          ∀ z ∈ D,
            W (a + z) = -(stripPoleCoefficient s : ℂ) / z ^ 2 + E z ∧
            2 / Complex.cosh (a₀ + z) ^ 2 = -(2 : ℂ) / z ^ 2 + E₀ z ∧
            ‖E z‖ ≤ C ∧ ‖E₀ z‖ ≤ C ∧
            ‖E z - E₀ z‖ ≤ C * s * (1 + |Real.log ‖z‖|) := by
  obtain ⟨ρ, C, ε, hρ, hρmax, hC, hε, hjoined⟩ :=
    exists_analyticOnNhd_truncatedScaledPotential_joined
  refine ⟨ρ, C, min ε (1 / 1024), hρ, hρmax, hC, lt_min hε (by norm_num),
    min_le_right _ _, ?_⟩
  intro p P v η hp hp₁ hsmall hη hscale hP hv hP₀ hv₀ hleast
  dsimp only
  let s := pulseExponent p
  let T := pulseEnd s
  let H := stripWidth s
  let a := Complex.I * (H : ℂ)
  let f := oscillatorDensity p P η
  let R := centeredOpenRectangle (T + 1 / 4) H
  have hs : 0 < s := by unfold s pulseExponent; positivity
  have hsmax : s ≤ 1 / 1024 := hsmall.trans (min_le_right _ _)
  have hT : 65 < T :=
    ((lt_div_iff₀ (mul_pos two_pos hs)).mpr (by linarith only [hsmax])).trans_le
      (inv_two_mul_le_pulseEnd hs)
  have hTpos : 0 < T := by linarith only [hT]
  have hTadd : T < T + 1 / 4 := by linarith
  have hH₀ : Real.pi / 2 ≤ H :=
    pi_div_two_le_stripWidth hs.le (by linarith only [hsmax])
  have hH : 0 < H := Real.pi_div_two_pos.trans_le hH₀
  have hρH : ρ < H := by linarith only [hρmax, hH₀, Real.one_le_pi_div_two]
  have hscaleT : T = Real.pi * η / 2 :=
    pulseEnd_eq_pi_mul_div_two hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  have htruncated (t : ℝ) (ht : |t| ≤ T) :
      truncatedScaledPotential p P η t = f t := by
    change truncatedScaledPotential p P η t = oscillatorDensity p P η t
    rw [oscillatorDensity_eq_scaled hη hP₀ hscale]
    rcases ht.lt_or_eq with ht | ht
    · exact truncatedScaledPotential_eq_of_abs_lt (ht.trans_eq hscaleT)
    · have hend := ht.trans hscaleT
      rw [truncatedScaledPotential_eq_zero hend.ge,
        oscillator_eq_zero_at_scaled_endpoint hp hp₁ hη hscale hP hv hP₀ hv₀ hleast hend,
        zero_pow (Nat.sub_ne_zero_of_lt hp₁), mul_zero, zero_div]
  obtain ⟨F, E, E₀, hF, hFreal, hcompact, hE, hE₀, hpole⟩ :=
    hjoined hp hp₁ (hsmall.trans (min_le_left _ _)) hη hscale hP hv hP₀ hv₀ hleast
  obtain ⟨V, hV, hVreal, hcompare, hVbound, _, _, _, _, _⟩ :=
    exists_analyticOnNhd_oscillator_tailEndpoint hp hη hscale hP hv hP₀ hv₀ hsmax
  obtain ⟨heven, hperiod⟩ := oscillatorDensity_even_periodic hp hη hscale hP hv hP₀ hv₀
  have hVopen : AnalyticOnNhd ℂ V
      {z : ℂ | 64 < z.re ∧ z.re < T + 1 / 4 ∧ |z.im| < H} := by
    intro z hz
    exact hV z (Or.inl (mem_complexRectangle.mpr
      ⟨⟨hz.1.le, hz.2.1.le⟩, Ioo_subset_Icc_self (abs_lt.mp hz.2.2)⟩))
  obtain ⟨A, hA, hAF, _, hAleft, hAtrace, _⟩ :=
    exists_analyticOnNhd_oscillator_strip_reflection
      (show 64 < T by linarith only [hT]) hH
      (hF.mono fun _ hz => ⟨hz.1.le, hz.2⟩) hVopen
      (fun t ht => (hFreal t ht.le).trans
        (congrArg Complex.ofReal (htruncated t ((ht.trans hT).le))))
      (fun t ht => hVreal t ⟨ht.1, ht.2.trans hTadd.le⟩) heven
  have hAV : EqOn A V (R ∩ complexRectangle 64 (T + 1 / 4) (-H) H) := by
    apply eqOn_of_analyticOnNhd_of_eqOn_real_Ioo
      (((convex_centeredOpenRectangle _ _).inter
        (convex_complexRectangle _ _ _ _)).isPreconnected)
      (hA.mono inter_subset_left) (fun z hz => hV z (Or.inl hz.2))
      (show (64 : ℝ) < 65 by norm_num)
    · intro t ht
      have htpos : 0 < t := by linarith only [ht.1]
      have htT := ht.2.trans hT
      exact ⟨⟨by simpa only [Complex.ofReal_re, abs_of_pos htpos] using htT.trans hTadd,
        by simpa only [Complex.ofReal_im, abs_zero] using hH⟩,
        mem_complexRectangle.mpr (by
          rw [Complex.ofReal_re, Complex.ofReal_im]
          exact ⟨⟨ht.1.le, (htT.trans hTadd).le⟩, ⟨neg_nonpos.mpr hH.le, hH.le⟩⟩)⟩
    · intro t ht
      have htT := ht.2.trans hT
      exact (hAtrace t ⟨by linarith only [ht.1, hTpos], htT.le⟩).trans
        (hVreal t ⟨ht.1.le, (htT.trans hTadd).le⟩).symm
  have hAreal (t : ℝ) (ht : |t| < T + 1 / 4) : A (t : ℂ) = (f t : ℂ) := by
    have hz : |(t : ℂ).im| < H := by simpa only [Complex.ofReal_im, abs_zero] using hH
    obtain ⟨hlo, hhi⟩ := abs_lt.mp ht
    by_cases htR : T < t
    · have h64 : 64 ≤ t := by linarith only [hT, htR]
      exact (hAV ⟨⟨by simpa only [Complex.ofReal_re] using ht, hz⟩, mem_complexRectangle.mpr (by
        rw [Complex.ofReal_re, Complex.ofReal_im]
        exact ⟨⟨h64, hhi.le⟩, ⟨neg_nonpos.mpr hH.le, hH.le⟩⟩)⟩).trans
        (hVreal t ⟨h64, hhi.le⟩)
    by_cases htL : t < -T
    · have h64 : t < -64 := by linarith only [hT, htL]
      change A (t : ℂ) = (f t : ℂ)
      rw [hAleft (show (t : ℂ) ∈ {z : ℂ |
        -(T + 1 / 4) < z.re ∧ z.re < -64 ∧ |z.im| < H} from ⟨hlo, h64, hz⟩)]
      change conj (V (-conj (t : ℂ))) = (f t : ℂ)
      rw [Complex.conj_ofReal, ← Complex.ofReal_neg,
        hVreal (-t) ⟨(lt_neg.mp h64).le, (neg_lt.mp hlo).le⟩, Complex.conj_ofReal, heven t]
    exact hAtrace t ⟨le_of_not_gt htL, le_of_not_gt htR⟩
  obtain ⟨W, hW, hWperiod, hWA, hWreal⟩ :=
    exists_analyticOnNhd_periodic_strip_of_real (show 1 < T by linarith only [hT])
      hH hA hperiod hAreal
  have hWcentral (z : ℂ) (hx : |z.re| < 65) (hy : 0 ≤ z.im) (hy' : z.im < H) : W z = F z :=
    (hWA (show z ∈ R from
      ⟨hx.trans (hT.trans hTadd), by simpa only [abs_of_nonneg hy] using hy'⟩)).trans
      (hAF ⟨hx, hy, hy'⟩)
  have hWtail (t y : ℝ) (ht : t ∈ Icc 64 T) (hy : |y| < H) :
      W ((t : ℂ) + (y : ℂ) * Complex.I) = V ((t : ℂ) + (y : ℂ) * Complex.I) := by
    have hR : (t : ℂ) + (y : ℂ) * Complex.I ∈ R := by
      change |((t : ℂ) + (y : ℂ) * Complex.I).re| < T + 1 / 4 ∧
        |((t : ℂ) + (y : ℂ) * Complex.I).im| < H
      rw [complex_point_re, complex_point_im, abs_of_nonneg (by linarith only [ht.1])]
      exact ⟨ht.2.trans_lt hTadd, hy⟩
    exact (hWA hR).trans (hAV ⟨hR, mem_complexRectangle.mpr (by
      rw [complex_point_re, complex_point_im]
      exact ⟨⟨ht.1, ht.2.trans hTadd.le⟩, Ioo_subset_Icc_self (abs_lt.mp hy)⟩)⟩)
  have htailBound (t : ℝ) (ht : t ∈ Icc 64 T) (y : ℝ) (hy : |y| < H) :
      ‖W ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 2 * Real.exp (-t / 8) := by
    rw [hWtail t y ht hy]
    exact hVbound t ht y (Ioo_subset_Icc_self (abs_lt.mp hy))
  refine ⟨W, E, E₀, hW, hWperiod, hWreal,
    (fun t ht => (hWreal t).trans (congrArg Complex.ofReal (htruncated t ht).symm)),
    eq_conj_of_neg_conj_of_analyticOnNhd_horizontalStrip hH hW hWreal heven,
    ?_, ?_, ?_, htailBound, hE, hE₀, ?_⟩
  · intro y hy
    have hright : ‖W ((T : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 2 := by
      refine (htailBound T ⟨by linarith only [hT], le_rfl⟩ y hy).trans ?_
      have he := Real.exp_le_one_iff.mpr (show -T / 8 ≤ 0 by linarith only [hTpos])
      simpa only [mul_one] using mul_le_mul_of_nonneg_left he (show (0 : ℝ) ≤ 2 by norm_num)
    have hshift : -(T : ℂ) + (y : ℂ) * Complex.I + (↑(2 * T) : ℂ) =
        (T : ℂ) + (y : ℂ) * Complex.I := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    have hside := hWperiod (-(T : ℂ) + (y : ℂ) * Complex.I)
    rw [hshift] at hside
    exact ⟨hright, hside ▸ hright⟩
  · intro z hx hy hy' hd
    rw [hWcentral z (hx.trans_lt (by norm_num)) hy hy']
    exact hcompact z (hx.trans (by norm_num)) ⟨hy, hy'.le⟩ hd
  · intro t ht y hy hy'
    rw [hWtail t y ht (by simpa only [abs_of_nonneg hy] using hy')]
    exact hcompare t ht y ⟨hy, hy'.le⟩
  · intro z hz
    have hre : (a + z).re = z.re := by
      simp only [a, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, zero_add]
    have him : (a + z).im = H + z.im := by
      simp only [a, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add]
    have hx : |(a + z).re| < 65 := by
      rw [hre]
      exact ((Complex.abs_re_le_norm z).trans_lt hz.2).trans_le (hρmax.trans (by norm_num))
    have hy : 0 ≤ (a + z).im := by
      rw [him]
      have hzabs := (Complex.abs_im_le_norm z).trans_lt (hz.2.trans hρH)
      linarith only [neg_le_abs z.im, hzabs]
    have hy' : (a + z).im < H := by
      rw [him]
      linarith only [hz.1]
    rw [hWcentral (a + z) hx hy hy']
    exact hpole z hz

end NLW
