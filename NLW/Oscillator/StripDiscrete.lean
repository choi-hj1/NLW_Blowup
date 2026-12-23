module

public import NLW.Oscillator.StripRescaling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Rescaled strip estimates for a single comparison parameter -/

public section

open MeasureTheory Set

namespace NLW

/-- For a single positive parameter `s ≤ s₀`, compare the translated, cut-off
slice of `Ws` with the full translated slice of `W₀`. The local pole expansions
and logarithmic remainder bounds, together with unscaled tail bounds, give
integrable rescaled errors of size `C / u` and `C * (1 / u + s)`. The same
constant works for every choice of the pair and every admissible `s` and `u`. -/
theorem strip_rescaling_l1_estimates_single
    {r s₀ A B : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hs₁ : s₀ ≤ 1 / 4)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (s : ℝ) (hs : 0 < s) (hs' : s ≤ s₀)
        (W₀ Ws E₀ Es : ℂ → ℂ) (K₀ Ks Ts : ℝ) (hcut : r ≤ Ts)
        (u : ℝ) (hu : 0 < u) (hur : 1 / u ≤ r),
        let z := fun t : ℝ => (t : ℂ) - Complex.I * ((1 / u : ℝ) : ℂ)
        let F₀ := fun t => W₀ (Complex.I * (K₀ : ℂ) + z t)
        let Fs := fun t => if |t| ≤ Ts then Ws (Complex.I * (Ks : ℂ) + z t) else 0
        let q := fun t => (Fs t - F₀ t) / (s : ℂ)
        (hmeas₀ : AEStronglyMeasurable F₀ volume) →
        (hmeas : AEStronglyMeasurable Fs volume) →
        (hexp₀ : ∀ t, |t| ≤ r →
          W₀ (Complex.I * (K₀ : ℂ) + z t) = (-2 : ℂ) / z t ^ 2 + E₀ (z t)) →
        (hexp : ∀ t, |t| ≤ r →
          Ws (Complex.I * (Ks : ℂ) + z t) =
            -(stripPoleCoefficient s : ℂ) / z t ^ 2 + Es (z t)) →
        (hE₀ : ∀ t, |t| ≤ r → ‖E₀ (z t)‖ ≤ A * (1 + |Real.log ‖z t‖|)) →
        (hE : ∀ t, |t| ≤ r → ‖Es (z t) - E₀ (z t)‖ ≤ A * s * (1 + |Real.log ‖z t‖|)) →
        (htail₀ : IntegrableOn F₀ (Icc (-r) r)ᶜ ∧
          (∫ t in (Icc (-r) r)ᶜ, ‖F₀ t‖) ≤ B) →
        (htail : IntegrableOn q (Icc (-r) r)ᶜ ∧
          (∫ t in (Icc (-r) r)ᶜ, ‖q t‖) ≤ B) →
        let err₀ := fun x => stripRescale u F₀ x - (-2 : ℂ) * stripPoleKernel 1 x
        let err := fun x => (stripRescale u Fs x - stripRescale u F₀ x) / (s : ℂ) -
          (-6 : ℂ) * stripPoleKernel 1 x
        (Integrable err₀ ∧ (∫ x : ℝ, ‖err₀ x‖) ≤ C / u) ∧
          (Integrable err ∧ (∫ x : ℝ, ‖err x‖) ≤ C * (1 / u + s)) := by
  let D := (1 + (r ^ 2)⁻¹) * Real.pi
  have hD : 0 ≤ D :=
    mul_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr (pow_pos hr 2).le)) Real.pi_pos.le
  let C := 1 + (6 * A + B + 22 * D) + 64 * Real.pi
  have hCtail : 6 * A + B + 22 * D ≤ C := by dsimp [C]; linarith only [Real.pi_pos]
  have hCpole : 64 * Real.pi ≤ C := by dsimp [C]; linarith only [hA, hB, hD]
  have hC : 0 < C := lt_of_lt_of_le (mul_pos (by norm_num) Real.pi_pos) hCpole
  refine ⟨C, hC, ?_⟩
  intro s hs hs' W₀ Ws E₀ Es K₀ Ks Ts hcut u hu hur z F₀ Fs q
    hmeas₀ hmeas hexp₀ hexp hE₀ hE htail₀ htail err₀ err
  have hF₀ (t : ℝ) (ht : |t| ≤ r) :
      F₀ t = (-2 : ℂ) * stripPoleKernel (1 / u) t + E₀ (z t) := by
    simpa only [F₀, z, stripPoleKernel, div_eq_mul_inv] using hexp₀ t ht
  have hFs (t : ℝ) (ht : |t| ≤ r) :
      Fs t = -(stripPoleCoefficient s : ℂ) * stripPoleKernel (1 / u) t + Es (z t) := by
    simpa only [Fs, ite_eq_left (ht.trans hcut), z, stripPoleKernel, div_eq_mul_inv] using
      hexp t ht
  have hlocal₀ (t : ℝ) (ht : |t| ≤ r) :
      ‖F₀ t - (-2 : ℂ) * stripPoleKernel (1 / u) t‖ ≤ A * (1 + |Real.log ‖z t‖|) := by
    rw [hF₀ t ht, add_sub_cancel_left]
    exact hE₀ t ht
  have hbound {c : ℂ} (hc : ‖c‖ ≤ 22) :
      (6 * A + B + ‖c‖ * (1 + (r ^ 2)⁻¹) * Real.pi) / u ≤ C / u := by
    apply div_le_div_of_nonneg_right _ hu.le
    rw [mul_assoc ‖c‖]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right hc hD) _).trans hCtail
  obtain ⟨hi₀, hb₀⟩ := integrable_stripRescale_sub_pole_and_integral_norm_le hu hur hr₁ hA
    F₀ (-2) hmeas₀ hlocal₀ htail₀.1 htail₀.2
  refine ⟨⟨hi₀, hb₀.trans (hbound (by rw [norm_neg, Complex.norm_ofNat]; norm_num))⟩, ?_⟩
  let d := (stripPoleCoefficient s - 2) / s
  have hd₆ : |d - 6| ≤ 64 * s :=
    abs_stripPoleCoefficient_sub_two_div_sub_six_le hs (hs'.trans hs₁)
  have hd : |d| ≤ 22 := by
    have hds := abs_le.mp hd₆
    exact abs_le.mpr ⟨by linarith only [hds.1, hs'.trans hs₁],
      by linarith only [hds.2, hs'.trans hs₁]⟩
  have hqm : AEStronglyMeasurable q volume := by
    simpa only [q, div_eq_mul_inv, Pi.sub_apply] using
      (hmeas.sub hmeas₀).mul_const (s : ℂ)⁻¹
  have hlocal (t : ℝ) (ht : |t| ≤ r) :
      ‖q t - (-(d : ℂ)) * stripPoleKernel (1 / u) t‖ ≤ A * (1 + |Real.log ‖z t‖|) := by
    have he : q t - (-(d : ℂ)) * stripPoleKernel (1 / u) t =
        (Es (z t) - E₀ (z t)) / (s : ℂ) := by
      dsimp only [q, d]
      rw [hFs t ht, hF₀ t ht]
      push_cast
      simp only [div_eq_mul_inv]
      ring
    rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, div_le_iff₀ hs]
    calc
      _ ≤ A * s * (1 + |Real.log ‖z t‖|) := hE t ht
      _ = _ := by ring
  obtain ⟨hiq, hbq⟩ := integrable_stripRescale_sub_pole_and_integral_norm_le hu hur hr₁ hA
    q (-(d : ℂ)) hqm hlocal htail.1 htail.2
  have hbq' := hbq.trans (hbound (by rwa [norm_neg, Complex.norm_real, Real.norm_eq_abs]))
  let P := fun x => -((d - 6 : ℝ) : ℂ) * stripPoleKernel 1 x
  have hiP : Integrable P := (integrable_stripPoleKernel zero_lt_one).const_mul _
  have hbP : (∫ x : ℝ, ‖P x‖) ≤ C * s := by
    simp only [P, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    rw [integral_const_mul, integral_norm_stripPoleKernel_one]
    calc
      _ ≤ (64 * s) * Real.pi := mul_le_mul_of_nonneg_right hd₆ Real.pi_pos.le
      _ = (64 * Real.pi) * s := by ring
      _ ≤ C * s := mul_le_mul_of_nonneg_right hCpole hs.le
  have hsplit (x : ℝ) :
      err x = (stripRescale u q x - (-(d : ℂ)) * stripPoleKernel 1 x) + P x := by
    simp only [err, stripRescale, q, P, Complex.ofReal_sub, Complex.ofReal_ofNat, div_eq_mul_inv]
    ring
  rw [funext hsplit]
  refine ⟨hiq.add hiP, ?_⟩
  calc
    _ ≤ ∫ x : ℝ, (‖stripRescale u q x - (-(d : ℂ)) * stripPoleKernel 1 x‖ + ‖P x‖) :=
      integral_mono (hiq.add hiP).norm (hiq.norm.add hiP.norm) (fun _ => norm_add_le _ _)
    _ ≤ C / u + C * s := by rw [integral_add hiq.norm hiP.norm]; exact add_le_add hbq' hbP
    _ = _ := by ring

end NLW
