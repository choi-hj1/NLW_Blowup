module

public import NLW.Oscillator.RationalComparison

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform L¹ thresholds for the shifted potentials -/

public section

open MeasureTheory

namespace NLW

private theorem integrable_and_integral_norm_le_of_lintegral_le
    {f : ℝ → ℂ} {a : ℝ} (hf : AEStronglyMeasurable f volume) (ha : 0 ≤ a)
    (h : (∫⁻ x, ‖f x‖ₑ) ≤ ENNReal.ofReal a) :
    Integrable f ∧ (∫ x, ‖f x‖) ≤ a := by
  refine ⟨⟨hf, h.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [integral_norm_eq_lintegral_eNorm hf, ← ENNReal.toReal_ofReal ha]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h

private theorem integral_norm_add_le {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x, ‖f x + g x‖) ≤ (∫ x, ‖f x‖) + (∫ x, ‖g x‖) := by
  rw [← integral_add hf.norm hg.norm]
  exact integral_mono (hf.add hg).norm (hf.norm.add hg.norm) fun x => norm_add_le _ _

/-- Finite bounds on the two shifted comparison errors give integrable potentials and
an explicit bound on the unscaled error of `V` from the rational potential. -/
theorem integrable_and_integral_norm_rational_errors
    {V W : ℝ → ℂ} {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hVm : AEStronglyMeasurable V volume) (hWm : AEStronglyMeasurable W volume)
    (hW : (∫⁻ x, ‖W x - rationalPotential x‖ₑ) ≤ ENNReal.ofReal a)
    (hR : (∫⁻ x, ‖(V x - W x) / (s : ℂ) - 3 * rationalPotential x‖ₑ) ≤ ENNReal.ofReal b) :
    Integrable V ∧ Integrable W ∧
      (∫ x, ‖W x - rationalPotential x‖) ≤ a ∧
      (∫ x, ‖(V x - W x) / (s : ℂ) - 3 * rationalPotential x‖) ≤ b ∧
      (∫ x, ‖V x - rationalPotential x‖) ≤ a + s * (b + 6 * Real.pi) := by
  let E : ℝ → ℂ := fun x => W x - rationalPotential x
  let R : ℝ → ℂ := fun x => (V x - W x) / (s : ℂ) - 3 * rationalPotential x
  let Q : ℝ → ℂ := fun x => (V x - W x) / (s : ℂ)
  have hU := integrable_rationalPotential
  obtain ⟨hEi, hE⟩ : Integrable E ∧ (∫ x, ‖E x‖) ≤ a :=
    integrable_and_integral_norm_le_of_lintegral_le (hWm.sub hU.aestronglyMeasurable) ha hW
  have hQm : AEStronglyMeasurable Q volume := by
    simpa only [Q, div_eq_mul_inv, Pi.mul_def, Pi.sub_def] using
      (hVm.sub hWm).mul (aestronglyMeasurable_const (b := (s : ℂ)⁻¹))
  obtain ⟨hRi, hRb⟩ : Integrable R ∧ (∫ x, ‖R x‖) ≤ b :=
    integrable_and_integral_norm_le_of_lintegral_le
      (hQm.sub (hU.const_mul 3).aestronglyMeasurable) hb hR
  have hQeq : (fun x => R x + 3 * rationalPotential x) = Q :=
    funext fun x => sub_add_cancel _ _
  have hQi : Integrable Q := hQeq ▸ hRi.add (hU.const_mul 3)
  have hQ : (∫ x, ‖Q x‖) ≤ b + 6 * Real.pi := by
    calc
      _ ≤ (∫ x, ‖R x‖) + (∫ x, ‖(3 : ℂ) * rationalPotential x‖) := by
        simpa only [← hQeq] using integral_norm_add_le hRi (hU.const_mul 3)
      _ ≤ _ := by
        simp only [norm_mul, Complex.norm_ofNat, integral_const_mul, integral_norm_rationalPotential]
        linarith only [hRb]
  have hsQ (x : ℝ) : (s : ℂ) * Q x = V x - W x :=
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')
  have hWi : Integrable W := by
    convert hEi.add hU using 1
    exact funext fun x => (sub_add_cancel (W x) (rationalPotential x)).symm
  have hVi : Integrable V := by
    convert (hQi.const_mul (s : ℂ)).add hWi using 1
    exact funext fun x => ((congrArg (· + W x) (hsQ x)).trans (sub_add_cancel _ _)).symm
  refine ⟨hVi, hWi, hE, hRb, ?_⟩
  have hVeq (x : ℝ) : V x - rationalPotential x = E x + (s : ℂ) * Q x := by
    rw [hsQ]
    dsimp only [E]
    ring
  calc
    _ ≤ (∫ x, ‖E x‖) + (∫ x, ‖(s : ℂ) * Q x‖) := by
      simp_rw [hVeq]
      exact integral_norm_add_le hEi (hQi.const_mul (s : ℂ))
    _ ≤ _ := by
      simp only [norm_mul, Complex.norm_of_nonneg hs.le, integral_const_mul]
      exact add_le_add hE (mul_le_mul_of_nonneg_left hQ hs.le)

/-- For any positive comparison constant and tolerance one can choose the large-`u`
and small-`s` thresholds uniformly over the potentials. The bounds on the two input
errors are extended nonnegative integrals, so they also give integrability. With
`ε = min η 1`, the proof takes `u₁ = max 1 (2 * C / ε)` and
`s₀ = min (ε / (2 * C)) (ε / (2 * (1 + 6 * Real.pi)))`. -/
theorem exists_rational_reflection_thresholds {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∃ u₁ s₀ : ℝ, 1 ≤ u₁ ∧ 0 < s₀ ∧
      ∀ {u s : ℝ}, u₁ ≤ u → 0 < s → s ≤ s₀ →
      ∀ {V W : ℝ → ℂ}, AEStronglyMeasurable V volume → AEStronglyMeasurable W volume →
      (∫⁻ x, ‖W x - rationalPotential x‖ₑ) ≤ ENNReal.ofReal (C / u) →
      (∫⁻ x, ‖(V x - W x) / (s : ℂ) - 3 * rationalPotential x‖ₑ) ≤
        ENNReal.ofReal (C * (1 / u + s)) →
      Integrable V ∧ Integrable W ∧
        (∫ x, ‖W x - rationalPotential x‖) ≤ η ∧
        (∫ x, ‖(V x - W x) / (s : ℂ) - 3 * rationalPotential x‖) ≤ η ∧
        (∫ x, ‖V x - rationalPotential x‖) ≤ η ∧
        (∫ x, ‖V x‖) ≤ 2 * Real.pi + 1 ∧ (∫ x, ‖W x‖) ≤ 2 * Real.pi + 1 := by
  let ε := min η 1
  have hε : 0 < ε := lt_min hη zero_lt_one
  have hεη : ε ≤ η := min_le_left _ _
  have hε1 : ε ≤ 1 := min_le_right _ _
  have htwoC : 0 < 2 * C := by linarith only [hC]
  have hden : 0 < 2 * (1 + 6 * Real.pi) := by linarith [Real.pi_pos]
  refine ⟨max 1 (2 * C / ε), min (ε / (2 * C)) (ε / (2 * (1 + 6 * Real.pi))),
    le_max_left _ _, lt_min (div_pos hε htwoC) (div_pos hε hden), ?_⟩
  intro u s hu hs hs₀ V W hVm hWm hW hR
  have hu_pos : 0 < u := zero_lt_one.trans_le ((le_max_left _ _).trans hu)
  have hCu : C / u ≤ ε / 2 := by
    have h := (div_le_iff₀ hε).mp ((le_max_right 1 _).trans hu)
    apply (div_le_iff₀ hu_pos).mpr
    linarith only [h]
  have hCs : C * s ≤ ε / 2 := by
    have h := (le_div_iff₀ htwoC).mp (hs₀.trans (min_le_left _ _))
    linarith only [h]
  have hscaled : C * (1 / u + s) ≤ ε := by
    rw [mul_add, mul_one_div]
    linarith only [hCu, hCs]
  have hsPi : s * (1 + 6 * Real.pi) ≤ ε / 2 := by
    have h := (le_div_iff₀ hden).mp (hs₀.trans (min_le_right _ _))
    linarith only [h]
  obtain ⟨hVi, hWi, hWe, hRe, hVe⟩ := integrable_and_integral_norm_rational_errors hs
    (div_nonneg hC.le hu_pos.le) (mul_nonneg hC.le (add_nonneg (div_nonneg zero_le_one hu_pos.le) hs.le))
    hVm hWm hW hR
  have hWe' : (∫ x, ‖W x - rationalPotential x‖) ≤ ε :=
    hWe.trans (hCu.trans (by linarith only [hε]))
  have hVe' : (∫ x, ‖V x - rationalPotential x‖) ≤ ε := by
    calc
      _ ≤ C / u + s * (C * (1 / u + s) + 6 * Real.pi) := hVe
      _ ≤ ε / 2 + s * (1 + 6 * Real.pi) := add_le_add hCu
        (mul_le_mul_of_nonneg_left (add_le_add (hscaled.trans hε1) le_rfl) hs.le)
      _ ≤ ε := by linarith only [hsPi]
  have hnorm {P : ℝ → ℂ} (hPi : Integrable P)
      (hPe : (∫ x, ‖P x - rationalPotential x‖) ≤ ε) :
      (∫ x, ‖P x‖) ≤ 2 * Real.pi + 1 := by
    calc
      _ = ∫ x, ‖(P x - rationalPotential x) + rationalPotential x‖ := by
        simp only [sub_add_cancel]
      _ ≤ (∫ x, ‖P x - rationalPotential x‖) + (∫ x, ‖rationalPotential x‖) :=
        integral_norm_add_le (hPi.sub integrable_rationalPotential) integrable_rationalPotential
      _ ≤ _ := by
        rw [integral_norm_rationalPotential]
        linarith only [hPe, hε1]
  exact ⟨hVi, hWi, hWe'.trans hεη, hRe.trans (hscaled.trans hεη), hVe'.trans hεη,
    hnorm hVi hVe', hnorm hWi hWe'⟩

end NLW
