module

public import NLW.Angular.HeatDuhamel

import NLW.Angular.DuhamelDecay
import NLW.Angular.ModeSum

/-! # Summed heat-mode solutions from decaying forcing

An inverse-square time bound on the forcing provides a summable uniform
majorant for the modes and their frequency-weighted values.
-/

public section

open MeasureTheory Set

namespace NLW

private theorem heat_mode_majorant_of_scaled_time_decay
    {μ : ℕ → ℝ} {g : ℕ → ℝ → ℝ} {c : ℕ → ℝ} {b a : ℝ}
    (hμ : ∀ n, 0 ≤ μ n) (hg : ∀ n, Continuous (g n)) (ha : 0 ≤ a) (hb : 1 ≤ b)
    (hc : ∀ n, 0 ≤ c n) (hcs : Summable (fun n => (1 + μ n) * c n))
    (hdecay : ∀ n t, a ≤ t → |g n t| ≤ c n * ((1 + t / b) ^ 2)⁻¹) :
    ∃ d : ℕ → ℝ, Summable d ∧ (∀ n, 0 ≤ d n) ∧ (∀ n, IntegrableOn (g n) (Ioi a)) ∧
      (∀ n t, a ≤ t → |g n t| ≤ d n) ∧
      (∀ n t, a ≤ t → (1 + μ n) * |heatModeInverse (μ n) b a (g n) t| ≤ d n) := by
  obtain ⟨C, hC, hmode⟩ := exists_abs_heat_mode_inverse_le_of_scaled_time_decay 0
  have hmode' (n : ℕ) (t : ℝ) (ht : a ≤ t) :
      IntegrableOn (g n) (Ioi a) ∧ |heatModeInverse (μ n) b a (g n) t| ≤ C * c n * b := by
    simpa only [pow_zero, inv_one, mul_one] using
      hmode (hμ n) hb ha ht (hg n) (hc n) (hdecay n)
  let w (n : ℕ) := (1 + μ n) * c n
  have hw (n : ℕ) : 0 ≤ w n := mul_nonneg (add_nonneg zero_le_one (hμ n)) (hc n)
  have hCb : 0 ≤ C * b := mul_nonneg hC (zero_le_one.trans hb)
  refine ⟨fun n => w n + (C * b) * w n, hcs.add (hcs.mul_left (C * b)),
    fun n => add_nonneg (hw n) (mul_nonneg hCb (hw n)),
    fun n => (hmode' n a le_rfl).1, ?_, ?_⟩
  · intro n t ht
    have hweight : 1 ≤ 1 + t / b :=
      le_add_of_nonneg_right (div_nonneg (ha.trans ht) (zero_le_one.trans hb))
    have hinv : ((1 + t / b) ^ 2)⁻¹ ≤ 1 := by
      simpa only [inv_one] using inv_anti₀ zero_lt_one (one_le_pow₀ hweight (n := 2))
    calc
      |g n t| ≤ c n := (hdecay n t ht).trans (mul_le_of_le_one_right (hc n) hinv)
      _ ≤ w n := le_mul_of_one_le_left (hc n) (le_add_of_nonneg_right (hμ n))
      _ ≤ w n + (C * b) * w n := le_add_of_nonneg_right (mul_nonneg hCb (hw n))
  · intro n t ht
    calc
      (1 + μ n) * |heatModeInverse (μ n) b a (g n) t| ≤ (1 + μ n) * (C * c n * b) :=
        mul_le_mul_of_nonneg_left (hmode' n t ht).2 (add_nonneg zero_le_one (hμ n))
      _ = (C * b) * w n := by
        rw [mul_right_comm C (c n) b, mul_left_comm (1 + μ n)]
      _ ≤ w n + (C * b) * w n := le_add_of_nonneg_left (hw n)

/-- The forcing is integrable mode by mode, and the forcing, heat inverse, and
frequency-weighted heat inverse are summable at every time on the half-line. -/
theorem integrableOn_Ioi_and_summable_heat_mode_inverse_of_scaled_time_decay
    {μ : ℕ → ℝ} {g : ℕ → ℝ → ℝ} {c : ℕ → ℝ} {b a : ℝ}
    (hμ : ∀ n, 0 ≤ μ n) (hg : ∀ n, Continuous (g n)) (ha : 0 ≤ a) (hb : 1 ≤ b)
    (hc : ∀ n, 0 ≤ c n) (hcs : Summable (fun n => (1 + μ n) * c n))
    (hdecay : ∀ n t, a ≤ t → |g n t| ≤ c n * ((1 + t / b) ^ 2)⁻¹) :
    (∀ n, IntegrableOn (g n) (Ioi a)) ∧
      ∀ t ≥ a, Summable (fun n => g n t) ∧
        Summable (fun n => heatModeInverse (μ n) b a (g n) t) ∧
        Summable (fun n => μ n * heatModeInverse (μ n) b a (g n) t) := by
  obtain ⟨d, hd, _, hgi, hforcing, hmode⟩ :=
    heat_mode_majorant_of_scaled_time_decay hμ hg ha hb hc hcs hdecay
  refine ⟨hgi, fun t ht => ⟨Summable.of_norm_bounded hd (fun n => ?_),
    Summable.of_norm_bounded hd (fun n => ?_), Summable.of_norm_bounded hd (fun n => ?_)⟩⟩
  · simpa only [Real.norm_eq_abs] using hforcing n t ht
  · rw [Real.norm_eq_abs]
    exact (le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (hμ n))).trans
      (hmode n t ht)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hμ n)]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)).trans
      (hmode n t ht)

/-- Under the forcing decay and weighted summability hypotheses, the actual
sum of the heat inverses solves the summed equation, including at the base time. -/
theorem hasDerivWithinAt_tsum_heat_mode_inverse_of_scaled_time_decay
    {μ : ℕ → ℝ} {g : ℕ → ℝ → ℝ} {c : ℕ → ℝ} {b a x : ℝ}
    (hμ : ∀ n, 0 ≤ μ n) (hg : ∀ n, Continuous (g n)) (ha : 0 ≤ a) (hx : a ≤ x) (hb : 1 ≤ b)
    (hc : ∀ n, 0 ≤ c n) (hcs : Summable (fun n => (1 + μ n) * c n))
    (hdecay : ∀ n t, a ≤ t → |g n t| ≤ c n * ((1 + t / b) ^ 2)⁻¹) :
    HasDerivWithinAt (fun t => ∑' n, heatModeInverse (μ n) b a (g n) t)
      ((∑' n, g n x) - (∑' n, μ n * heatModeInverse (μ n) b a (g n) x)) (Ici a) x := by
  obtain ⟨d, hd, hd_nonneg, hgi, hforcing, hmode⟩ :=
    heat_mode_majorant_of_scaled_time_decay hμ hg ha hb hc hcs hdecay
  exact hasDerivWithinAt_tsum_heat_mode_inverse hμ hg hgi ha hx hb hd_nonneg hd hforcing hmode

end NLW
