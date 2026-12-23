module

public import Mathlib.Analysis.Complex.Exponential
public import NLW.Angular.SpectralCutoff

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scalar bounds for the forward and backward spectral modes -/

public section

namespace NLW

/-- The forward high-frequency multiplier decays to every natural order in
the ratio of the source scale to the observation scale. -/
theorem abs_exp_mul_one_sub_spectralCutoff_le (j : ℕ) {μ b x t : ℝ}
    (hμ : 0 ≤ μ) (hb : 1 ≤ b) (ht : 0 ≤ t) (htx : t ≤ x) :
    |Real.exp (-μ * (x - t)) * (1 - spectralCutoff ((b + t) * μ))| ≤
      (Real.exp 1 * (Nat.factorial j : ℝ)) * ((b + t) / (b + x)) ^ j := by
  have hbt : 0 < b + t := by linarith only [hb, ht]
  have hbx : 0 < b + x := hbt.trans_le (add_le_add_right htx b)
  have harg : 0 ≤ (b + t) * μ := mul_nonneg hbt.le hμ
  by_cases hlow : (b + t) * μ ≤ 1
  · rw [spectralCutoff_eq_one (by rwa [abs_of_nonneg harg]), sub_self, mul_zero, abs_zero]
    positivity
  have hrecip : 1 / (b + t) ≤ μ := by
    apply (div_le_iff₀ hbt).mpr
    rw [mul_comm μ]
    exact le_of_not_ge hlow
  have hshift : (b + x) / (b + t) = 1 + (x - t) / (b + t) := by
    rw [show b + x = b + t + (x - t) by ring, add_div, div_self hbt.ne']
  have hExp : -μ * (x - t) ≤ 1 - (b + x) / (b + t) := by
    have h := mul_le_mul_of_nonneg_right hrecip (sub_nonneg.mpr htx)
    rw [one_div_mul_eq_div] at h
    rw [hshift]
    linarith only [h]
  obtain ⟨hcut₀, hcut₁⟩ := spectralCutoff_mem_Icc ((b + t) * μ)
  rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hcut₁))]
  have hfact : 0 < (Nat.factorial j : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  calc
    _ ≤ Real.exp (-μ * (x - t)) :=
      mul_le_of_le_one_right (Real.exp_pos _).le (sub_le_self _ hcut₀)
    _ ≤ Real.exp (1 - (b + x) / (b + t)) := Real.exp_le_exp.mpr hExp
    _ = Real.exp 1 / Real.exp ((b + x) / (b + t)) := Real.exp_sub _ _
    _ ≤ Real.exp 1 / (((b + x) / (b + t)) ^ j / (Nat.factorial j : ℝ)) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le
        (div_pos (pow_pos (div_pos hbx hbt) j) hfact)
        (Real.pow_div_factorial_le_exp _ (div_pos hbx hbt).le j)
    _ = _ := by rw [div_div_eq_mul_div, div_eq_mul_one_div, ← one_div_pow, one_div_div]

/-- The forward estimate has a positive constant that depends only on the
power of the scale ratio. -/
theorem exists_abs_exp_mul_one_sub_spectralCutoff_bound (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ b x t : ℝ}, 0 ≤ μ → 1 ≤ b → 0 ≤ t → t ≤ x →
      |Real.exp (-μ * (x - t)) * (1 - spectralCutoff ((b + t) * μ))| ≤
        C * ((b + t) / (b + x)) ^ j :=
  ⟨Real.exp 1 * (Nat.factorial j : ℝ), by positivity,
    fun hμ hb ht htx => abs_exp_mul_one_sub_spectralCutoff_le j hμ hb ht htx⟩

/-- The backward low-frequency multiplier is uniformly bounded by exp(2)
because the cutoff vanishes once the scaled spectral parameter reaches two. -/
theorem abs_exp_mul_spectralCutoff_le {μ b x t : ℝ}
    (hμ : 0 ≤ μ) (hb : 1 ≤ b) (hx : 0 ≤ x) (hxt : x ≤ t) :
    |Real.exp (μ * (t - x)) * spectralCutoff ((b + t) * μ)| ≤ Real.exp 2 := by
  have hbt : 0 < b + t := by linarith only [hb, hx, hxt]
  have harg : 0 ≤ (b + t) * μ := mul_nonneg hbt.le hμ
  by_cases hhigh : 2 ≤ (b + t) * μ
  · rw [spectralCutoff_eq_zero (by rwa [abs_of_nonneg harg]), mul_zero, abs_zero]
    exact (Real.exp_pos _).le
  obtain ⟨hcut₀, hcut₁⟩ := spectralCutoff_mem_Icc ((b + t) * μ)
  rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hcut₀)]
  calc
    _ ≤ Real.exp (μ * (t - x)) := mul_le_of_le_one_right (Real.exp_pos _).le hcut₁
    _ ≤ Real.exp 2 := by
      apply Real.exp_le_exp.mpr
      calc
        μ * (t - x) ≤ μ * (b + t) :=
          mul_le_mul_of_nonneg_left (by linarith only [hb, hx]) hμ
        _ = (b + t) * μ := mul_comm _ _
        _ ≤ 2 := le_of_not_ge hhigh

/-- The forward multiplier transports an inverse-power bound at the source
scale to the same inverse power at the observation scale. -/
theorem abs_exp_mul_one_sub_spectralCutoff_mul_le_of_decay (j : ℕ) {μ b x t a A : ℝ}
    (hμ : 0 ≤ μ) (hb : 1 ≤ b) (ht : 0 ≤ t) (htx : t ≤ x)
    (ha : |a| ≤ A / (b + t) ^ j) :
    |Real.exp (-μ * (x - t)) * (1 - spectralCutoff ((b + t) * μ)) * a| ≤
      (Real.exp 1 * (Nat.factorial j : ℝ)) * A / (b + x) ^ j := by
  have hbt : 0 < b + t := by linarith only [hb, ht]
  have hbx : 0 < b + x := hbt.trans_le (add_le_add_right htx b)
  rw [abs_mul]
  calc
    _ ≤ ((Real.exp 1 * (Nat.factorial j : ℝ)) * ((b + t) / (b + x)) ^ j) *
        (A / (b + t) ^ j) :=
      mul_le_mul (abs_exp_mul_one_sub_spectralCutoff_le j hμ hb ht htx) ha
        (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [div_pow]
      field_simp [hbt.ne', hbx.ne']

end NLW
