module

public import NLW.Angular.BurgersIntegral
public import NLW.Angular.FrequencyBounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Smallness of the incoming Burgers characteristic parameter -/

public section

namespace NLW

/-- The frequency bounds control the total displacement by `(57 / 8) * Λ ^ 2`. -/
theorem abs_burgIntegral_le_of_one_le {Λ b κ : ℝ} (hΛ : 4 ≤ Λ)
    (hb₁ : Λ ^ 2 / 256 ≤ b) (hb₂ : b ≤ 5 * Λ ^ 2) (hκ : 1 ≤ κ) :
    |burgIntegral b κ| ≤ (57 / 8) * Λ ^ 2 := by
  have hΛsq : 16 ≤ Λ ^ 2 := by
    nlinarith only [hΛ, sq_nonneg (Λ - 4)]
  have hb₀ : (1 : ℝ) / 16 ≤ b := by
    linarith only [hΛsq, hb₁]
  have hb : 0 < b := lt_of_lt_of_le (by norm_num) hb₀
  have hdiv : 2 / b ≤ 32 := (div_le_iff₀ hb).2 (by linarith only [hb₀])
  rw [abs_of_nonneg (burgIntegral_nonneg hb hκ)]
  exact (burgIntegral_le hb hκ).trans (by linarith only [hb₂, hdiv, hΛsq])

private theorem abs_mul_burgIntegral_le_quarter_of_abs_le {Λ n a b κ : ℝ} {N : ℕ}
    (hΛ : 4 ≤ Λ) (hN : 56033280 ≤ N) (hn₁ : 1 ≤ n) (hn₈ : n ≤ 8)
    (ha : |a| ≤ 245760 / (Λ ^ 2 * (N : ℝ)))
    (hκ : |burgIntegral b κ| ≤ (57 / 8) * Λ ^ 2) :
    |n * a * burgIntegral b κ| ≤ 1 / 4 := by
  have hΛpos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hN' : (56033280 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := lt_of_lt_of_le (by norm_num) hN'
  have hn : 0 ≤ n := zero_le_one.trans hn₁
  rw [abs_mul, abs_mul, abs_of_nonneg hn]
  calc
    n * |a| * |burgIntegral b κ| ≤
        (8 * (245760 / (Λ ^ 2 * (N : ℝ)))) * ((57 / 8) * Λ ^ 2) :=
      mul_le_mul_of_nonneg (mul_le_mul_of_nonneg' hn₈ ha (abs_nonneg a) (by norm_num))
        hκ (mul_nonneg hn (abs_nonneg a))
        (mul_nonneg (by norm_num) (sq_nonneg Λ))
    _ = 14008320 / (N : ℝ) := by
      field_simp [hΛpos.ne', hNpos.ne']
      ring
    _ ≤ 1 / 4 := (div_le_iff₀ hNpos).2 (by linarith only [hN'])

/-- For the stated amplitude and frequency ranges, the characteristic parameter has
absolute value at most one quarter on the half-line starting at one. -/
theorem abs_mul_burgIntegral_le_quarter {Λ n a b κ : ℝ} {N : ℕ}
    (hΛ : 4 ≤ Λ) (hN : 56033280 ≤ N) (hn₁ : 1 ≤ n) (hn₈ : n ≤ 8)
    (hb₁ : Λ ^ 2 / 256 ≤ b) (hb₂ : b ≤ 5 * Λ ^ 2)
    (ha : |a| ≤ 245760 / (Λ ^ 2 * (N : ℝ))) (hκ : 1 ≤ κ) :
    |n * a * burgIntegral b κ| ≤ 1 / 4 :=
  abs_mul_burgIntegral_le_quarter_of_abs_le hΛ hN hn₁ hn₈ ha
    (abs_burgIntegral_le_of_one_le hΛ hb₁ hb₂ hκ)

/-- The quarter bound extends to a left neighborhood of one, with a radius chosen
uniformly over the temporal frequency and amplitude in the stated ranges. -/
theorem exists_pos_abs_mul_burgIntegral_le_quarter {Λ b : ℝ} {N : ℕ}
    (hΛ : 4 ≤ Λ) (hN : 56033280 ≤ N)
    (hb₁ : Λ ^ 2 / 256 ≤ b) (hb₂ : b ≤ 5 * Λ ^ 2) :
    ∃ δ > (0 : ℝ), ∀ {n a κ : ℝ}, 1 ≤ n → n ≤ 8 →
      |a| ≤ 245760 / (Λ ^ 2 * (N : ℝ)) → 1 - δ ≤ κ →
      |n * a * burgIntegral b κ| ≤ 1 / 4 := by
  have hΛpos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hbound : 0 < (57 / 8 : ℝ) * Λ ^ 2 := mul_pos (by norm_num) (pow_pos hΛpos 2)
  obtain ⟨r, hr, hclose⟩ :=
    Metric.continuousAt_iff.mp (continuous_burgIntegral b).continuousAt _ hbound
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro n a κ hn₁ hn₈ ha hκ
  by_cases hκ₁ : 1 ≤ κ
  · exact abs_mul_burgIntegral_le_quarter hΛ hN hn₁ hn₈ hb₁ hb₂ ha hκ₁
  · have hdist : dist κ (1 : ℝ) < r := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hκ₁))]
      linarith only [hr, hκ]
    have hnear : |burgIntegral b κ| < (57 / 8) * Λ ^ 2 := by
      simpa only [Real.dist_eq, burgIntegral_one, sub_zero] using hclose hdist
    exact abs_mul_burgIntegral_le_quarter_of_abs_le hΛ hN hn₁ hn₈ ha hnear.le

/-- For a scaled planar vector, the radial-to-temporal frequency ratio satisfies
the quarter bound on a half-line whose left endpoint is below one. -/
theorem exists_pos_abs_mul_burgIntegral_radial_frequency_le_quarter
    {Λ n : ℝ} {N : ℕ} (z : ℝ × ℝ) (hΛ : 4 ≤ Λ) (hN : 56033280 ≤ N)
    (hn₁ : 1 ≤ n) (hn₈ : n ≤ 8) (hz₁ : 1 ≤ planarNormSq z)
    (hz₂₀ : planarNormSq z ≤ 20) :
    ∃ δ > (0 : ℝ), ∀ {a κ : ℝ},
      |a| ≤ 245760 / (Λ ^ 2 * (N : ℝ)) → 1 - δ ≤ κ →
      |n * a * burgIntegral (radialFrequency (Λ • z) n / n) κ| ≤ 1 / 4 := by
  obtain ⟨hb₁, hb₂⟩ := radial_frequency_smul_div_bounds Λ z n hn₁ hn₈ hz₁ hz₂₀
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_abs_mul_burgIntegral_le_quarter hΛ hN hb₁ hb₂
  exact ⟨δ, hδ, fun ha hκ => hsmall hn₁ hn₈ ha hκ⟩

end NLW
