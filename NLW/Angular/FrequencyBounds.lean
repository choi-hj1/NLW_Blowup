module

public import NLW.Angular.Determinant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Frequency bounds for scaled planar vectors

The temporal projection cancels the scale, while the radial frequency and
its ratio to the temporal frequency obey quadratic bounds in the scale.
-/

public section

namespace NLW

/-- Scaling both coordinates multiplies the squared length by the squared scale. -/
theorem planar_norm_sq_smul (Λ : ℝ) (z : ℝ × ℝ) :
    planarNormSq (Λ • z) = Λ ^ 2 * planarNormSq z := by
  change (Λ * z.1) ^ 2 + (Λ * z.2) ^ 2 = Λ ^ 2 * (z.1 ^ 2 + z.2 ^ 2)
  ring

/-- The temporal projection of a scaled vector is the unscaled coordinate projection. -/
theorem projected_frequency_smul (Λ : ℝ) (z : ℝ × ℝ) (hΛ : Λ ≠ 0) :
    projectedFrequency Λ (Λ • z) = z.1 + Real.sqrt 2 * z.2 := by
  change (Λ * z.1 + Real.sqrt 2 * (Λ * z.2)) / Λ = _
  calc
    _ = Λ * (z.1 + Real.sqrt 2 * z.2) / Λ := by ring
    _ = _ := mul_div_cancel_left₀ _ hΛ

/-- Twice the product of the temporal and radial frequencies is half the squared length. -/
theorem two_mul_mul_radial_frequency (u : ℝ × ℝ) (n : ℝ) (hn : n ≠ 0) :
    2 * n * radialFrequency u n = planarNormSq u / 2 := by
  unfold radialFrequency
  field_simp [hn]
  ring

/-- Bounds for the radial frequency when `1 ≤ n ≤ 8` and `1 ≤ planarNormSq z ≤ 20`. -/
theorem radial_frequency_smul_bounds (Λ : ℝ) (z : ℝ × ℝ) (n : ℝ)
    (hn₁ : 1 ≤ n) (hn₈ : n ≤ 8) (hz₁ : 1 ≤ planarNormSq z)
    (hz₂₀ : planarNormSq z ≤ 20) :
    Λ ^ 2 / 32 ≤ radialFrequency (Λ • z) n ∧
      radialFrequency (Λ • z) n ≤ 5 * Λ ^ 2 := by
  have hn : 0 < n := lt_of_lt_of_le zero_lt_one hn₁
  have hden : 0 < 4 * n := mul_pos (by norm_num) hn
  have hΛsq : 0 ≤ Λ ^ 2 := sq_nonneg Λ
  rw [radialFrequency, planar_norm_sq_smul]
  constructor
  · apply (le_div_iff₀ hden).2
    nlinarith only [mul_le_mul_of_nonneg_left hn₈ hΛsq,
      mul_le_mul_of_nonneg_left hz₁ hΛsq]
  · apply (div_le_iff₀ hden).2
    nlinarith only [mul_le_mul_of_nonneg_left hn₁ hΛsq,
      mul_le_mul_of_nonneg_left hz₂₀ hΛsq]

/-- Bounds for the radial frequency divided by the temporal frequency on the same ranges. -/
theorem radial_frequency_smul_div_bounds (Λ : ℝ) (z : ℝ × ℝ) (n : ℝ)
    (hn₁ : 1 ≤ n) (hn₈ : n ≤ 8) (hz₁ : 1 ≤ planarNormSq z)
    (hz₂₀ : planarNormSq z ≤ 20) :
    Λ ^ 2 / 256 ≤ radialFrequency (Λ • z) n / n ∧
      radialFrequency (Λ • z) n / n ≤ 5 * Λ ^ 2 := by
  have hn : 0 < n := lt_of_lt_of_le zero_lt_one hn₁
  have hΛsq : 0 ≤ Λ ^ 2 := sq_nonneg Λ
  obtain ⟨hlo, hhi⟩ := radial_frequency_smul_bounds Λ z n hn₁ hn₈ hz₁ hz₂₀
  constructor
  · apply (le_div_iff₀ hn).2
    nlinarith only [hlo, mul_le_mul_of_nonneg_left hn₈ hΛsq]
  · apply (div_le_iff₀ hn).2
    nlinarith only [hhi, mul_le_mul_of_nonneg_left hn₁ hΛsq]

end NLW
