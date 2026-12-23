module

public import NLW.Angular.QuadraticHeight
public import NLW.Angular.FrequencyBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic integer numerators for the inward symbol

Clearing denominators in the inward symbol gives a quadratic integer pair.
Its height gives a polynomial bound for the reciprocal, including at resonance
under the real inverse convention.
-/

public section

namespace NLW

private theorem quad_height_nonneg (z : ℤ × ℤ) : 0 ≤ quadHeight z := by
  unfold quadHeight
  positivity

/-- Dividing a quadratic integer value by a real denominator costs at most the absolute
denominator in the reciprocal bound. The bound also holds at a zero value. -/
theorem abs_inv_quad_value_div_le (z : ℤ × ℤ) (b : ℝ) :
    |(quadValue z / b)⁻¹| ≤ |b| * quadHeight z := by
  rw [inv_div, div_eq_mul_inv, _root_.abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg b)
  by_cases hz : quadValue z = 0
  · simpa only [hz, inv_zero, abs_zero] using quad_height_nonneg z
  · exact abs_inv_quad_value_le_quad_height z hz

/-- The reciprocal temporal frequency is controlled by the denominator and angular height. -/
theorem abs_inv_quadratic_temporal_frequency_le (m : ℤ × ℤ) (P : ℕ) :
    |(quadValue m / (P : ℝ))⁻¹| ≤ (P : ℝ) * quadHeight m := by
  have h := abs_inv_quad_value_div_le m (P : ℝ)
  rw [abs_of_nonneg (Nat.cast_nonneg P : (0 : ℝ) ≤ P)] at h
  exact h

/-- The reciprocal radial label is controlled by the denominator and radial height. -/
theorem abs_inv_quadratic_radial_label_le (z : ℤ × ℤ) (d : ℕ) :
    |(quadValue z / (d : ℝ))⁻¹| ≤ (d : ℝ) * quadHeight z :=
  abs_inv_quadratic_temporal_frequency_le z d

/-- The coefficient pair for the symbol after multiplication by `2 * d * P²`. -/
@[expose] def quadraticSymbolNumerator (m z : ℤ × ℤ) (P d Λ : ℕ) : ℤ × ℤ :=
  (4 * (P : ℤ)) • quadMul m z +
    -((d : ℤ) * (Λ : ℤ) ^ 2) • (m.1 ^ 2 + m.2 ^ 2, (0 : ℤ))

private theorem quad_value_zsmul (a : ℤ) (z : ℤ × ℤ) :
    quadValue (a • z) = (a : ℝ) * quadValue z := by
  change ((a * z.1 : ℤ) : ℝ) + Real.sqrt 2 * ((a * z.2 : ℤ) : ℝ) = _
  simp only [quadValue, Int.cast_mul]
  ring

/-- The inward symbol is the real value of its quadratic integer numerator divided by
`2 * d * P²`. -/
theorem quadratic_symbol_eq_quad_value_div (m z : ℤ × ℤ) (P d Λ : ℕ)
    (hP : 0 < P) (hd : 0 < d) :
    2 * (quadValue m / (P : ℝ)) * (quadValue z / (d : ℝ)) -
        planarNormSq ((Λ : ℝ) * m.1 / P, (Λ : ℝ) * m.2 / P) / 2 =
      quadValue (quadraticSymbolNumerator m z P d Λ) / (2 * (d : ℝ) * (P : ℝ) ^ 2) := by
  have hP' : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [quadraticSymbolNumerator, quad_value_add, quad_value_zsmul, quad_value_mul,
    planarNormSq, Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_ofNat,
    Int.cast_natCast]
  have hreal : quadValue (m.1 ^ 2 + m.2 ^ 2, 0) = (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 := by
    simp only [quadValue, Int.cast_add, Int.cast_pow, Int.cast_zero, mul_zero, add_zero]
  rw [hreal]
  field_simp [hP', hd']
  ring

/-- The numerator height grows at most quadratically in the two input heights. -/
theorem quad_height_quadratic_symbol_numerator_le (m z : ℤ × ℤ) (P d Λ : ℕ) :
    quadHeight (quadraticSymbolNumerator m z P d Λ) ≤
      (4 * (P : ℝ) + 2 * (d : ℝ) * (Λ : ℝ) ^ 2) * (1 + quadHeight m + quadHeight z) ^ 2 := by
  let H := 1 + quadHeight m + quadHeight z
  have hm := quad_height_nonneg m
  have hz := quad_height_nonneg z
  have hmH : quadHeight m ≤ H := by dsimp [H]; linarith only [hz]
  have hzH : quadHeight z ≤ H := by dsimp [H]; linarith only [hm]
  have hH := hm.trans hmH
  have hmul : quadHeight (quadMul m z) ≤ H ^ 2 := by
    calc
      _ ≤ quadHeight m * quadHeight z := quad_height_mul_le m z
      _ ≤ H * H := mul_le_mul hmH hzH hz hH
      _ = _ := (pow_two H).symm
  have h₁ : |(m.1 : ℝ)| ≤ H := by
    apply le_trans _ hmH
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (abs_nonneg _))
  have h₂ : |(m.2 : ℝ)| ≤ H := by
    apply le_trans _ hmH
    have h := abs_nonneg (m.2 : ℝ)
    have h' := abs_nonneg (m.1 : ℝ)
    unfold quadHeight
    linarith only [h, h']
  have hnorm : quadHeight (m.1 ^ 2 + m.2 ^ 2, 0) ≤ 2 * H ^ 2 := by
    have hs₁ := (sq_le_sq₀ (abs_nonneg (m.1 : ℝ)) hH).2 h₁
    have hs₂ := (sq_le_sq₀ (abs_nonneg (m.2 : ℝ)) hH).2 h₂
    rw [sq_abs] at hs₁ hs₂
    simp only [quadHeight, Int.cast_add, Int.cast_pow, Int.cast_zero, abs_zero, mul_zero, add_zero]
    rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    linarith only [hs₁, hs₂]
  unfold quadraticSymbolNumerator
  refine (quad_height_add_le _ _).trans ?_
  simp only [quad_height_zsmul, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_neg,
    Int.cast_pow, abs_neg, abs_of_nonneg (show 0 ≤ 4 * (P : ℝ) by positivity),
    abs_of_nonneg (show 0 ≤ (d : ℝ) * (Λ : ℝ) ^ 2 by positivity)]
  calc
    _ ≤ (4 * (P : ℝ)) * H ^ 2 + ((d : ℝ) * (Λ : ℝ) ^ 2) * (2 * H ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hmul (by positivity))
        (mul_le_mul_of_nonneg_left hnorm (by positivity))
    _ = _ := by ring

/-- The reciprocal of the inward symbol is bounded by a quadratic polynomial in the two
input heights, with the bound valid even at resonance. -/
theorem abs_inv_quadratic_symbol_le (m z : ℤ × ℤ) (P d Λ : ℕ)
    (hP : 0 < P) (hd : 0 < d) :
    |(2 * (quadValue m / (P : ℝ)) * (quadValue z / (d : ℝ)) -
        planarNormSq ((Λ : ℝ) * m.1 / P, (Λ : ℝ) * m.2 / P) / 2)⁻¹| ≤
      (2 * (d : ℝ) * (P : ℝ) ^ 2) * (4 * (P : ℝ) + 2 * (d : ℝ) * (Λ : ℝ) ^ 2) *
        (1 + quadHeight m + quadHeight z) ^ 2 := by
  rw [quadratic_symbol_eq_quad_value_div m z P d Λ hP hd]
  have hden : 0 ≤ 2 * (d : ℝ) * (P : ℝ) ^ 2 := by positivity
  calc
    _ ≤ (2 * (d : ℝ) * (P : ℝ) ^ 2) * quadHeight (quadraticSymbolNumerator m z P d Λ) := by
      have h :=
        abs_inv_quad_value_div_le (quadraticSymbolNumerator m z P d Λ) (2 * (d : ℝ) * (P : ℝ) ^ 2)
      rw [abs_of_nonneg hden] at h
      exact h
    _ ≤ _ := by
      simpa only [← mul_assoc] using
        mul_le_mul_of_nonneg_left (quad_height_quadratic_symbol_numerator_le m z P d Λ) hden

end NLW
