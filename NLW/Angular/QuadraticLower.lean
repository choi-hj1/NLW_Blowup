module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Small divisor bounds for the square root of two

The integer norm controls a linear form in `1` and `√2`, including after
division by a positive common denominator.
-/

public section

namespace NLW

/-- The linear form is nonzero for nontrivial integer coefficients. -/
private theorem int_add_sqrt_two_mul_ne_zero (A B : ℤ) (h : A ≠ 0 ∨ B ≠ 0) :
    (A : ℝ) + Real.sqrt 2 * (B : ℝ) ≠ 0 := by
  intro hsum
  by_cases hB : B = 0
  · have hA : (A : ℝ) = 0 := by simpa [hB] using hsum
    exact (h.resolve_right (not_not_intro hB)) (Int.cast_eq_zero.mp hA)
  · apply irrational_sqrt_two.ne_rational (-A) B
    rw [Int.cast_neg, eq_div_iff (Int.cast_ne_zero.mpr hB)]
    exact eq_neg_of_add_eq_zero_right hsum

/-- The two conjugate real factors multiply to the cast of the integer norm. -/
private theorem int_quadratic_norm_factor (A B : ℤ) :
    ((A ^ 2 - 2 * B ^ 2 : ℤ) : ℝ) =
      ((A : ℝ) + Real.sqrt 2 * (B : ℝ)) * ((A : ℝ) - Real.sqrt 2 * (B : ℝ)) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc
    _ = (A : ℝ) ^ 2 - Real.sqrt 2 ^ 2 * (B : ℝ) ^ 2 := by
      rw [hsq]
      norm_cast
    _ = _ := by ring

/-- The quadratic norm of a nontrivial integer pair is nonzero. -/
theorem int_sq_sub_two_mul_sq_ne_zero (A B : ℤ) (h : A ≠ 0 ∨ B ≠ 0) :
    A ^ 2 - 2 * B ^ 2 ≠ 0 := by
  intro hnorm
  have hplus := int_add_sqrt_two_mul_ne_zero A B h
  have hminus : (A : ℝ) - Real.sqrt 2 * (B : ℝ) ≠ 0 := by
    simpa only [Int.cast_neg, mul_neg, sub_eq_add_neg] using
      int_add_sqrt_two_mul_ne_zero A (-B) (h.imp id (fun hB => neg_ne_zero.mpr hB))
  apply mul_ne_zero hplus hminus
  rw [← int_quadratic_norm_factor, hnorm, Int.cast_zero]

/-- The absolute linear form times its weighted integer height is at least one. -/
theorem one_le_abs_int_add_sqrt_two_mul_mul_height (A B : ℤ) (h : A ≠ 0 ∨ B ≠ 0) :
    1 ≤ |(A : ℝ) + Real.sqrt 2 * (B : ℝ)| * (|(A : ℝ)| + 2 * |(B : ℝ)|) := by
  have hnorm : (1 : ℝ) ≤ |((A ^ 2 - 2 * B ^ 2 : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (int_sq_sub_two_mul_sq_ne_zero A B h)
  have hsqrt : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hconj : |(A : ℝ) - Real.sqrt 2 * (B : ℝ)| ≤ |(A : ℝ)| + 2 * |(B : ℝ)| := by
    calc
      _ = |(A : ℝ) + -(Real.sqrt 2 * (B : ℝ))| := by rw [sub_eq_add_neg]
      _ ≤ |(A : ℝ)| + |-(Real.sqrt 2 * (B : ℝ))| := abs_add_le _ _
      _ = |(A : ℝ)| + Real.sqrt 2 * |(B : ℝ)| := by
        rw [abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hsqrt (abs_nonneg _))
  rw [int_quadratic_norm_factor, abs_mul] at hnorm
  exact hnorm.trans (mul_le_mul_of_nonneg_left hconj (abs_nonneg _))

/-- Dividing the linear form by a positive natural denominator scales the bound by its inverse. -/
theorem inv_le_abs_int_add_sqrt_two_mul_div_mul_height (A B : ℤ) (q : ℕ)
    (h : A ≠ 0 ∨ B ≠ 0) (hq : 0 < q) :
    1 / (q : ℝ) ≤ |((A : ℝ) + Real.sqrt 2 * (B : ℝ)) / (q : ℝ)| *
      (|(A : ℝ)| + 2 * |(B : ℝ)|) := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [abs_div, abs_of_pos hq', div_mul_eq_mul_div₀]
  exact div_le_div_of_nonneg_right (one_le_abs_int_add_sqrt_two_mul_mul_height A B h) hq'.le

end NLW
