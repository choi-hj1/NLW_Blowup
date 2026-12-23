module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Prod
import NLW.Angular.QuadraticLower
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arithmetic and height of quadratic integer pairs

A pair of integers gives the coefficients of an element of `ℤ[√2]`. The
weighted absolute values of the coefficients control products, finite integer
linear combinations, and reciprocals of nonzero real values.
-/

public section

open scoped BigOperators

namespace NLW

/-- The real value of a pair of coefficients in the basis `1, √2`. -/
@[expose] noncomputable def quadValue (z : ℤ × ℤ) : ℝ :=
  (z.1 : ℝ) + Real.sqrt 2 * (z.2 : ℝ)

/-- The weighted sum of the absolute values of the two coefficients. -/
@[expose] def quadHeight (z : ℤ × ℤ) : ℝ :=
  |(z.1 : ℝ)| + 2 * |(z.2 : ℝ)|

/-- Multiply coefficient pairs using the relation `(√2)² = 2`. -/
@[expose] def quadMul (z w : ℤ × ℤ) : ℤ × ℤ :=
  (z.1 * w.1 + 2 * z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- Real evaluation respects componentwise addition. -/
theorem quad_value_add (z w : ℤ × ℤ) :
    quadValue (z + w) = quadValue z + quadValue w := by
  change ((z.1 + w.1 : ℤ) : ℝ) + Real.sqrt 2 * ((z.2 + w.2 : ℤ) : ℝ) = _
  simp only [quadValue, Int.cast_add]
  ring

/-- Real evaluation respects componentwise negation. -/
theorem quad_value_neg (z : ℤ × ℤ) : quadValue (-z) = -quadValue z := by
  change ((-z.1 : ℤ) : ℝ) + Real.sqrt 2 * ((-z.2 : ℤ) : ℝ) = _
  simp only [quadValue, Int.cast_neg, mul_neg]
  ring

/-- Real evaluation sends quadratic integer multiplication to real multiplication. -/
theorem quad_value_mul (z w : ℤ × ℤ) :
    quadValue (quadMul z w) = quadValue z * quadValue w := by
  have hsquare : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [quadValue, quadMul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  calc
    _ = ((z.1 : ℝ) + Real.sqrt 2 * (z.2 : ℝ)) *
        ((w.1 : ℝ) + Real.sqrt 2 * (w.2 : ℝ)) -
        (Real.sqrt 2 ^ 2 - 2) * (z.2 : ℝ) * (w.2 : ℝ) := by ring
    _ = _ := by rw [hsquare, sub_self, zero_mul, zero_mul, sub_zero]

/-- The zero coefficient pair has zero height. -/
@[simp] theorem quad_height_zero : quadHeight 0 = 0 := by
  change |((0 : ℤ) : ℝ)| + 2 * |((0 : ℤ) : ℝ)| = 0
  simp only [Int.cast_zero, abs_zero, mul_zero, add_zero]

/-- Negating both coefficients preserves height. -/
@[simp] theorem quad_height_neg (z : ℤ × ℤ) : quadHeight (-z) = quadHeight z := by
  change |((-z.1 : ℤ) : ℝ)| + 2 * |((-z.2 : ℤ) : ℝ)| = quadHeight z
  simp only [quadHeight, Int.cast_neg, abs_neg]

/-- The height satisfies the triangle inequality for componentwise addition. -/
theorem quad_height_add_le (z w : ℤ × ℤ) :
    quadHeight (z + w) ≤ quadHeight z + quadHeight w := by
  change |((z.1 + w.1 : ℤ) : ℝ)| + 2 * |((z.2 + w.2 : ℤ) : ℝ)| ≤ _
  simp only [quadHeight, Int.cast_add]
  calc
    _ ≤ (|(z.1 : ℝ)| + |(w.1 : ℝ)|) + 2 * (|(z.2 : ℝ)| + |(w.2 : ℝ)|) :=
      add_le_add (abs_add_le _ _) (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num))
    _ = _ := by ring

/-- The height of the product is at most the product of the heights. -/
theorem quad_height_mul_le (z w : ℤ × ℤ) :
    quadHeight (quadMul z w) ≤ quadHeight z * quadHeight w := by
  simp only [quadHeight, quadMul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  calc
    _ ≤ (|(z.1 : ℝ) * (w.1 : ℝ)| + |2 * (z.2 : ℝ) * (w.2 : ℝ)|) +
        2 * (|(z.1 : ℝ) * (w.2 : ℝ)| + |(z.2 : ℝ) * (w.1 : ℝ)|) :=
      add_le_add (abs_add_le _ _) (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num))
    _ ≤ _ := by
      simp only [_root_.abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
      calc
        _ ≤ _ + 2 * |(z.2 : ℝ)| * |(w.2 : ℝ)| :=
          le_add_of_nonneg_right
            (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (abs_nonneg _))
        _ = _ := by ring

/-- Integer scaling multiplies height by the absolute value of the scalar. -/
theorem quad_height_zsmul (n : ℤ) (z : ℤ × ℤ) :
    quadHeight (n • z) = |(n : ℝ)| * quadHeight z := by
  change |((n * z.1 : ℤ) : ℝ)| + 2 * |((n * z.2 : ℤ) : ℝ)| = _
  simp only [quadHeight, Int.cast_mul, _root_.abs_mul]
  ring

/-- The height of a finite sum is at most the sum of the individual heights. -/
theorem quad_height_sum_le {ι : Type*} (s : Finset ι) (z : ι → ℤ × ℤ) :
    quadHeight (∑ i ∈ s, z i) ≤ ∑ i ∈ s, quadHeight (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, quad_height_zero, le_refl]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (quad_height_add_le _ _).trans (add_le_add (le_refl _) ih)

/-- A common height bound on the summands controls any finite integer linear combination. -/
theorem quad_height_sum_zsmul_le {ι : Type*} (s : Finset ι) (n : ι → ℤ) (z : ι → ℤ × ℤ)
    (H : ℝ) (hH : ∀ i ∈ s, quadHeight (z i) ≤ H) :
    quadHeight (∑ i ∈ s, n i • z i) ≤ (∑ i ∈ s, |(n i : ℝ)|) * H := by
  rw [Finset.sum_mul]
  refine (quad_height_sum_le s (fun i => n i • z i)).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [quad_height_zsmul]
  exact mul_le_mul_of_nonneg_left (hH i hi) (abs_nonneg _)

/-- The integer quadratic norm bounds the product of absolute real value and height from below. -/
theorem one_le_abs_quad_value_mul_quad_height (z : ℤ × ℤ) (hz : quadValue z ≠ 0) :
    1 ≤ |quadValue z| * quadHeight z := by
  have hcoeff : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
    by_contra! h
    exact hz (by simp only [quadValue, h.1, h.2, Int.cast_zero, mul_zero, add_zero])
  exact one_le_abs_int_add_sqrt_two_mul_mul_height z.1 z.2 hcoeff

/-- The reciprocal of a nonzero real value has absolute value at most the height. -/
theorem abs_inv_quad_value_le_quad_height (z : ℤ × ℤ) (hz : quadValue z ≠ 0) :
    |(quadValue z)⁻¹| ≤ quadHeight z := by
  rw [abs_inv]
  exact (inv_le_iff_one_le_mul₀' (abs_pos.mpr hz)).mpr
    (one_le_abs_quad_value_mul_quad_height z hz)

end NLW
