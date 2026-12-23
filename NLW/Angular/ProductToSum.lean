module

public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Ring

/-!
# Product-to-sum identities

Real sine and cosine products expressed at sums and differences of angles.
-/

public section

namespace NLW

/-- Twice a product of cosines is the sum of the cosines at the sum and difference. -/
theorem two_cos_mul_cos (x y : ℝ) :
    2 * Real.cos x * Real.cos y = Real.cos (x + y) + Real.cos (x - y) := by
  rw [Real.cos_add, Real.cos_sub]
  ring

/-- Twice a product of sines is the cosine at the difference minus the cosine at the sum. -/
theorem two_sin_mul_sin (x y : ℝ) :
    2 * Real.sin x * Real.sin y = Real.cos (x - y) - Real.cos (x + y) := by
  rw [Real.cos_sub, Real.cos_add]
  ring

/-- Twice a sine times a cosine is the sum of the sines at the sum and difference. -/
theorem two_sin_mul_cos (x y : ℝ) :
    2 * Real.sin x * Real.cos y = Real.sin (x + y) + Real.sin (x - y) := by
  rw [Real.sin_add, Real.sin_sub]
  ring

/-- Four times a sine times two cosines is the sum of the four signed-angle sines. -/
theorem four_sin_mul_cos_mul_cos (x y z : ℝ) :
    4 * Real.sin x * Real.cos y * Real.cos z =
      Real.sin (x + y + z) + Real.sin (x + y - z) +
        Real.sin (x - y + z) + Real.sin (x - y - z) := by
  calc
    _ = (2 * Real.sin x * Real.cos y) * (2 * Real.cos z) := by ring
    _ = 2 * Real.sin (x + y) * Real.cos z + 2 * Real.sin (x - y) * Real.cos z := by
      rw [two_sin_mul_cos x y]
      ring
    _ = _ := by
      rw [two_sin_mul_cos (x + y) z, two_sin_mul_cos (x - y) z]
      ring

end NLW
