module

public import NLW.Angular.Determinant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Bounds for the normalized angular coordinates

The three bands have heights `1`, `3`, and `4`. The bounds are on the
projection onto `(1, √2)`, squared Euclidean length, and the oriented
determinant from the first band to the second.
-/

public section

namespace NLW

private theorem normalized_coordinate_bounds {x y : ℝ}
    (hx₀ : 0 ≤ x) (hx₂ : x ≤ 2) (hy₁ : 1 ≤ y) (hy₄ : y ≤ 4) :
    (1 ≤ x + Real.sqrt 2 * y ∧ x + Real.sqrt 2 * y ≤ 8) ∧
      (1 ≤ planarNormSq (x, y) ∧ planarNormSq (x, y) ≤ 20) := by
  have hs₁ : 1 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hs₂ : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hy₀ : 0 ≤ y := by linarith only [hy₁]
  have hp₁ : 1 * 1 ≤ Real.sqrt 2 * y :=
    mul_le_mul hs₁ hy₁ (by norm_num) (Real.sqrt_nonneg 2)
  have hp₂ : Real.sqrt 2 * y ≤ (3 / 2) * 4 :=
    mul_le_mul hs₂ hy₄ hy₀ (by norm_num)
  have hySq₁ : (1 : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy₁ 2
  have hySq₄ : y ^ 2 ≤ (4 : ℝ) ^ 2 := pow_le_pow_left₀ hy₀ hy₄ 2
  have hxSq₂ : x ^ 2 ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ hx₀ hx₂ 2
  change (1 ≤ x + Real.sqrt 2 * y ∧ x + Real.sqrt 2 * y ≤ 8) ∧
    (1 ≤ x ^ 2 + y ^ 2 ∧ x ^ 2 + y ^ 2 ≤ 20)
  exact ⟨⟨by linarith only [hx₀, hp₁], by linarith only [hx₂, hp₂]⟩,
    ⟨by linarith only [sq_nonneg x, hySq₁], by linarith only [hxSq₂, hySq₄]⟩⟩

/-- Projection and squared length bounds for the first band `(1 + a, 1)`. -/
theorem normalized_band_a_bounds {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 10) :
    (1 ≤ (1 + a) + Real.sqrt 2 * 1 ∧ (1 + a) + Real.sqrt 2 * 1 ≤ 8) ∧
      (1 ≤ planarNormSq (1 + a, 1) ∧ planarNormSq (1 + a, 1) ≤ 20) :=
  normalized_coordinate_bounds (by linarith only [ha₀]) (by linarith only [ha₁])
    (by norm_num) (by norm_num)

/-- Projection and squared length bounds for the second band `(b, 3)`. -/
theorem normalized_band_b_bounds {b : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1 / 10) :
    (1 ≤ b + Real.sqrt 2 * 3 ∧ b + Real.sqrt 2 * 3 ≤ 8) ∧
      (1 ≤ planarNormSq (b, 3) ∧ planarNormSq (b, 3) ≤ 20) :=
  normalized_coordinate_bounds hb₀ (by linarith only [hb₁]) (by norm_num) (by norm_num)

/-- Projection and squared length bounds for the third band `(1 + c, 4)`. -/
theorem normalized_band_c_bounds {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1 / 5) :
    (1 ≤ (1 + c) + Real.sqrt 2 * 4 ∧ (1 + c) + Real.sqrt 2 * 4 ≤ 8) ∧
      (1 ≤ planarNormSq (1 + c, 4) ∧ planarNormSq (1 + c, 4) ≤ 20) :=
  normalized_coordinate_bounds (by linarith only [hc₀]) (by linarith only [hc₁])
    (by norm_num) (by norm_num)

/-- The oriented determinant from the first band to the second lies in `[2, 4]`. -/
theorem normalized_band_a_b_det_bounds {a b : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 10) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1 / 10) :
    2 ≤ planarDet (1 + a, 1) (b, 3) ∧ planarDet (1 + a, 1) (b, 3) ≤ 4 := by
  change 2 ≤ (1 + a) * 3 - 1 * b ∧ (1 + a) * 3 - 1 * b ≤ 4
  exact ⟨by linarith only [ha₀, hb₁], by linarith only [ha₁, hb₀]⟩

end NLW
