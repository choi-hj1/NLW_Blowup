module

public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Dyadic weight bounds for commutator summation -/

public section

namespace NLW

/-- The commutator gain cancels the order shift in the near-block exponent. -/
theorem dyadic_near_exponent_eq (m l u d : ℤ) :
    m * (u + 1 - d) - l * u + m * (d - 1) = (m - l) * u := by
  ring

/-- The weighted near-block exponent is at most five for adjacent dyadic indices. -/
theorem dyadic_near_exponent_le {m l u d : ℤ} (hnear : |m - l| ≤ 1)
    (hu₁ : -5 ≤ u) (hu₂ : u ≤ 5) :
    m * (u + 1 - d) - l * u + m * (d - 1) ≤ 5 := by
  rw [dyadic_near_exponent_eq]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hnear
  have hdiff : m - l = -1 ∨ m - l = 0 ∨ m - l = 1 := by omega
  rcases hdiff with h | h | h <;> rw [h] <;> omega

/-- The weighted near-block coefficient is bounded by thirty-two. -/
theorem dyadic_near_zpow_le {m l u d : ℤ} (hnear : |m - l| ≤ 1)
    (hu₁ : -5 ≤ u) (hu₂ : u ≤ 5) :
    (2 : ℝ) ^ (m * (u + 1 - d) - l * u + m * (d - 1)) ≤ 32 := by
  calc
    _ ≤ (2 : ℝ) ^ (5 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (dyadic_near_exponent_le hnear hu₁ hu₂)
    _ = 32 := by norm_num

/-- For the two symbol orders, the sum of the positive parts of the weight exponents
is bounded by eight. -/
theorem dyadic_far_exponent_factor_le {u d : ℤ} (hu₁ : -5 ≤ u) (hu₂ : u ≤ 5)
    (hd : d = 0 ∨ d = -2) : max 0 (u + 1 - d) + max 0 (-u) ≤ 8 := by
  rcases hd with rfl | rfl <;> omega

/-- For nonnegative indices the undamped weight exponent is bounded by the larger
index times the sum of the positive parts of the two weight exponents. -/
theorem dyadic_far_weight_exponent_le_max {m l : ℤ} (u d : ℤ) (hm : 0 ≤ m) (hl : 0 ≤ l) :
    m * (u + 1 - d) - l * u ≤ (max 0 (u + 1 - d) + max 0 (-u)) * max m l := by
  have hm' : m * (u + 1 - d) ≤ max m l * max 0 (u + 1 - d) :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hm).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_max_left _ _))
  have hl' : l * (-u) ≤ max m l * max 0 (-u) :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hl).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_max_left _ _))
  rw [sub_eq_add_neg, ← mul_neg, mul_comm (max 0 (u + 1 - d) + max 0 (-u)), mul_add]
  exact add_le_add hm' hl'

/-- The undamped far-block weight exponent is bounded by eight times the larger index. -/
theorem dyadic_far_weight_exponent_le {m l u d : ℤ} (hm : 0 ≤ m) (hl : 0 ≤ l)
    (hu₁ : -5 ≤ u) (hu₂ : u ≤ 5) (hd : d = 0 ∨ d = -2) :
    m * (u + 1 - d) - l * u ≤ 8 * max m l :=
  (dyadic_far_weight_exponent_le_max u d hm hl).trans
    (mul_le_mul_of_nonneg_right (dyadic_far_exponent_factor_le hu₁ hu₂ hd)
      (hm.trans (le_max_left _ _)))

/-- The undamped far-block weight is bounded by two to the power of eight times the
larger index. -/
theorem dyadic_far_weight_zpow_le {m l u d : ℤ} (hm : 0 ≤ m) (hl : 0 ≤ l)
    (hu₁ : -5 ≤ u) (hu₂ : u ≤ 5) (hd : d = 0 ∨ d = -2) :
    (2 : ℝ) ^ (m * (u + 1 - d) - l * u) ≤ (2 : ℝ) ^ (8 * max m l) :=
  zpow_le_zpow_right₀ (by norm_num) (dyadic_far_weight_exponent_le hm hl hu₁ hu₂ hd)

/-- The exponent of the weighted far-block coefficient retains a decay of two orders
in the larger dyadic index. -/
theorem dyadic_far_exponent_le {m l u d : ℤ} (hm : 0 ≤ m) (hl : 0 ≤ l)
    (hu₁ : -5 ≤ u) (hu₂ : u ≤ 5) (hd : d = 0 ∨ d = -2) :
    m * (u + 1 - d) - l * u - 10 * max m l ≤ -2 * max m l := by
  have hweight := dyadic_far_weight_exponent_le hm hl hu₁ hu₂ hd
  omega

/-- The weighted far-block coefficient is bounded by two to the power of minus twice
the larger index. -/
theorem dyadic_far_zpow_le {m l u d : ℤ} (hm : 0 ≤ m) (hl : 0 ≤ l)
    (hu₁ : -5 ≤ u) (hu₂ : u ≤ 5) (hd : d = 0 ∨ d = -2) :
    (2 : ℝ) ^ (m * (u + 1 - d) - l * u - 10 * max m l) ≤ (2 : ℝ) ^ (-2 * max m l) :=
  zpow_le_zpow_right₀ (by norm_num) (dyadic_far_exponent_le hm hl hu₁ hu₂ hd)

end NLW
