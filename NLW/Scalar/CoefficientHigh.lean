module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import NLW.Scalar.Thresholds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # High-frequency coefficient bounds

The fourth-order multiplier in Section 9.4 preserves the gain from `n` spatial derivatives above the
threshold. The derivative order can absorb both the coefficient loss and the stage-dependent loss.
-/

public section

namespace NLW

/-- Above `c ≤ H * freq`, `n ≥ 4` derivatives gain `H ^ n` with a constant
depending only on `c` and `n`. -/
theorem rpow_neg_mul_thresholdD4_le {H freq c : ℝ} {n : ℕ}
    (hH : 0 < H) (hHone : H ≤ 1) (hc : 0 < c) (hfreq : c ≤ H * freq)
    (hn : 4 ≤ n) :
    freq ^ (-(n : ℝ)) * thresholdD4 H freq ≤
      (c ^ (-(n : ℝ)) + c ^ (4 - (n : ℝ))) * H ^ (n : ℝ) := by
  have hscaled : 0 < H * freq := hc.trans_le hfreq
  have hfreqPos : 0 < freq := pos_of_mul_pos_right hscaled hH.le
  have hD : thresholdD4 H freq ≤ 1 + (H * freq) ^ (4 : ℕ) := by
    have hH5 : H ^ (5 : ℕ) ≤ H := pow_le_of_le_one hH.le hHone (by decide)
    unfold thresholdD4
    exact add_le_add_right
      (pow_le_pow_left₀ (mul_nonneg (pow_nonneg hH.le _) hfreqPos.le)
        (mul_le_mul_of_nonneg_right hH5 hfreqPos.le) _) _
  have hnReal : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hscaledPow : (H * freq) ^ (-(n : ℝ)) * H ^ (n : ℝ) = freq ^ (-(n : ℝ)) := by
    rw [Real.mul_rpow hH.le hfreqPos.le, mul_right_comm, ← Real.rpow_add hH,
      neg_add_cancel, Real.rpow_zero, one_mul]
  have hfour : (H * freq) ^ (4 : ℕ) = (H * freq) ^ (4 : ℝ) := by
    norm_cast
  calc
    freq ^ (-(n : ℝ)) * thresholdD4 H freq ≤
        freq ^ (-(n : ℝ)) * (1 + (H * freq) ^ (4 : ℕ)) :=
      mul_le_mul_of_nonneg_left hD (Real.rpow_pos_of_pos hfreqPos _).le
    _ = ((H * freq) ^ (-(n : ℝ)) + (H * freq) ^ (4 - (n : ℝ))) * H ^ (n : ℝ) := by
      rw [← hscaledPow, hfour, sub_eq_add_neg, Real.rpow_add hscaled]
      ring
    _ ≤ (c ^ (-(n : ℝ)) + c ^ (4 - (n : ℝ))) * H ^ (n : ℝ) :=
      mul_le_mul_of_nonneg_right
        (add_le_add (Real.rpow_le_rpow_of_nonpos hc hfreq (neg_nonpos.mpr (Nat.cast_nonneg n)))
          (Real.rpow_le_rpow_of_nonpos hc hfreq (sub_nonpos.mpr hnReal)))
        (Real.rpow_pos_of_pos hH _).le

/-- The derivative gain absorbs the coefficient and stage losses once the
remaining exponent reaches `180`. -/
theorem rpow_mul_rpow_neg_mul_thresholdD4_le {H freq c : ℝ} {n i : ℕ}
    (hH : 0 < H) (hHone : H ≤ 1) (hc : 0 < c) (hfreq : c ≤ H * freq)
    (hn : 4 ≤ n) (hi : 180 ≤ (n : ℝ) / 2 - 2 - (i : ℝ) / 32) :
    H ^ (-2 - (n : ℝ) / 2 - (i : ℝ) / 32) * (freq ^ (-(n : ℝ)) * thresholdD4 H freq) ≤
      (c ^ (-(n : ℝ)) + c ^ (4 - (n : ℝ))) * H ^ (180 : ℝ) := by
  let C : ℝ := c ^ (-(n : ℝ)) + c ^ (4 - (n : ℝ))
  have hC : 0 ≤ C := add_nonneg (Real.rpow_pos_of_pos hc _).le (Real.rpow_pos_of_pos hc _).le
  calc
    _ ≤ H ^ (-2 - (n : ℝ) / 2 - (i : ℝ) / 32) * (C * H ^ (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (rpow_neg_mul_thresholdD4_le hH hHone hc hfreq hn)
        (Real.rpow_pos_of_pos hH _).le
    _ = C * H ^ ((n : ℝ) / 2 - 2 - (i : ℝ) / 32) := by
      rw [mul_left_comm, ← Real.rpow_add hH]
      congr 2
      ring
    _ ≤ C * H ^ (180 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hH hHone hi) hC

/-- The explicit choice `n = 365 + i` gives a strict exponent margin at every stage. -/
theorem coefficient_high_order_bounds (i : ℕ) :
    4 ≤ 365 + i ∧ 180 < ((365 + i : ℕ) : ℝ) / 2 - 2 - (i : ℝ) / 32 := by
  constructor
  · omega
  · rw [Nat.cast_add, Nat.cast_ofNat]
    linarith only [Nat.cast_nonneg (α := ℝ) i]

end NLW
