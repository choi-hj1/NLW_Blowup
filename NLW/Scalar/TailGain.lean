module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Scalar gains at high frequencies

The fourth-power cutoff supplies a gain when moving to a higher derivative
order. A sufficiently high order absorbs the loss in the remainder estimate.
-/

public section

namespace NLW

/-- Above the fourth-power cutoff, each extra derivative gains a factor of `H ^ 4`. -/
theorem pow_le_tail_gain {H freq : ℝ} (hH : 0 < H)
    (hfreq : H ^ (-4 : ℝ) ≤ freq) {n j : ℕ} (hnj : n ≤ j) :
    freq ^ n ≤ H ^ (4 * (j - n)) * freq ^ j := by
  rw [Real.rpow_neg hH.le, Real.rpow_ofNat] at hfreq
  have hfreqPos : 0 < freq := (inv_pos.mpr (pow_pos hH 4)).trans_le hfreq
  have hproduct : 1 ≤ H ^ 4 * freq := by
    have h := mul_le_mul_of_nonneg_left hfreq (pow_nonneg hH.le 4)
    rwa [mul_inv_cancel₀ (pow_ne_zero 4 hH.ne')] at h
  have hpower : 1 ≤ H ^ (4 * (j - n)) * freq ^ (j - n) := by
    rw [pow_mul, ← mul_pow]
    exact one_le_pow₀ hproduct
  calc
    freq ^ n ≤ freq ^ n * (H ^ (4 * (j - n)) * freq ^ (j - n)) :=
      (le_mul_iff_one_le_right (pow_pos hfreqPos n)).mpr hpower
    _ = H ^ (4 * (j - n)) * freq ^ j := by
      rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hnj]

/-- A single larger derivative order absorbs the remainder loss for all
scales in `(0, 1]`. -/
theorem exists_tail_gain_order (m n : ℕ) :
    ∃ j : ℕ, n < j ∧ ∀ {H : ℝ}, 0 < H → H ≤ 1 →
      H ^ (4 * (j - n)) * H ^ (-2 - (j : ℝ) / 2) ≤ H ^ (m : ℝ) := by
  let j := 2 * n + m + 2
  have hnj : n < j := by dsimp [j]; omega
  refine ⟨j, hnj, ?_⟩
  intro H hH hHone
  rw [← Real.rpow_natCast, ← Real.rpow_add hH]
  apply Real.rpow_le_rpow_of_exponent_ge hH hHone
  rw [Nat.cast_mul, Nat.cast_sub hnj.le]
  have hj : (j : ℝ) = 2 * (n : ℝ) + m + 2 := by
    simp only [j, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [hj, Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]

/-- The fourth-power cutoff divided by the number of inputs still reaches
the second-power cutoff when `H ^ 2 * (p + 1) ≤ 1`. -/
theorem inv_sq_le_inv_fourth_div {H : ℝ} (hH : 0 < H) (p : ℕ)
    (hscale : H ^ 2 * ((p : ℝ) + 1) ≤ 1) :
    H ^ (-2 : ℝ) ≤ H ^ (-4 : ℝ) / ((p : ℝ) + 1) := by
  have hp : 0 < (p : ℝ) + 1 := by positivity
  have hbound : (p : ℝ) + 1 ≤ H ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hH.le, Real.rpow_ofNat, ← one_div, le_div_iff₀ (pow_pos hH 2)]
    simpa only [mul_comm] using hscale
  apply (le_div_iff₀ hp).mpr
  calc
    H ^ (-2 : ℝ) * ((p : ℝ) + 1) ≤ H ^ (-2 : ℝ) * H ^ (-2 : ℝ) :=
      mul_le_mul_of_nonneg_left hbound (Real.rpow_pos_of_pos hH _).le
    _ = H ^ (-4 : ℝ) := by rw [← Real.rpow_add hH]; norm_num

end NLW
