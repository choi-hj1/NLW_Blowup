module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Denominators for the low-frequency sign pairings

Nonzero harmonics have a denominator bounded below by half the harmonic magnitude.
For the zero harmonic and unequal signs, cancellation of the factor `k` gives a
smooth denominator whose reciprocal is uniformly bounded on compact positive regions.
-/

public section

open scoped ContDiff

namespace NLW

private theorem one_le_abs_int_cast {n : ℤ} (hn : n ≠ 0) : 1 ≤ |(n : ℝ)| := by
  rw [← Int.cast_abs, ← Int.cast_one, Int.cast_le]
  exact Int.one_le_abs hn

/-- The sign correction costs at most half the magnitude of a nonzero harmonic. -/
theorem half_abs_int_le_abs_low_denominator {n : ℤ} {j t β : ℝ}
    (hn : n ≠ 0) (hj : j = 1 ∨ j = -1) (ht : t = 1 ∨ t = -1)
    (hβ : |2 * β| < 1 / 2) :
    |(n : ℝ)| / 2 ≤ |(n : ℝ) + (j - t) * β| := by
  have hj_abs : |j| = 1 := by rcases hj with rfl | rfl <;> norm_num
  have ht_abs : |t| = 1 := by rcases ht with rfl | rfl <;> norm_num
  have hsign : |j - t| ≤ 2 := by
    simpa only [sub_eq_add_neg, abs_neg, hj_abs, ht_abs, one_add_one_eq_two] using
      (abs_add_le j (-t))
  have hshift : |(j - t) * β| ≤ |2 * β| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right hsign (abs_nonneg β)
  have htriangle : |(n : ℝ)| ≤ |(n : ℝ) + (j - t) * β| + |(j - t) * β| := by
    simpa only [add_neg_cancel_right, abs_neg] using
      (abs_add_le ((n : ℝ) + (j - t) * β) (-((j - t) * β)))
  linarith only [one_le_abs_int_cast hn, htriangle, hshift.trans_lt hβ]

/-- The reciprocal for a nonzero harmonic has magnitude at most `2 / |n|`. -/
theorem abs_inv_low_denominator_le {n : ℤ} {j t β : ℝ}
    (hn : n ≠ 0) (hj : j = 1 ∨ j = -1) (ht : t = 1 ∨ t = -1)
    (hβ : |2 * β| < 1 / 2) :
    |((n : ℝ) + (j - t) * β)⁻¹| ≤ 2 / |(n : ℝ)| := by
  have hpos : 0 < |(n : ℝ)| / 2 := by linarith only [one_le_abs_int_cast hn]
  calc
    |((n : ℝ) + (j - t) * β)⁻¹| = 1 / |(n : ℝ) + (j - t) * β| := by
      rw [abs_inv, one_div]
    _ ≤ 1 / (|(n : ℝ)| / 2) :=
      one_div_le_one_div_of_le hpos (half_abs_int_le_abs_low_denominator hn hj ht hβ)
    _ = 2 / |(n : ℝ)| := by rw [div_div_eq_mul_div, one_mul]

/-- Away from zero the divided denominator agrees with its canceled expression. -/
theorem low_cross_denominator_eq {β b : ℝ → ℝ} {j t k : ℝ}
    (hβ : β k = k * b k) (hk : k ≠ 0) :
    (j - t) * β k / k = (j - t) * b k := by
  rw [hβ, mul_comm k (b k), ← mul_assoc, mul_div_cancel_right₀ _ hk]

/-- Away from zero the reciprocal agrees with the inverse of the canceled denominator. -/
theorem inv_low_cross_denominator_eq {β b : ℝ → ℝ} {j t k : ℝ}
    (hβ : β k = k * b k) (hk : k ≠ 0) :
    (((j - t) * β k) / k)⁻¹ = ((j - t) * b k)⁻¹ := by
  rw [low_cross_denominator_eq hβ hk]

/-- The canceled denominator is smooth through zero, with value `(j - t) * b 0`. -/
theorem contDiff_low_cross_denominator {b : ℝ → ℝ} {j t : ℝ}
    (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (fun k ↦ (j - t) * b k) :=
  contDiff_const.mul hb

/-- For unequal signs the reciprocal of the canceled denominator is smooth at
every positive point of `b`, including zero when `b 0 > 0`. -/
theorem contDiffAt_inv_low_cross_denominator {b : ℝ → ℝ} {j t k : ℝ}
    (hb : ContDiff ℝ ∞ b) (hjt : j ≠ t) (hk : 0 < b k) :
    ContDiffAt ℝ ∞ (fun x ↦ ((j - t) * b x)⁻¹) k :=
  (contDiff_low_cross_denominator hb).contDiffAt.fun_inv
    (mul_ne_zero (sub_ne_zero.mpr hjt) hk.ne')

/-- A compact set where `b` is positive has a positive lower bound `m` for `b`.
The extended cross denominator has magnitude at least `2 * m` there, and its
reciprocal has magnitude at most `1 / (2 * m)`. -/
theorem exists_abs_inv_low_cross_denominator_le_on_compact {s : Set ℝ} {b : ℝ → ℝ}
    {j t : ℝ} (hs : IsCompact s) (hb : ContinuousOn b s) (hpos : ∀ k ∈ s, 0 < b k)
    (hj : j = 1 ∨ j = -1) (ht : t = 1 ∨ t = -1) (hjt : j ≠ t) :
    ∃ m : ℝ, 0 < m ∧ (∀ k ∈ s, m ≤ b k) ∧
      ∀ k ∈ s, 2 * m ≤ |(j - t) * b k| ∧ |((j - t) * b k)⁻¹| ≤ 1 / (2 * m) := by
  have hsign : |j - t| = 2 := by
    rcases hj with rfl | rfl <;> rcases ht with rfl | rfl
    all_goals first | exact (hjt rfl).elim | norm_num
  obtain ⟨m, hm, hmb⟩ := hs.exists_forall_le' hb hpos
  refine ⟨m, hm, hmb, fun k hk ↦ ?_⟩
  have hden : 2 * m ≤ |(j - t) * b k| := by
    rw [abs_mul, hsign, abs_of_pos (hpos k hk)]
    exact mul_le_mul_of_nonneg_left (hmb k hk) (by norm_num)
  refine ⟨hden, ?_⟩
  rw [abs_inv, ← one_div]
  exact one_div_le_one_div_of_le (mul_pos two_pos hm) hden

end NLW
