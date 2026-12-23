module

public import NLW.Scalar.ShiftWeight
public import NLW.Scalar.TailGain
import Mathlib.Data.Finset.Max

/-! # Japanese brackets of finite frequency sums -/

public section

namespace NLW

open scoped BigOperators

variable {ι E : Type*} [NormedAddCommGroup E]

/-- The bracket of the sum of a nonempty family is bounded by the sum of its brackets. -/
theorem japaneseBracket_sum_le (s : Finset ι) (hs : s.Nonempty) (ξ : ι → E) :
    japaneseBracket (∑ i ∈ s, ξ i) ≤ ∑ i ∈ s, japaneseBracket (ξ i) := by
  apply Finset.le_sum_nonempty_of_subadditive japaneseBracket _ hs ξ
  intro x y
  exact (japaneseBracket_add_le x y).trans
    (add_le_add_right (norm_le_japaneseBracket y) _)

/-- A largest input bracket bounds the sum of the brackets after multiplication by the cardinality. -/
theorem exists_max_japaneseBracket_sum_le (s : Finset ι) (hs : s.Nonempty) (ξ : ι → E) :
    ∃ i ∈ s, (∀ j ∈ s, japaneseBracket (ξ j) ≤ japaneseBracket (ξ i)) ∧
      (∑ j ∈ s, japaneseBracket (ξ j)) ≤ (s.card : ℝ) * japaneseBracket (ξ i) := by
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun j => japaneseBracket (ξ j)) hs
  refine ⟨i, hi, hmax, ?_⟩
  calc
    (∑ j ∈ s, japaneseBracket (ξ j)) ≤ ∑ _j ∈ s, japaneseBracket (ξ i) :=
      Finset.sum_le_sum hmax
    _ = (s.card : ℝ) * japaneseBracket (ξ i) := by
      rw [Finset.sum_const, nsmul_eq_mul]

/-- At the fourth-power output cutoff, one of at most `p + 1` inputs reaches the
second-power cutoff when `H ^ 2 * (p + 1) ≤ 1`. -/
theorem exists_inv_sq_le_japaneseBracket_of_inv_fourth_le_sum
    (s : Finset ι) (hs : s.Nonempty) (ξ : ι → E) {H : ℝ} (hH : 0 < H) (p : ℕ)
    (hcard : s.card ≤ p + 1) (hscale : H ^ 2 * ((p : ℝ) + 1) ≤ 1)
    (houtput : H ^ (-4 : ℝ) ≤ japaneseBracket (∑ i ∈ s, ξ i)) :
    ∃ i ∈ s, H ^ (-2 : ℝ) ≤ japaneseBracket (ξ i) := by
  obtain ⟨i, hi, _, hsum⟩ := exists_max_japaneseBracket_sum_le s hs ξ
  have hcardReal : (s.card : ℝ) ≤ (p : ℝ) + 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (Nat.cast_le.mpr hcard : (s.card : ℝ) ≤ ((p + 1 : ℕ) : ℝ))
  have hbound : H ^ (-4 : ℝ) ≤ ((p : ℝ) + 1) * japaneseBracket (ξ i) :=
    houtput.trans ((japaneseBracket_sum_le s hs ξ).trans
      (hsum.trans (mul_le_mul_of_nonneg_right hcardReal (japaneseBracket_pos (ξ i)).le)))
  have hp : 0 < (p : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg p) zero_lt_one
  refine ⟨i, hi, (inv_sq_le_inv_fourth_div hH p hscale).trans ?_⟩
  exact (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using hbound)

end NLW
