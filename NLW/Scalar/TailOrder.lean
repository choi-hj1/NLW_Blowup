module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-! # Derivative orders for the scalar tails

The fourth- and second-power frequency cutoffs in Section 9.4 yield arbitrary decay by taking a
common higher derivative order. The order can also account for the weight loss at finitely many
stages.
-/

public section

namespace NLW

/-- The same explicit derivative order gives both tail bounds, uniformly for all stages
`i ≤ I` with exponent loss `i / 32`. -/
theorem tail_order_bounds_with_stage_loss (n : ℕ) (m : ℝ) (I : ℕ) :
    let j : ℕ := 2 * n + ⌈m⌉₊ + I + 2
    n < j ∧ ∀ {H : ℝ}, 0 < H → H ≤ 1 → ∀ {i : ℕ}, i ≤ I →
      H ^ (4 * ((j : ℝ) - n) - 2 - j / 2 - (i : ℝ) / 32) ≤ H ^ m ∧
      H ^ (2 * ((j : ℝ) - n) - 2 - j / 2 - (i : ℝ) / 32) ≤ H ^ m := by
  intro j
  refine ⟨?_, ?_⟩
  · dsimp only [j]
    omega
  · intro H hH hHone i hi
    have hj : (j : ℝ) = 2 * (n : ℝ) + (⌈m⌉₊ : ℝ) + I + 2 := by
      simp only [j, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have hm : m ≤ (⌈m⌉₊ : ℝ) := Nat.le_ceil m
    have hiI : (i : ℝ) ≤ I := Nat.cast_le.mpr hi
    have hi₀ : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
    have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hm₀ : 0 ≤ (⌈m⌉₊ : ℝ) := Nat.cast_nonneg _
    constructor <;> apply Real.rpow_le_rpow_of_exponent_ge hH hHone <;>
      linarith only [hj, hm, hiI, hi₀, hn₀, hm₀]

/-- An explicit order above `n` gains `H ^ m` at both cutoffs in Section 9.4. -/
theorem tail_order_bounds (n : ℕ) (m : ℝ) :
    let j : ℕ := 2 * n + ⌈m⌉₊ + 2
    n < j ∧ ∀ {H : ℝ}, 0 < H → H ≤ 1 →
      H ^ (4 * ((j : ℝ) - n) - 2 - j / 2) ≤ H ^ m ∧
      H ^ (2 * ((j : ℝ) - n) - 2 - j / 2) ≤ H ^ m := by
  obtain ⟨hnj, hbounds⟩ := tail_order_bounds_with_stage_loss n m 0
  refine ⟨hnj, ?_⟩
  intro H hH hHone
  simpa only [Nat.cast_zero, zero_div, sub_zero] using hbounds hH hHone (le_refl 0)

end NLW
