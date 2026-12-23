module

public import Mathlib.Analysis.Normed.Module.Basic
public import NLW.Scalar.ShiftWeight
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Order.MinMax

/-! # Japanese brackets under a one-step update of an arithmetic mean -/

public section

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The bracket of the updated mean is bounded by the larger bracket of the old mean
and the new term. -/
theorem japaneseBracket_mean_succ_le_max (x y : E) {n : ℕ} (hn : 0 < n) :
    japaneseBracket (((n + 1 : ℕ) : ℝ)⁻¹ • (x + y)) ≤
      max (japaneseBracket ((n : ℝ)⁻¹ • x)) (japaneseBracket y) := by
  have hnReal : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsucc : 0 < (n : ℝ) + 1 := add_pos hnReal zero_lt_one
  let m := max ‖(n : ℝ)⁻¹ • x‖ ‖y‖
  have hx : ‖x‖ ≤ (n : ℝ) * m := by
    apply (inv_mul_le_iff₀ hnReal).mp
    rw [← norm_smul_of_nonneg (inv_nonneg.mpr hnReal.le)]
    exact le_max_left _ _
  have hnorm : ‖((n + 1 : ℕ) : ℝ)⁻¹ • (x + y)‖ ≤ m := by
    rw [Nat.cast_succ, norm_smul_of_nonneg (inv_nonneg.mpr hsucc.le)]
    apply (inv_mul_le_iff₀ hsucc).mpr
    calc
      ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
      _ ≤ (n : ℝ) * m + m := add_le_add hx (le_max_right _ _)
      _ = ((n : ℝ) + 1) * m := by rw [add_mul, one_mul]
  have bracket_le_of_norm_le {u v : E} (h : ‖u‖ ≤ ‖v‖) :
      japaneseBracket u ≤ japaneseBracket v :=
    Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ (norm_nonneg u) h 2) 1)
  exact le_max_iff.mpr ((le_max_iff.mp hnorm).imp bracket_le_of_norm_le bracket_le_of_norm_le)

/-- A monotone function of the updated mean bracket satisfies the same maximum bound. -/
theorem monotone_japaneseBracket_mean_succ_le_max {α : Type*} [LinearOrder α]
    {V : ℝ → α} (hV : Monotone V) (x y : E) {n : ℕ} (hn : 0 < n) :
    V (japaneseBracket (((n + 1 : ℕ) : ℝ)⁻¹ • (x + y))) ≤
      max (V (japaneseBracket ((n : ℝ)⁻¹ • x))) (V (japaneseBracket y)) := by
  rw [← hV.map_max]
  exact hV (japaneseBracket_mean_succ_le_max x y hn)

end NLW
