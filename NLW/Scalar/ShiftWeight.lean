module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

/-! # Translation estimates for the Japanese bracket -/

public section

namespace NLW

variable {E : Type*} [NormedAddCommGroup E]

/-- The Japanese bracket with the norm of the underlying space. -/
@[expose] noncomputable def japaneseBracket (x : E) : ℝ :=
  Real.sqrt (1 + ‖x‖ ^ 2)

/-- The Japanese bracket is at least one. -/
theorem one_le_japaneseBracket (x : E) : 1 ≤ japaneseBracket x := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ‖x‖))

/-- The Japanese bracket dominates the norm. -/
theorem norm_le_japaneseBracket (x : E) : ‖x‖ ≤ japaneseBracket x :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)

/-- The Japanese bracket is strictly positive. -/
theorem japaneseBracket_pos (x : E) : 0 < japaneseBracket x :=
  zero_lt_one.trans_le (one_le_japaneseBracket x)

/-- Negating the argument leaves its Japanese bracket equal to the original value. -/
@[simp] theorem japaneseBracket_neg (x : E) : japaneseBracket (-x) = japaneseBracket x := by
  rw [japaneseBracket, japaneseBracket, norm_neg]

/-- Translating the argument increases the bracket by at most the norm of the shift. -/
theorem japaneseBracket_add_le (x z : E) :
    japaneseBracket (x + z) ≤ japaneseBracket x + ‖z‖ := by
  have hnorm := norm_add_le x z
  have hsq := pow_le_pow_left₀ (norm_nonneg (x + z)) hnorm 2
  have hbracket : japaneseBracket x ^ 2 = 1 + ‖x‖ ^ 2 :=
    Real.sq_sqrt (zero_lt_one_add_norm_sq x).le
  have hcross := mul_nonneg (sub_nonneg.mpr (norm_le_japaneseBracket x)) (norm_nonneg z)
  change Real.sqrt (1 + ‖x + z‖ ^ 2) ≤ japaneseBracket x + ‖z‖
  rw [Real.sqrt_le_left (add_nonneg (japaneseBracket_pos x).le (norm_nonneg z))]
  nlinarith only [hsq, hbracket, hcross]

/-- The absolute change in the bracket is bounded by the norm of the shift. -/
theorem abs_japaneseBracket_add_sub_le (x z : E) :
    |japaneseBracket (x + z) - japaneseBracket x| ≤ ‖z‖ := by
  have hreverse : japaneseBracket x ≤ japaneseBracket (x + z) + ‖z‖ := by
    simpa only [add_neg_cancel_right, norm_neg] using japaneseBracket_add_le (x + z) (-z)
  rw [abs_le]
  exact ⟨by linarith only [hreverse], sub_le_iff_le_add'.mpr (japaneseBracket_add_le x z)⟩

/-- The Japanese bracket is 1-Lipschitz for the norm metric. -/
theorem lipschitzWith_japaneseBracket : LipschitzWith 1 (japaneseBracket : E → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
  simpa only [add_sub_cancel] using abs_japaneseBracket_add_sub_le y (x - y)

/-- The bracket at a translated point is bounded by twice the product of the brackets. -/
theorem japaneseBracket_add_le_mul (x z : E) :
    japaneseBracket (x + z) ≤ (2 * japaneseBracket z) * japaneseBracket x := by
  calc
    japaneseBracket (x + z) ≤ japaneseBracket x + ‖z‖ := japaneseBracket_add_le x z
    _ ≤ japaneseBracket z * japaneseBracket x + japaneseBracket z * japaneseBracket x :=
      add_le_add
        (le_mul_of_one_le_left (japaneseBracket_pos x).le (one_le_japaneseBracket z))
        ((norm_le_japaneseBracket z).trans
          (le_mul_of_one_le_right (japaneseBracket_pos z).le (one_le_japaneseBracket x)))
    _ = (2 * japaneseBracket z) * japaneseBracket x := by rw [mul_assoc, two_mul]

/-- Peetre's comparison for every integer exponent, with a shift factor raised to
the absolute value of the exponent. -/
theorem japaneseBracket_add_zpow_le (x z : E) (r : ℤ) :
    japaneseBracket (x + z) ^ r ≤ (2 * japaneseBracket z) ^ |r| * japaneseBracket x ^ r := by
  rw [← Int.natCast_natAbs, zpow_natCast]
  cases r with
  | ofNat n =>
    change japaneseBracket (x + z) ^ (n : ℤ) ≤
      (2 * japaneseBracket z) ^ n * japaneseBracket x ^ (n : ℤ)
    rw [zpow_natCast, zpow_natCast, ← mul_pow]
    exact pow_le_pow_left₀ (japaneseBracket_pos (x + z)).le (japaneseBracket_add_le_mul x z) n
  | negSucc n =>
    have hreverse : japaneseBracket x ≤ (2 * japaneseBracket z) * japaneseBracket (x + z) := by
      simpa only [add_neg_cancel_right, japaneseBracket_neg] using
        japaneseBracket_add_le_mul (x + z) (-z)
    change japaneseBracket (x + z) ^ (Int.negSucc n) ≤
      (2 * japaneseBracket z) ^ (n + 1) * japaneseBracket x ^ (Int.negSucc n)
    simp only [zpow_negSucc]
    apply (le_mul_inv_iff₀ (pow_pos (japaneseBracket_pos x) (n + 1))).2
    apply (inv_mul_le_iff₀' (pow_pos (japaneseBracket_pos (x + z)) (n + 1))).2
    rw [← mul_pow]
    exact pow_le_pow_left₀ (japaneseBracket_pos x).le hreverse (n + 1)

end NLW
