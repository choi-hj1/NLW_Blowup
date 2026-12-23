module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Ring

/-! # Exponential weights for the Volterra kernel -/

public section

namespace NLW

/-- The exponentially weighted Volterra kernel is uniformly bounded by `b / c`
for `t ∈ [0, b]` and `s ∈ [0, 1]`. -/
theorem exp_volterra_le {t b c s : ℝ} (ht : t ∈ Set.Icc 0 b) (hc : 0 < c)
    (hs : s ∈ Set.Icc 0 1) :
    Real.exp (-c * t) * (t ^ 2 * (1 - s) * Real.exp (c * (s * t))) ≤ b / c := by
  let x := c * t * (1 - s)
  have hx_nonneg : 0 ≤ x := mul_nonneg (mul_nonneg hc.le ht.1) (sub_nonneg.mpr hs.2)
  have hx : x ≤ Real.exp x :=
    (le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1)).trans (Real.add_one_le_exp x)
  have hweight : Real.exp (-c * t) * Real.exp (c * (s * t)) = Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [x]
    ring
  have hdecay : x * Real.exp (-x) ≤ 1 := by
    calc
      x * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right hx (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  apply (le_div_iff₀ hc).2
  calc
    (Real.exp (-c * t) * (t ^ 2 * (1 - s) * Real.exp (c * (s * t)))) * c =
        t * (x * Real.exp (-x)) := by
      rw [← hweight]
      dsimp only [x]
      ring
    _ ≤ b * 1 :=
      mul_le_mul ht.2 hdecay (mul_nonneg hx_nonneg (Real.exp_nonneg _)) (ht.1.trans ht.2)
    _ = b := mul_one b

/-- A scalar with exponential envelope `M * exp (c * (s * t))` contributes at most
`M * (b / c)` in absolute value after multiplication by the weighted Volterra kernel. -/
theorem exp_volterra_mul_abs_le {t b c s y M : ℝ} (ht : t ∈ Set.Icc 0 b)
    (hc : 0 < c) (hs : s ∈ Set.Icc 0 1) (hM : 0 ≤ M)
    (hy : |y| ≤ M * Real.exp (c * (s * t))) :
    Real.exp (-c * t) * (t ^ 2 * (1 - s) * |y|) ≤ M * (b / c) := by
  have hkernel : 0 ≤ t ^ 2 * (1 - s) := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hs.2)
  calc
    Real.exp (-c * t) * (t ^ 2 * (1 - s) * |y|) ≤
        Real.exp (-c * t) * (t ^ 2 * (1 - s) * (M * Real.exp (c * (s * t)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy hkernel) (Real.exp_nonneg _)
    _ = M * (Real.exp (-c * t) * (t ^ 2 * (1 - s) * Real.exp (c * (s * t)))) := by ring
    _ ≤ M * (b / c) := mul_le_mul_of_nonneg_left (exp_volterra_le ht hc hs) hM

end NLW
