module

public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Scalar core primitive comparison

The difference of the two primitive derivatives on the overlap is quadratic
in `1 - v`. Matching their values at one point gives an explicit interval bound.
-/

public section

namespace NLW

/-- The difference of the core and comparison derivative formulas factors as a square. -/
theorem core_primitive_defect_eq {v : ℝ} (hv : v ≠ 0) :
    (1 - v ^ 2) / v - 2 * (1 - v) = (1 - v) ^ 2 / v := by
  field_simp [hv]
  ring

/-- If `v` stays above `1 / 2`, the derivative defect is bounded by `2 * C ^ 2 * α ^ 2`. -/
theorem abs_core_primitive_defect_le {v C α : ℝ} (hv : 1 / 2 ≤ v)
    (hclose : |1 - v| ≤ C * α) :
    |(1 - v ^ 2) / v - 2 * (1 - v)| ≤ 2 * C ^ 2 * α ^ 2 := by
  have hv_pos : 0 < v := lt_of_lt_of_le (by norm_num) hv
  have hsquare : (1 - v) ^ 2 ≤ (C * α) ^ 2 := by
    rw [← sq_abs (1 - v)]
    exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hclose)).2 hclose
  rw [core_primitive_defect_eq hv_pos.ne',
    abs_of_nonneg (div_nonneg (sq_nonneg _) hv_pos.le)]
  apply (div_le_iff₀ hv_pos).2
  calc
    (1 - v) ^ 2 ≤ (C * α) ^ 2 := hsquare
    _ = (2 * C ^ 2 * α ^ 2) * (1 / 2) := by ring
    _ ≤ (2 * C ^ 2 * α ^ 2) * v :=
      mul_le_mul_of_nonneg_left hv (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (sq_nonneg _))

/-- Two scalar primitives matched at `x₀` differ by at most the derivative defect bound
times the distance to `x₀`. The estimate applies on either side of the matching point. -/
theorem abs_core_primitive_sub_le_mul_dist {F G v : ℝ → ℝ} {a b x₀ x C α : ℝ}
    (hx₀ : x₀ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) (hmatch : F x₀ = G x₀)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivWithinAt F ((1 - v t ^ 2) / v t) (Set.Icc a b) t)
    (hG : ∀ t ∈ Set.Icc a b, HasDerivWithinAt G (2 * (1 - v t)) (Set.Icc a b) t)
    (hv : ∀ t ∈ Set.Icc a b, 1 / 2 ≤ v t) (hclose : ∀ t ∈ Set.Icc a b, |1 - v t| ≤ C * α) :
    |F x - G x| ≤ (2 * C ^ 2 * α ^ 2) * |x - x₀| := by
  have hbound := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hF t ht).sub (hG t ht))
    (fun t ht => by
      rw [Real.norm_eq_abs]
      exact abs_core_primitive_defect_le (hv t ht) (hclose t ht)) hx₀ hx
  simpa only [Real.norm_eq_abs, Pi.sub_apply, hmatch, sub_self, sub_zero] using hbound

/-- The comparison is uniform on the compact interval, with the derivative defect bound
multiplied by its length `b - a`. -/
theorem abs_core_primitive_sub_le_mul_length {F G v : ℝ → ℝ} {a b x₀ C α : ℝ}
    (hx₀ : x₀ ∈ Set.Icc a b) (hmatch : F x₀ = G x₀)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivWithinAt F ((1 - v t ^ 2) / v t) (Set.Icc a b) t)
    (hG : ∀ t ∈ Set.Icc a b, HasDerivWithinAt G (2 * (1 - v t)) (Set.Icc a b) t)
    (hv : ∀ t ∈ Set.Icc a b, 1 / 2 ≤ v t) (hclose : ∀ t ∈ Set.Icc a b, |1 - v t| ≤ C * α) :
    ∀ x ∈ Set.Icc a b, |F x - G x| ≤ (2 * C ^ 2 * α ^ 2) * (b - a) := by
  intro x hx
  have hdist : |x - x₀| ≤ b - a := abs_le.2
    ⟨by linarith only [hx.1, hx₀.2], by linarith only [hx.2, hx₀.1]⟩
  exact (abs_core_primitive_sub_le_mul_dist hx₀ hx hmatch hF hG hv hclose).trans
    (mul_le_mul_of_nonneg_left hdist
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)))

end NLW
