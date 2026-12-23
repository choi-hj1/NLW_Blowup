module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Radial comparison on the positive half-line

The integrating factor `sinh x ^ 2` converts the differential inequalities in the radial comparison
of Lemma 3.3 into monotonicity from the axis.
-/

public section

open Set

namespace NLW

/-- The reference profile in the comparison for the regular radial solution. -/
@[expose] noncomputable def radialReference (x : ℝ) : ℝ :=
  Real.cosh x / Real.sinh x - x / (Real.sinh x) ^ 2

/-- Multiplying the reference profile by the integrating factor gives its numerator. -/
theorem radialReference_mul_sinh_sq {x : ℝ} (hx : x ≠ 0) :
    radialReference x * (Real.sinh x) ^ 2 = Real.cosh x * Real.sinh x - x := by
  unfold radialReference
  field_simp [Real.sinh_ne_zero.mpr hx]

/-- The numerator of the reference profile is a primitive of twice the integrating factor. -/
theorem hasDerivAt_cosh_mul_sinh_sub_id (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.cosh y * Real.sinh y - y)
      (2 * (Real.sinh x) ^ 2) x := by
  have h := ((Real.hasDerivAt_cosh x).fun_mul (Real.hasDerivAt_sinh x)).fun_sub
    (hasDerivAt_id' x)
  convert h using 1
  simp only [← pow_two, Real.cosh_sq]
  ring

private theorem hasDerivAt_sinh_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ => (Real.sinh y) ^ 2) (2 * Real.sinh x * Real.cosh x) x := by
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using (Real.hasDerivAt_sinh x).fun_pow 2

/-- Differentiating the weighted profile gives the weighted radial differential expression. -/
theorem hasDerivAt_mul_sinh_sq {v : ℝ → ℝ} {v' x : ℝ} (hx : x ≠ 0)
    (hv : HasDerivAt v v' x) :
    HasDerivAt (fun y : ℝ => v y * (Real.sinh y) ^ 2)
      ((v' + 2 * v x * (Real.cosh x / Real.sinh x)) * (Real.sinh x) ^ 2) x := by
  convert hv.fun_mul (hasDerivAt_sinh_sq x) using 1
  field_simp [Real.sinh_ne_zero.mpr hx]

private theorem continuous_cosh_mul_sinh_sub_id :
    Continuous (fun y : ℝ => Real.cosh y * Real.sinh y - y) :=
  (Real.continuous_cosh.mul Real.continuous_sinh).sub continuous_id

private theorem nonneg_of_hasDerivAt_nonneg_on_pos {f f' : ℝ → ℝ}
    (hd : ∀ y > 0, HasDerivAt f (f' y) y)
    (hc : ContinuousOn f (Ici 0)) (h0 : f 0 = 0)
    (hn : ∀ y > 0, 0 ≤ f' y)
    {x : ℝ} (hx : 0 < x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Ici 0) hc ?_ ?_
    · intro y hy
      rw [interior_Ici, mem_Ioi] at hy
      exact (hd y hy).hasDerivWithinAt
    · intro y hy
      rw [interior_Ici, mem_Ioi] at hy
      exact hn y hy
  simpa only [h0] using hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx.le

/-- A continuous profile satisfying the radial differential bounds is trapped between
the reference profile scaled by `b` and the reference profile itself. -/
theorem mul_radialReference_le_and_le_radialReference {v : ℝ → ℝ} {b x : ℝ}
    (hv : ContinuousOn v (Ici 0)) (hd : ∀ y > 0, DifferentiableAt ℝ v y)
    (hl : ∀ y > 0, 2 * b ≤ deriv v y + 2 * v y * (Real.cosh y / Real.sinh y))
    (hu : ∀ y > 0, deriv v y + 2 * v y * (Real.cosh y / Real.sinh y) ≤ 2)
    (hx : 0 < x) :
    b * radialReference x ≤ v x ∧ v x ≤ radialReference x := by
  have hweight : ContinuousOn (fun y : ℝ => v y * (Real.sinh y) ^ 2) (Ici 0) :=
    hv.mul (Real.continuous_sinh.pow 2).continuousOn
  have hl' : b * (Real.cosh x * Real.sinh x - x) ≤ v x * (Real.sinh x) ^ 2 := by
    apply sub_nonneg.mp
    refine nonneg_of_hasDerivAt_nonneg_on_pos
      (fun y hy => (hasDerivAt_mul_sinh_sq hy.ne' (hd y hy).hasDerivAt).fun_sub
        ((hasDerivAt_cosh_mul_sinh_sub_id y).const_mul b))
      (hweight.sub (continuous_const.mul continuous_cosh_mul_sinh_sub_id).continuousOn)
      (by simp) ?_ hx
    intro y hy
    have h := mul_le_mul_of_nonneg_right (hl y hy) (sq_nonneg (Real.sinh y))
    rw [show b * (2 * (Real.sinh y) ^ 2) = (2 * b) * (Real.sinh y) ^ 2 by ring]
    exact sub_nonneg.mpr h
  have hu' : v x * (Real.sinh x) ^ 2 ≤ Real.cosh x * Real.sinh x - x := by
    apply sub_nonneg.mp
    refine nonneg_of_hasDerivAt_nonneg_on_pos
      (fun y hy => (hasDerivAt_cosh_mul_sinh_sub_id y).fun_sub
        (hasDerivAt_mul_sinh_sq hy.ne' (hd y hy).hasDerivAt))
      (continuous_cosh_mul_sinh_sub_id.continuousOn.sub hweight) (by simp) ?_ hx
    intro y hy
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hu y hy) (sq_nonneg (Real.sinh y)))
  have hs := pow_pos (Real.sinh_pos_iff.mpr hx) 2
  rw [← radialReference_mul_sinh_sq hx.ne', ← mul_assoc] at hl'
  rw [← radialReference_mul_sinh_sq hx.ne'] at hu'
  exact ⟨le_of_mul_le_mul_right hl' hs, le_of_mul_le_mul_right hu' hs⟩

/-- The reference profile is strictly positive at every positive radius. -/
theorem radialReference_pos {x : ℝ} (hx : 0 < x) : 0 < radialReference x := by
  have hm : StrictMonoOn (fun y : ℝ => Real.cosh y * Real.sinh y - y) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) continuous_cosh_mul_sinh_sub_id.continuousOn ?_
    intro y hy
    rw [interior_Ici, mem_Ioi] at hy
    rw [(hasDerivAt_cosh_mul_sinh_sub_id y).deriv]
    exact mul_pos (by norm_num) (pow_pos (Real.sinh_pos_iff.mpr hy) 2)
  have hn : 0 < Real.cosh x * Real.sinh x - x := by
    simpa only [Real.sinh_zero, mul_zero, sub_zero] using
      hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx
  have hs := pow_pos (Real.sinh_pos_iff.mpr hx) 2
  apply (mul_lt_mul_iff_left₀ hs).mp
  rwa [zero_mul, radialReference_mul_sinh_sq hx.ne']

/-- The reference profile is strictly below one at every positive radius. -/
theorem radialReference_lt_one {x : ℝ} (hx : 0 < x) : radialReference x < 1 := by
  have hm : StrictMonoOn (fun y : ℝ =>
      (Real.sinh y) ^ 2 - (Real.cosh y * Real.sinh y - y)) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      ((Real.continuous_sinh.pow 2).sub continuous_cosh_mul_sinh_sub_id).continuousOn ?_
    intro y hy
    rw [interior_Ici, mem_Ioi] at hy
    rw [((hasDerivAt_sinh_sq y).fun_sub (hasDerivAt_cosh_mul_sinh_sub_id y)).deriv]
    calc
      0 < 2 * Real.sinh y * (Real.cosh y - Real.sinh y) :=
        mul_pos (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr hy))
          (sub_pos.mpr (Real.sinh_lt_cosh y))
      _ = 2 * Real.sinh y * Real.cosh y - 2 * (Real.sinh y) ^ 2 := by ring
  have hn : Real.cosh x * Real.sinh x - x < (Real.sinh x) ^ 2 := by
    apply sub_pos.mp
    simpa only [Real.sinh_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero] using
      hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx
  have hs := pow_pos (Real.sinh_pos_iff.mpr hx) 2
  rw [← radialReference_mul_sinh_sq hx.ne'] at hn
  exact (mul_lt_mul_iff_left₀ hs).mp (by simpa only [one_mul] using hn)

end NLW
