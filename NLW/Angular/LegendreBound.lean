module

public import NLW.Angular.LegendreODE

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Uniform bounds for Legendre functions and their weighted derivatives -/

public section

open Set
open scoped ContDiff

namespace NLW

private noncomputable def legendreEnergy (n : ℕ) (x : ℝ) : ℝ :=
  (n : ℝ) * ((n : ℝ) + 1) * legendre n x ^ 2 +
    (1 - x ^ 2) * deriv (legendre n) x ^ 2

private theorem hasDerivAt_legendreEnergy (n : ℕ) (x : ℝ) :
    HasDerivAt (legendreEnergy n) (2 * x * deriv (legendre n) x ^ 2) x := by
  have hP := ((contDiff_legendre n).differentiable (by simp) x).hasDerivAt
  have hD := (((contDiff_infty_iff_deriv.mp (contDiff_legendre n)).2).differentiable
    (by simp) x).hasDerivAt
  have hw : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * x)) x := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
      ((hasDerivAt_id' x).fun_pow 2).const_sub 1
  unfold legendreEnergy
  refine (((hP.fun_pow 2).const_mul ((n : ℝ) * ((n : ℝ) + 1))).fun_add
    (hw.fun_mul (hD.fun_pow 2))).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  linear_combination (2 * deriv (legendre n) x) * legendre_ode n x

private theorem legendreEnergy_le (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    legendreEnergy n x ≤ (n : ℝ) * ((n : ℝ) + 1) := by
  have hcont : Continuous (legendreEnergy n) :=
    (show Differentiable ℝ (legendreEnergy n) from fun y =>
      (hasDerivAt_legendreEnergy n y).differentiableAt).continuous
  obtain ⟨hxl, hxr⟩ := abs_le.mp hx
  rcases le_or_gt 0 x with hright | hleft
  · have hm : MonotoneOn (legendreEnergy n) (Icc 0 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y =>
        2 * y * deriv (legendre n) y ^ 2) (convex_Icc _ _) hcont.continuousOn
        (fun y _ => (hasDerivAt_legendreEnergy n y).hasDerivWithinAt) ?_
      intro y hy
      rw [interior_Icc] at hy
      exact mul_nonneg (mul_nonneg zero_le_two hy.1.le) (sq_nonneg _)
    calc
      _ ≤ legendreEnergy n 1 := hm ⟨hright, hxr⟩ (by norm_num) hxr
      _ = _ := by simp [legendreEnergy]
  · have hm : AntitoneOn (legendreEnergy n) (Icc (-1) 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun y =>
        2 * y * deriv (legendre n) y ^ 2) (convex_Icc _ _) hcont.continuousOn
        (fun y _ => (hasDerivAt_legendreEnergy n y).hasDerivWithinAt) ?_
      intro y hy
      rw [interior_Icc] at hy
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two hy.2.le)
        (sq_nonneg _)
    have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [pow_right_comm]; norm_num
    calc
      _ ≤ legendreEnergy n (-1) := hm (by norm_num) ⟨hxl, hleft.le⟩ hxl
      _ = _ := by simp [legendreEnergy, legendre_apply_neg_one, hsq]

/-- On `[-1,1]` the Legendre function is bounded by one in absolute value, and its
squared derivative weighted by `1 - x²` is bounded by the eigenvalue. -/
theorem legendre_bounds (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |legendre n x| ≤ 1 ∧
      (1 - x ^ 2) * deriv (legendre n) x ^ 2 ≤ (n : ℝ) * ((n : ℝ) + 1) := by
  have hE := legendreEnergy_le n hx
  have hweight : 0 ≤ 1 - x ^ 2 := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr hx)
  have hD : 0 ≤ (1 - x ^ 2) * deriv (legendre n) x ^ 2 :=
    mul_nonneg hweight (sq_nonneg _)
  have hP : 0 ≤ (n : ℝ) * ((n : ℝ) + 1) * legendre n x ^ 2 := by positivity
  refine ⟨?_, (le_add_of_nonneg_left hP).trans hE⟩
  cases n with
  | zero => simp
  | succ n =>
    have hdegree : 0 < (n.succ : ℝ) * ((n.succ : ℝ) + 1) := by positivity
    apply (sq_le_one_iff_abs_le_one _).mp
    apply le_of_mul_le_mul_left _ hdegree
    simpa only [mul_one] using (le_add_of_nonneg_right hD).trans hE

theorem abs_legendre_le_one (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) : |legendre n x| ≤ 1 :=
  (legendre_bounds n hx).1

theorem one_sub_sq_mul_sq_deriv_legendre_le (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    (1 - x ^ 2) * deriv (legendre n) x ^ 2 ≤ (n : ℝ) * ((n : ℝ) + 1) :=
  (legendre_bounds n hx).2

end NLW
