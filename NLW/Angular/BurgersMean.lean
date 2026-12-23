module

public import NLW.Angular.CosInverse
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Angular mean and derivative bounds for the Burgers cosine profile -/

public section

namespace NLW

/-- The angular derivative of the Burgers inverse is the reciprocal of the angular Jacobian. -/
theorem hasDerivAt_burg_inverse_angle {t : ℝ} (ht : |t| < 1) (z : ℝ) :
    HasDerivAt (fun w : ℝ => burgInverse (t, w))
      (1 / (1 - t * Real.sin (burgInverse (t, z)))) z := by
  have hline : HasDerivAt (fun w : ℝ => (t, w)) (0, 1) z :=
    (hasDerivAt_const z t).prodMk (hasDerivAt_id' z)
  have h := (has_fderiv_at_burg_inverse (p := (t, z)) ht).comp_hasDerivAt z hline
  simpa only [Function.comp_def, burg_inverse_fderiv_apply, mul_zero, sub_zero] using h

/-- An angular primitive of the cosine profile, obtained by integrating cosine against the
characteristic Jacobian in the initial angle. -/
theorem hasDerivAt_burg_cos_primitive {t : ℝ} (ht : |t| < 1) (z : ℝ) :
    HasDerivAt (fun w : ℝ => Real.sin (burgInverse (t, w)) -
      (t / 2) * Real.sin (burgInverse (t, w)) ^ 2) (Real.cos (burgInverse (t, z))) z := by
  have hs := (hasDerivAt_burg_inverse_angle ht z).sin
  refine (hs.sub ((hs.fun_pow 2).const_mul (t / 2))).congr_deriv ?_
  field_simp [(burg_jacobian_pos ht (burgInverse (t, z))).ne']
  ring

/-- The Burgers cosine profile has zero angular integral over a full period. -/
theorem integral_cos_burg_inverse_eq_zero {t : ℝ} (ht : |t| < 1) :
    (∫ z in (0 : ℝ)..2 * Real.pi, Real.cos (burgInverse (t, z))) = 0 := by
  have hcont : Continuous (fun z : ℝ => burgInverse (t, z)) :=
    continuous_iff_continuousAt.mpr fun z => (hasDerivAt_burg_inverse_angle ht z).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => hasDerivAt_burg_cos_primitive ht z)
    ((Real.continuous_cos.comp hcont).intervalIntegrable 0 (2 * Real.pi))]
  have hturn := burg_inverse_add_two_pi ht 0
  rw [zero_add] at hturn
  simp only [hturn, Real.sin_add_two_pi, sub_self]

/-- When `|t| ≤ 1/4`, the inverse angle has angular derivative bounded in absolute value
by `4/3` at every angle. -/
theorem abs_deriv_burg_inverse_angle_le {t : ℝ} (ht : |t| ≤ 1 / 4) (z : ℝ) :
    |deriv (fun w : ℝ => burgInverse (t, w)) z| ≤ 4 / 3 := by
  have ht' : |t| < 1 := ht.trans_lt (by norm_num)
  have hmul : t * Real.sin (burgInverse (t, z)) ≤ 1 / 4 := by
    calc
      _ ≤ |t * Real.sin (burgInverse (t, z))| := le_abs_self _
      _ ≤ |t| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sin_le_one _)
      _ ≤ _ := ht
  have hden : 3 / 4 ≤ 1 - t * Real.sin (burgInverse (t, z)) := by
    linarith only [hmul]
  rw [(hasDerivAt_burg_inverse_angle ht' z).deriv,
    abs_of_pos (one_div_pos.mpr (burg_jacobian_pos ht' _))]
  calc
    _ ≤ 1 / (3 / 4 : ℝ) := one_div_le_one_div_of_le (by norm_num) hden
    _ = _ := by norm_num

/-- When `|t| ≤ 1/4`, the Burgers cosine profile has angular derivative bounded in
absolute value by `4/3` at every angle. -/
theorem abs_deriv_cos_burg_inverse_angle_le {t : ℝ} (ht : |t| ≤ 1 / 4) (z : ℝ) :
    |deriv (fun w : ℝ => Real.cos (burgInverse (t, w))) z| ≤ 4 / 3 := by
  have ht' : |t| < 1 := ht.trans_lt (by norm_num)
  have h := hasDerivAt_burg_inverse_angle ht' z
  rw [h.cos.deriv, abs_mul, abs_neg, ← h.deriv]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
    (abs_deriv_burg_inverse_angle_le ht z)

end NLW
