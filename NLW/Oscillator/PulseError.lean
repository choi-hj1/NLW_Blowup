module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exponential estimates for the real oscillator pulse -/

public section

namespace NLW

private theorem half_exp_le_cosh (x : ℝ) : Real.exp x / 2 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  linarith only [(Real.exp_pos (-x)).le]

private theorem cosh_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.cosh x ≤ Real.exp x := by
  have h : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith only [hx])
  rw [Real.cosh_eq]
  linarith only [h]

private theorem inv_cosh_le (x : ℝ) : (Real.cosh x)⁻¹ ≤ 2 * Real.exp (-x) := by
  have h := one_div_le_one_div_of_le (half_pos (Real.exp_pos x)) (half_exp_le_cosh x)
  rw [Real.exp_neg, ← div_eq_mul_inv]
  simpa only [one_div, inv_div] using h

/-- The power correction in the pulse is bounded by `4 * s * x` on the nonnegative half-line. -/
theorem one_sub_exp_neg_mul_log_cosh_le {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) :
    1 - Real.exp (-(4 * s * Real.log (Real.cosh x))) ≤ 4 * s * x := by
  have hlog : Real.log (Real.cosh x) ≤ x := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.cosh_pos x) (cosh_le_exp_of_nonneg hx)
  calc
    _ ≤ 4 * s * Real.log (Real.cosh x) := by
      linarith only [Real.add_one_le_exp (-(4 * s * Real.log (Real.cosh x)))]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)

/-- For `0 ≤ s ≤ 1/4`, the perturbed pulse is bounded by `4 * exp (-x)`. -/
theorem abs_pulse_potential_le {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 4) (x : ℝ) :
    |2 * (1 - s) * Real.cosh x ^ (-2 + 4 * s)| ≤ 4 * Real.exp (-x) := by
  have hcoef : 0 ≤ 2 * (1 - s) := by linarith only [hs']
  have hpow : 0 ≤ Real.cosh x ^ (-2 + 4 * s) :=
    Real.rpow_nonneg (Real.cosh_pos x).le _
  rw [abs_of_nonneg (mul_nonneg hcoef hpow)]
  calc
    _ ≤ 2 * (Real.cosh x)⁻¹ := by
      apply mul_le_mul _ _ hpow (by norm_num)
      · linarith only [hs]
      · rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (Real.one_le_cosh x) (by linarith only [hs'])
    _ ≤ _ := by linarith only [inv_cosh_le x]

private theorem inv_cosh_sq_le (x : ℝ) : (Real.cosh x ^ 2)⁻¹ ≤ 4 * Real.exp (-2 * x) := by
  rw [← inv_pow]
  calc
    _ ≤ (2 * Real.exp (-x)) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (Real.cosh_pos x).le) (inv_cosh_le x) 2
    _ = _ := by
      rw [show -2 * x = -x + -x by ring, Real.exp_add]
      ring

/-- The limiting pulse is bounded by `8 * exp (-2 * x)`. -/
theorem abs_limiting_pulse_le (x : ℝ) :
    |2 / Real.cosh x ^ 2| ≤ 8 * Real.exp (-2 * x) := by
  rw [abs_of_nonneg (by positivity), div_eq_mul_inv]
  linarith only [inv_cosh_sq_le x]

/-- At the same pulse coordinate the perturbation is bounded by `16 * s * (1 + x) * exp (-x)`. -/
theorem abs_pulse_potential_sub_limiting_le {s x : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1 / 4) (hx : 0 ≤ x) :
    |2 * (1 - s) * Real.cosh x ^ (-2 + 4 * s) - 2 / Real.cosh x ^ 2| ≤
      16 * s * (1 + x) * Real.exp (-x) := by
  have hpow : 0 ≤ Real.cosh x ^ (-2 + 4 * s) :=
    Real.rpow_nonneg (Real.cosh_pos x).le _
  have hdecay : 2 * Real.cosh x ^ (-2 + 4 * s) ≤ 4 * Real.exp (-x) := by
    calc
      _ ≤ 2 * (Real.cosh x)⁻¹ := by
        rw [← Real.rpow_neg_one]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Real.rpow_le_rpow_of_exponent_le (Real.one_le_cosh x) (by linarith only [hs'])
      _ ≤ _ := by linarith only [inv_cosh_le x]
  have hfactor : Real.cosh x ^ (-2 + 4 * s) *
      Real.exp (-(4 * s * Real.log (Real.cosh x))) = (Real.cosh x ^ 2)⁻¹ := by
    rw [show -(4 * s * Real.log (Real.cosh x)) = Real.log (Real.cosh x) * (-(4 * s)) by ring,
      ← Real.rpow_def_of_pos (Real.cosh_pos x), ← Real.rpow_add (Real.cosh_pos x),
      show (-2 + 4 * s) + -(4 * s) = - (2 : ℝ) by ring,
      Real.rpow_neg (Real.cosh_pos x).le, Real.rpow_two]
  have hnonneg : 0 ≤ 1 - Real.exp (-(4 * s * Real.log (Real.cosh x))) := by
    have hlog := Real.log_nonneg (Real.one_le_cosh x)
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have habs : |(1 - Real.exp (-(4 * s * Real.log (Real.cosh x)))) - s| ≤
      4 * s * (1 + x) := by
    have hupper := one_sub_exp_neg_mul_log_cosh_le hs hx
    have hprod : 0 ≤ s * x := mul_nonneg hs hx
    apply abs_le.mpr
    constructor <;> nlinarith only [hnonneg, hupper, hs, hprod]
  rw [div_eq_mul_inv, ← hfactor]
  rw [show 2 * (1 - s) * Real.cosh x ^ (-2 + 4 * s) -
      2 * (Real.cosh x ^ (-2 + 4 * s) * Real.exp (-(4 * s * Real.log (Real.cosh x)))) =
      (2 * Real.cosh x ^ (-2 + 4 * s)) *
        ((1 - Real.exp (-(4 * s * Real.log (Real.cosh x)))) - s) by ring]
  rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hpow)]
  calc
    _ ≤ (4 * Real.exp (-x)) * (4 * s * (1 + x)) :=
      mul_le_mul hdecay habs (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- The derivative of the limiting pulse in the real pulse coordinate. -/
theorem hasDerivAt_limiting_pulse (x : ℝ) :
    HasDerivAt (fun y : ℝ => 2 / Real.cosh y ^ 2)
      (-4 * (Real.sinh x / Real.cosh x) / Real.cosh x ^ 2) x := by
  have h := (hasDerivAt_const x (2 : ℝ)).fun_div ((Real.hasDerivAt_cosh x).fun_pow 2)
    (pow_ne_zero 2 (Real.cosh_pos x).ne')
  convert h using 1
  norm_num
  field_simp [(Real.cosh_pos x).ne']
  ring

/-- The derivative of the limiting pulse has absolute value at most `16 * exp (-2 * x)`. -/
theorem abs_deriv_limiting_pulse_le (x : ℝ) :
    |deriv (fun y : ℝ => 2 / Real.cosh y ^ 2) x| ≤ 16 * Real.exp (-2 * x) := by
  have hquot : |Real.sinh x / Real.cosh x| ≤ 1 := by
    rw [abs_div, abs_of_pos (Real.cosh_pos x)]
    exact (div_le_one (Real.cosh_pos x)).mpr (Real.abs_sinh_lt_cosh (x := x)).le
  rw [(hasDerivAt_limiting_pulse x).deriv, div_eq_mul_inv, abs_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (Real.cosh_pos x).le 2))]
  calc
    _ ≤ (4 * 1) * (4 * Real.exp (-2 * x)) := by
      apply mul_le_mul _ (inv_cosh_sq_le x) (by positivity) (by norm_num)
      simpa only [abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num)] using
        mul_le_mul_of_nonneg_left hquot (show (0 : ℝ) ≤ 4 by norm_num)
    _ = _ := by ring

/-- The limiting pulse varies by at most `16 * (x - T) * exp (-2 * T)` between `T` and `x`. -/
theorem abs_limiting_pulse_sub_le {T x : ℝ} (hTx : T ≤ x) :
    |2 / Real.cosh T ^ 2 - 2 / Real.cosh x ^ 2| ≤
      16 * (x - T) * Real.exp (-2 * T) := by
  rcases hTx.eq_or_lt with rfl | hTx'
  · simp
  let f (y : ℝ) := 2 / Real.cosh y ^ 2
  have hf (y : ℝ) : HasDerivAt f (deriv f y) y := (hasDerivAt_limiting_pulse y).differentiableAt.hasDerivAt
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope f (deriv f) hTx'
    (fun y _ => (hf y).continuousAt.continuousWithinAt) (fun y _ => hf y)
  have hd := (eq_div_iff (sub_ne_zero.mpr hTx'.ne')).mp hc'
  change |f T - f x| ≤ _
  rw [abs_sub_comm, ← hd, abs_mul, abs_of_pos (sub_pos.mpr hTx')]
  calc
    _ ≤ (16 * Real.exp (-2 * c)) * (x - T) :=
      mul_le_mul_of_nonneg_right (abs_deriv_limiting_pulse_le c) (sub_nonneg.mpr hTx)
    _ ≤ (16 * Real.exp (-2 * T)) * (x - T) := by
      have he : Real.exp (-2 * c) ≤ Real.exp (-2 * T) :=
        Real.exp_le_exp.mpr (by linarith only [hc.1])
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num))
        (sub_nonneg.mpr hTx)
    _ = _ := by ring

end NLW
