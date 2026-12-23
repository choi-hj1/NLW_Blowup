module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import NLW.Radial.Bounds
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Derivatives of the interior radial ratios -/

public section

namespace NLW

/-- Differentiate the parameter divided by the slope deficit. -/
theorem hasDerivAt_radial_parameter_div_deficit {α s : ℝ} {v : ℝ → ℝ}
    (hv : DifferentiableAt ℝ v s) (hv₁ : v s < 1) :
    HasDerivAt (fun x => α / (1 - v x))
      (α / (1 - v s) * deriv v s / (1 - v s)) s := by
  have hden := hv.hasDerivAt.const_sub 1
  have hd := (sub_pos.mpr hv₁).ne'
  convert (hasDerivAt_const s α).fun_div hden hd using 1
  simp only [zero_mul, zero_sub, mul_neg, neg_neg, pow_two, div_mul_eq_mul_div, div_div]

/-- Differentiate the hyperbolic cotangent correction divided by the slope deficit. -/
theorem hasDerivAt_radial_coth_sub_one_div_deficit {s : ℝ} {v : ℝ → ℝ}
    (hs : 0 < s) (hv : DifferentiableAt ℝ v s) (hv₁ : v s < 1) :
    HasDerivAt (fun x => (Real.cosh x / Real.sinh x - 1) / (1 - v x))
      ((Real.cosh s / Real.sinh s - 1) / (1 - v s) *
        (deriv v s / (1 - v s) - (2 + (Real.cosh s / Real.sinh s - 1) / (1 - v s) *
          (1 - v s)))) s := by
  have hsinh := (Real.sinh_pos_iff.mpr hs).ne'
  have hd := (sub_pos.mpr hv₁).ne'
  have hcoth :
      HasDerivAt (fun x => Real.cosh x / Real.sinh x - 1)
        (-(Real.cosh s / Real.sinh s - 1) * (2 + (Real.cosh s / Real.sinh s - 1))) s := by
    convert ((Real.hasDerivAt_cosh s).fun_div (Real.hasDerivAt_sinh s) hsinh).sub_const 1
      using 1
    field_simp [hsinh]
    ring
  convert hcoth.fun_div (hv.hasDerivAt.const_sub 1) hd using 1
  simp only [div_mul_cancel₀ _ hd]
  field_simp [hd]
  ring

/-- Differentiate a constant divided by the principal radial coefficient. -/
theorem hasDerivAt_radial_const_div_coefficient {t α s : ℝ} {v : ℝ → ℝ}
    (hv : DifferentiableAt ℝ v s) (hα : 0 < α) (hv₀ : 0 < v s) (hvb : v s < 1 - α) :
    HasDerivAt (fun x => t / ((1 - (1 + 2 * α) * (v x) ^ 2) / (1 - (v x) ^ 2)))
      (t * 4 * α * v s * deriv v s /
        ((1 - (v s) ^ 2) ^ 2 * ((1 - (1 + 2 * α) * (v s) ^ 2) / (1 - (v s) ^ 2)) ^ 2)) s := by
  have hα₁ : α < 1 := by linarith only [hv₀, hvb]
  have hv₁ : v s < 1 := hvb.trans (sub_lt_self 1 hα)
  have hd : 1 - (v s) ^ 2 ≠ 0 :=
    (sub_pos.mpr (by
      simpa only [one_pow] using pow_lt_pow_left₀ hv₁ hv₀.le (by decide : 2 ≠ 0))).ne'
  have hA := (radial_coefficient_bounds hα hα₁ hv₀.le hvb.le).1.ne'
  have hvSq : HasDerivAt (fun x => (v x) ^ 2) (2 * v s * deriv v s) s := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hv.hasDerivAt.fun_pow 2
  have hcoeff :
      HasDerivAt (fun x => (1 - (1 + 2 * α) * (v x) ^ 2) / (1 - (v x) ^ 2))
        (-(4 * α * v s * deriv v s) / (1 - (v s) ^ 2) ^ 2) s := by
    convert (((hvSq.const_mul (1 + 2 * α)).const_sub 1).fun_div (hvSq.const_sub 1) hd)
      using 1
    congr 1
    ring
  convert (hasDerivAt_const s t).fun_div hcoeff hA using 1
  simp only [zero_mul, zero_sub, neg_div, mul_neg, neg_neg, ← div_div]
  ring

end NLW
