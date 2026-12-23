module

public import NLW.Radial.Coordinates
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Smoothness of the radial coordinate and scaled ratio -/

public section

open scoped BigOperators ContDiff

namespace NLW

/-- The radial coordinate is smooth in its real argument for every fixed pair of parameters. -/
theorem contDiff_radial_kappa (α L : ℝ) : ContDiff ℝ ∞ (radialKappa α L) := by
  have hlinear : ContDiff ℝ ∞ (fun s : ℝ => -2 * s) :=
    contDiff_const.mul contDiff_id
  exact hlinear.exp.div_const (α * L)

/-- For positive parameters, multiplying the radial ratio of a smooth slope by the radial
coordinate gives a smooth function. -/
theorem contDiff_radial_kappa_mul_ratio {α L : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun s => radialKappa α L s * radialRatio α L v s) := by
  have hk := contDiff_radial_kappa α L
  have hnum : ContDiff ℝ ∞ (fun s => 1 - v s) := contDiff_const.sub hv
  have hden : ContDiff ℝ ∞ (fun s => α * radialKappa α L s) := contDiff_const.mul hk
  exact hk.mul (hnum.fun_div hden fun s => (mul_pos hα (radial_kappa_pos hα hL)).ne')

/-- Every finite Taylor sum evaluated at the scaled radial coordinate is smooth. -/
theorem contDiff_radial_taylor_sum (α L : ℝ) (c : ℕ → ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (fun s => ∑ i ∈ Finset.range (n + 1), c i * (L * radialKappa α L s) ^ i) := by
  have hscaled : ContDiff ℝ ∞ (fun s => L * radialKappa α L s) :=
    contDiff_const.mul (contDiff_radial_kappa α L)
  exact ContDiff.sum fun i _ => contDiff_const.mul (hscaled.pow i)

end NLW
