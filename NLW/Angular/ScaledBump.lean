module

public import NLW.Statement
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Iterated derivatives of translated and rescaled bumps -/

public section

open scoped ContDiff

namespace NLW

/-- Translating the argument by `q` and then dilating it by `a` multiplies the
`n`th Fréchet derivative by `a ^ n` at the transformed point. -/
theorem iteratedFDeriv_comp_const_smul_sub {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : ℝ) (q : Space) (n : ℕ) (x : Space) :
    iteratedFDeriv ℝ n (fun y => f (a • (y - q))) x =
      a ^ n • iteratedFDeriv ℝ n f (a • (x - q)) := by
  rw [iteratedFDeriv_comp_sub (f := fun z => f (a • z)),
    iteratedFDeriv_comp_const_smul a (contDiff_infty.mp hf n)]

/-- The norm of the `n`th Fréchet derivative of a bump at positive radius `r`
scales exactly by `(r⁻¹) ^ n`. -/
theorem norm_iteratedFDeriv_scaled_bump {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    {r : ℝ} (hr : 0 < r) (q : Space) (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n (fun y => f (r⁻¹ • (y - q))) x‖ =
      (r⁻¹) ^ n * ‖iteratedFDeriv ℝ n f (r⁻¹ • (x - q))‖ := by
  rw [iteratedFDeriv_comp_const_smul_sub hf, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) n)]

end NLW

end
