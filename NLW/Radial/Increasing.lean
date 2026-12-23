module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import NLW.Radial.Inward

/-!
# Positivity of the radial driving term

At a zero of `b - v * coth`, the vanishing of the derivative of `v` makes
the derivative of the driving term strictly positive whenever `v` is positive.
-/

public section

namespace NLW

/-- The derivative of hyperbolic cotangent at a positive real argument. -/
theorem hasDerivAt_coth {t : ℝ} (ht : 0 < t) :
    HasDerivAt Real.coth (-1 / Real.sinh t ^ 2) t := by
  have hnum : Real.sinh t * Real.sinh t - Real.cosh t * Real.cosh t = -1 := by
    rw [← sq, ← sq, ← neg_sub, Real.cosh_sq_sub_sinh_sq]
  rw [show Real.coth = (fun x => Real.cosh x / Real.sinh x) from
    funext fun x => Real.coth_eq_cosh_div_sinh (x := x)]
  simpa only [hnum] using
    (Real.hasDerivAt_cosh t).fun_div (Real.hasDerivAt_sinh t) (Real.sinh_pos_iff.mpr ht).ne'

/-- The derivative of `b - v * coth` at a positive point where `v` is stationary. -/
theorem hasDerivAt_sub_mul_coth_of_hasDerivAt_zero {v : ℝ → ℝ} {b t : ℝ}
    (ht : 0 < t) (hv : HasDerivAt v 0 t) :
    HasDerivAt (fun x => b - v x * (Real.cosh x / Real.sinh x))
      (v t / Real.sinh t ^ 2) t := by
  simpa only [Real.coth_eq_cosh_div_sinh, zero_mul, zero_div, zero_add,
    neg_div, mul_neg, neg_neg, ← mul_div_assoc, mul_one] using
    (hv.fun_mul (hasDerivAt_coth ht)).const_sub b

/-- The radial driving term stays positive on a positive ray if it starts
positive and the positive profile `v` is stationary at each zero of the term. -/
theorem sub_mul_coth_pos_of_deriv_eq_zero_at_zeros {v : ℝ → ℝ} {b s : ℝ}
    (hs : 0 < s) (hv : DifferentiableOn ℝ v (Set.Ici s))
    (hvpos : ∀ t ≥ s, 0 < v t) (hstart : 0 < b - v s * Real.coth s)
    (hzero : ∀ t ≥ s, b - v t * Real.coth t = 0 → deriv v t = 0) :
    ∀ t ≥ s, 0 < b - v t * Real.coth t := by
  have hcoth : ContinuousOn Real.coth (Set.Ici s) := by
    intro t ht
    exact (hasDerivAt_coth (hs.trans_le (Set.mem_Ici.mp ht))).continuousAt.continuousWithinAt
  refine pos_of_hasDerivAt_pos_at_zeros
    (continuousOn_const.sub (hv.continuousOn.mul hcoth)) hstart ?_
  intro t hst hcontact
  have ht : 0 < t := hs.trans hst
  have hd := ((hv t hst.le).differentiableAt (Ici_mem_nhds hst)).hasDerivAt
  rw [hzero t hst.le hcontact] at hd
  refine ⟨v t / Real.sinh t ^ 2, div_pos (hvpos t hst.le) (pow_pos (Real.sinh_pos_iff.mpr ht) 2), ?_⟩
  simpa only [Real.coth_eq_cosh_div_sinh] using
    hasDerivAt_sub_mul_coth_of_hasDerivAt_zero (b := b) ht hd

end NLW
