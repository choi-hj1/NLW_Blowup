module

public import NLW.Angular.Mean
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-! # Angular means of periodic derivatives -/

public section

open MeasureTheory Set
open scoped Interval

namespace NLW

/-- The directional derivative of a continuously differentiable function that is
`2 * Real.pi`-periodic in each coordinate has zero angular mean in every fixed direction. -/
theorem angularMean_fderiv_eq_zero {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hf₁ : ∀ x y : ℝ, f (x + 2 * Real.pi, y) = f (x, y))
    (hf₂ : ∀ x y : ℝ, f (x, y + 2 * Real.pi) = f (x, y))
    (z : ℝ × ℝ) : angularMean (fun θ => fderiv ℝ f θ z) = 0 := by
  have hderiv := hf.differentiable one_ne_zero
  have hcont (v : ℝ × ℝ) : Continuous (fun θ => fderiv ℝ f θ v) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h₁ (y : ℝ) :
      (∫ x in (0 : ℝ)..(2 * Real.pi), fderiv ℝ f (x, y) (1, 0)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => f (x, y)) (f' := fun x => fderiv ℝ f (x, y) (1, 0))
      (fun x _ => (hderiv (x, y)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y)))
      (((hcont (1, 0)).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
    simpa only [zero_add, sub_eq_zero] using hf₁ 0 y
  have h₂ (x : ℝ) :
      (∫ y in (0 : ℝ)..(2 * Real.pi), fderiv ℝ f (x, y) (0, 1)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => f (x, y)) (f' := fun y => fderiv ℝ f (x, y) (0, 1))
      (fun y _ => (hderiv (x, y)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y)))
      (((hcont (0, 1)).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
    simpa only [zero_add, sub_eq_zero] using hf₂ x 0
  have hm₁ : angularMean (fun θ => fderiv ℝ f θ (1, 0)) = 0 := by
    have hint : IntegrableOn (fun θ : ℝ × ℝ => fderiv ℝ f θ (1, 0))
        (uIoc 0 (2 * Real.pi) ×ˢ uIoc 0 (2 * Real.pi)) :=
      ((hcont (1, 0)).continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
    unfold angularMean
    rw [intervalIntegral_intervalIntegral_swap
      (F := fun x y => fderiv ℝ f (x, y) (1, 0)) hint]
    simp only [h₁, intervalIntegral.integral_zero, zero_div]
  have hm₂ : angularMean (fun θ => fderiv ℝ f θ (0, 1)) = 0 := by
    simp only [angularMean, h₂, intervalIntegral.integral_zero, zero_div]
  have hz : z = z.1 • ((1, 0) : ℝ × ℝ) + z.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  have hsplit :
      (fun θ => fderiv ℝ f θ z) =
        fun θ => z.1 * fderiv ℝ f θ (1, 0) + z.2 * fderiv ℝ f θ (0, 1) := by
    funext θ
    conv_lhs => rw [hz]
    simp only [map_add, map_smul, smul_eq_mul]
  rw [hsplit, angularMean_add
    (f := fun θ => z.1 * fderiv ℝ f θ (1, 0))
    (g := fun θ => z.2 * fderiv ℝ f θ (0, 1))
    (continuous_const.mul (hcont (1, 0)))
    (continuous_const.mul (hcont (0, 1))), angularMean_const_mul, angularMean_const_mul,
    hm₁, hm₂, mul_zero, mul_zero, add_zero]

end NLW
