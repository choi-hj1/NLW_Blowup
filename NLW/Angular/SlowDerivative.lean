module

public import NLW.Angular.Mean
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import NLW.Angular.MeanDerivative
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! # First derivatives of angular means with respect to slow variables -/

public section

open MeasureTheory Set
open scoped Interval

namespace NLW

private theorem angularMean_eq_setIntegral {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    angularMean g =
      (∫ θ in Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi), g θ) / (2 * Real.pi) ^ 2 := by
  have hk : IsCompact (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  have hi := hg.continuousOn.integrableOn_compact (μ := volume) hk
  rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
  rw [setIntegral_prod g hi]
  simp only [angularMean, intervalIntegral.integral_of_le (mul_nonneg zero_le_two Real.pi_pos.le),
    integral_Icc_eq_integral_Ioc]

/-- The first derivative in a slow direction commutes with angular averaging. -/
theorem angularMean_fderiv_snd {f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (x w : ℝ × ℝ) :
    angularMean (fun θ => fderiv ℝ f (θ, x) (0, w)) =
      fderiv ℝ (fun y => angularMean (fun θ => f (θ, y))) x w := by
  let k := Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)
  have hk : IsCompact k := isCompact_Icc.prod isCompact_Icc
  have hslice (θ y : ℝ × ℝ) :
      fderiv ℝ (fun z => f (θ, z)) y =
        (fderiv ℝ f (θ, y)).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) :=
    (((hf.differentiable one_ne_zero (θ, y)).hasFDerivAt).comp y
      (hasFDerivAt_prodMk_right θ y)).fderiv
  have hcont : Continuous (fun θ => fderiv ℝ (fun y => f (θ, y)) x) := by
    simp only [hslice]
    exact ((hf.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const)).clm_comp
      continuous_const
  have hswap : ContDiff ℝ 1 (Function.uncurry (fun (y θ : ℝ × ℝ) => f (θ, y))) :=
    hf.comp (ContinuousLinearEquiv.prodComm ℝ (ℝ × ℝ) (ℝ × ℝ)).contDiff
  have h :=
    hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := volume) (x₀ := x)
      Filter.univ_mem hk hk.measure_ne_top Subset.rfl hswap.contDiffOn
  have hmean (y : ℝ × ℝ) :
      angularMean (fun θ => f (θ, y)) = (∫ θ in k, f (θ, y)) / (2 * Real.pi) ^ 2 :=
    angularMean_eq_setIntegral (hf.continuous.comp (continuous_id.prodMk continuous_const))
  have hmeanDeriv : (fun y => angularMean (fun θ => f (θ, y))) =
      ((2 * Real.pi) ^ 2)⁻¹ • (fun y => ∫ θ in k, f (θ, y)) := by
    funext y
    change _ = ((2 * Real.pi) ^ 2)⁻¹ • (∫ θ in k, f (θ, y))
    rw [hmean, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [hmeanDeriv, (h.const_smul (((2 * Real.pi) ^ 2)⁻¹)).fderiv]
  change _ = ((2 * Real.pi) ^ 2)⁻¹ •
    ((∫ θ in k, fderiv ℝ (fun y => f (θ, y)) x) w)
  rw [ContinuousLinearMap.integral_apply (hcont.continuousOn.integrableOn_compact hk)]
  have heval (θ : ℝ × ℝ) : fderiv ℝ (fun y => f (θ, y)) x w = fderiv ℝ f (θ, x) (0, w) := by
    rw [hslice]
    rfl
  simp only [heval, smul_eq_mul]
  have hcontEval : Continuous (fun θ => fderiv ℝ f (θ, x) (0, w)) :=
    ((hf.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const)).clm_apply
      continuous_const
  rw [angularMean_eq_setIntegral hcontEval, div_eq_mul_inv, mul_comm]

/-- The angular component of a mixed direction has zero angular mean for a function
that is `2 * Real.pi`-periodic in both angular coordinates. The slow component is the
directional derivative of the angular mean. -/
theorem angularMean_fderiv_eq_fderiv_angularMean {f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f)
    (hf₁ : ∀ (a b : ℝ) (y : ℝ × ℝ), f ((a + 2 * Real.pi, b), y) = f ((a, b), y))
    (hf₂ : ∀ (a b : ℝ) (y : ℝ × ℝ), f ((a, b + 2 * Real.pi), y) = f ((a, b), y))
    (x v w : ℝ × ℝ) :
    angularMean (fun θ => fderiv ℝ f (θ, x) (v, w)) =
      fderiv ℝ (fun y => angularMean (fun θ => f (θ, y))) x w := by
  have hslice : ContDiff ℝ 1 (fun θ => f (θ, x)) := hf.comp (contDiff_prodMk_left x)
  have hfast (θ : ℝ × ℝ) :
      fderiv ℝ (fun α => f (α, x)) θ v = fderiv ℝ f (θ, x) (v, 0) := by
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L v)
      (((hf.differentiable one_ne_zero (θ, x)).hasFDerivAt).comp θ
        (hasFDerivAt_prodMk_left θ x)).fderiv
  have hzero := angularMean_fderiv_eq_zero hslice (fun a b => hf₁ a b x)
    (fun a b => hf₂ a b x) v
  simp only [hfast] at hzero
  have hsplit (θ : ℝ × ℝ) :
      fderiv ℝ f (θ, x) (v, w) = fderiv ℝ f (θ, x) (v, 0) + fderiv ℝ f (θ, x) (0, w) := by
    rw [← map_add]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  have hcont (z : (ℝ × ℝ) × (ℝ × ℝ)) : Continuous (fun θ => fderiv ℝ f (θ, x) z) :=
    ((hf.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const)).clm_apply
      continuous_const
  simp only [hsplit]
  rw [angularMean_add (hcont (v, 0)) (hcont (0, w)), hzero, zero_add, angularMean_fderiv_snd hf]

end NLW
