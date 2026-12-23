module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import NLW.Cauchy.IntervalTrace

/-! # Smooth even radial coefficients at the origin -/

public section

open scoped ContDiff

namespace NLW

/-- The smooth extension of `sinh x / x` to the real line. -/
@[expose] noncomputable def sinhc (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.cosh (t * x)

/-- The integral definition of `sinhc` is smooth everywhere. -/
theorem contDiff_sinhc : ContDiff ℝ ∞ sinhc :=
  contDiff_spatial_intervalIntegral (w := fun t x : ℝ => Real.cosh (t * x))
    (Real.contDiff_cosh.comp (contDiff_fst.mul contDiff_snd)) 0 1

/-- Hyperbolic sine divided by its argument extends evenly through the origin. -/
theorem sinhc_even : Function.Even sinhc := by
  intro x
  simp only [sinhc, mul_neg, Real.cosh_neg]

/-- The value of the regularized hyperbolic sine at the origin is one. -/
@[simp] theorem sinhc_zero : sinhc 0 = 1 := by
  simp only [sinhc, mul_zero, Real.cosh_zero, intervalIntegral.integral_const, sub_zero, one_smul]

/-- The regularized hyperbolic sine is bounded below by one. -/
theorem one_le_sinhc (x : ℝ) : 1 ≤ sinhc x := by
  have hg : Continuous (fun t : ℝ => Real.cosh (t * x)) :=
    Real.continuous_cosh.comp (continuous_id.mul continuous_const)
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1)
    zero_le_one ((continuous_const (y := (1 : ℝ))).intervalIntegrable 0 1)
    (hg.intervalIntegrable 0 1) (fun t _ => Real.one_le_cosh (t * x))
  simpa only [sinhc, intervalIntegral.integral_const, sub_zero, one_smul] using h

/-- The regularized hyperbolic sine is strictly positive at every real argument. -/
theorem sinhc_pos (x : ℝ) : 0 < sinhc x :=
  zero_lt_one.trans_le (one_le_sinhc x)

/-- Multiplying by the argument recovers hyperbolic sine, including at zero. -/
theorem mul_sinhc (x : ℝ) : x * sinhc x = Real.sinh x := by
  calc
    _ = ∫ t in (0 : ℝ)..x, Real.cosh t := by
      simpa only [sinhc, smul_eq_mul, zero_mul, one_mul] using
        intervalIntegral.smul_integral_comp_mul_right Real.cosh (a := (0 : ℝ)) (b := 1) x
    _ = Real.sinh x - Real.sinh 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => Real.hasDerivAt_sinh t) (Real.continuous_cosh.intervalIntegrable 0 x)
    _ = _ := by rw [Real.sinh_zero, sub_zero]

/-- Away from zero, the integral definition is the usual quotient. -/
theorem sinhc_eq_sinh_div {x : ℝ} (hx : x ≠ 0) : sinhc x = Real.sinh x / x :=
  (eq_div_iff hx).mpr ((mul_comm _ _).trans (mul_sinhc x))

/-- The smooth radial coefficient whose expression away from zero is
`x * (cosh x / sinh x)`. -/
@[expose] noncomputable def radialCoth (x : ℝ) : ℝ :=
  Real.cosh x / sinhc x

/-- The radial coefficient is smooth everywhere. -/
theorem contDiff_radialCoth : ContDiff ℝ ∞ radialCoth :=
  Real.contDiff_cosh.div contDiff_sinhc (fun x => (sinhc_pos x).ne')

/-- The radial coefficient is even. -/
theorem radialCoth_even : Function.Even radialCoth := by
  intro x
  rw [radialCoth, radialCoth, Real.cosh_neg, sinhc_even x]

/-- The radial coefficient takes the value one at the origin. -/
@[simp] theorem radialCoth_zero : radialCoth 0 = 1 := by
  rw [radialCoth, Real.cosh_zero, sinhc_zero, div_one]

/-- The radial coefficient is positive on the real line. -/
theorem radialCoth_pos (x : ℝ) : 0 < radialCoth x :=
  div_pos (Real.cosh_pos x) (sinhc_pos x)

/-- Off the origin the radial coefficient is the argument times the usual
hyperbolic cotangent quotient. -/
theorem radialCoth_eq_mul_cosh_div_sinh {x : ℝ} (hx : x ≠ 0) :
    radialCoth x = x * (Real.cosh x / Real.sinh x) := by
  rw [radialCoth, sinhc_eq_sinh_div hx, div_div_eq_mul_div, mul_comm (Real.cosh x) x, mul_div_assoc]

end NLW
