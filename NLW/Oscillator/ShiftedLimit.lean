module

public import NLW.Oscillator.RationalMode
public import NLW.Oscillator.ShiftedReflectionless

import NLW.Oscillator.StripRescaling
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The rational limit of the shifted reflectionless potential

The first derivative of the hyperbolic sine gives the pointwise limit.
The sine chord bound gives an integrable majorant independent of the rescaling parameter.
-/

public section

open Complex (I)
open Filter MeasureTheory Set
open scoped Topology

namespace NLW

private theorem cosh_shifted_eq (u x : ℝ) :
    Complex.cosh (shiftedReflectionlessArgument u x) =
      I * Complex.sinh (((x : ℂ) - I) / (u : ℂ)) := by
  rw [shiftedReflectionlessArgument,
    show I * (Real.pi : ℂ) / 2 = (Real.pi : ℂ) / 2 * I by ring,
    Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
    Complex.cos_pi_div_two, Complex.sin_pi_div_two, zero_mul, one_mul, zero_add]

/-- The squared norm of the shifted hyperbolic cosine splits into two real squares. -/
theorem norm_cosh_shiftedReflectionlessArgument_sq (u x : ℝ) :
    ‖Complex.cosh (shiftedReflectionlessArgument u x)‖ ^ 2 =
      Real.sinh (x / u) ^ 2 + Real.sin (1 / u) ^ 2 := by
  rw [cosh_shifted_eq, norm_mul, Complex.norm_I, one_mul, Complex.sq_norm,
    show ((x : ℂ) - I) / (u : ℂ) = ((x / u : ℝ) : ℂ) - ((1 / u : ℝ) : ℂ) * I by
      simp only [Complex.ofReal_div, Complex.ofReal_one]
      ring,
    Complex.sinh_sub, Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero,
    add_zero, sub_self, zero_sub]
  linear_combination
    Real.sinh (x / u) ^ 2 * Real.sin_sq_add_cos_sq (1 / u) +
    Real.sin (1 / u) ^ 2 * Real.cosh_sq_sub_sinh_sq (x / u)

/-- The shifted potential is jointly continuous at every pair with rescaling parameter at least one. -/
theorem continuousAt_uncurry_shiftedReflectionlessPotential {u x : ℝ} (hu : 1 ≤ u) :
    ContinuousAt (fun p : ℝ × ℝ => shiftedReflectionlessPotential p.1 p.2) (u, x) := by
  have hparam : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_fst
  have hspace : Continuous (fun p : ℝ × ℝ => (p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_snd
  have hne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hu).ne'
  have harg : ContinuousAt (fun p : ℝ × ℝ => shiftedReflectionlessArgument p.1 p.2) (u, x) :=
    continuousAt_const.add ((hspace.continuousAt.sub continuousAt_const).div hparam.continuousAt hne)
  exact (continuousAt_const.div (hparam.continuousAt.pow 2) (pow_ne_zero 2 hne)).div
    ((Complex.continuous_cosh.continuousAt.comp harg).pow 2)
    (pow_ne_zero 2 (cosh_shiftedReflectionlessArgument_ne_zero hu x))

/-- Each spatial profile is continuous for rescaling parameter at least one. -/
theorem continuous_shiftedReflectionlessPotential {u : ℝ} (hu : 1 ≤ u) :
    Continuous (shiftedReflectionlessPotential u) :=
  continuous_iff_continuousAt.mpr fun _ =>
    (continuousAt_uncurry_shiftedReflectionlessPotential hu).comp
      (continuousAt_const.prodMk continuousAt_id)

/-- The sine chord bound gives uniform domination by the unit-offset pole density. -/
theorem norm_shiftedReflectionlessPotential_le {u : ℝ} (hu : 1 ≤ u) (x : ℝ) :
    ‖shiftedReflectionlessPotential u x‖ ≤
      (2 / (2 / Real.pi) ^ 2) * (1 + x ^ 2)⁻¹ := by
  have hu₀ : 0 < u := zero_lt_one.trans_le hu
  have ht : 0 < 1 / u := div_pos one_pos hu₀
  have htπ : 1 / u ≤ Real.pi / 2 :=
    (div_le_one hu₀).mpr hu |>.trans (by linarith only [Real.two_le_pi])
  let c : ℝ := 2 / Real.pi
  have hc : 0 < c := div_pos (by norm_num) Real.pi_pos
  have hc₁ : c ≤ 1 := (div_le_one Real.pi_pos).mpr Real.two_le_pi
  have hs : (c * (1 / u)) ^ 2 ≤ Real.sin (1 / u) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hc.le ht.le) (Real.mul_le_sin ht.le htπ) 2
  have hh : (x / u) ^ 2 ≤ Real.sinh (x / u) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg (x / u))
      (Real.self_le_sinh_iff.mpr (abs_nonneg (x / u))) 2
    simpa only [← Real.abs_sinh, sq_abs] using h
  have hden : c ^ 2 * (1 + x ^ 2) ≤
      u ^ 2 * (Real.sinh (x / u) ^ 2 + Real.sin (1 / u) ^ 2) := by
    calc
      c ^ 2 * (1 + x ^ 2) ≤ x ^ 2 + c ^ 2 := by
        have hc₂ : c ^ 2 ≤ 1 := pow_le_one₀ hc.le hc₁
        have h := mul_le_mul_of_nonneg_right hc₂ (sq_nonneg x)
        linarith only [h]
      _ = u ^ 2 * ((x / u) ^ 2 + (c * (1 / u)) ^ 2) := by
        field_simp [hu₀.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hh hs) (sq_nonneg u)
  rw [shiftedReflectionlessPotential, norm_div, norm_div, Complex.norm_ofNat, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hu₀.le, norm_pow,
    norm_cosh_shiftedReflectionlessArgument_sq, div_div]
  change _ ≤ (2 / c ^ 2) * (1 + x ^ 2)⁻¹
  rw [← div_eq_mul_inv, div_div]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden

/-- The shifted potential belongs to the absolutely integrable class for every parameter at least one. -/
theorem integrable_shiftedReflectionlessPotential {u : ℝ} (hu : 1 ≤ u) :
    Integrable (shiftedReflectionlessPotential u) := by
  have h := ((integrable_stripPoleKernel (h := 1) zero_lt_one).norm).const_mul
    (2 / (2 / Real.pi) ^ 2)
  refine h.mono' (continuous_shiftedReflectionlessPotential hu).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  simpa only [norm_stripPoleKernel, one_pow, add_comm (x ^ 2)] using
    norm_shiftedReflectionlessPotential_le hu x

/-- At each real point, the shifted potential tends to the rational double pole. -/
theorem tendsto_shiftedReflectionlessPotential (x : ℝ) :
    Tendsto (fun u => shiftedReflectionlessPotential u x) atTop (𝓝 (rationalPotential x)) := by
  let z : ℂ := (x : ℂ) - I
  have hz : z ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    norm_num [z, Complex.sub_im] at him
  have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z 0 := by
    have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    simpa only [one_mul] using h.mul_const z
  have hderiv : HasDerivAt (fun t : ℝ => Complex.sinh ((t : ℂ) * z)) z 0 := by
    change HasDerivAt (Complex.sinh ∘ fun t : ℝ => (t : ℂ) * z) z 0
    simpa only [Complex.ofReal_zero, zero_mul, Complex.cosh_zero, one_mul] using
      (Complex.hasDerivAt_sinh ((0 : ℂ) * z)).comp (0 : ℝ) hlin
  have hinv : Tendsto (fun u : ℝ => u⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero,
      (eventually_ge_atTop (1 : ℝ)).mono fun _ hu =>
        inv_ne_zero (zero_lt_one.trans_le hu).ne'⟩
  have hscaled : Tendsto (fun u : ℝ => (u : ℂ) * Complex.sinh (z / (u : ℂ))) atTop (𝓝 z) := by
    refine (hderiv.tendsto_slope_zero.comp hinv).congr fun u => ?_
    simp only [Function.comp_apply, zero_add, Complex.ofReal_zero, zero_mul, Complex.sinh_zero,
      sub_zero, Complex.real_smul, inv_inv, Complex.ofReal_inv, div_eq_mul_inv, mul_comm z]
  have h := (tendsto_const_nhds (x := (-2 : ℂ))).div (hscaled.pow 2) (pow_ne_zero 2 hz)
  refine h.congr fun u => ?_
  change -2 / ((u : ℂ) * Complex.sinh (z / (u : ℂ))) ^ 2 =
    shiftedReflectionlessPotential u x
  rw [shiftedReflectionlessPotential, cosh_shifted_eq, div_div, mul_pow I, Complex.I_sq,
    neg_one_mul, mul_neg, div_neg, neg_div, mul_pow]

/-- The integral of the absolute difference from the rational potential tends to zero. -/
theorem tendsto_integral_norm_shiftedReflectionlessPotential_sub_rationalPotential :
    Tendsto (fun u => ∫ x : ℝ, ‖shiftedReflectionlessPotential u x - rationalPotential x‖)
      atTop (𝓝 0) := by
  have hbound := ((integrable_stripPoleKernel (h := 1) zero_lt_one).norm).const_mul
    (2 / (2 / Real.pi) ^ 2 + 2)
  have hlarge : ∀ᶠ u : ℝ in atTop, 1 ≤ u := eventually_ge_atTop 1
  simpa only [integral_zero] using
    (tendsto_integral_filter_of_dominated_convergence (μ := volume) (f := fun _ : ℝ => (0 : ℝ))
      (F := fun u x => ‖shiftedReflectionlessPotential u x - rationalPotential x‖)
      (fun x => (2 / (2 / Real.pi) ^ 2 + 2) * ‖stripPoleKernel 1 x‖)
      (hlarge.mono fun _ hu =>
        ((continuous_shiftedReflectionlessPotential hu).sub continuous_rationalPotential).norm.aestronglyMeasurable)
      (hlarge.mono fun u hu => Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_stripPoleKernel, one_pow,
          add_comm (x ^ 2), add_mul]
        exact (norm_sub_le _ _).trans (add_le_add (norm_shiftedReflectionlessPotential_le hu x)
          (norm_rationalPotential x).le))
      hbound
      (Eventually.of_forall fun x => by
        simpa only [sub_self, norm_zero] using
          ((tendsto_shiftedReflectionlessPotential x).sub
            (tendsto_const_nhds (x := rationalPotential x))).norm))

end NLW
