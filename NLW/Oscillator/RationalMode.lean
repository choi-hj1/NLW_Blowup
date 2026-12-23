module

public import NLW.Oscillator.HighScatter
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rational traveling mode on the shifted line

The rational potential and its positive-frequency mode at frequency one have
explicit derivatives and free coefficients on the real line.
-/

public section

open Complex (I)
open Filter MeasureTheory
open scoped Topology

namespace NLW

/-- The rational potential with a double pole at the imaginary unit. -/
@[expose] noncomputable def rationalPotential (x : ℝ) : ℂ :=
  -2 / ((x : ℂ) - I) ^ 2

/-- The positive-frequency traveling mode of the rational potential. -/
@[expose] noncomputable def rationalMode (x : ℝ) : ℂ :=
  Complex.exp (I * (x : ℂ)) * (1 + I / ((x : ℂ) - I))

private theorem shifted_ne_zero (x : ℝ) : (x : ℂ) - I ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  norm_num at him

private noncomputable def reciprocal (x : ℝ) : ℂ := ((x : ℂ) - I)⁻¹

private theorem rationalMode_eq_reciprocal (x : ℝ) :
    rationalMode x = Complex.exp (I * (x : ℂ)) * (1 + I * reciprocal x) := by
  rw [rationalMode, reciprocal, div_eq_mul_inv]

private theorem hasDerivAt_reciprocal (x : ℝ) :
    HasDerivAt reciprocal (-(reciprocal x) ^ 2) x := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ) - I) 1 x :=
    Complex.ofRealCLM.hasDerivAt.sub_const I
  unfold reciprocal
  simpa only [div_eq_mul_inv, neg_one_mul, inv_pow] using
    h.fun_inv (shifted_ne_zero x)

private theorem hasDerivAt_plane_wave (x : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (I * (t : ℂ))) (Complex.exp (I * (x : ℂ)) * I) x := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  simpa only [mul_one] using (h.const_mul I).cexp

private theorem hasDerivAt_rational_amplitude (x : ℝ) :
    HasDerivAt (fun t => 1 + I * reciprocal t) (-(I * reciprocal x ^ 2)) x := by
  simpa only [mul_neg] using ((hasDerivAt_reciprocal x).const_mul I).const_add 1

private theorem hasDerivAt_rationalMode_reciprocal (x : ℝ) :
    HasDerivAt rationalMode
      (Complex.exp (I * (x : ℂ)) * (I * (1 + I * reciprocal x) - I * reciprocal x ^ 2)) x := by
  rw [funext rationalMode_eq_reciprocal]
  convert (hasDerivAt_plane_wave x).fun_mul (hasDerivAt_rational_amplitude x) using 1
  ring

/-- The rational mode is differentiable everywhere on the real line. -/
theorem hasDerivAt_rationalMode (x : ℝ) : HasDerivAt rationalMode (deriv rationalMode x) x := by
  have h := hasDerivAt_rationalMode_reciprocal x
  rw [h.deriv]
  exact h

/-- The first derivative of the rational mode in the real variable. -/
theorem deriv_rationalMode (x : ℝ) :
    deriv rationalMode x =
      Complex.exp (I * (x : ℂ)) *
        (I * (1 + I / ((x : ℂ) - I)) - I / ((x : ℂ) - I) ^ 2) := by
  rw [(hasDerivAt_rationalMode_reciprocal x).deriv, reciprocal, inv_pow]
  simp only [div_eq_mul_inv]

/-- The rational mode's velocity is differentiable with acceleration given by the equation. -/
theorem hasDerivAt_deriv_rationalMode (x : ℝ) :
    HasDerivAt (deriv rationalMode) (-(1 + rationalPotential x) * rationalMode x) x := by
  have h := (hasDerivAt_plane_wave x).mul
    (((hasDerivAt_rational_amplitude x).const_mul I).sub
      (((hasDerivAt_reciprocal x).fun_pow 2).const_mul I))
  rw [funext fun t => (hasDerivAt_rationalMode_reciprocal t).deriv]
  convert h using 1
  rw [rationalMode_eq_reciprocal, show rationalPotential x = -2 * reciprocal x ^ 2 by
    simp only [rationalPotential, reciprocal, inv_pow, div_eq_mul_inv]]
  simp only [Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  calc
    _ = Complex.exp (I * (x : ℂ)) *
        (-(1 + (-2) * reciprocal x ^ 2) * (1 + I * reciprocal x)) := by ring
    _ = Complex.exp (I * (x : ℂ)) *
        (I ^ 2 * (1 + I * reciprocal x) - 2 * I ^ 2 * reciprocal x ^ 2 +
          2 * I * reciprocal x ^ 3) := by rw [Complex.I_sq]; ring
    _ = _ := by ring

/-- The rational mode solves the shifted-line oscillator equation everywhere on the real line. -/
theorem rationalMode_ode (x : ℝ) :
    deriv (deriv rationalMode) x + (1 + rationalPotential x) * rationalMode x = 0 := by
  rw [(hasDerivAt_deriv_rationalMode x).deriv, neg_mul, neg_add_cancel]

private theorem abs_le_norm_shifted (x : ℝ) : |x| ≤ ‖(x : ℂ) - I‖ := by
  simpa only [Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero] using
    Complex.abs_re_le_norm ((x : ℂ) - I)

/-- The exact norm of the rational potential on the real line. -/
theorem norm_rationalPotential (x : ℝ) : ‖rationalPotential x‖ = 2 * (1 + x ^ 2)⁻¹ := by
  rw [rationalPotential, norm_div, norm_neg, Complex.norm_ofNat, norm_pow, Complex.sq_norm,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero, Complex.sub_im,
    Complex.ofReal_im, Complex.I_im]
  rw [div_eq_mul_inv]
  congr 2
  ring

/-- The rational potential has norm at most two on the real line. -/
theorem norm_rationalPotential_le_two (x : ℝ) : ‖rationalPotential x‖ ≤ 2 := by
  have h : (1 : ℝ) ≤ 1 + x ^ 2 := le_add_of_nonneg_right (sq_nonneg x)
  rw [norm_rationalPotential]
  exact mul_le_of_le_one_right (by norm_num)
    ((inv_le_one₀ (zero_lt_one.trans_le h)).mpr h)

/-- The rational potential is continuous everywhere on the real line. -/
theorem continuous_rationalPotential : Continuous rationalPotential :=
  continuous_const.div ((Complex.continuous_ofReal.sub continuous_const).pow 2)
    (fun x => pow_ne_zero 2 (shifted_ne_zero x))

/-- The rational potential is absolutely integrable over the whole real line. -/
theorem integrable_rationalPotential : Integrable rationalPotential := by
  apply (integrable_norm_iff continuous_rationalPotential.aestronglyMeasurable).mp
  exact (integrable_inv_one_add_sq.const_mul 2).congr
    (Eventually.of_forall fun x => (norm_rationalPotential x).symm)

private theorem rational_amplitude_eq (x : ℝ) :
    1 + I / ((x : ℂ) - I) = (x : ℂ) / ((x : ℂ) - I) := by
  field_simp [shifted_ne_zero x]
  ring

/-- The rational mode has norm at most one on the real line. -/
theorem norm_rationalMode_le_one (x : ℝ) : ‖rationalMode x‖ ≤ 1 := by
  rw [rationalMode, rational_amplitude_eq, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
    norm_div, Complex.norm_real, Real.norm_eq_abs]
  exact (div_le_one (norm_pos_iff.mpr (shifted_ne_zero x))).mpr (abs_le_norm_shifted x)

private theorem freeCoeffA_rationalMode_eq_reciprocal (x : ℝ) :
    freeCoeffA 1 rationalMode (deriv rationalMode) x =
      1 + I * reciprocal x - reciprocal x ^ 2 / 2 := by
  rw [freeCoeffA, rationalMode_eq_reciprocal, (hasDerivAt_rationalMode_reciprocal x).deriv]
  simp only [Complex.ofReal_one, one_mul]
  rw [show (Complex.exp (I * (x : ℂ)) * (1 + I * reciprocal x) +
      Complex.exp (I * (x : ℂ)) * (I * (1 + I * reciprocal x) - I * reciprocal x ^ 2) / I) / 2 =
      (1 + I * reciprocal x - reciprocal x ^ 2 / 2) * Complex.exp (I * (x : ℂ)) by
    field_simp [Complex.I_ne_zero]
    ring]
  rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

private theorem freeCoeffB_rationalMode_eq_reciprocal (x : ℝ) :
    freeCoeffB 1 rationalMode (deriv rationalMode) x =
      Complex.exp (2 * (I * (x : ℂ))) * (reciprocal x ^ 2 / 2) := by
  rw [freeCoeffB, rationalMode_eq_reciprocal, (hasDerivAt_rationalMode_reciprocal x).deriv]
  simp only [Complex.ofReal_one, one_mul]
  rw [show (Complex.exp (I * (x : ℂ)) * (1 + I * reciprocal x) -
      Complex.exp (I * (x : ℂ)) * (I * (1 + I * reciprocal x) - I * reciprocal x ^ 2) / I) / 2 =
      (reciprocal x ^ 2 / 2) * Complex.exp (I * (x : ℂ)) by
    field_simp [Complex.I_ne_zero]
    ring]
  rw [mul_assoc, ← Complex.exp_add, ← two_mul, mul_comm]

/-- The exact free coefficients at frequency one for the rational mode and its velocity. -/
theorem freeCoeffPair_rationalMode (x : ℝ) :
    freeCoeffPair 1 rationalMode (deriv rationalMode) x =
      (1 + I / ((x : ℂ) - I) - 1 / (2 * ((x : ℂ) - I) ^ 2),
        Complex.exp (2 * (I * (x : ℂ))) / (2 * ((x : ℂ) - I) ^ 2)) := by
  rw [freeCoeffPair, freeCoeffA_rationalMode_eq_reciprocal, freeCoeffB_rationalMode_eq_reciprocal]
  apply Prod.ext
  · simp only [reciprocal, inv_pow]
    field_simp [shifted_ne_zero x]
  · simp only [reciprocal, inv_pow]
    field_simp [shifted_ne_zero x]

private theorem tendsto_reciprocal_zero {l : Filter ℝ}
    (h : Tendsto (fun x : ℝ => |x|) l atTop) : Tendsto reciprocal l (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp h)
  filter_upwards [h.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
  rw [reciprocal, norm_inv]
  exact (inv_le_inv₀ (hx.trans_le (abs_le_norm_shifted x)) hx).mpr (abs_le_norm_shifted x)

private theorem tendsto_freeCoeffPair_rationalMode {l : Filter ℝ}
    (h : Tendsto (fun x : ℝ => |x|) l atTop) :
    Tendsto (freeCoeffPair 1 rationalMode (deriv rationalMode)) l (𝓝 (1, 0)) := by
  have hq := tendsto_reciprocal_zero h
  have ha : Tendsto (freeCoeffA 1 rationalMode (deriv rationalMode)) l (𝓝 1) := by
    rw [funext freeCoeffA_rationalMode_eq_reciprocal]
    simpa only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, add_zero, sub_zero] using
      ((tendsto_const_nhds (x := (1 : ℂ))).add (hq.const_mul I)).sub ((hq.pow 2).div_const 2)
  have hb : Tendsto (freeCoeffB 1 rationalMode (deriv rationalMode)) l (𝓝 0) := by
    have hz : Tendsto (fun x => reciprocal x ^ 2 / 2) l (𝓝 0) := by
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] using (hq.pow 2).div_const 2
    refine squeeze_zero_norm' (a := fun x => ‖reciprocal x ^ 2 / 2‖) ?_
      (by simpa only [norm_zero] using hz.norm)
    exact Eventually.of_forall fun x => by
      rw [freeCoeffB_rationalMode_eq_reciprocal, norm_mul,
        show (2 : ℂ) * (I * (x : ℂ)) = ((2 * x : ℝ) : ℂ) * I by
          rw [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
  exact ha.prodMk_nhds hb

/-- At the right end the free coefficients of the rational mode tend to (1, 0). -/
theorem tendsto_freeCoeffPair_rationalMode_atTop :
    Tendsto (freeCoeffPair 1 rationalMode (deriv rationalMode)) atTop (𝓝 (1, 0)) :=
  tendsto_freeCoeffPair_rationalMode tendsto_abs_atTop_atTop

/-- At the left end the free coefficients of the rational mode tend to (1, 0). -/
theorem tendsto_freeCoeffPair_rationalMode_atBot :
    Tendsto (freeCoeffPair 1 rationalMode (deriv rationalMode)) atBot (𝓝 (1, 0)) :=
  tendsto_freeCoeffPair_rationalMode tendsto_abs_atBot_atTop

/-- The integrand for the rational mode's reflection variation has a fourth-order denominator. -/
theorem rationalPotential_mul_rationalMode_sq (x : ℝ) :
    rationalPotential x * rationalMode x ^ 2 =
      -2 * Complex.exp (2 * (I * (x : ℂ))) * (x : ℂ) ^ 2 / ((x : ℂ) - I) ^ 4 := by
  rw [rationalPotential, rationalMode, rational_amplitude_eq, mul_pow, ← Complex.exp_natCast_mul]
  push_cast
  field_simp [shifted_ne_zero x]

/-- The reflection integrand is absolutely integrable by the uniform mode bound. -/
theorem integrable_rationalPotential_mul_rationalMode_sq :
    Integrable (fun x => rationalPotential x * rationalMode x ^ 2) := by
  have hf : Continuous rationalMode := continuous_iff_continuousAt.mpr
    fun x => (hasDerivAt_rationalMode x).continuousAt
  refine integrable_rationalPotential.mono
    (continuous_rationalPotential.mul (hf.pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_pow]
  apply mul_le_of_le_one_right (norm_nonneg _)
  simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (norm_rationalMode_le_one x) 2

end NLW
