module

public import NLW.Scalar.StripFourier
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier inversion on the real trace of a holomorphic strip

The period is `π`, so the integer index `j` corresponds to angular frequency
`2j`. The strip estimate controls every fixed order of termwise differentiation.
-/

public section

namespace NLW

open Complex Set

private theorem pi_mul_frequency (j : ℤ) :
    2 * (Real.pi : ℂ) * I * (j : ℂ) / Real.pi = 2 * (j : ℂ) * I := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  apply (div_eq_iff hpi).mpr
  ring

private theorem fourier_pi_coe_apply (j : ℤ) (x : ℝ) :
    AddCircle.fourier j (x : AddCircle Real.pi) =
      Complex.exp (2 * (j : ℂ) * I * x) := by
  rw [AddCircle.fourier_coe_apply, mul_div_right_comm, pi_mul_frequency]

private theorem real_mem_horizontalStrip {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (x : ℂ) ∈ horizontalStrip a := by
  simpa only [horizontalStrip, mem_ofPred_eq, Complex.ofReal_im, abs_zero] using ha

private theorem norm_frequency (j : ℤ) : ‖2 * (j : ℂ) * I‖ = 2 * |(j : ℝ)| := by
  simp only [norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_intCast,
    Complex.norm_real, Real.norm_eq_abs]
  norm_num

/-- Every fixed polynomial frequency weight preserves absolute summability of
the strip Fourier coefficients. -/
theorem summable_norm_stripFourierCoeff_mul_frequency_pow {a : ℝ} {V : ℂ → ℂ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ => V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (n : ℕ) : Summable (fun j : ℤ => ‖stripFourierCoeff V j‖ * ‖2 * (j : ℂ) * I‖ ^ n) := by
  let C : ℝ := (2 / a) ^ n * (n.factorial : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ((summable_weighted_stripFourierCoeff ha hV hper).mul_left C).of_nonneg_of_le
    (fun j => mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)) (fun j => ?_)
  have hpow : (a * |(j : ℝ)|) ^ n ≤ Real.exp (a * |(j : ℝ)|) * (n.factorial : ℝ) :=
    (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos n)).mp
      (Real.pow_div_factorial_le_exp _ (mul_nonneg ha.le (abs_nonneg _)) n)
  rw [norm_frequency]
  calc
    _ = (2 / a) ^ n * ((a * |(j : ℝ)|) ^ n) * ‖stripFourierCoeff V j‖ := by
      rw [← mul_pow, show 2 / a * (a * |(j : ℝ)|) = 2 * |(j : ℝ)| by
        field_simp, mul_comm]
    _ ≤ (2 / a) ^ n * (Real.exp (a * |(j : ℝ)|) * (n.factorial : ℝ)) *
        ‖stripFourierCoeff V j‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (norm_nonneg _)
    _ = _ := by dsimp [C]; ring

/-- The period-`π` Fourier series converges pointwise to the real trace of the
holomorphic periodic function. -/
theorem hasSum_stripFourier {a : ℝ} {V : ℂ → ℂ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ => V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (θ : ℝ) :
    HasSum (fun j : ℤ => stripFourierCoeff V j * Complex.exp (2 * (j : ℂ) * I * θ))
      (V θ) := by
  let : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  have htrace : Continuous (fun x : ℝ => V (x : ℂ)) :=
    hV.continuousOn.comp_continuous Complex.continuous_ofReal (real_mem_horizontalStrip ha)
  have hperiod : Function.Periodic (fun x : ℝ => V (x : ℂ)) Real.pi := by
    intro x
    simpa only [Complex.ofReal_add] using hper (real_mem_horizontalStrip ha x)
  let f : C(AddCircle Real.pi, ℂ) :=
    ⟨hperiod.lift, isQuotientMap_quotient_mk'.continuous_iff.mpr (by
      change Continuous (fun x : ℝ => hperiod.lift (x : AddCircle Real.pi))
      simpa only [Function.Periodic.lift_coe] using htrace)⟩
  have hf (x : ℝ) : f (x : AddCircle Real.pi) = V x := hperiod.lift_coe x
  have hcoeff (j : ℤ) : AddCircle.fourierCoeff f j = stripFourierCoeff V j := by
    rw [AddCircle.fourierCoeff_eq_intervalIntegral f j 0, zero_add, stripFourierCoeff,
      Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, one_div]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [fourier_pi_coe_apply, hf, smul_eq_mul, mul_comm, Int.cast_neg]
    congr 2
    ring
  have hnorm : Summable (fun j : ℤ => ‖stripFourierCoeff V j‖) := by
    simpa only [pow_zero, mul_one] using
      summable_norm_stripFourierCoeff_mul_frequency_pow ha hV hper 0
  have hsum : Summable (AddCircle.fourierCoeff f) :=
    hnorm.of_norm.congr (fun j => (hcoeff j).symm)
  simpa only [hcoeff, hf, fourier_pi_coe_apply, smul_eq_mul] using
    AddCircle.hasSum_fourier_series_apply_of_summable hsum (θ : AddCircle Real.pi)

/-- Pointwise Fourier inversion on the real trace, with modes of frequency `2j`. -/
theorem stripFourier_inversion {a : ℝ} {V : ℂ → ℂ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ => V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (θ : ℝ) :
    V θ = ∑' j : ℤ, stripFourierCoeff V j * Complex.exp (2 * (j : ℂ) * I * θ) :=
  (hasSum_stripFourier ha hV hper θ).tsum_eq.symm

private theorem norm_stripFourier_term (V : ℂ → ℂ) (n : ℕ) (j : ℤ) (θ : ℝ) :
    ‖stripFourierCoeff V j * (2 * (j : ℂ) * I) ^ n * Complex.exp (2 * (j : ℂ) * I * θ)‖ =
      ‖stripFourierCoeff V j‖ * ‖2 * (j : ℂ) * I‖ ^ n := by
  rw [← fourier_pi_coe_apply, norm_mul, AddCircle.fourier_apply, Circle.norm_coe, mul_one,
    norm_mul, norm_pow]

private theorem hasDerivAt_stripFourier_term (V : ℂ → ℂ) (n : ℕ) (j : ℤ) (θ : ℝ) :
    HasDerivAt (fun x : ℝ =>
      stripFourierCoeff V j * (2 * (j : ℂ) * I) ^ n * Complex.exp (2 * (j : ℂ) * I * x))
      (stripFourierCoeff V j * (2 * (j : ℂ) * I) ^ (n + 1) *
        Complex.exp (2 * (j : ℂ) * I * θ)) θ := by
  have h := AddCircle.hasDerivAt_fourier Real.pi j θ
  rw [pi_mul_frequency, fourier_pi_coe_apply] at h
  simp_rw [fourier_pi_coe_apply] at h
  simpa only [pow_succ, mul_assoc] using
    h.const_mul (stripFourierCoeff V j * (2 * (j : ℂ) * I) ^ n)

/-- Every fixed real-angle derivative is the sum of its termwise differentiated
Fourier series. Each derivative multiplies the coefficient by `2jI`. -/
theorem hasSum_iteratedDeriv_stripFourier {a : ℝ} {V : ℂ → ℂ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ => V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (n : ℕ) (θ : ℝ) :
    HasSum (fun j : ℤ =>
      stripFourierCoeff V j * (2 * (j : ℂ) * I) ^ n * Complex.exp (2 * (j : ℂ) * I * θ))
      (iteratedDeriv n (fun x : ℝ => V (x : ℂ)) θ) := by
  have hsum (m : ℕ) (x : ℝ) :
      Summable (fun j : ℤ =>
        stripFourierCoeff V j * (2 * (j : ℂ) * I) ^ m * Complex.exp (2 * (j : ℂ) * I * x)) := by
    apply Summable.of_norm
    simpa only [norm_stripFourier_term] using
      summable_norm_stripFourierCoeff_mul_frequency_pow ha hV hper m
  induction n generalizing θ with
  | zero =>
    simpa only [iteratedDeriv_zero, pow_zero, mul_one] using hasSum_stripFourier ha hV hper θ
  | succ n ih =>
    have heq : iteratedDeriv n (fun x : ℝ => V (x : ℂ)) = fun x : ℝ =>
        ∑' j : ℤ, stripFourierCoeff V j * (2 * (j : ℂ) * I) ^ n *
          Complex.exp (2 * (j : ℂ) * I * x) :=
      funext fun x => (ih x).tsum_eq.symm
    have hd := hasDerivAt_tsum
      (summable_norm_stripFourierCoeff_mul_frequency_pow ha hV hper (n + 1))
      (hasDerivAt_stripFourier_term V n)
      (fun j x => (norm_stripFourier_term V (n + 1) j x).le) (hsum n 0) θ
    rw [iteratedDeriv_succ, heq, hd.deriv]
    exact (hsum (n + 1) θ).hasSum

end NLW
