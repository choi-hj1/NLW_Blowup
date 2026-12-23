module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The real pulse coordinate and its endpoint -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

/-- The pulse coordinate measured from the center of the pulse. -/
@[expose] noncomputable def pulseMap (s x : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..x, Real.cosh v ^ (-2 * s)

/-- The positive endpoint of the pulse coordinate for `s > 0`. -/
@[expose] noncomputable def pulseEnd (s : ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), Real.cosh v ^ (-2 * s)

private theorem contDiff_pulse_integrand (s : ℝ) :
    ContDiff ℝ ∞ (fun v : ℝ => Real.cosh v ^ (-2 * s)) :=
  Real.contDiff_cosh.rpow_const_of_ne (fun v => (Real.cosh_pos v).ne')

/-- The pulse coordinate vanishes at its center. -/
@[simp] theorem pulseMap_zero (s : ℝ) : pulseMap s 0 = 0 :=
  intervalIntegral.integral_same

/-- The derivative of the pulse coordinate is its integrand. -/
theorem hasDerivAt_pulseMap (s x : ℝ) :
    HasDerivAt (pulseMap s) (Real.cosh x ^ (-2 * s)) x :=
  ((contDiff_pulse_integrand s).continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

/-- The pointwise derivative of the pulse coordinate. -/
theorem deriv_pulseMap (s x : ℝ) :
    deriv (pulseMap s) x = Real.cosh x ^ (-2 * s) :=
  (hasDerivAt_pulseMap s x).deriv

/-- The pulse coordinate is smooth in its spatial variable. -/
theorem contDiff_pulseMap (s : ℝ) : ContDiff ℝ ∞ (pulseMap s) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (hasDerivAt_pulseMap s x).differentiableAt, ?_⟩
  rw [show deriv (pulseMap s) = (fun x => Real.cosh x ^ (-2 * s)) from
    funext (deriv_pulseMap s)]
  exact contDiff_pulse_integrand s

/-- The pulse coordinate is odd by evenness of its integrand. -/
theorem odd_pulseMap (s : ℝ) : Function.Odd (pulseMap s) := by
  intro x
  unfold pulseMap
  rw [← intervalIntegral.integral_symm 0 x]
  simpa only [Real.cosh_neg, neg_neg, neg_zero] using
    (intervalIntegral.integral_comp_neg
      (f := fun v : ℝ => Real.cosh v ^ (-2 * s)) (a := 0) (b := -x))

/-- The pulse coordinate is strictly increasing. -/
theorem strictMono_pulseMap (s : ℝ) : StrictMono (pulseMap s) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [deriv_pulseMap]
  exact Real.rpow_pos_of_pos (Real.cosh_pos x) _

/-- For a positive parameter, the pulse coordinate is bounded in magnitude by its input. -/
theorem abs_pulseMap_le_abs {s : ℝ} (hs : 0 < s) (x : ℝ) : |pulseMap s x| ≤ |x| := by
  have h_nonneg : ∀ y : ℝ, 0 ≤ y → |pulseMap s y| ≤ |y| := by
    intro y hy
    have hp : 0 ≤ pulseMap s y := by
      rw [← pulseMap_zero s]
      exact (strictMono_pulseMap s).monotone hy
    rw [abs_of_nonneg hp, abs_of_nonneg hy, pulseMap]
    calc
      (∫ v in (0 : ℝ)..y, Real.cosh v ^ (-2 * s)) ≤ ∫ _ in (0 : ℝ)..y, (1 : ℝ) :=
        intervalIntegral.integral_mono hy
          ((contDiff_pulse_integrand s).continuous.intervalIntegrable 0 y)
          (continuous_const.intervalIntegrable 0 y)
          (fun v => Real.rpow_le_one_of_one_le_of_nonpos (Real.one_le_cosh v)
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr zero_le_two) hs.le))
      _ = y := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  by_cases hx : 0 ≤ x
  · exact h_nonneg x hx
  · simpa only [odd_pulseMap s x, abs_neg] using h_nonneg (-x) (neg_nonneg.mpr (le_of_not_ge hx))

/-- The exponential with decay rate `2 * s` bounds the pulse integrand from below on the positive
half-line. -/
theorem exp_le_pulse_integrand {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    Real.exp (-2 * s * x) ≤ Real.cosh x ^ (-2 * s) := by
  have hcosh : Real.cosh x ≤ Real.exp x := by
    rw [Real.cosh_eq, div_le_iff₀ zero_lt_two, mul_two]
    exact add_le_add_right (Real.exp_le_exp.mpr (neg_le_self hx)) _
  rw [mul_comm (-2 * s) x, Real.exp_mul]
  exact Real.rpow_le_rpow_of_nonpos (Real.cosh_pos x) hcosh
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr zero_le_two) hs.le)

/-- The pulse integrand is bounded above by the decaying exponential times `2 ^ (2 * s)`. -/
theorem pulse_integrand_le_exp {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Real.cosh x ^ (-2 * s) ≤ (2 : ℝ) ^ (2 * s) * Real.exp (-2 * s * x) := by
  have hcosh : Real.exp x / 2 ≤ Real.cosh x := by
    rw [Real.cosh_eq]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (Real.exp_pos _).le) zero_le_two
  calc
    Real.cosh x ^ (-2 * s) ≤ (Real.exp x / 2) ^ (-2 * s) :=
      Real.rpow_le_rpow_of_nonpos (div_pos (Real.exp_pos _) zero_lt_two) hcosh
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr zero_le_two) hs.le)
    _ = (2 : ℝ) ^ (2 * s) * Real.exp (-2 * s * x) := by
      rw [Real.div_rpow (Real.exp_pos _).le zero_le_two, neg_mul,
        Real.rpow_neg zero_le_two, div_inv_eq_mul, ← Real.exp_mul, mul_comm x, mul_comm]

private theorem exp_mul_Ioi_zero {a : ℝ} (ha : a < 0) :
    IntegrableOn (fun x : ℝ => Real.exp (a * x)) (Ioi (0 : ℝ)) ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (a * x)) = -1 / a := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (a * y) / a) (Real.exp (a * x)) x := by
    simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ ha.ne] using
      (((hasDerivAt_id x).const_mul a).exp.div_const a)
  have ht : Tendsto (fun x : ℝ => Real.exp (a * x) / a) atTop (𝓝 0) := by
    simpa only [zero_div, Function.comp_apply, id_eq] using
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha)).div_const a
  have hi := integrableOn_Ioi_deriv_of_nonneg' (a := (0 : ℝ))
    (fun x _ => hd x) (fun x _ => (Real.exp_pos (a * x)).le) ht
  refine ⟨hi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x) hi ht,
    mul_zero, Real.exp_zero, zero_sub, neg_div]

/-- The pulse integrand is integrable on the positive half-line when `s > 0`. -/
theorem integrableOn_pulse_integrand_Ioi {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun v : ℝ => Real.cosh v ^ (-2 * s)) (Ioi (0 : ℝ)) := by
  have he := (exp_mul_Ioi_zero
    (mul_neg_of_neg_of_pos (neg_neg_of_pos zero_lt_two) hs)).1
  apply (he.const_mul ((2 : ℝ) ^ (2 * s))).mono'
    (contDiff_pulse_integrand s).continuous.aestronglyMeasurable
  exact ae_of_all _ (fun v => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (Real.cosh_pos v) _)]
    exact pulse_integrand_le_exp hs v)

/-- The pulse coordinate tends to its positive endpoint at positive infinity. -/
theorem tendsto_pulseMap_atTop {s : ℝ} (hs : 0 < s) :
    Tendsto (pulseMap s) atTop (𝓝 (pulseEnd s)) :=
  intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_pulse_integrand_Ioi hs) tendsto_id

/-- Integrating the lower exponential bound gives a lower bound for the endpoint. -/
theorem inv_two_mul_le_pulseEnd {s : ℝ} (hs : 0 < s) : 1 / (2 * s) ≤ pulseEnd s := by
  obtain ⟨hi, he⟩ := exp_mul_Ioi_zero (mul_neg_of_neg_of_pos (neg_neg_of_pos zero_lt_two) hs)
  calc
    1 / (2 * s) = ∫ x in Ioi (0 : ℝ), Real.exp (-2 * s * x) := by
      rw [he, neg_mul, neg_div_neg_eq]
    _ ≤ pulseEnd s :=
      setIntegral_mono_on hi (integrableOn_pulse_integrand_Ioi hs) measurableSet_Ioi
        (fun x hx => exp_le_pulse_integrand hs (le_of_lt hx))

/-- Integrating the upper exponential bound gives an upper bound for the endpoint. -/
theorem pulseEnd_le_rpow_div {s : ℝ} (hs : 0 < s) :
    pulseEnd s ≤ (2 : ℝ) ^ (2 * s) / (2 * s) := by
  obtain ⟨hi, he⟩ := exp_mul_Ioi_zero (mul_neg_of_neg_of_pos (neg_neg_of_pos zero_lt_two) hs)
  calc
    pulseEnd s ≤ ∫ x in Ioi (0 : ℝ), (2 : ℝ) ^ (2 * s) * Real.exp (-2 * s * x) :=
      setIntegral_mono_on (integrableOn_pulse_integrand_Ioi hs)
        (hi.const_mul _) measurableSet_Ioi (fun x _ => pulse_integrand_le_exp hs x)
    _ = (2 : ℝ) ^ (2 * s) / (2 * s) := by
      rw [integral_const_mul, he, neg_mul, neg_div_neg_eq, mul_one_div]

end NLW
