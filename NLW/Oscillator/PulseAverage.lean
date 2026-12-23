module

public import NLW.Oscillator.Energy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Velocity averages on an oscillator pulse

Between zeros of the position, integration by parts equates the kinetic and
power integrals. Energy conservation then gives the normalized kinetic
integral and the signed integral after rescaling the pulse.
-/

public section

namespace NLW

variable {p : ℕ} {P v : ℝ → ℝ}

/-- Between two zeros of the position, the velocity square and the
position to the power `p + 1` have equal oriented integrals. -/
theorem oscillator_integral_sq_velocity_eq_integral_pow {a b : ℝ}
    (hP : ∀ t, HasDerivAt P (v t) t)
    (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (ha : P a = 0) (hb : P b = 0) :
    (∫ t in a..b, v t ^ 2) = ∫ t in a..b, P t ^ (p + 1) := by
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := P) (v := v) (a := a) (b := b)
    hPc.continuousOn hvc.continuousOn (fun t _ => hP t) (fun t _ => hv t)
    (hvc.intervalIntegrable a b) ((hPc.pow p).neg.intervalIntegrable a b)
  simp only [ha, hb, zero_mul, sub_self, zero_sub, mul_neg, ← pow_succ',
    intervalIntegral.integral_neg, ← pow_two] at hparts
  exact (neg_inj.mp hparts).symm

private theorem oscillator_alpha_pos_of_one_lt (hp : 1 < p) :
    0 < oscillatorAlpha p := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  exact div_pos zero_lt_two (sub_pos.mpr hp')

/-- The integral of the squared velocity normalized by its value at the
right zero of a pulse of phase length `π`. -/
theorem oscillator_integral_normalized_sq_velocity (hp : 1 < p)
    (hP : ∀ t, HasDerivAt P (v t) t)
    (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (ha : P (-(Real.pi / 2)) = 0) (hb : P (Real.pi / 2) = 0)
    (hvb : v (Real.pi / 2) ≠ 0) :
    (∫ t in -(Real.pi / 2)..(Real.pi / 2), (v t / v (Real.pi / 2)) ^ 2) =
      Real.pi * (1 + oscillatorAlpha p) / (1 + 2 * oscillatorAlpha p) := by
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  have hpoint t :
      v t ^ 2 + (2 / ((p : ℝ) + 1)) * P t ^ (p + 1) = v (Real.pi / 2) ^ 2 := by
    simpa only [oscillatorEnergy, hb, zero_pow (Nat.succ_ne_zero p), mul_zero, add_zero]
      using oscillatorEnergy_conserved hP hv (Real.pi / 2) t
  have hint := intervalIntegral.integral_congr (μ := MeasureTheory.volume)
    (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (fun t _ => hpoint t)
  have hvint : IntervalIntegrable (fun t => v t ^ 2) MeasureTheory.volume
      (-(Real.pi / 2)) (Real.pi / 2) := (hvc.pow 2).intervalIntegrable _ _
  have hPint : IntervalIntegrable (fun t => (2 / ((p : ℝ) + 1)) * P t ^ (p + 1))
      MeasureTheory.volume (-(Real.pi / 2)) (Real.pi / 2) :=
    (continuous_const.mul (hPc.pow (p + 1))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hvint hPint,
    intervalIntegral.integral_const_mul,
    ← oscillator_integral_sq_velocity_eq_integral_pow hP hv ha hb,
    ← one_add_mul, intervalIntegral.integral_const, smul_eq_mul] at hint
  have hlength : Real.pi / 2 - -(Real.pi / 2) = Real.pi := by ring
  rw [hlength] at hint
  have hnormalized :
      (1 + 2 / ((p : ℝ) + 1)) *
        (∫ t in -(Real.pi / 2)..(Real.pi / 2), (v t / v (Real.pi / 2)) ^ 2) = Real.pi := by
    simp_rw [div_pow]
    rw [intervalIntegral.integral_div, ← mul_div_assoc, hint,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hvb)]
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hplus : (p : ℝ) + 1 ≠ 0 := by positivity
  have hfactor :
      (1 + 2 / ((p : ℝ) + 1)) * (1 + oscillatorAlpha p) = 1 + 2 * oscillatorAlpha p := by
    unfold oscillatorAlpha
    field_simp [hplus, sub_ne_zero.mpr hp'.ne']
    ring
  have hden : 0 < 1 + 2 * oscillatorAlpha p :=
    add_pos zero_lt_one (mul_pos zero_lt_two (oscillator_alpha_pos_of_one_lt hp))
  apply (eq_div_iff hden.ne').2
  rw [← hfactor, ← mul_assoc, mul_comm _ (1 + 2 / ((p : ℝ) + 1)), hnormalized]

/-- Rescaling a phase pulse by a positive factor `η` gives the signed
integral of the normalized velocity square minus one. -/
theorem oscillator_integral_rescaled_normalized_sq_velocity_sub_one (hp : 1 < p)
    (hP : ∀ t, HasDerivAt P (v t) t)
    (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (ha : P (-(Real.pi / 2)) = 0) (hb : P (Real.pi / 2) = 0)
    (hvb : v (Real.pi / 2) ≠ 0) {η : ℝ} (hη : 0 < η) :
    (∫ T in -(Real.pi * η / 2)..(Real.pi * η / 2), (v (T / η) / v (Real.pi / 2)) ^ 2 - 1) =
      -(Real.pi * η * oscillatorAlpha p) / (1 + 2 * oscillatorAlpha p) := by
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  have hcont : Continuous (fun t => (v t / v (Real.pi / 2)) ^ 2) :=
    (hvc.div_const _).pow _
  have hupper : Real.pi * η / 2 / η = Real.pi / 2 := by
    rw [mul_div_right_comm, mul_div_cancel_right₀ _ hη.ne']
  have hlower : -(Real.pi * η / 2) / η = -(Real.pi / 2) := by
    rw [neg_div, hupper]
  rw [intervalIntegral.integral_comp_div
      (fun t => (v t / v (Real.pi / 2)) ^ 2 - 1) hη.ne',
    hlower, hupper, smul_eq_mul,
    intervalIntegral.integral_sub (hcont.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
    oscillator_integral_normalized_sq_velocity hp hP hv ha hb hvb,
    intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hden : 0 < 1 + 2 * oscillatorAlpha p :=
    add_pos zero_lt_one (mul_pos zero_lt_two (oscillator_alpha_pos_of_one_lt hp))
  apply (eq_div_iff hden.ne').2
  rw [mul_assoc η, sub_mul, div_mul_cancel₀ _ hden.ne']
  ring

/-- The rescaled pulse has a strictly negative integrated velocity defect. -/
theorem oscillator_integral_rescaled_normalized_sq_velocity_sub_one_neg (hp : 1 < p)
    (hP : ∀ t, HasDerivAt P (v t) t)
    (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (ha : P (-(Real.pi / 2)) = 0) (hb : P (Real.pi / 2) = 0)
    (hvb : v (Real.pi / 2) ≠ 0) {η : ℝ} (hη : 0 < η) :
    (∫ T in -(Real.pi * η / 2)..(Real.pi * η / 2), (v (T / η) / v (Real.pi / 2)) ^ 2 - 1) < 0 := by
  rw [oscillator_integral_rescaled_normalized_sq_velocity_sub_one hp hP hv ha hb hvb hη]
  have hα := oscillator_alpha_pos_of_one_lt hp
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (mul_pos Real.pi_pos hη) hα))
    (add_pos zero_lt_one (mul_pos zero_lt_two hα))

end NLW
