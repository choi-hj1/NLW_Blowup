module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Free oscillator basis at zero frequency

The integral representation gives joint smoothness of the regular sine and
bounds for every frequency derivative, including at zero frequency.
-/

public section

open MeasureTheory Set
open scoped ContDiff Interval Topology

namespace NLW

/-- The free oscillator mode with initial position zero and initial velocity one. -/
@[expose] noncomputable def regularSin (u T : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..T, Real.cos (u * v)

/-- The free oscillator mode with initial position one and initial velocity zero. -/
@[expose] noncomputable def regularCos (u T : ℝ) : ℝ :=
  Real.cos (u * T)

/-- The regular sine at zero frequency is the time coordinate. -/
@[simp] theorem regularSin_zero_freq (T : ℝ) : regularSin 0 T = T := by
  simp [regularSin, intervalIntegral.integral_const]

/-- At nonzero frequency the integral evaluates to the sine divided by the frequency. -/
theorem regularSin_eq_sin_div {u : ℝ} (hu : u ≠ 0) (T : ℝ) :
    regularSin u T = Real.sin (u * T) / u := by
  have h (v : ℝ) : HasDerivAt (fun t : ℝ => Real.sin (u * t) / u) (Real.cos (u * v)) v := by
    have hm : HasDerivAt (fun t : ℝ => u * t) u v := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id v).const_mul u
    simpa only [mul_div_cancel_right₀ _ hu] using hm.sin.div_const u
  have hc : Continuous (fun v : ℝ => Real.cos (u * v)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [regularSin, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => h v)
    (hc.intervalIntegrable 0 T)]
  simp

/-- The regular cosine is one at zero frequency. -/
@[simp] theorem regularCos_zero_freq (T : ℝ) : regularCos 0 T = 1 := by
  simp [regularCos]

/-- The regular sine vanishes at time zero. -/
@[simp] theorem regularSin_zero_time (u : ℝ) : regularSin u 0 = 0 := by
  rw [regularSin, intervalIntegral.integral_same]

/-- The regular cosine is one at time zero. -/
@[simp] theorem regularCos_zero_time (u : ℝ) : regularCos u 0 = 1 := by
  simp [regularCos]

/-- The regular sine is even in frequency. -/
theorem regularSin_even (T : ℝ) : Function.Even (fun u => regularSin u T) := by
  intro u
  simp only [regularSin, neg_mul, Real.cos_neg]

/-- The regular cosine is even in frequency. -/
theorem regularCos_even (T : ℝ) : Function.Even (fun u => regularCos u T) := by
  intro u
  simp only [regularCos, neg_mul, Real.cos_neg]

/-- Rescaling the integration variable puts the regular sine on a fixed interval. -/
theorem regularSin_eq_unit_interval (u T : ℝ) :
    regularSin u T = T * ∫ v in (0 : ℝ)..1, Real.cos ((u * T) * v) := by
  simpa only [regularSin, mul_assoc, mul_zero, mul_one, smul_eq_mul] using
    (intervalIntegral.smul_integral_comp_mul_left (fun v => Real.cos (u * v))
      (a := 0) (b := 1) T).symm

/-- The regular sine is jointly smooth in frequency and time. -/
theorem contDiff_regularSin : ContDiff ℝ ∞ (fun p : ℝ × ℝ => regularSin p.1 p.2) := by
  have hcos : ContDiff ℝ ∞
      (Function.uncurry (fun (p : ℝ × ℝ) (v : ℝ) => Real.cos ((p.1 * p.2) * v))) :=
    Real.contDiff_cos.comp
      (((contDiff_fst.comp contDiff_fst).mul (contDiff_snd.comp contDiff_fst)).mul contDiff_snd)
  have hint := hcos.parametric_integral (μ := volume) (s₀ := Ioc (0 : ℝ) 1)
    isCompact_Icc Ioc_subset_Icc_self (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  simp_rw [regularSin_eq_unit_interval, intervalIntegral.integral_of_le zero_le_one]
  exact contDiff_snd.mul hint

/-- The regular cosine is jointly smooth in frequency and time. -/
theorem contDiff_regularCos : ContDiff ℝ ∞ (fun p : ℝ × ℝ => regularCos p.1 p.2) :=
  Real.contDiff_cos.comp (contDiff_fst.mul contDiff_snd)

/-- The time derivative of the regular sine is the regular cosine. -/
theorem hasDerivAt_regularSin_time (u T : ℝ) :
    HasDerivAt (regularSin u) (regularCos u T) T := by
  have hc : Continuous (fun v : ℝ => Real.cos (u * v)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 T)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- The time derivative of the regular cosine in terms of the ordinary sine. -/
theorem hasDerivAt_regularCos_time_sin (u T : ℝ) :
    HasDerivAt (regularCos u) (-Real.sin (u * T) * u) T := by
  have hm : HasDerivAt (fun t : ℝ => u * t) u T := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id T).const_mul u
  exact hm.cos

/-- The time derivative of the regular cosine is minus the frequency squared times the regular sine. -/
theorem hasDerivAt_regularCos_time (u T : ℝ) :
    HasDerivAt (regularCos u) (-(u ^ 2) * regularSin u T) T := by
  refine (hasDerivAt_regularCos_time_sin u T).congr_deriv ?_
  by_cases hu : u = 0
  · simp [hu]
  · rw [regularSin_eq_sin_div hu, pow_two, neg_mul, neg_mul, mul_assoc, ← mul_div_assoc,
      mul_div_cancel_left₀ _ hu, mul_comm u (Real.sin (u * T))]

/-- Each frequency derivative of the regular cosine is a scaled derivative of cosine. -/
theorem iteratedDeriv_regularCos (n : ℕ) (u T : ℝ) :
    iteratedDeriv n (fun q => regularCos q T) u = T ^ n * iteratedDeriv n Real.cos (u * T) := by
  simpa only [regularCos, mul_comm u T, mul_comm _ T] using
    congrFun (iteratedDeriv_comp_const_mul (n := n) Real.contDiff_cos T) u

private theorem norm_scaled_cos_deriv_le (n : ℕ) (u v : ℝ) :
    ‖v ^ n * iteratedDeriv n Real.cos (u * v)‖ ≤ |v| ^ n := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg v) _) (Real.abs_iteratedDeriv_cos_le_one n _)

/-- The absolute value of the order-`n` frequency derivative of the regular cosine is at most `|T| ^ n`. -/
theorem abs_iteratedDeriv_regularCos_le (n : ℕ) (u T : ℝ) :
    |iteratedDeriv n (fun q => regularCos q T) u| ≤ |T| ^ n := by
  rw [iteratedDeriv_regularCos, ← Real.norm_eq_abs]
  exact norm_scaled_cos_deriv_le n u T

private theorem continuous_scaled_cos_deriv (n : ℕ) (u : ℝ) :
    Continuous (fun v : ℝ => v ^ n * iteratedDeriv n Real.cos (u * v)) :=
  (continuous_id.pow n).mul
    ((Real.contDiff_cos (n := n)).continuous_iteratedDeriv' n
      |>.comp (continuous_const.mul continuous_id))

private theorem hasDerivAt_integral_scaled_cos_deriv (n : ℕ) (u T : ℝ) :
    HasDerivAt (fun q : ℝ => ∫ v in (0 : ℝ)..T, v ^ n * iteratedDeriv n Real.cos (q * v))
      (∫ v in (0 : ℝ)..T, v ^ (n + 1) * iteratedDeriv (n + 1) Real.cos (u * v)) u := by
  have hpoint (q v : ℝ) :
      HasDerivAt (fun p : ℝ => v ^ n * iteratedDeriv n Real.cos (p * v))
        (v ^ (n + 1) * iteratedDeriv (n + 1) Real.cos (q * v)) q := by
    have hm : HasDerivAt (fun p : ℝ => p * v) v q := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id q).mul_const v
    have h := (Real.differentiable_iteratedDeriv_cos n (q * v)).hasDerivAt
    refine ((h.comp q hm).const_mul (v ^ n)).congr_deriv ?_
    rw [iteratedDeriv_succ, pow_succ, mul_assoc, mul_comm v]
  simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (uIoc (0 : ℝ) T))
    (F := fun q v => v ^ n * iteratedDeriv n Real.cos (q * v))
    (F' := fun q v => v ^ (n + 1) * iteratedDeriv (n + 1) Real.cos (q * v))
    (bound := fun v => |v| ^ (n + 1)) (s := univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun q => (continuous_scaled_cos_deriv n q).aestronglyMeasurable)
    (intervalIntegrable_iff.mp ((continuous_scaled_cos_deriv n u).intervalIntegrable 0 T))
    (continuous_scaled_cos_deriv (n + 1) u).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v q _ => norm_scaled_cos_deriv_le (n + 1) q v)
    (intervalIntegrable_iff.mp ((continuous_abs.pow (n + 1)).intervalIntegrable 0 T))
    (Filter.Eventually.of_forall fun v q _ => hpoint q v)).2.const_smul
      (if 0 ≤ T then (1 : ℝ) else -1)

/-- Every frequency derivative of the regular sine is obtained by differentiating its integrand. -/
theorem iteratedDeriv_regularSin (n : ℕ) (u T : ℝ) :
    iteratedDeriv n (fun q => regularSin q T) u =
      ∫ v in (0 : ℝ)..T, v ^ n * iteratedDeriv n Real.cos (u * v) := by
  induction n generalizing u with
  | zero => simp only [regularSin, iteratedDeriv_zero, pow_zero, one_mul]
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih]
    exact (hasDerivAt_integral_scaled_cos_deriv n u T).deriv

/-- The absolute value of the order-`n` frequency derivative of the regular sine is at most `|T| ^ (n + 1)`. -/
theorem abs_iteratedDeriv_regularSin_le (n : ℕ) (u T : ℝ) :
    |iteratedDeriv n (fun q => regularSin q T) u| ≤ |T| ^ (n + 1) := by
  rw [iteratedDeriv_regularSin, ← Real.norm_eq_abs]
  calc
    _ ≤ |T| ^ n * |T - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro v hv
      refine (norm_scaled_cos_deriv_le n u v).trans (pow_le_pow_left₀ (abs_nonneg v) ?_ n)
      simpa only [sub_zero] using abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hv)
    _ = _ := by rw [sub_zero, pow_succ]

end NLW
