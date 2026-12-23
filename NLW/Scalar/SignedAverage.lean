module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith

/-! # Signed time averages on infinite rays

Integrating a differential inequality for a bounded primitive controls the oriented
average of a bounded measurable function, even if the inequality starts later.
-/

public section

open Filter MeasureTheory Set

namespace NLW

/-- Integrate a lower bound for the sum of the derivative of an absolutely continuous
primitive and an interval-integrable control. -/
theorem mul_length_le_sub_add_integral_of_ae_le_deriv_add
    {F v : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hF : AbsolutelyContinuousOnInterval F a b) (hv : IntervalIntegrable v volume a b)
    (h : ∀ᵐ t ∂volume.restrict (Icc a b), c ≤ deriv F t + v t) :
    c * (b - a) ≤ F b - F a + ∫ t in a..b, v t := by
  have hint := intervalIntegral.integral_mono_ae_restrict hab
    (intervalIntegrable_const (c := c)) (hF.intervalIntegrable_deriv.add hv) h
  rw [intervalIntegral.integral_add hF.intervalIntegrable_deriv hv,
    hF.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a)]
    at hint
  exact hint

/-- Integrate an upper bound for the sum of the derivative and the control,
with the integral taken from the later endpoint to the earlier endpoint. -/
theorem mul_length_le_sub_add_reverse_integral_of_ae_deriv_add_le
    {F v : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hF : AbsolutelyContinuousOnInterval F a b) (hv : IntervalIntegrable v volume a b)
    (h : ∀ᵐ t ∂volume.restrict (Icc a b), deriv F t + v t ≤ -c) :
    c * (b - a) ≤ F a - F b + ∫ t in b..a, v t := by
  have hneg : ∀ᵐ t ∂volume.restrict (Icc a b), c ≤ deriv (-F) t + (-v) t := by
    filter_upwards [h] with t ht
    rw [deriv.neg, Pi.neg_apply]
    linarith only [ht]
  have hint := mul_length_le_sub_add_integral_of_ae_le_deriv_add hab hF.neg hv.neg hneg
  rw [intervalIntegral.integral_symm a b]
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at hint
  linarith only [hint]

private theorem intervalIntegrable_of_ae_abs_le {v : ℝ → ℝ} {M : ℝ}
    (hv : AEMeasurable v volume) (hM : ∀ᵐ t, |v t| ≤ M) (a b : ℝ) :
    IntervalIntegrable v volume a b := by
  rw [intervalIntegrable_iff]
  apply Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hv.aestronglyMeasurable
  exact ae_restrict_of_ae (by simpa only [Real.norm_eq_abs] using hM)

private theorem abs_intervalIntegral_le_of_ae_abs_le {v : ℝ → ℝ} {M a b : ℝ}
    (hab : a ≤ b) (hv : IntervalIntegrable v volume a b) (hM : ∀ᵐ t, |v t| ≤ M) :
    |∫ t in a..b, v t| ≤ M * (b - a) := by
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  have hint := intervalIntegral.integral_mono_ae hab hv.abs
    (intervalIntegrable_const (c := M)) hM
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a)] using hint

private theorem eventual_lower_and_le_liminf_of_affine_bound
    {I : ℝ → ℝ} {c C M : ℝ}
    (hlower : ∀ᶠ T in atTop, c * T - C ≤ I T)
    (hupper : ∀ᶠ T in atTop, I T ≤ M * T) :
    (∀ d < c, ∀ᶠ T in atTop, d ≤ I T / T) ∧
      c ≤ liminf (fun T ↦ I T / T) atTop := by
  have hevent : ∀ d < c, ∀ᶠ T in atTop, d ≤ I T / T := by
    intro d hd
    filter_upwards [hlower, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (C / (c - d))]
      with T hT hpos hlarge
    have hC : C ≤ T * (c - d) := (div_le_iff₀ (sub_pos.mpr hd)).1 hlarge
    apply (le_div_iff₀ (zero_lt_one.trans_le hpos)).2
    rw [mul_sub, mul_comm T c, mul_comm T d] at hC
    linarith only [hT, hC]
  refine ⟨hevent, ?_⟩
  have hub : ∀ᶠ T in atTop, I T / T ≤ M := by
    filter_upwards [hupper, eventually_ge_atTop (1 : ℝ)] with T hT hpos
    exact (div_le_iff₀ (zero_lt_one.trans_le hpos)).2 hT
  have hcob := isCoboundedUnder_ge_of_eventually_le atTop hub
  apply le_of_not_gt
  intro hlt
  obtain ⟨d, hd₁, hd₂⟩ := exists_between hlt
  exact (not_le_of_gt hd₁) (le_liminf_of_le hcob (hevent d hd₂))

/-- On a future ray, every strict lower bound `d < c` holds for all sufficiently
large averaging lengths, and the liminf is at least `c`. The average starts at
any finite `b`, and the differential inequality and bounds on the primitive are
used from `a` onward. In particular, `c = n₀ / 2` with `n₀ > 0` gives a positive liminf. -/
theorem future_signed_average_of_ae_le_deriv_add
    {F v : ℝ → ℝ} {a b c B M : ℝ}
    (hF : ∀ t ≥ a, AbsolutelyContinuousOnInterval F a t)
    (hB : ∀ t ≥ a, |F t| ≤ B)
    (hv : AEMeasurable v volume) (hM : ∀ᵐ t, |v t| ≤ M)
    (h : ∀ᵐ t ∂volume.restrict (Ici a), c ≤ deriv F t + v t) :
    (∀ d < c, ∀ᶠ T in atTop, d ≤ (∫ t in b..b + T, v t) / T) ∧
      c ≤ liminf (fun T ↦ (∫ t in b..b + T, v t) / T) atTop := by
  have hint := intervalIntegrable_of_ae_abs_le hv hM
  apply eventual_lower_and_le_liminf_of_affine_bound
    (C := c * (a - b) + 2 * B - ∫ t in b..a, v t) (M := M)
  · filter_upwards [eventually_ge_atTop (a - b)] with T hT
    have hat : a ≤ b + T := by linarith only [hT]
    have hdiff : ∀ᵐ t ∂volume.restrict (Icc a (b + T)), c ≤ deriv F t + v t :=
      ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ ht.1) h
    have htail := mul_length_le_sub_add_integral_of_ae_le_deriv_add
      hat (hF _ hat) (hint a (b + T)) hdiff
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint b a) (hint a (b + T))
    linarith only [htail, hsplit, (abs_le.mp (hB _ hat)).2, (abs_le.mp (hB a le_rfl)).1]
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have hbt : b ≤ b + T := le_add_of_nonneg_right hT
    have hbound := abs_intervalIntegral_le_of_ae_abs_le hbt (hint b (b + T)) hM
    rw [add_sub_cancel_left] at hbound
    exact (le_abs_self _).trans hbound

/-- On a past ray, the upper bound `-c` for the differential expression gives
the same lower bounds for the oriented average from any finite `b` to `b - T`.
The inequality and the primitive bound are used to the left of `a`. -/
theorem past_signed_average_of_ae_deriv_add_le
    {F v : ℝ → ℝ} {a b c B M : ℝ}
    (hF : ∀ t ≤ a, AbsolutelyContinuousOnInterval F t a)
    (hB : ∀ t ≤ a, |F t| ≤ B)
    (hv : AEMeasurable v volume) (hM : ∀ᵐ t, |v t| ≤ M)
    (h : ∀ᵐ t ∂volume.restrict (Iic a), deriv F t + v t ≤ -c) :
    (∀ d < c, ∀ᶠ T in atTop, d ≤ (∫ t in b..b - T, v t) / T) ∧
      c ≤ liminf (fun T ↦ (∫ t in b..b - T, v t) / T) atTop := by
  have hint := intervalIntegrable_of_ae_abs_le hv hM
  apply eventual_lower_and_le_liminf_of_affine_bound
    (C := c * (b - a) + 2 * B - ∫ t in b..a, v t) (M := M)
  · filter_upwards [eventually_ge_atTop (b - a)] with T hT
    have hta : b - T ≤ a := by linarith only [hT]
    have hdiff : ∀ᵐ t ∂volume.restrict (Icc (b - T) a), deriv F t + v t ≤ -c :=
      ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ ht.2) h
    have htail := mul_length_le_sub_add_reverse_integral_of_ae_deriv_add_le
      hta (hF _ hta) (hint (b - T) a) hdiff
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint b a) (hint a (b - T))
    linarith only [htail, hsplit, (abs_le.mp (hB _ hta)).2, (abs_le.mp (hB a le_rfl)).1]
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have htb : b - T ≤ b := sub_le_self b hT
    have hbound := abs_intervalIntegral_le_of_ae_abs_le htb (hint (b - T) b) hM
    rw [sub_sub_cancel] at hbound
    rw [intervalIntegral.integral_symm (b - T) b]
    exact (neg_le_abs _).trans hbound

end NLW
