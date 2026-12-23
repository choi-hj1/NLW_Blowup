module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Smooth time windows for continuous localization in the shift parameter. -/

public section

namespace NLW

open MeasureTheory
open scoped ContDiff

private noncomputable def shiftBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private theorem shiftBump_sq_integral_pos : 0 < ∫ x, shiftBump x ^ 2 := by
  have hc : Continuous (fun x => shiftBump x ^ 2) := shiftBump.continuous.pow 2
  have hs : HasCompactSupport (fun x => shiftBump x ^ 2) :=
    shiftBump.hasCompactSupport.comp_left (g := fun y : ℝ => y ^ 2) (by simp)
  refine integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ)) hc
    (hc.integrable_of_hasCompactSupport hs) (fun x => sq_nonneg _) ?_
  rw [shiftBump.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [shiftBump]))]
  norm_num

/-- A fixed smooth real bump on the unit interval, normalized in Lebesgue L². -/
noncomputable def shiftWindowBump (x : ℝ) : ℝ :=
  shiftBump x / Real.sqrt (∫ y, shiftBump y ^ 2)

/-- The normalized bump is smooth. -/
theorem contDiff_shiftWindowBump : ContDiff ℝ ∞ shiftWindowBump :=
  shiftBump.contDiff.div_const _

/-- The normalized bump is supported in the closed unit ball. -/
theorem tsupport_shiftWindowBump_subset :
    tsupport shiftWindowBump ⊆ Metric.closedBall (0 : ℝ) 1 := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  apply (Metric.ball_subset_closedBall : Metric.ball (0 : ℝ) 1 ⊆ _)
  rw [show Metric.ball (0 : ℝ) 1 = Function.support shiftBump from shiftBump.support_eq.symm]
  exact fun hz => hx (by simp only [shiftWindowBump, hz, zero_div])

/-- The normalized bump has compact support. -/
theorem hasCompactSupport_shiftWindowBump : HasCompactSupport shiftWindowBump :=
  (isCompact_closedBall (0 : ℝ) 1).of_isClosed_subset isClosed_closure
    tsupport_shiftWindowBump_subset

/-- The squared bump has Lebesgue integral one. -/
theorem integral_shiftWindowBump_sq : (∫ x, shiftWindowBump x ^ 2) = 1 := by
  simp_rw [shiftWindowBump, div_pow]
  rw [integral_div, Real.sq_sqrt shiftBump_sq_integral_pos.le,
    div_self shiftBump_sq_integral_pos.ne']

private theorem tsupport_iteratedDeriv_subset_base (n : ℕ) (f : ℝ → ℝ) :
    tsupport (iteratedDeriv n f) ⊆ tsupport f := by
  induction n with
  | zero => rw [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

/-- The squared derivatives of the profile are integrable, including order zero. -/
theorem integrable_iteratedDeriv_shiftWindowBump_sq (n : ℕ) :
    Integrable (fun x => iteratedDeriv n shiftWindowBump x ^ 2) := by
  have hs : HasCompactSupport (iteratedDeriv n shiftWindowBump) :=
    hasCompactSupport_shiftWindowBump.mono' (subset_closure.trans
      (tsupport_iteratedDeriv_subset_base n _))
  have hc : Continuous (fun x => iteratedDeriv n shiftWindowBump x ^ 2) :=
    (contDiff_shiftWindowBump.continuous_iteratedDeriv n (by simp)).pow 2
  exact hc.integrable_of_hasCompactSupport
    (hs.comp_left (g := fun y : ℝ => y ^ 2) (by simp))

/-- The time window of scale T, centered at s, evaluated at a. -/
@[expose] noncomputable def normalizedShiftWindow (T s a : ℝ) : ℝ :=
  shiftWindowBump ((a - s) / T)

/-- For fixed scale, the time window is jointly smooth in center and evaluation point. -/
theorem contDiff_shiftWindow_joint (T : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => normalizedShiftWindow T p.1 p.2) :=
  contDiff_shiftWindowBump.comp ((contDiff_snd.sub contDiff_fst).div_const T)

/-- For fixed center and scale, the time window is smooth in its evaluation point. -/
theorem contDiff_shiftWindow (T s : ℝ) : ContDiff ℝ ∞ (normalizedShiftWindow T s) :=
  contDiff_shiftWindowBump.comp ((contDiff_id.sub contDiff_const).div_const T)

/-- Each derivative in the evaluation point rescales by one inverse power of the scale. -/
theorem iteratedDeriv_shiftWindow (n : ℕ) (T s a : ℝ) :
    iteratedDeriv n (normalizedShiftWindow T s) a =
      (T⁻¹) ^ n * iteratedDeriv n shiftWindowBump ((a - s) / T) := by
  change iteratedDeriv n (fun x => (fun y => shiftWindowBump (y / T)) (x - s)) a = _
  rw [iteratedDeriv_comp_sub_const n (fun y => shiftWindowBump (y / T)) s]
  simp_rw [div_eq_inv_mul]
  rw [iteratedDeriv_comp_const_mul (contDiff_shiftWindowBump.of_le (by simp))]

/-- Every time derivative is jointly smooth in center and evaluation point at fixed scale. -/
theorem contDiff_iteratedDeriv_shiftWindow_joint (n : ℕ) (T : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => iteratedDeriv n (normalizedShiftWindow T p.1) p.2) := by
  have hprofile : ContDiff ℝ ∞ (iteratedDeriv n shiftWindowBump) := by
    rw [iteratedDeriv_eq_iterate]
    exact contDiff_shiftWindowBump.iterate_deriv n
  simp only [iteratedDeriv_shiftWindow]
  exact contDiff_const.mul (hprofile.comp ((contDiff_snd.sub contDiff_fst).div_const T))

/-- Viewed as a function of the center, each time derivative is supported within
one window radius of the evaluation point. This includes the window at order zero. -/
theorem tsupport_iteratedDeriv_shiftWindow_center_subset (n : ℕ) {T : ℝ}
    (hT : 0 < T) (a : ℝ) :
    tsupport (fun s => iteratedDeriv n (normalizedShiftWindow T s) a) ⊆ Metric.closedBall a T := by
  refine closure_minimal (fun s hs => ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq]
  by_contra! hout
  have harg : (a - s) / T ∉ Metric.closedBall (0 : ℝ) 1 := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hT, not_le]
    exact (lt_div_iff₀ hT).2 (by rwa [one_mul, abs_sub_comm])
  have hzero : iteratedDeriv n shiftWindowBump ((a - s) / T) = 0 := by
    by_contra hne
    exact harg (tsupport_shiftWindowBump_subset (tsupport_iteratedDeriv_subset_base n _
      (subset_closure (show (a - s) / T ∈ Function.support
        (iteratedDeriv n shiftWindowBump) from hne))))
  exact hs ((iteratedDeriv_shiftWindow n T s a).trans (by rw [hzero, mul_zero]))

/-- Every time derivative vanishes when the center is more than one scale away. -/
theorem iteratedDeriv_shiftWindow_eq_zero_of_lt_abs_sub (n : ℕ) {T s a : ℝ}
    (hT : 0 < T) (h : T < |s - a|) : iteratedDeriv n (normalizedShiftWindow T s) a = 0 := by
  by_contra hne
  have hs := tsupport_iteratedDeriv_shiftWindow_center_subset n hT a
    (subset_closure (show s ∈ Function.support
      (fun s => iteratedDeriv n (normalizedShiftWindow T s) a) from hne))
  exact h.not_ge (by simpa only [Metric.mem_closedBall, Real.dist_eq] using hs)

/-- At fixed center, every time derivative is supported in the closed window interval. -/
theorem tsupport_iteratedDeriv_shiftWindow_subset (n : ℕ) {T : ℝ}
    (hT : 0 < T) (s : ℝ) :
    tsupport (iteratedDeriv n (normalizedShiftWindow T s)) ⊆ Metric.closedBall s T := by
  refine closure_minimal (fun a ha => ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm]
  exact le_of_not_gt fun h => ha (iteratedDeriv_shiftWindow_eq_zero_of_lt_abs_sub n hT h)

/-- For fixed evaluation point, the squared time derivatives are integrable over centers. -/
theorem integrable_iteratedDeriv_shiftWindow_sq (n : ℕ) {T : ℝ} (hT : 0 < T) (a : ℝ) :
    Integrable (fun s => iteratedDeriv n (normalizedShiftWindow T s) a ^ 2) := by
  have hc : Continuous (fun s => iteratedDeriv n (normalizedShiftWindow T s) a ^ 2) :=
    ((contDiff_iteratedDeriv_shiftWindow_joint n T).continuous.comp
      (continuous_id.prodMk continuous_const)).pow 2
  have hs : HasCompactSupport (fun s => iteratedDeriv n (normalizedShiftWindow T s) a) :=
    (isCompact_closedBall a T).of_isClosed_subset isClosed_closure
      (tsupport_iteratedDeriv_shiftWindow_center_subset n hT a)
  exact hc.integrable_of_hasCompactSupport
    (hs.comp_left (g := fun y : ℝ => y ^ 2) (by simp))

private theorem integral_comp_shift_div (f : ℝ → ℝ) {T : ℝ} (hT : 0 < T) (a : ℝ) :
    (∫ s, f ((a - s) / T)) = T * ∫ x, f x := by
  have hshift : (∫ s, f ((a - s) / T)) = ∫ s, f (s / T) :=
    integral_sub_left_eq_self (fun s => f (s / T)) volume a
  rw [hshift, Measure.integral_comp_div, abs_of_pos hT, smul_eq_mul]

/-- Squared time derivatives integrated over centers separate into a scale factor and
the fixed squared derivative integral of the profile. -/
theorem integral_iteratedDeriv_shiftWindow_sq (n : ℕ) {T : ℝ} (hT : 0 < T) (a : ℝ) :
    (∫ s, iteratedDeriv n (normalizedShiftWindow T s) a ^ 2) =
      ((T⁻¹ ^ n) ^ 2 * T) * ∫ x, iteratedDeriv n shiftWindowBump x ^ 2 := by
  simp_rw [iteratedDeriv_shiftWindow, mul_pow]
  rw [integral_const_mul, integral_comp_shift_div (fun x => iteratedDeriv n shiftWindowBump x ^ 2)
    hT a, mul_assoc]

/-- The squared window has integral T over all centers. -/
theorem integral_shiftWindow_sq {T : ℝ} (hT : 0 < T) (a : ℝ) :
    (∫ s, normalizedShiftWindow T s a ^ 2) = T := by
  simpa only [iteratedDeriv_zero, pow_zero, one_pow, one_mul, integral_shiftWindowBump_sq,
    mul_one] using integral_iteratedDeriv_shiftWindow_sq 0 hT a

/-- The first time derivative has squared integral over centers scaling as T⁻¹. -/
theorem integral_deriv_shiftWindow_sq {T : ℝ} (hT : 0 < T) (a : ℝ) :
    (∫ s, deriv (normalizedShiftWindow T s) a ^ 2) = T⁻¹ * ∫ x, deriv shiftWindowBump x ^ 2 := by
  have hscale : (T⁻¹) ^ 2 * T = T⁻¹ := by field_simp
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero, pow_one, hscale] using
    integral_iteratedDeriv_shiftWindow_sq 1 hT a

/-- The second time derivative has squared integral over centers scaling as 1 / T³. -/
theorem integral_deriv_deriv_shiftWindow_sq {T : ℝ} (hT : 0 < T) (a : ℝ) :
    (∫ s, deriv (deriv (normalizedShiftWindow T s)) a ^ 2) =
      (T ^ 3)⁻¹ * ∫ x, deriv (deriv shiftWindowBump) x ^ 2 := by
  have hscale : ((T⁻¹) ^ 2) ^ 2 * T = (T ^ 3)⁻¹ := by field_simp
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
    (integral_iteratedDeriv_shiftWindow_sq 2 hT a).trans
      (congrArg (fun c : ℝ => c * ∫ x, iteratedDeriv 2 shiftWindowBump x ^ 2) hscale)

end NLW

end
