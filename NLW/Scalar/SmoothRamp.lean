module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! # Smooth ramps

Integrating a stretched smooth transition gives the ramps used to increase the
temporal weight. A compact-interval bound for the derivative of the transition
gives a single choice of durations for a sequence of curvature tolerances.
-/

public section

open Set
open scoped ContDiff Topology

namespace NLW

/-- The ramp obtained by integrating the transition stretched to duration `T`. -/
@[expose] noncomputable def smoothRamp (T t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.smoothTransition (s / T)

/-- The first derivative is the stretched smooth transition. -/
theorem hasDerivAt_smoothRamp (T t : ℝ) :
    HasDerivAt (smoothRamp T) (Real.smoothTransition (t / T)) t := by
  have hc : Continuous (fun s : ℝ => Real.smoothTransition (s / T)) :=
    Real.smoothTransition.continuous.comp (continuous_id.div_const T)
  exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt

/-- The derivative of the ramp equals the transition at the rescaled time. -/
theorem deriv_smoothRamp (T t : ℝ) :
    deriv (smoothRamp T) t = Real.smoothTransition (t / T) :=
  (hasDerivAt_smoothRamp T t).deriv

/-- The ramp is smooth on the full real line. -/
theorem contDiff_smoothRamp (T : ℝ) : ContDiff ℝ ∞ (smoothRamp T) := by
  refine contDiff_infty_iff_deriv.2 ⟨fun t => (hasDerivAt_smoothRamp T t).differentiableAt, ?_⟩
  rw [show deriv (smoothRamp T) = (fun t => Real.smoothTransition (t / T)) from
    funext (deriv_smoothRamp T)]
  exact Real.smoothTransition.contDiff.comp (contDiff_id.div_const T)

/-- A ramp with positive duration vanishes on the nonpositive half-line. -/
theorem smoothRamp_eq_zero_of_nonpos {T t : ℝ} (hT : 0 < T) (ht : t ≤ 0) :
    smoothRamp T t = 0 := by
  unfold smoothRamp
  calc
    (∫ s in (0 : ℝ)..t, Real.smoothTransition (s / T)) = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_ge ht]
      exact fun s hs => Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs.2 hT.le)
    _ = 0 := by simp

/-- The derivative of a ramp lies in the closed unit interval. -/
theorem deriv_smoothRamp_mem_Icc (T t : ℝ) :
    deriv (smoothRamp T) t ∈ Icc (0 : ℝ) 1 := by
  rw [deriv_smoothRamp]
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The ramp has unit slope at and after the end of its transition. -/
theorem deriv_smoothRamp_eq_one_of_le {T t : ℝ} (hT : 0 < T) (ht : T ≤ t) :
    deriv (smoothRamp T) t = 1 := by
  rw [deriv_smoothRamp]
  exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hT).2 (by simpa only [one_mul] using ht))

/-- A ramp with positive duration lies between zero and the positive part of time. -/
theorem smoothRamp_mem_Icc {T : ℝ} (hT : 0 < T) (t : ℝ) :
    smoothRamp T t ∈ Icc (0 : ℝ) (max t 0) := by
  obtain ht | ht := le_total t 0
  · rw [smoothRamp_eq_zero_of_nonpos hT ht, max_eq_right ht]
    exact ⟨le_rfl, le_rfl⟩
  · rw [max_eq_left ht]
    have hc : Continuous (fun s : ℝ => Real.smoothTransition (s / T)) :=
      Real.smoothTransition.continuous.comp (continuous_id.div_const T)
    refine ⟨intervalIntegral.integral_nonneg_of_forall ht
      (fun s => Real.smoothTransition.nonneg (s / T)), ?_⟩
    calc
      smoothRamp T t ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
        intervalIntegral.integral_mono ht (hc.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) (fun s => Real.smoothTransition.le_one (s / T))
      _ = t := by simp [intervalIntegral.integral_const, smul_eq_mul]

/-- The second derivative scales inversely with the duration of the ramp. -/
theorem deriv_deriv_smoothRamp (T t : ℝ) :
    deriv (deriv (smoothRamp T)) t = deriv Real.smoothTransition (t / T) / T := by
  rw [show deriv (smoothRamp T) = (fun s => Real.smoothTransition (s / T)) from
    funext (deriv_smoothRamp T)]
  have hd : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
  simpa only [Function.comp_def, div_eq_mul_inv, one_mul] using
    ((hd (t / T)).hasDerivAt.comp t ((hasDerivAt_id' t).div_const T)).deriv

/-- The absolute derivative of the unscaled transition has a global nonnegative bound.
The extreme value theorem gives the bound on `[0, 1]`, and the derivative vanishes outside it. -/
theorem exists_abs_deriv_smoothTransition_le :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := by
  have hc : Continuous (fun t : ℝ => |deriv Real.smoothTransition t|) :=
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).abs
  obtain ⟨x, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (zero_le_one : (0 : ℝ) ≤ 1)) hc.continuousOn
  refine ⟨|deriv Real.smoothTransition x|, abs_nonneg _, fun t => ?_⟩
  by_cases ht₀ : t < 0
  · have hd : HasDerivAt Real.smoothTransition 0 t := by
      apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds ht₀] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    rw [hd.deriv, abs_zero]
    exact abs_nonneg _
  by_cases ht₁ : 1 < t
  · have hd : HasDerivAt Real.smoothTransition 0 t := by
      apply (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds ht₁] with y hy
      exact Real.smoothTransition.one_of_one_le hy.le
    rw [hd.deriv, abs_zero]
    exact abs_nonneg _
  exact hmax ⟨le_of_not_gt ht₀, le_of_not_gt ht₁⟩

/-- For each positive tolerance there is a positive duration. The associated integral ramp
is smooth on the real line, vanishes at nonpositive times, and has slope in `[0, 1]` with
unit slope from the end of the transition onwards. Its value lies in `[0, max t 0]`.
The scaled curvature is uniformly at most half the specified tolerance. -/
theorem exists_smooth_ramp_sequence {ν : ℝ} (hν : 0 < ν) {τ : ℕ → ℝ}
    (hτ : ∀ i, 0 < τ i) :
    ∃ T : ℕ → ℝ, ∀ i,
      let S := smoothRamp (T i)
      0 < T i ∧ ContDiff ℝ ∞ S ∧
        (∀ t ≤ 0, S t = 0) ∧
        (∀ t, deriv S t ∈ Icc (0 : ℝ) 1) ∧
        (∀ t, T i ≤ t → deriv S t = 1) ∧
        (∀ t, S t ∈ Icc (0 : ℝ) (max t 0)) ∧
        (∀ t, ν * |deriv (deriv S) t| ≤ τ i / 2 ∧ ν * |deriv (deriv S) t| < τ i) := by
  obtain ⟨M, hM, hbound⟩ := exists_abs_deriv_smoothTransition_le
  refine ⟨fun i => (2 * (ν * M) + τ i) / τ i, fun i => ?_⟩
  let T := (2 * (ν * M) + τ i) / τ i
  change 0 < T ∧ ContDiff ℝ ∞ (smoothRamp T) ∧ _
  have hνM : 0 ≤ ν * M := mul_nonneg hν.le hM
  have hT : 0 < T :=
    div_pos (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) hνM) (hτ i)) (hτ i)
  refine ⟨hT, contDiff_smoothRamp T, fun _ ht => smoothRamp_eq_zero_of_nonpos hT ht,
    deriv_smoothRamp_mem_Icc T, fun _ ht => deriv_smoothRamp_eq_one_of_le hT ht,
    smoothRamp_mem_Icc hT, fun t => ?_⟩
  have hscale : T * τ i = 2 * (ν * M) + τ i := div_mul_cancel₀ _ (hτ i).ne'
  have hcurv : ν * |deriv (deriv (smoothRamp T)) t| ≤ τ i / 2 := by
    rw [deriv_deriv_smoothRamp, abs_div, abs_of_pos hT, ← mul_div_assoc]
    apply (div_le_iff₀ hT).2
    calc
      ν * |deriv Real.smoothTransition (t / T)| ≤ ν * M :=
        mul_le_mul_of_nonneg_left (hbound _) hν.le
      _ ≤ τ i / 2 * T := by
        rw [div_mul_eq_mul_div, mul_comm (τ i) T, hscale]
        linarith only [hτ i]
  exact ⟨hcurv, hcurv.trans_lt (by linarith only [hτ i])⟩

end NLW
