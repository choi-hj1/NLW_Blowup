module

public import NLW.Statement
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Overlap of two translates of a spatial window

The overlap deficit of an L²-normalized window is half the squared distance
between its two translates. Lipschitz regularity bounds this deficit quadratically
in the shift. Reflection symmetry gives cancellation of the first moments.
-/

public section

namespace NLW

open MeasureTheory Set Metric
open scoped NNReal

/-- The product of a spatial window at the two opposite translates of a point. -/
@[expose] def windowOverlap (χ : Space → ℝ) (r t : Space) : ℝ :=
  χ (t + r) * χ (t - r)

/-- An even window gives an even overlap in the spatial variable. -/
theorem windowOverlap_even {χ : Space → ℝ} (h_even : Function.Even χ) (r : Space) :
    Function.Even (windowOverlap χ r) := by
  intro t
  have hplus : -t + r = -(t - r) := by abel
  have hminus : -t - r = -(t + r) := by abel
  rw [windowOverlap, hplus, hminus, h_even (t - r), h_even (t + r),
    windowOverlap, mul_comm]

/-- A nonnegative window gives a nonnegative overlap. -/
theorem windowOverlap_nonneg {χ : Space → ℝ} (h_nonneg : ∀ t, 0 ≤ χ t) (r t : Space) :
    0 ≤ windowOverlap χ r t :=
  mul_nonneg (h_nonneg _) (h_nonneg _)

/-- The overlap is supported in the closed unit ball when the window is. -/
theorem support_windowOverlap_subset {χ : Space → ℝ}
    (h_support : Function.support χ ⊆ closedBall 0 1) (r : Space) :
    Function.support (windowOverlap χ r) ⊆ closedBall 0 1 := by
  intro t ht
  have hmul : χ (t + r) * χ (t - r) ≠ 0 := ht
  have hplus := h_support (left_ne_zero_of_mul hmul)
  have hminus := h_support (right_ne_zero_of_mul hmul)
  simp only [mem_closedBall, dist_eq_norm, sub_zero] at hplus hminus ⊢
  have hsum : (t + r) + (t - r) = (2 : ℝ) • t := by
    rw [two_smul, sub_eq_add_neg]
    abel
  have htriangle := norm_add_le (t + r) (t - r)
  rw [hsum, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htriangle
  linarith only [htriangle, hplus, hminus]

/-- The overlap vanishes outside the closed unit ball. -/
theorem windowOverlap_eq_zero_of_one_lt_norm {χ : Space → ℝ}
    (h_support : Function.support χ ⊆ closedBall 0 1) (r : Space) {t : Space}
    (ht : 1 < ‖t‖) : windowOverlap χ r t = 0 := by
  by_contra h
  have hm := support_windowOverlap_subset h_support r h
  exact ht.not_ge (by simpa only [mem_closedBall, dist_eq_norm, sub_zero] using hm)

/-- The overlap of a continuous window is continuous. -/
theorem continuous_windowOverlap {χ : Space → ℝ} (hχ : Continuous χ) (r : Space) :
    Continuous (windowOverlap χ r) :=
  (hχ.comp (continuous_id.add continuous_const)).mul
    (hχ.comp (continuous_id.sub continuous_const))

/-- The overlap of a continuous unit-ball window is integrable. -/
theorem integrable_windowOverlap {χ : Space → ℝ} (hχ : Continuous χ)
    (h_support : Function.support χ ⊆ closedBall 0 1) (r : Space) :
    Integrable (windowOverlap χ r) :=
  (continuous_windowOverlap hχ r).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
      (support_windowOverlap_subset h_support r))

/-- The deficit of a normalized overlap is exactly half the squared difference
of the two translates. -/
theorem one_sub_integral_windowOverlap {χ : Space → ℝ} (hχ : Continuous χ)
    (h_support : Function.support χ ⊆ closedBall 0 1)
    (h_norm : (∫ t, χ t ^ 2) = 1) (r : Space) :
    1 - (∫ t, windowOverlap χ r t) = (1 / 2 : ℝ) * ∫ t, (χ (t + r) - χ (t - r)) ^ 2 := by
  have h_sq : Integrable (fun t ↦ χ t ^ 2) := by
    apply (hχ.pow 2).integrable_of_hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) ?_
    intro t ht
    apply h_support
    intro h
    apply ht
    change χ t ^ 2 = 0
    simp only [h, pow_two, mul_zero]
  have h_expand : (fun t ↦ (χ (t + r) - χ (t - r)) ^ 2) =
      fun t ↦ (χ (t + r) ^ 2 + χ (t - r) ^ 2) - 2 * windowOverlap χ r t := by
    funext t
    unfold windowOverlap
    ring
  have h_split := integral_sub ((h_sq.comp_add_right r).add (h_sq.comp_sub_right r))
    ((integrable_windowOverlap hχ h_support r).const_mul 2)
  simp only [Pi.add_apply] at h_split
  rw [h_expand, h_split,
    integral_add (h_sq.comp_add_right r) (h_sq.comp_sub_right r), integral_const_mul,
    integral_add_right_eq_self (fun t ↦ χ t ^ 2) r,
    integral_sub_right_eq_self (fun t ↦ χ t ^ 2) r, h_norm]
  ring

/-- The normalized overlap has mass at most one. -/
theorem integral_windowOverlap_le_one {χ : Space → ℝ} (hχ : Continuous χ)
    (h_support : Function.support χ ⊆ closedBall 0 1)
    (h_norm : (∫ t, χ t ^ 2) = 1) (r : Space) :
    (∫ t, windowOverlap χ r t) ≤ 1 := by
  rw [← sub_nonneg, one_sub_integral_windowOverlap hχ h_support h_norm r]
  exact mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- The overlap of a nonnegative window has nonnegative mass. -/
theorem integral_windowOverlap_nonneg {χ : Space → ℝ} (h_nonneg : ∀ t, 0 ≤ χ t) (r : Space) :
    0 ≤ ∫ t, windowOverlap χ r t :=
  integral_nonneg (windowOverlap_nonneg h_nonneg r)

private theorem volume_real_closedBall_one (r : Space) :
    volume.real (closedBall r 1) = volume.real (closedBall (0 : Space) 1) := by
  have h_ball : closedBall r 1 = (fun t : Space ↦ t + (-r)) ⁻¹' closedBall 0 1 := by
    ext t
    simp only [mem_closedBall, dist_eq_norm, mem_preimage, sub_eq_add_neg, neg_zero, add_zero]
  unfold Measure.real
  rw [h_ball, measure_preimage_add_right]

/-- For every shift, the normalized overlap deficit is bounded by four times the volume
of the unit ball times the squares of the Lipschitz constant and the shift norm. -/
theorem one_sub_integral_windowOverlap_le {χ : Space → ℝ} {K : ℝ≥0}
    (hχ : LipschitzWith K χ) (h_support : Function.support χ ⊆ closedBall 0 1)
    (h_norm : (∫ t, χ t ^ 2) = 1) (r : Space) :
    1 - (∫ t, windowOverlap χ r t) ≤
      4 * volume.real (closedBall (0 : Space) 1) * (K : ℝ) ^ 2 * ‖r‖ ^ 2 := by
  let U := closedBall (-r) 1 ∪ closedBall r 1
  have hU : IsCompact U := (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  have h_zero (t : Space) (ht : t ∉ U) : (χ (t + r) - χ (t - r)) ^ 2 = 0 := by
    have hplus : χ (t + r) = 0 := by
      by_contra h
      apply ht
      refine Or.inl ?_
      simpa only [mem_closedBall, dist_eq_norm, sub_zero, sub_neg_eq_add] using h_support h
    have hminus : χ (t - r) = 0 := by
      by_contra h
      apply ht
      refine Or.inr ?_
      simpa only [mem_closedBall, dist_eq_norm, sub_zero] using h_support h
    rw [hplus, hminus, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have h_bound (t : Space) : (χ (t + r) - χ (t - r)) ^ 2 ≤ (2 * (K : ℝ) * ‖r‖) ^ 2 := by
    have h_dist := hχ.dist_le_mul (t + r) (t - r)
    have h_sub : (t + r) - (t - r) = (2 : ℝ) • r := by
      rw [two_smul]
      abel
    rw [dist_eq_norm, dist_eq_norm, h_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h_dist
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr
      (by simpa only [Real.norm_eq_abs, ← mul_assoc, mul_comm (K : ℝ) 2] using h_dist)
  have h_cont : Continuous (fun t ↦ (χ (t + r) - χ (t - r)) ^ 2) :=
    ((hχ.continuous.comp (continuous_id.add continuous_const)).sub
      (hχ.continuous.comp (continuous_id.sub continuous_const))).pow 2
  have h_integral :
      (∫ t, (χ (t + r) - χ (t - r)) ^ 2) ≤ volume.real U * (2 * (K : ℝ) * ‖r‖) ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h_zero, ← smul_eq_mul,
      ← setIntegral_const]
    exact integral_mono (h_cont.continuousOn.integrableOn_compact hU)
      (integrableOn_const hU.measure_ne_top) h_bound
  have h_vol : volume.real U ≤ 2 * volume.real (closedBall (0 : Space) 1) := by
    calc
      volume.real U ≤ volume.real (closedBall (-r) 1) + volume.real (closedBall r 1) :=
        measureReal_union_le _ _
      _ = _ := by rw [volume_real_closedBall_one (-r), volume_real_closedBall_one r, two_mul]
  rw [one_sub_integral_windowOverlap hχ.continuous h_support h_norm]
  calc
    _ ≤ (1 / 2 : ℝ) * (volume.real U * (2 * (K : ℝ) * ‖r‖) ^ 2) :=
      mul_le_mul_of_nonneg_left h_integral (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (2 * volume.real (closedBall (0 : Space) 1) * (2 * (K : ℝ) * ‖r‖) ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_vol (sq_nonneg _)) (by norm_num)
    _ = _ := by ring

/-- The first-moment integrand against a continuous real-linear functional is integrable. -/
theorem integrable_windowOverlap_first_moment {χ : Space → ℝ} (hχ : Continuous χ)
    (h_support : Function.support χ ⊆ closedBall 0 1) (r : Space) (L : Space →L[ℝ] ℝ) :
    Integrable (fun t ↦ L t * windowOverlap χ r t) := by
  have h_compact := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Space) 1) (support_windowOverlap_subset h_support r)
  exact (L.continuous.mul (continuous_windowOverlap hχ r)).integrable_of_hasCompactSupport
    (h_compact.mul_left (f := fun t ↦ L t))

/-- Every first moment against a continuous real-linear functional vanishes by reflection. -/
theorem integral_windowOverlap_first_moment_eq_zero {χ : Space → ℝ}
    (h_even : Function.Even χ) (r : Space) (L : Space →L[ℝ] ℝ) :
    (∫ t, L t * windowOverlap χ r t) = 0 := by
  have h_reflect := integral_neg_eq_self (fun t ↦ L t * windowOverlap χ r t) volume
  have h_symm (t : Space) : windowOverlap χ r (-t) = windowOverlap χ r t :=
    windowOverlap_even h_even r t
  simp only [map_neg, h_symm, neg_mul, integral_neg] at h_reflect
  linarith only [h_reflect]

end NLW
