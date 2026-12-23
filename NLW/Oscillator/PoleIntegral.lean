module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Regularized pole integral

The principal inverse square root splits into a constant term and a quadratic
remainder. The regularized integral retains this splitting at the origin.
-/

public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace NLW

/-- The principal inverse square root used in the pole integral. -/
@[expose] noncomputable def poleG (q : ℂ) : ℂ :=
  (1 - q ^ 2) ^ (-(1 / 2) : ℂ)

/-- The regular factor in the quadratic remainder of the inverse square root. -/
@[expose] noncomputable def poleB (q : ℂ) : ℂ :=
  poleG q ^ 2 / (poleG q + 1)

/-- The regularized integral coefficient of the quadratic remainder. -/
@[expose] noncomputable def poleD (s : ℝ) (q : ℂ) : ℂ :=
  ((1 - 2 * s : ℝ) : ℂ) *
    ∫ t in (0 : ℝ)..1, (↑(t ^ (2 - 2 * s)) : ℂ) * poleB ((t : ℂ) * q)

/-- The normalized integral factor in the local pole coordinate. -/
@[expose] noncomputable def poleA (s : ℝ) (q : ℂ) : ℂ :=
  1 + q ^ 2 * poleD s q

/-- The principal inverse square root takes the value one at the origin. -/
@[simp] theorem poleG_zero : poleG 0 = 1 := by
  simp [poleG]

/-- The quadratic remainder coefficient takes the value one half at the origin. -/
@[simp] theorem poleB_zero : poleB 0 = 1 / 2 := by
  norm_num [poleB, poleG_zero]

/-- The normalized pole factor equals one at the origin for every parameter. -/
@[simp] theorem poleA_zero (s : ℝ) : poleA s 0 = 1 := by
  simp [poleA]

private theorem pole_mem_slitPlane {q : ℂ} (hq : ‖q‖ < 1) :
    1 - q ^ 2 ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_of_norm_lt_one (z := -(q ^ 2 : ℂ))
  rw [norm_neg, norm_pow]
  nlinarith only [hq, norm_nonneg q, mul_nonneg (norm_nonneg q) (sub_nonneg.mpr hq.le)]

private theorem poleG_sq {q : ℂ} (hq : ‖q‖ < 1) :
    poleG q ^ 2 = (1 - q ^ 2)⁻¹ := by
  have hn := Complex.slitPlane_ne_zero (pole_mem_slitPlane hq)
  rw [poleG, pow_two, ← Complex.cpow_add _ _ hn]
  rw [show (-(1 / 2) : ℂ) + -(1 / 2) = -1 by ring, Complex.cpow_neg_one]

private theorem poleG_add_one_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : poleG q + 1 ≠ 0 := by
  intro h
  have he : poleG q = -1 := eq_neg_of_add_eq_zero_left h
  have hi := poleG_sq hq
  rw [he, neg_sq, one_pow] at hi
  have hz : 1 - q ^ 2 = 1 := by
    rw [← inv_inv (1 - q ^ 2 : ℂ), ← hi, inv_one]
  have hq0 : q = 0 := by
    apply sq_eq_zero_iff.mp
    exact sub_eq_zero.mp (by linear_combination -hz)
  subst q
  simp at h

/-- On the unit disk the inverse square root has the exact quadratic remainder. -/
theorem poleG_sub_one {q : ℂ} (hq : ‖q‖ < 1) :
    poleG q - 1 = q ^ 2 * poleB q := by
  have hn := Complex.slitPlane_ne_zero (pole_mem_slitPlane hq)
  have he : poleG q ^ 2 * (1 - q ^ 2) = 1 := by
    rw [poleG_sq hq, inv_mul_cancel₀ hn]
  unfold poleB
  rw [← mul_div_assoc]
  apply (eq_div_iff (poleG_add_one_ne_zero hq)).2
  linear_combination he

private theorem differentiableAt_poleG {q : ℂ} (hq : ‖q‖ < 1) :
    DifferentiableAt ℂ poleG q :=
  (differentiableAt_const _ |>.sub (differentiableAt_id.pow 2)).cpow_const
    (pole_mem_slitPlane hq)

/-- The inverse square root is holomorphic throughout the open unit disk. -/
theorem analyticOnNhd_poleG : AnalyticOnNhd ℂ poleG (Metric.ball 0 1) :=
  DifferentiableOn.analyticOnNhd (fun q hq =>
    have hq' : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
    (differentiableAt_poleG hq').differentiableWithinAt) Metric.isOpen_ball

/-- The regular factor is holomorphic throughout the open unit disk. -/
theorem analyticOnNhd_poleB : AnalyticOnNhd ℂ poleB (Metric.ball 0 1) := by
  intro q hq
  have hq' : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
  have hg := analyticOnNhd_poleG q hq
  exact (hg.pow 2).div (hg.add analyticAt_const) (poleG_add_one_ne_zero hq')

private theorem norm_mul_le_of_mem_unitInterval {q : ℂ} {t : ℝ} (ht : t ∈ Icc 0 1) :
    ‖(t : ℂ) * q‖ ≤ ‖q‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

private theorem continuousOn_pole_comp {f : ℂ → ℂ} {q : ℂ} (hq : ‖q‖ < 1)
    (hf : ContinuousOn f (Metric.ball 0 1)) :
    ContinuousOn (fun t : ℝ => f ((t : ℂ) * q)) (Icc 0 1) := by
  apply hf.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
  intro t ht
  simpa [Metric.mem_ball, dist_zero_right] using (norm_mul_le_of_mem_unitInterval (q := q) ht).trans_lt hq

private theorem intervalIntegrable_pole_rpow (r : ℝ) (hr : -1 < r) :
    IntervalIntegrable (fun t : ℝ => (↑(t ^ r) : ℂ)) volume 0 1 :=
  intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp
    (intervalIntegral.intervalIntegrable_rpow' hr)).ofReal)

private theorem intervalIntegrable_poleB {s : ℝ} {q : ℂ} (hs : s < 1) (hq : ‖q‖ < 1) :
    IntervalIntegrable (fun t : ℝ => (↑(t ^ (2 - 2 * s)) : ℂ) * poleB ((t : ℂ) * q))
      volume 0 1 := by
  apply (intervalIntegrable_pole_rpow _ (by linarith)).mul_continuousOn
  rw [uIcc_of_le zero_le_one]
  exact continuousOn_pole_comp hq analyticOnNhd_poleB.continuousOn

/-- The regularized expression agrees exactly with the unregularized pole integral. -/
theorem poleA_eq_integral {s : ℝ} {q : ℂ} (hs : s < 1 / 2) (hq : ‖q‖ ≤ 1 / 4) :
    poleA s q = ((1 - 2 * s : ℝ) : ℂ) *
      ∫ t in (0 : ℝ)..1, (↑(t ^ (-2 * s)) : ℂ) * poleG ((t : ℂ) * q) := by
  have hq' : ‖q‖ < 1 := hq.trans_lt (by norm_num)
  have hr : -1 < -2 * s := by linarith
  have ha : 0 < 1 - 2 * s := by linarith
  have hpow : (∫ t in (0 : ℝ)..1, (↑(t ^ (-2 * s)) : ℂ)) =
      (((1 - 2 * s)⁻¹ : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal, integral_rpow (Or.inl hr),
      Real.one_rpow, Real.zero_rpow (by linarith : -2 * s + 1 ≠ 0), sub_zero, one_div]
    congr 2
    ring
  have hsplit : (∫ t in (0 : ℝ)..1, (↑(t ^ (-2 * s)) : ℂ) * poleG ((t : ℂ) * q)) =
      ∫ t in (0 : ℝ)..1, (↑(t ^ (-2 * s)) : ℂ) +
        q ^ 2 * ((↑(t ^ (2 - 2 * s)) : ℂ) * poleB ((t : ℂ) * q)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    dsimp only
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hg := poleG_sub_one ((norm_mul_le_of_mem_unitInterval (q := q) ht').trans_lt hq')
    rw [show poleG ((t : ℂ) * q) = 1 + ((t : ℂ) * q) ^ 2 * poleB ((t : ℂ) * q) by
      linear_combination hg]
    rw [show (2 - 2 * s : ℝ) = -2 * s + 2 by ring, Real.rpow_add ht.1,
      Real.rpow_two, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  rw [hsplit, intervalIntegral.integral_add (intervalIntegrable_pole_rpow _ hr)
    ((intervalIntegrable_poleB (by linarith) hq').const_mul _),
    intervalIntegral.integral_const_mul, hpow, poleA, poleD, mul_add]
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one]
  ring

private theorem poleB_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℂ, ‖q‖ ≤ 1 / 2 → ‖poleB q‖ ≤ C ∧ ‖deriv poleB q‖ ≤ C := by
  have hdisk : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ Metric.ball 0 1 := by
    intro q hq
    rw [Metric.mem_closedBall] at hq
    exact Metric.mem_ball.mpr (hq.trans_lt (by norm_num))
  have h₁ := isCompact_closedBall (0 : ℂ) (1 / 2) |>.bddAbove_image
    (analyticOnNhd_poleB.continuousOn.norm.mono hdisk)
  have h₂ := isCompact_closedBall (0 : ℂ) (1 / 2) |>.bddAbove_image
    (analyticOnNhd_poleB.deriv.continuousOn.norm.mono hdisk)
  obtain ⟨C₁, h₁⟩ := h₁
  obtain ⟨C₂, h₂⟩ := h₂
  refine ⟨max 1 (max C₁ C₂), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro q hq
  have hm : q ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hq
  exact ⟨(h₁ ⟨q, hm, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (h₂ ⟨q, hm, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

private theorem norm_pole_rpow_le_one {s t : ℝ} (hs : s < 1) (ht : t ∈ Icc 0 1) :
    ‖(↑(t ^ (2 - 2 * s)) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.1 _)]
  exact Real.rpow_le_one ht.1 ht.2 (by linarith)

/-- The complex derivative is given by differentiating the regular factor inside the integral. -/
theorem hasDerivAt_poleD {s : ℝ} {q : ℂ} (hs : s < 1) (hq : ‖q‖ < 1 / 2) :
    HasDerivAt (poleD s) (((1 - 2 * s : ℝ) : ℂ) *
      ∫ t in (0 : ℝ)..1, (↑(t ^ (2 - 2 * s)) : ℂ) *
        (deriv poleB ((t : ℂ) * q) * (t : ℂ))) q := by
  let U := Metric.ball (0 : ℂ) (1 / 2)
  have hqU : q ∈ U := by simpa [U, Metric.mem_ball, dist_zero_right] using hq
  have hu (z : ℂ) (hz : z ∈ U) : ‖z‖ < 1 / 2 := by
    simpa [U, Metric.mem_ball, dist_zero_right] using hz
  obtain ⟨C, hC, hbound⟩ := poleB_bounds
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  have ht_ae : ∀ᵐ t ∂μ, t ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hInt (z : ℂ) (hz : z ∈ U) :
      Integrable (fun t : ℝ => (↑(t ^ (2 - 2 * s)) : ℂ) * poleB ((t : ℂ) * z)) μ := by
    have h := intervalIntegrable_iff.mp
      (intervalIntegrable_poleB hs ((hu z hz).trans (by norm_num)))
    simpa [μ, uIoc_of_le zero_le_one, IntegrableOn] using h
  have hDerivInt :
      IntervalIntegrable (fun t : ℝ => (↑(t ^ (2 - 2 * s)) : ℂ) *
        (deriv poleB ((t : ℂ) * q) * (t : ℂ))) volume 0 1 := by
    apply (intervalIntegrable_pole_rpow _ (by linarith)).mul_continuousOn
    rw [uIcc_of_le zero_le_one]
    exact (continuousOn_pole_comp (hq.trans (by norm_num))
      analyticOnNhd_poleB.deriv.continuousOn).mul Complex.continuous_ofReal.continuousOn
  have hMeas : AEStronglyMeasurable (fun t : ℝ => (↑(t ^ (2 - 2 * s)) : ℂ) *
        (deriv poleB ((t : ℂ) * q) * (t : ℂ))) μ := by
    have h := (intervalIntegrable_iff.mp hDerivInt).aestronglyMeasurable
    simpa [μ, uIoc_of_le zero_le_one, IntegrableOn] using h
  unfold poleD
  simp only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  apply HasDerivAt.const_mul
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (s := U)
    (F := fun z t => (↑(t ^ (2 - 2 * s)) : ℂ) * poleB ((t : ℂ) * z))
    (F' := fun z t => (↑(t ^ (2 - 2 * s)) : ℂ) * (deriv poleB ((t : ℂ) * z) * (t : ℂ)))
    (bound := fun _ => C) (Metric.isOpen_ball.mem_nhds hqU) ?_ (hInt q hqU)
    hMeas ?_ (integrable_const C) ?_).2
  · filter_upwards [Metric.isOpen_ball.mem_nhds hqU] with z hz
    exact (hInt z hz).aestronglyMeasurable
  · filter_upwards [ht_ae] with t ht z hz
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hb := (hbound _ ((norm_mul_le_of_mem_unitInterval ht').trans (hu z hz).le)).2
    rw [norm_mul, norm_mul, Complex.norm_real t, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) ht.1.le) (norm_pole_rpow_le_one hs ht')).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ht.2).trans hb)
  · filter_upwards [ht_ae] with t ht z hz
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hz' : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using
        (norm_mul_le_of_mem_unitInterval (q := z) ht').trans_lt ((hu z hz).trans (by norm_num))
    have h := (analyticOnNhd_poleB _ hz').differentiableAt.hasDerivAt
    have hm : HasDerivAt (fun p : ℂ => (t : ℂ) * p) (t : ℂ) z := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul (t : ℂ)
    exact (h.comp z hm).const_mul _

/-- For each parameter below one the regularized integral is holomorphic on the disk. -/
theorem analyticOnNhd_poleD {s : ℝ} (hs : s < 1) :
    AnalyticOnNhd ℂ (poleD s) (Metric.ball 0 (1 / 2)) :=
  DifferentiableOn.analyticOnNhd (fun q hq =>
    have hq' : ‖q‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hq
    (hasDerivAt_poleD hs hq').differentiableAt.differentiableWithinAt) Metric.isOpen_ball

/-- The normalized pole factor inherits holomorphicity from the regularized integral. -/
theorem analyticOnNhd_poleA {s : ℝ} (hs : s < 1) :
    AnalyticOnNhd ℂ (poleA s) (Metric.ball 0 (1 / 2)) := fun q hq =>
  analyticAt_const.add ((analyticAt_id.pow 2).mul (analyticOnNhd_poleD hs q hq))

/-- The regularized integral and its complex derivative share a uniform bound on the closed disk. -/
theorem exists_poleD_norm_deriv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (0 : ℝ) (1 / 16), ∀ q : ℂ, ‖q‖ ≤ 1 / 4 →
      ‖poleD s q‖ ≤ C ∧ ‖deriv (poleD s) q‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := poleB_bounds
  refine ⟨C, hC, ?_⟩
  intro s hs q hq
  have hs' : s < 1 := hs.2.trans_lt (by norm_num)
  have hq' : ‖q‖ < 1 / 2 := hq.trans_lt (by norm_num)
  have hcoeff : ‖(((1 - 2 * s : ℝ) : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
    linarith [hs.1]
  have harg {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : ‖(t : ℂ) * q‖ ≤ 1 / 2 :=
    (norm_mul_le_of_mem_unitInterval ⟨ht.1.le, ht.2⟩).trans hq'.le
  constructor
  · rw [poleD, norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) hcoeff).trans
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_).trans_eq (by norm_num)
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (norm_pole_rpow_le_one hs' ⟨ht.1.le, ht.2⟩)).trans (hb _ (harg ht)).1
  · rw [(hasDerivAt_poleD hs' hq').deriv, norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) hcoeff).trans
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_).trans_eq (by norm_num)
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    rw [norm_mul, norm_mul, Complex.norm_real t, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) ht.1.le) (norm_pole_rpow_le_one hs' ⟨ht.1.le, ht.2⟩)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ht.2).trans (hb _ (harg ht)).2)

private theorem abs_pole_log_weight_le {s t : ℝ} (hs : s < 1 / 2) (ht : t ∈ Ioc 0 1) :
    |Real.log t * t ^ (2 - 2 * s)| ≤ 1 := by
  have hp : t ^ (2 - 2 * s) ≤ t := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith : (1 : ℝ) ≤ 2 - 2 * s)
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
  exact (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans
    (by simpa only [abs_mul, abs_of_pos ht.1] using (Real.abs_log_mul_self_lt t ht.1 ht.2).le)

private theorem norm_pole_log_integrand_le {s t C : ℝ} {q : ℂ}
    (hs : s < 1 / 2) (ht : t ∈ Ioc 0 1) (hb : ‖poleB ((t : ℂ) * q)‖ ≤ C) :
    ‖(↑(Real.log t * (-2) * t ^ (2 - 2 * s)) : ℂ) * poleB ((t : ℂ) * q)‖ ≤ 2 * C := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show Real.log t * (-2) * t ^ (2 - 2 * s) = -2 * (Real.log t * t ^ (2 - 2 * s)) by ring,
    abs_mul, show |(-2 : ℝ)| = 2 by norm_num, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (norm_nonneg _) (abs_pole_log_weight_le hs ht)).trans hb)
    (by norm_num)

private theorem hasDerivAt_pole_integral_real {s : ℝ} {q : ℂ}
    (hs : s < 1 / 2) (hq : ‖q‖ ≤ 1 / 4) :
    HasDerivAt
      (fun u : ℝ => ∫ t in (0 : ℝ)..1, (↑(t ^ (2 - 2 * u)) : ℂ) * poleB ((t : ℂ) * q))
      (∫ t in (0 : ℝ)..1,
        (↑(Real.log t * (-2) * t ^ (2 - 2 * s)) : ℂ) * poleB ((t : ℂ) * q)) s := by
  have hq' : ‖q‖ < 1 := hq.trans_lt (by norm_num)
  obtain ⟨C, hC, hbound⟩ := poleB_bounds
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  have ht_ae : ∀ᵐ t ∂μ, t ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hInt {u : ℝ} (hu : u < 1 / 2) :
      Integrable (fun t : ℝ => (↑(t ^ (2 - 2 * u)) : ℂ) * poleB ((t : ℂ) * q)) μ := by
    have h := intervalIntegrable_iff.mp (intervalIntegrable_poleB (by linarith) hq')
    simpa [μ, uIoc_of_le zero_le_one, IntegrableOn] using h
  have hMeas : AEStronglyMeasurable (fun t : ℝ =>
      (↑(Real.log t * (-2) * t ^ (2 - 2 * s)) : ℂ) * poleB ((t : ℂ) * q)) μ := by
    have hlog : ContinuousOn Real.log (Ioc (0 : ℝ) 1) :=
      Real.continuousOn_log.mono fun _ ht => ht.1.ne'
    have hw : Continuous (fun t : ℝ => t ^ (2 - 2 * s)) :=
      Real.continuous_rpow_const (by linarith)
    have hB := (continuousOn_pole_comp hq' analyticOnNhd_poleB.continuousOn).mono
      (Ioc_subset_Icc_self : Ioc (0 : ℝ) 1 ⊆ Icc 0 1)
    exact ContinuousOn.aestronglyMeasurable ((Complex.continuous_ofReal.comp_continuousOn
      ((hlog.mul continuousOn_const).mul hw.continuousOn)).mul hB) measurableSet_Ioc
  simp only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (s := Iio (1 / 2))
    (F := fun u t => (↑(t ^ (2 - 2 * u)) : ℂ) * poleB ((t : ℂ) * q))
    (F' := fun u t => (↑(Real.log t * (-2) * t ^ (2 - 2 * u)) : ℂ) * poleB ((t : ℂ) * q))
    (bound := fun _ => 2 * C) (Iio_mem_nhds hs) ?_ (hInt hs) hMeas
    ?_ (integrable_const _) ?_).2
  · filter_upwards [Iio_mem_nhds hs] with u hu
    exact (hInt hu).aestronglyMeasurable
  · filter_upwards [ht_ae] with t ht u hu
    have hz : ‖(t : ℂ) * q‖ ≤ 1 / 2 :=
      (norm_mul_le_of_mem_unitInterval ⟨ht.1.le, ht.2⟩).trans (hq.trans (by norm_num))
    exact norm_pole_log_integrand_le hu ht (hbound _ hz).1
  · filter_upwards [ht_ae] with t ht u _
    have hu : HasDerivAt (fun v : ℝ => 2 - 2 * v) (-2) u := by
      simpa only [id_eq, mul_one, zero_sub, Pi.sub_def] using
        (hasDerivAt_const u (2 : ℝ)).sub ((hasDerivAt_id u).const_mul 2)
    exact ((hu.const_rpow ht.1).ofReal_comp).mul_const _

/-- The real parameter derivative differentiates both the normalization and the power weight. -/
theorem hasDerivAt_poleD_real {s : ℝ} {q : ℂ} (hs : s < 1 / 2) (hq : ‖q‖ ≤ 1 / 4) :
    HasDerivAt (fun u : ℝ => poleD u q)
      ((-2 : ℂ) * (∫ t in (0 : ℝ)..1, (↑(t ^ (2 - 2 * s)) : ℂ) * poleB ((t : ℂ) * q)) +
        ((1 - 2 * s : ℝ) : ℂ) * (∫ t in (0 : ℝ)..1,
          (↑(Real.log t * (-2) * t ^ (2 - 2 * s)) : ℂ) * poleB ((t : ℂ) * q))) s := by
  have h : HasDerivAt (fun u : ℝ => 1 - 2 * u) (-2) s := by
    simpa only [id_eq, mul_one, zero_sub, Pi.sub_def] using
      (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).const_mul 2)
  unfold poleD
  simpa only [Complex.ofReal_neg, Complex.ofReal_ofNat, Pi.mul_def] using
    h.ofReal_comp.mul (hasDerivAt_pole_integral_real hs hq)

/-- The real parameter derivative is uniformly bounded on the parameter interval and closed disk. -/
theorem exists_poleD_real_deriv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (0 : ℝ) (1 / 16), ∀ q : ℂ, ‖q‖ ≤ 1 / 4 →
      ‖deriv (fun u : ℝ => poleD u q) s‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := poleB_bounds
  refine ⟨4 * C, by positivity, ?_⟩
  intro s hs q hq
  have hs' : s < 1 / 2 := hs.2.trans_lt (by norm_num)
  have hcoeff : ‖(((1 - 2 * s : ℝ) : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
    linarith [hs.1]
  have harg {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : ‖(t : ℂ) * q‖ ≤ 1 / 2 :=
    (norm_mul_le_of_mem_unitInterval ⟨ht.1.le, ht.2⟩).trans (hq.trans (by norm_num))
  have hweight : ‖∫ t in (0 : ℝ)..1,
      (↑(t ^ (2 - 2 * s)) : ℂ) * poleB ((t : ℂ) * q)‖ ≤ C := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_).trans_eq (by norm_num)
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (norm_pole_rpow_le_one (hs'.trans (by norm_num)) ⟨ht.1.le, ht.2⟩)).trans (hb _ (harg ht)).1
  have hlog : ‖∫ t in (0 : ℝ)..1,
      (↑(Real.log t * (-2) * t ^ (2 - 2 * s)) : ℂ) * poleB ((t : ℂ) * q)‖ ≤ 2 * C := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * C) ?_).trans_eq (by norm_num)
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    exact norm_pole_log_integrand_le hs' ht (hb _ (harg ht)).1
  rw [(hasDerivAt_poleD_real hs' hq).deriv]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have h := (mul_le_of_le_one_left (norm_nonneg _) hcoeff).trans hlog
  linarith only [mul_le_mul_of_nonneg_left hweight (show (0 : ℝ) ≤ 2 by norm_num), h]

/-- At each point of the closed disk the regularized coefficient is uniformly Lipschitz in the real parameter. -/
theorem exists_poleD_lipschitz_in_s :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℂ, ‖q‖ ≤ 1 / 4 →
      ∀ s ∈ Icc (0 : ℝ) (1 / 16), ∀ u ∈ Icc (0 : ℝ) (1 / 16),
        ‖poleD s q - poleD u q‖ ≤ C * |s - u| := by
  obtain ⟨C, hC, hb⟩ := exists_poleD_real_deriv_bound
  refine ⟨C, hC, ?_⟩
  intro q hq s hs u hu
  rw [← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (0 : ℝ) (1 / 16))
    (fun v hv => (hasDerivAt_poleD_real (hv.2.trans_lt (by norm_num)) hq).differentiableAt)
    (fun v hv => hb v hv q hq) (convex_Icc _ _) hu hs

end NLW
