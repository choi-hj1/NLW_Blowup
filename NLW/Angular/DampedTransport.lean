module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Scalar integration along damped characteristics -/

public section

open scoped ContDiff

namespace NLW

/-- The exponentially weighted interval integral with initial point `κ₀`. -/
@[expose] noncomputable def dampedIntegral (b κ₀ : ℝ) (g : ℝ → ℝ) (κ : ℝ) : ℝ :=
  ∫ t in κ₀..κ, Real.exp (-b * (κ - t)) * g t

/-- The weighted integral has zero initial data. -/
@[simp] theorem dampedIntegral_self (b κ₀ : ℝ) (g : ℝ → ℝ) :
    dampedIntegral b κ₀ g κ₀ = 0 :=
  intervalIntegral.integral_same

private theorem dampedIntegral_eq_mul (b κ₀ : ℝ) (g : ℝ → ℝ) :
    dampedIntegral b κ₀ g =
      fun κ => Real.exp (-b * κ) * ∫ t in κ₀..κ, Real.exp (b * t) * g t := by
  funext κ
  unfold dampedIntegral
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [show -b * (κ - t) = -b * κ + b * t by ring, Real.exp_add, mul_assoc]

/-- A continuous source gives the characteristic equation `u' = g - b * u` at every point. -/
theorem hasDerivAt_dampedIntegral (b κ₀ : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (κ : ℝ) :
    HasDerivAt (dampedIntegral b κ₀ g) (g κ - b * dampedIntegral b κ₀ g κ) κ := by
  have hsource : Continuous (fun t : ℝ => Real.exp (b * t) * g t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hg
  have hprim := intervalIntegral.integral_hasDerivAt_right (a := κ₀) (b := κ)
    (hsource.intervalIntegrable _ _) hsource.aestronglyMeasurable.stronglyMeasurableAtFilter
    hsource.continuousAt
  have hweight := ((hasDerivAt_id' κ).const_mul (-b)).exp
  rw [dampedIntegral_eq_mul]
  refine (hweight.fun_mul hprim).congr_deriv ?_
  simp only [mul_one]
  have hcancel : Real.exp (-b * κ) * Real.exp (b * κ) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  rw [← mul_assoc (Real.exp (-b * κ)) (Real.exp (b * κ)), hcancel, one_mul]
  ring

/-- The classical derivative of the damped characteristic integral. -/
theorem deriv_dampedIntegral (b κ₀ : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (κ : ℝ) :
    deriv (dampedIntegral b κ₀ g) κ = g κ - b * dampedIntegral b κ₀ g κ :=
  (hasDerivAt_dampedIntegral b κ₀ hg κ).deriv

/-- A smooth source gives a smooth solution on the whole real line. -/
theorem contDiff_dampedIntegral (b κ₀ : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (dampedIntegral b κ₀ g) := by
  have hdiff : Differentiable ℝ (dampedIntegral b κ₀ g) :=
    fun κ => (hasDerivAt_dampedIntegral b κ₀ hg.continuous κ).differentiableAt
  have hderiv : deriv (dampedIntegral b κ₀ g) = fun κ => g κ - b * dampedIntegral b κ₀ g κ :=
    funext (deriv_dampedIntegral b κ₀ hg.continuous)
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr hdiff.continuous
  | succ n ih =>
    push_cast
    refine contDiff_succ_iff_deriv.mpr ⟨hdiff, by simp, ?_⟩
    rw [hderiv]
    exact (contDiff_infty.mp hg n).sub (contDiff_const.mul ih)

/-- Positive damping gives a bound independent of the length of the forward interval. -/
theorem abs_dampedIntegral_le {b κ₀ κ M : ℝ} {g : ℝ → ℝ}
    (hb : 0 < b) (hκ : κ₀ ≤ κ) (hg : ∀ t ∈ Set.Icc κ₀ κ, |g t| ≤ M) :
    |dampedIntegral b κ₀ g κ| ≤ M / b := by
  have hM : 0 ≤ M := (abs_nonneg (g κ₀)).trans (hg κ₀ ⟨le_rfl, hκ⟩)
  have hbound : Continuous (fun t : ℝ => M * Real.exp (-b * (κ - t))) :=
    continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
  have hmass :
      (∫ t in κ₀..κ, M * Real.exp (-b * (κ - t))) =
        M / b - (M / b) * Real.exp (-b * (κ - κ₀)) := by
    have hprimitive (t : ℝ) :
        HasDerivAt (fun s => (M / b) * Real.exp (-b * (κ - s)))
          (M * Real.exp (-b * (κ - t))) t := by
      have h := ((((hasDerivAt_id' t).const_sub κ).const_mul (-b)).exp).const_mul (M / b)
      refine h.congr_deriv ?_
      field_simp [hb.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hprimitive t)
      (hbound.intervalIntegrable _ _)]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
  rw [← Real.norm_eq_abs, dampedIntegral]
  refine (intervalIntegral.norm_integral_le_of_norm_le hκ
    (Filter.Eventually.of_forall fun t ht => ?_) (hbound.intervalIntegrable _ _)).trans ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hg t ⟨ht.1.le, ht.2⟩) (Real.exp_pos _).le
  · rw [hmass]
    exact sub_le_self _ (mul_nonneg (div_nonneg hM hb.le) (Real.exp_pos _).le)

end NLW
