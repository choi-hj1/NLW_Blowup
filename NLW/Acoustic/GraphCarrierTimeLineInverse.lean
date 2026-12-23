module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The exponentially weighted energy estimate on the time line

This module contains an energy estimate on the time line, for Theorem 3(ii): a forward solution from
zero data whose energy grows at most at the rate `2κ` has, for every larger exponential rate `μ`, an
energy controlled in the weighted time integral by the source, with a constant depending only on `μ
- κ`.

The constant does not depend on the length of the interval `[a, T]`. This
module does not prove a whole-line limit `T → ∞`, nor the commuted-derivative
estimates; the differential energy inequality `E' ≤ 2κE + …` is an input
hypothesis, not derived here.
-/

public section

open Set MeasureTheory

namespace NLW

noncomputable section

private theorem hasDerivAt_exp_weight (μ t : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (-(2 * μ) * x)) (-(2 * μ) * Real.exp (-(2 * μ) * t)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -(2 * μ) * x) (-(2 * μ)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(2 * μ))
  exact h1.exp.congr_deriv (mul_comm _ _)

/-- Weighted Grönwall inequality on a time interval for a forward energy vanishing at the initial
time (for Theorem 3(ii)). If `E' ≤ 2κE + G`, then `2(μ - κ) ∫ e^{-2μt} E ≤ ∫ e^{-2μt} G`. This
multiplied form needs no hypothesis `κ < μ`; dividing by `2(μ - κ)` requires `μ > κ`. -/
theorem two_mul_sub_mul_integral_exp_weight_le
    {E E' G : ℝ → ℝ} {a T κ μ : ℝ} (haT : a ≤ T)
    (hE : ∀ t, HasDerivAt E (E' t) t) (hG : Continuous G)
    (ha : E a = 0) (hT : 0 ≤ E T)
    (hineq : ∀ t ∈ Ioo a T, E' t ≤ 2 * κ * E t + G t) :
    2 * (μ - κ) * ∫ t in a..T, Real.exp (-(2 * μ) * t) * E t ≤
      ∫ t in a..T, Real.exp (-(2 * μ) * t) * G t := by
  have hEc : Continuous E := continuous_iff_continuousAt.2 fun t ↦ (hE t).continuousAt
  let w : ℝ → ℝ := fun t ↦ Real.exp (-(2 * μ) * t)
  have hwc : Continuous w := by fun_prop
  let k : ℝ → ℝ := fun s ↦ 2 * (μ - κ) * (w s * E s) - w s * G s
  have hk : Continuous k := by fun_prop
  let Φ : ℝ → ℝ := fun t ↦ w t * E t + ∫ s in a..t, k s
  have hΦ (t : ℝ) : HasDerivAt Φ (w t * (E' t - 2 * κ * E t - G t)) t := by
    have h := ((hasDerivAt_exp_weight μ t).mul (hE t)).add
      (hk.integral_hasStrictDerivAt a t).hasDerivAt
    exact h.congr_deriv (by simp only [k, w]; ring)
  have hanti : AntitoneOn Φ (Icc a T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a T)
      (fun t _ ↦ (hΦ t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hΦ t).hasDerivWithinAt) (fun t ht ↦ ?_)
    rw [interior_Icc] at ht
    have h := hineq t ht
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hle := hanti ⟨le_rfl, haT⟩ ⟨haT, le_rfl⟩ haT
  have hΦa : Φ a = 0 := by
    simp only [Φ, ha, mul_zero, intervalIntegral.integral_same, add_zero]
  have hint : (∫ s in a..T, k s) = 2 * (μ - κ) * (∫ t in a..T, w t * E t) -
      ∫ t in a..T, w t * G t := by
    simp only [k]
    have h1 : Continuous (fun s ↦ 2 * (μ - κ) * (w s * E s)) := by fun_prop
    have h2 : Continuous (fun s ↦ w s * G s) := by fun_prop
    rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _)
      (h2.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  have hwT : 0 ≤ w T * E T := mul_nonneg (Real.exp_pos _).le hT
  have hΦT : Φ T = w T * E T + ∫ s in a..T, k s := rfl
  rw [hΦa, hΦT, hint] at hle
  change 2 * (μ - κ) * (∫ t in a..T, w t * E t) ≤ ∫ t in a..T, w t * G t
  linarith

/-- An energy estimate with an exponential weight on the time line, for Theorem 3(ii). A forward
energy from zero data satisfying `E' ≤ 2κE + 2√E g` obeys, for every `μ > κ`, `(μ - κ)² ∫ e^{-2μt} E
≤ ∫ e^{-2μt} g²`, uniformly in the interval length. -/
theorem sq_sub_mul_integral_exp_weight_le
    {E E' g : ℝ → ℝ} {a T κ μ : ℝ} (hκμ : κ < μ) (haT : a ≤ T)
    (hE : ∀ t, HasDerivAt E (E' t) t) (hg : Continuous g)
    (ha : E a = 0) (hnn : ∀ t, 0 ≤ E t)
    (hineq : ∀ t ∈ Ioo a T, E' t ≤ 2 * κ * E t + 2 * Real.sqrt (E t) * g t) :
    (μ - κ) ^ 2 * ∫ t in a..T, Real.exp (-(2 * μ) * t) * E t ≤
      ∫ t in a..T, Real.exp (-(2 * μ) * t) * g t ^ 2 := by
  set ε := μ - κ with hε_def
  have hε : 0 < ε := sub_pos.2 hκμ
  have hG : Continuous (fun t ↦ g t ^ 2 / ε) := by fun_prop
  have hpt (t : ℝ) (ht : t ∈ Ioo a T) :
      E' t ≤ 2 * ((μ + κ) / 2) * E t + g t ^ 2 / ε := by
    have h := hineq t ht
    set s := Real.sqrt (E t)
    have hs : s ^ 2 = E t := Real.sq_sqrt (hnn t)
    have key : ε * s ^ 2 + g t ^ 2 / ε - 2 * s * g t = (ε * s - g t) ^ 2 / ε := by
      field_simp
      ring
    have hnonneg : 0 ≤ (ε * s - g t) ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
    have h2 : 2 * ((μ + κ) / 2) * E t = 2 * κ * E t + ε * s ^ 2 := by
      rw [hs, hε_def]; ring
    rw [h2]
    linarith
  have hmain := two_mul_sub_mul_integral_exp_weight_le (μ := μ) haT hE hG ha (hnn T) hpt
  have hc : 2 * (μ - (μ + κ) / 2) = ε := by rw [hε_def]; ring
  rw [hc] at hmain
  have hr : (∫ t in a..T, Real.exp (-(2 * μ) * t) * (g t ^ 2 / ε)) =
      ε⁻¹ * ∫ t in a..T, Real.exp (-(2 * μ) * t) * g t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    rw [div_eq_mul_inv]
    ring
  rw [hr] at hmain
  have h3 := mul_le_mul_of_nonneg_left hmain hε.le
  rw [← mul_assoc ε ε⁻¹, mul_inv_cancel₀ hε.ne', one_mul, ← mul_assoc, ← sq] at h3
  exact h3

end

end NLW
