module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Displacement and damping along outgoing rays

The displacement integrates the positive speed from the current radius to one.
The amplitude and nonlinear angular shift use the orientation from one to the current radius.
-/

public section

open scoped ContDiff

namespace NLW

/-- The scalar transverse speed of the outgoing ray with parameter `b`. -/
@[expose] noncomputable def outgoingSpeed (b κ : ℝ) : ℝ :=
  Real.sqrt b / Real.sqrt (1 + 4 * b * (1 - κ))

/-- The transverse distance traveled between radius one and radius `κ ≤ 1`. -/
@[expose] noncomputable def outgoingRayDisplacement (b κ : ℝ) : ℝ :=
  ∫ t in κ..1, outgoingSpeed b t

private theorem outgoing_radicand_pos {b κ : ℝ} (hb : 0 < b) (hκ : κ ≤ 1) :
    0 < 1 + 4 * b * (1 - κ) :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (mul_nonneg (by norm_num) hb.le) (sub_nonneg.mpr hκ))

/-- The outgoing speed is positive up to the initial radius. -/
theorem outgoingSpeed_pos {b κ : ℝ} (hb : 0 < b) (hκ : κ ≤ 1) :
    0 < outgoingSpeed b κ :=
  div_pos (Real.sqrt_pos.2 hb) (Real.sqrt_pos.2 (outgoing_radicand_pos hb hκ))

/-- The transverse displacement starts at zero. -/
@[simp] theorem outgoingRayDisplacement_one (b : ℝ) : outgoingRayDisplacement b 1 = 0 :=
  intervalIntegral.integral_same

private theorem hasDerivAt_outgoing_displacement_formula {b κ : ℝ}
    (hb : 0 < b) (hκ : κ ≤ 1) :
    HasDerivAt (fun t => (Real.sqrt (1 + 4 * b * (1 - t)) - 1) / (2 * Real.sqrt b))
      (-outgoingSpeed b κ) κ := by
  have hrad := (((hasDerivAt_id' κ).const_sub 1).const_mul (4 * b)).const_add 1
  have hsqrt := (Real.hasDerivAt_sqrt (outgoing_radicand_pos hb hκ).ne').comp κ hrad
  refine ((hsqrt.sub_const 1).div_const _).congr_deriv ?_
  have h₁ := (Real.sqrt_pos.2 hb).ne'
  have h₂ := (Real.sqrt_pos.2 (outgoing_radicand_pos hb hκ)).ne'
  dsimp only [Function.comp_apply, outgoingSpeed]
  field_simp [h₁, h₂]
  nlinarith only [Real.sq_sqrt hb.le]

/-- The outgoing speed integrates to the difference of square roots divided by `2√b`. -/
theorem outgoingRayDisplacement_eq {b κ : ℝ} (hb : 0 < b) (hκ : κ ≤ 1) :
    outgoingRayDisplacement b κ =
      (Real.sqrt (1 + 4 * b * (1 - κ)) - 1) / (2 * Real.sqrt b) := by
  have hcont : ContinuousOn (outgoingSpeed b) (Set.Icc κ 1) := by
    unfold outgoingSpeed
    refine continuousOn_const.div ?_ (fun t ht =>
      (Real.sqrt_pos.2 (outgoing_radicand_pos hb ht.2)).ne')
    exact (Real.continuous_sqrt.comp (continuous_const.add
      (continuous_const.mul (continuous_const.sub continuous_id)))).continuousOn
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := -(fun t => (Real.sqrt (1 + 4 * b * (1 - t)) - 1) / (2 * Real.sqrt b)))
    (fun t ht => by
      rw [Set.uIcc_of_le hκ] at ht
      simpa only [neg_neg] using (hasDerivAt_outgoing_displacement_formula hb ht.2).neg)
    (hcont.intervalIntegrable_of_Icc hκ)
  simpa only [outgoingRayDisplacement, Pi.neg_apply, sub_self, mul_zero, add_zero, Real.sqrt_one,
    zero_div, neg_zero, sub_neg_eq_add, zero_add] using h

/-- The derivative of the distance with respect to the left endpoint is the negative speed. -/
theorem hasDerivWithinAt_outgoingRayDisplacement {b κ : ℝ} (hb : 0 < b) (hκ : κ ≤ 1) :
    HasDerivWithinAt (outgoingRayDisplacement b) (-outgoingSpeed b κ) (Set.Iic 1) κ :=
  (hasDerivAt_outgoing_displacement_formula hb hκ).hasDerivWithinAt.congr
    (fun _ ht => outgoingRayDisplacement_eq hb ht) (outgoingRayDisplacement_eq hb hκ)

/-- The outgoing distance is nonnegative. -/
theorem outgoingRayDisplacement_nonneg {b κ : ℝ} (hb : 0 < b) (hκ : κ ≤ 1) :
    0 ≤ outgoingRayDisplacement b κ :=
  intervalIntegral.integral_nonneg hκ (fun _ ht => (outgoingSpeed_pos hb ht.2).le)

/-- The distance is at most the square root of the radial change, uniformly in `b`. -/
theorem outgoingRayDisplacement_le_sqrt {b κ : ℝ} (hb : 0 < b) (hκ : κ ≤ 1) :
    outgoingRayDisplacement b κ ≤ Real.sqrt (1 - κ) := by
  have hroot := Real.sqrt_nonneg (1 - κ)
  have hproduct := mul_nonneg (Real.sqrt_nonneg b) hroot
  have hsquare : (Real.sqrt b * Real.sqrt (1 - κ)) ^ 2 = b * (1 - κ) := by
    rw [mul_pow, Real.sq_sqrt hb.le, Real.sq_sqrt (sub_nonneg.mpr hκ)]
  have hle : Real.sqrt (1 + 4 * b * (1 - κ)) ≤ 1 + 2 * (Real.sqrt b * Real.sqrt (1 - κ)) := by
    apply (Real.sqrt_le_iff).2
    constructor <;> nlinarith only [hproduct, hsquare]
  rw [outgoingRayDisplacement_eq hb hκ, div_le_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.2 hb))]
  linarith only [hle]

/-- The outgoing amplitude multiplier, obtained by integrating the damping coefficient. -/
@[expose] noncomputable def outgoingAmplitude (a : ℝ → ℝ) (κ : ℝ) : ℝ :=
  Real.exp (∫ t in 1..κ, a t)

/-- The nonlinear angular displacement per unit of initial amplitude. -/
@[expose] noncomputable def outgoingShift (a μ : ℝ → ℝ) (κ : ℝ) : ℝ :=
  ∫ t in 1..κ, deriv μ t * outgoingAmplitude a t

/-- The amplitude starts at one. -/
@[simp] theorem outgoingAmplitude_one (a : ℝ → ℝ) : outgoingAmplitude a 1 = 1 := by
  rw [outgoingAmplitude, intervalIntegral.integral_same, Real.exp_zero]

/-- The angular shift starts at zero. -/
@[simp] theorem outgoingShift_one (a μ : ℝ → ℝ) : outgoingShift a μ 1 = 0 :=
  intervalIntegral.integral_same

/-- The exponential amplitude multiplier is positive. -/
theorem outgoingAmplitude_pos (a : ℝ → ℝ) (κ : ℝ) : 0 < outgoingAmplitude a κ :=
  Real.exp_pos _

/-- Nonnegative damping on the traversed interval bounds the amplitude by one. -/
theorem abs_outgoingAmplitude_le_one {a : ℝ → ℝ} {κ : ℝ} (hκ : κ ≤ 1)
    (ha : ∀ t ∈ Set.Icc κ 1, 0 ≤ a t) : |outgoingAmplitude a κ| ≤ 1 := by
  rw [abs_of_pos (outgoingAmplitude_pos a κ), outgoingAmplitude, Real.exp_le_one_iff,
    intervalIntegral.integral_symm κ 1]
  exact neg_nonpos.mpr (intervalIntegral.integral_nonneg hκ ha)

/-- The amplitude solves `A' = a A`. -/
theorem hasDerivAt_outgoingAmplitude {a : ℝ → ℝ} (ha : Continuous a) (κ : ℝ) :
    HasDerivAt (outgoingAmplitude a) (a κ * outgoingAmplitude a κ) κ := by
  have h := intervalIntegral.integral_hasDerivAt_right (a := 1) (b := κ)
    (ha.intervalIntegrable _ _) ha.aestronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  unfold outgoingAmplitude
  simpa only [mul_comm] using h.exp

private theorem continuous_outgoing_shift_integrand {a μ : ℝ → ℝ}
    (ha : Continuous a) (hμ : ContDiff ℝ 1 μ) :
    Continuous (fun t => deriv μ t * outgoingAmplitude a t) :=
  have hA : Differentiable ℝ (outgoingAmplitude a) :=
    fun t => (hasDerivAt_outgoingAmplitude ha t).differentiableAt
  hμ.continuous_deriv_one.mul hA.continuous

/-- The angular shift has derivative `μ' A`. -/
theorem hasDerivAt_outgoingShift {a μ : ℝ → ℝ} (ha : Continuous a) (hμ : ContDiff ℝ 1 μ)
    (κ : ℝ) : HasDerivAt (outgoingShift a μ) (deriv μ κ * outgoingAmplitude a κ) κ := by
  have hc := continuous_outgoing_shift_integrand ha hμ
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- The magnitude of the backward angular shift is at most the increase of `μ` from `κ` to one. -/
theorem abs_outgoingShift_le {a μ : ℝ → ℝ} {κ : ℝ} (hκ : κ ≤ 1)
    (ha : Continuous a) (hμ : ContDiff ℝ 1 μ) (ha_nonneg : ∀ t ∈ Set.Icc κ 1, 0 ≤ a t)
    (hμ_nonneg : ∀ t ∈ Set.Icc κ 1, 0 ≤ deriv μ t) :
    |outgoingShift a μ κ| ≤ μ 1 - μ κ := by
  have hnonneg : 0 ≤ ∫ t in κ..1, deriv μ t * outgoingAmplitude a t :=
    intervalIntegral.integral_nonneg hκ fun t ht =>
      mul_nonneg (hμ_nonneg t ht) (outgoingAmplitude_pos a t).le
  rw [outgoingShift, intervalIntegral.integral_symm κ 1, abs_neg, abs_of_nonneg hnonneg]
  have hderiv : IntervalIntegrable (deriv μ) MeasureTheory.volume κ 1 :=
    hμ.continuous_deriv_one.intervalIntegrable κ 1
  calc
    _ ≤ ∫ t in κ..1, deriv μ t := by
      apply intervalIntegral.integral_mono_on hκ
        ((continuous_outgoing_shift_integrand ha hμ).intervalIntegrable _ _) hderiv
      intro t ht
      have hA := abs_outgoingAmplitude_le_one ht.2
        (fun s hs => ha_nonneg s ⟨ht.1.trans hs.1, hs.2⟩)
      rw [abs_of_pos (outgoingAmplitude_pos a t)] at hA
      exact mul_le_of_le_one_right (hμ_nonneg t ht) hA
    _ = _ := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hμ.differentiable_one t).hasDerivAt) hderiv

end NLW
