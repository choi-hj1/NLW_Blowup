module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Ring

/-! # Magnitude dichotomy for the scalar ray equation

An integrating factor gives the exponential solution formula for a locally absolutely
continuous magnitude. For class (ii), the formula gives positivity throughout a
trajectory whenever the nonnegative magnitude fails to converge to zero along its
oriented end.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

private theorem absolutelyContinuousOnInterval_exp {g : ℝ → ℝ} {a b : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun x ↦ Real.exp (g x)) a b := by
  obtain ⟨C, hC⟩ := hg.exists_bound
  have hlip : LipschitzOnWith ⟨Real.exp C, (Real.exp_pos C).le⟩ Real.exp (Iic C) := by
    refine (convex_Iic C).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) ?_
    intro x hx
    change ‖Real.exp x‖ ≤ Real.exp C
    rw [Real.norm_of_nonneg (Real.exp_pos x).le]
    exact Real.exp_le_exp.mpr hx
  exact hlip.comp_absolutelyContinuousOnInterval
    (fun x hx ↦ (le_abs_self (g x)).trans (by simpa only [Real.norm_eq_abs] using hC x hx)) hg

/-- The integrating-factor formula on an interval, with the integral oriented from
`a` to `b`. Absolute continuity and the almost-everywhere equation suffice for
arbitrary real initial values. -/
theorem eq_mul_exp_intervalIntegral_of_ae_hasDerivAt_mul {k f : ℝ → ℝ} {a b : ℝ}
    (hk : AbsolutelyContinuousOnInterval k a b) (hf : IntervalIntegrable f volume a b)
    (hode : ∀ᵐ x, x ∈ uIcc a b → HasDerivAt k (f x * k x) x) :
    k b = k a * Real.exp (∫ x in a..b, f x) := by
  let F : ℝ → ℝ := fun x ↦ ∫ y in a..x, f y
  have hF : AbsolutelyContinuousOnInterval F a b :=
    hf.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hfactor : AbsolutelyContinuousOnInterval (fun x ↦ k x * Real.exp (-F x)) a b :=
    hk.fun_mul (absolutelyContinuousOnInterval_exp hF.fun_neg)
  have hzero : ∀ᵐ x, x ∈ uIcc a b →
      HasDerivAt (fun y ↦ k y * Real.exp (-F y)) 0 x := by
    filter_upwards [hode, hf.ae_hasDerivAt_integral] with x hkx hFx hx
    have hderivF : HasDerivAt F (f x) x := hFx hx a left_mem_uIcc
    have hd := (hkx hx).fun_mul hderivF.neg.exp
    convert hd using 1
    ring
  obtain ⟨C, hC⟩ := hfactor.const_of_ae_hasDerivAt_zero hzero
  have ha : F a = 0 := intervalIntegral.integral_same
  have hends : k b * Real.exp (-F b) = k a := by
    simpa only [ha, neg_zero, Real.exp_zero, mul_one] using
      (hC b right_mem_uIcc).trans (hC a left_mem_uIcc).symm
  calc
    k b = (k b * Real.exp (-F b)) * Real.exp (F b) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = k a * Real.exp (F b) := by rw [hends]

/-- A locally absolutely continuous solution of `k' = f * k` with locally integrable
`f` has the exponential formula between any two real times. -/
theorem eq_mul_exp_intervalIntegral_of_ae_deriv_eq_mul {k f : ℝ → ℝ}
    (hk : ∀ a b, AbsolutelyContinuousOnInterval k a b) (hf : LocallyIntegrable f volume)
    (hode : ∀ᵐ x, deriv k x = f x * k x) (a b : ℝ) :
    k b = k a * Real.exp (∫ x in a..b, f x) := by
  have hfi : IntervalIntegrable f volume a b :=
    intervalIntegrable_iff.mpr ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  refine eq_mul_exp_intervalIntegral_of_ae_hasDerivAt_mul (hk a b) hfi ?_
  filter_upwards [(hk a b).ae_differentiableAt, hode] with x hdiff heq hx
  rw [← heq]
  exact (hdiff hx).hasDerivAt

/-- A nonnegative magnitude solving the scalar equation is everywhere positive or
identically zero. Its value at time zero determines the branch. -/
theorem magnitude_pos_or_eq_zero {k f : ℝ → ℝ}
    (hk : ∀ a b, AbsolutelyContinuousOnInterval k a b) (hf : LocallyIntegrable f volume)
    (hode : ∀ᵐ x, deriv k x = f x * k x) (hnonneg : 0 ≤ k 0) :
    (∀ t, 0 < k t) ∨ k = 0 := by
  rcases hnonneg.eq_or_lt with hzero | hpos
  · right
    funext t
    rw [eq_mul_exp_intervalIntegral_of_ae_deriv_eq_mul hk hf hode 0 t, ← hzero, zero_mul]
    rfl
  · left
    intro t
    rw [eq_mul_exp_intervalIntegral_of_ae_deriv_eq_mul hk hf hode 0 t]
    exact mul_pos hpos (Real.exp_pos _)

/-- Failure to converge to zero forces a nonnegative magnitude to be positive at
every time. The filter can represent either oriented end of the trajectory. -/
theorem magnitude_pos_of_not_tendsto_zero {k f : ℝ → ℝ} {l : Filter ℝ}
    (hk : ∀ a b, AbsolutelyContinuousOnInterval k a b) (hf : LocallyIntegrable f volume)
    (hode : ∀ᵐ x, deriv k x = f x * k x) (hnonneg : 0 ≤ k 0)
    (hlimit : ¬ Tendsto k l (𝓝 0)) :
    ∀ t, 0 < k t := by
  rcases magnitude_pos_or_eq_zero hk hf hode hnonneg with hpos | hzero
  · exact hpos
  · exact (hlimit (hzero.symm ▸ tendsto_const_nhds)).elim

end NLW
