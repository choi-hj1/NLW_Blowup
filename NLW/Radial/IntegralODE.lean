module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! # The differential identity for the three-dimensional radial average -/

public section

open Set
open scoped Interval Topology

namespace NLW

/-- A continuous integrand on an open interval has a differentiable oriented primitive
with any base point in that interval. -/
theorem hasDerivAt_intervalIntegral_of_continuousOn_Ioo {f : ℝ → ℝ} {l u a b : ℝ}
    (hf : ContinuousOn f (Ioo l u)) (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u) :
    HasDerivAt (fun x => ∫ s in a..x, f s) (f b) b := by
  have hseg : uIcc a b ⊆ Ioo l u := ordConnected_Ioo.uIcc_subset ha hb
  exact intervalIntegral.integral_hasDerivAt_right (hf.mono hseg).intervalIntegrable
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hf b hb)
    ((hf b hb).continuousAt (isOpen_Ioo.mem_nhds hb))

/-- The oriented primitive of the weighted radial source has derivative `x² * F x`
at every point of the symmetric open interval. -/
theorem hasDerivAt_radial_primitive {F : ℝ → ℝ} {r x : ℝ} (hr : 0 < r)
    (hF : ContinuousOn F (Ioo (-r) r)) (hx : |x| < r) :
    HasDerivAt (fun y => ∫ s in (0 : ℝ)..y, s ^ 2 * F s) (x ^ 2 * F x) x := by
  have hweighted : ContinuousOn (fun s => s ^ 2 * F s) (Ioo (-r) r) :=
    (continuous_id.pow 2).continuousOn.mul hF
  exact hasDerivAt_intervalIntegral_of_continuousOn_Ioo hweighted
    ⟨neg_lt_zero.mpr hr, hr⟩ (abs_lt.mp hx)

/-- Rescaling the three-dimensional radial average gives an oriented integral from zero.
The formula includes negative scales and the degenerate interval at zero. -/
theorem cube_mul_radial_integral (F : ℝ → ℝ) (x : ℝ) :
    x ^ 3 * (∫ t in (0 : ℝ)..1, t ^ 2 * F (x * t)) =
      ∫ s in (0 : ℝ)..x, s ^ 2 * F s := by
  calc
    _ = x * (x ^ 2 * (∫ t in (0 : ℝ)..1, t ^ 2 * F (x * t))) := by ring
    _ = x * (∫ t in (0 : ℝ)..1, (x * t) ^ 2 * F (x * t)) := by
      rw [← intervalIntegral.integral_const_mul]
      simp only [mul_pow, mul_assoc]
    _ = _ := by
      simpa only [smul_eq_mul, mul_zero, mul_one] using
        (intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
          (fun s : ℝ => s ^ 2 * F s) x)

/-- At the origin the three-dimensional radial average is one third of the source value. -/
theorem radial_integral_zero (F : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..1, t ^ 2 * F (0 * t)) = F 0 / 3 := by
  simp only [zero_mul]
  rw [intervalIntegral.integral_mul_const, integral_pow]
  norm_num
  ring

/-- The three-dimensional radial average inverts `V ↦ x * deriv V x + 3 * V x`
throughout the symmetric open interval, including at the origin. -/
theorem mul_deriv_add_three_mul_eq_of_radial_integral {F V : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hF : ContinuousOn F (Ioo (-r) r))
    (_hV : ContinuousOn V (Ioo (-r) r)) (hVdiff : DifferentiableOn ℝ V (Ioo (-r) r))
    (hV_eq : ∀ x : ℝ, |x| < r → V x = ∫ t in (0 : ℝ)..1, t ^ 2 * F (x * t)) :
    ∀ x : ℝ, |x| < r → x * deriv V x + 3 * V x = F x := by
  intro x hx
  by_cases hzero : x = 0
  · subst x
    rw [hV_eq 0 hx, radial_integral_zero, zero_mul, zero_add]
    ring
  · have hnhds : Ioo (-r) r ∈ 𝓝 x := isOpen_Ioo.mem_nhds (abs_lt.mp hx)
    have heq : EqOn (fun y => y ^ 3 * V y)
        (fun y => ∫ s in (0 : ℝ)..y, s ^ 2 * F s) (Ioo (-r) r) := by
      intro y hy
      change y ^ 3 * V y = ∫ s in (0 : ℝ)..y, s ^ 2 * F s
      rw [hV_eq y (abs_lt.mpr hy)]
      exact cube_mul_radial_integral F y
    have hprimitive : HasDerivAt (fun y => y ^ 3 * V y) (x ^ 2 * F x) x :=
      (hasDerivAt_radial_primitive hr hF hx).congr_of_eventuallyEq (heq.eventuallyEq_of_mem hnhds)
    have hd := ((hasDerivAt_id' (x := x)).pow 3).mul
      (hVdiff.differentiableAt hnhds).hasDerivAt
    have hderiv := hd.deriv.symm.trans hprimitive.deriv
    apply mul_left_cancel₀ (pow_ne_zero 2 hzero)
    calc
      _ = (↑(3 : ℕ) * x ^ (3 - 1) * 1) * V x + x ^ 3 * deriv V x := by push_cast; ring
      _ = _ := hderiv

end NLW
