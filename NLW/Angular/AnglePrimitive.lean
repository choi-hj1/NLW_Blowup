module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.Ring.Periodic

import NLW.Cauchy.IntervalTrace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-! # Zero-mean angular primitives for profiles with slow variables -/

public section

open MeasureTheory
open scoped ContDiff

namespace NLW

/-- Integrate a profile from angle zero, subtract the average of that primitive over
`[0, T]`, and divide by the angular transport coefficient `-2 * s`. -/
@[expose] noncomputable def anglePrimitive (T s : ℝ)
    (f : ℝ × (ℝ × ℝ) × ℝ → ℝ) (p : ℝ × (ℝ × ℝ) × ℝ) : ℝ :=
  ((∫ t in (0 : ℝ)..p.2.2, f (p.1, p.2.1, t)) -
    (∫ u in (0 : ℝ)..T, ∫ t in (0 : ℝ)..u, f (p.1, p.2.1, t)) / T) / (-2 * s)

variable {T s : ℝ} {f : ℝ × (ℝ × ℝ) × ℝ → ℝ}

private theorem contDiff_angleIntegral {n : ℕ∞} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun p : ℝ × (ℝ × ℝ) × ℝ ↦
      ∫ t in (0 : ℝ)..p.2.2, f (p.1, p.2.1, t)) := by
  have hscaled : ContDiff ℝ n (Function.uncurry
      (fun (t : ℝ) (p : ℝ × (ℝ × ℝ) × ℝ) ↦ f (p.1, p.2.1, p.2.2 * t))) := by
    change ContDiff ℝ n (fun z : ℝ × (ℝ × (ℝ × ℝ) × ℝ) ↦
      f (z.2.1, z.2.2.1, z.2.2.2 * z.1))
    fun_prop
  have hint := contDiff_spatial_intervalIntegral hscaled 0 1
  have heq : (fun p : ℝ × (ℝ × ℝ) × ℝ ↦ ∫ t in (0 : ℝ)..p.2.2, f (p.1, p.2.1, t)) =
      fun p ↦ p.2.2 • ∫ t in (0 : ℝ)..1, f (p.1, p.2.1, p.2.2 * t) := by
    funext p
    simpa only [mul_zero, mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
        (fun t ↦ f (p.1, p.2.1, t)) p.2.2).symm
  rw [heq]
  exact contDiff_snd.snd.smul hint

/-- The normalized primitive has the same joint regularity as the source,
including smoothness in both the slow variables and the angle. -/
theorem contDiff_anglePrimitive {n : ℕ∞} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (anglePrimitive T s f) := by
  have hraw := contDiff_angleIntegral hf
  have hparam : ContDiff ℝ n (Function.uncurry
      (fun (u : ℝ) (p : ℝ × (ℝ × ℝ) × ℝ) ↦
        ∫ t in (0 : ℝ)..u, f (p.1, p.2.1, t))) := by
    exact hraw.comp ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.fst.comp contDiff_snd).prodMk contDiff_fst))
  have havg := contDiff_spatial_intervalIntegral hparam 0 T
  unfold anglePrimitive
  exact (hraw.sub (havg.div_const T)).div_const (-2 * s)

/-- A continuous periodic slice of zero integral yields a periodic normalized primitive
with the same period. -/
theorem periodic_anglePrimitive {κ : ℝ} {y : ℝ × ℝ}
    (hf : Continuous (fun θ ↦ f (κ, y, θ)))
    (hperiod : Function.Periodic (fun θ ↦ f (κ, y, θ)) T)
    (hmean : (∫ t in (0 : ℝ)..T, f (κ, y, t)) = 0) :
    Function.Periodic (fun θ ↦ anglePrimitive T s f (κ, y, θ)) T := by
  intro θ
  change anglePrimitive T s f (κ, y, θ + T) = anglePrimitive T s f (κ, y, θ)
  have hshift := hperiod.intervalIntegral_add_eq_add 0 θ (fun a b ↦ hf.intervalIntegrable a b)
  rw [zero_add, hmean, add_zero] at hshift
  simp only [anglePrimitive, hshift]

/-- The primitive has integral zero over the normalization interval. -/
theorem integral_anglePrimitive_eq_zero {κ : ℝ} {y : ℝ × ℝ} (hT : 0 < T)
    (hf : Continuous (fun θ ↦ f (κ, y, θ))) :
    (∫ θ in (0 : ℝ)..T, anglePrimitive T s f (κ, y, θ)) = 0 := by
  let F (u : ℝ) := ∫ t in (0 : ℝ)..u, f (κ, y, t)
  have hF : Continuous F := (intervalIntegral.differentiable_integral_of_continuous hf).continuous
  change (∫ θ in (0 : ℝ)..T, (F θ - (∫ u in (0 : ℝ)..T, F u) / T) / (-2 * s)) = 0
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub (hF.intervalIntegrable 0 T) (intervalIntegrable_const),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_div_cancel₀ _ hT.ne',
    sub_self, zero_div]

/-- The angle derivative is the profile divided by the transport coefficient,
with the slow variables held fixed. -/
theorem hasDerivAt_anglePrimitive {κ θ : ℝ} {y : ℝ × ℝ}
    (hf : Continuous (fun u ↦ f (κ, y, u))) :
    HasDerivAt (fun u ↦ anglePrimitive T s f (κ, y, u)) (f (κ, y, θ) / (-2 * s)) θ := by
  have h := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := θ)
    (hf.intervalIntegrable _ _) hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  exact (h.sub_const ((∫ u in (0 : ℝ)..T, ∫ t in (0 : ℝ)..u, f (κ, y, t)) / T)).div_const
    (-2 * s)

/-- Multiplying the angle derivative by `-2 * s` recovers the original profile. -/
theorem mul_deriv_anglePrimitive {κ θ : ℝ} {y : ℝ × ℝ} (hs : s ≠ 0)
    (hf : Continuous (fun u ↦ f (κ, y, u))) :
    (-2 * s) * deriv (fun u ↦ anglePrimitive T s f (κ, y, u)) θ = f (κ, y, θ) := by
  rw [(hasDerivAt_anglePrimitive hf).deriv,
    mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hs)]

end NLW
