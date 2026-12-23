module

public import NLW.Oscillator.Energy
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import NLW.Oscillator.HillTransfer
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The periodic inverse on the complement of the oscillator translation mode -/

public section

open MeasureTheory

namespace NLW

/-- The translation–scaling Wronskian evaluated at the initial angle. -/
@[expose] noncomputable def oscillatorNeutralWronskian (p : ℕ) (P v : ℝ → ℝ) : ℝ :=
  v 0 * deriv (oscillatorScalingMode p P v) 0 -
    deriv v 0 * oscillatorScalingMode p P v 0

/-- The translation–scaling Wronskian is constant on the whole real line. -/
theorem oscillator_neutral_wronskian_eq {p : ℕ} {P v : ℝ → ℝ}
    (hp : 1 < p) (hP : ∀ x, HasDerivAt P (v x) x)
    (hv : ∀ x, HasDerivAt v (-(P x ^ p)) x) (x : ℝ) :
    v x * deriv (oscillatorScalingMode p P v) x -
      deriv v x * oscillatorScalingMode p P v x = oscillatorNeutralWronskian p P v := by
  let q := fun t => (p : ℝ) * P t ^ (p - 1)
  let w := fun t => (1 + oscillatorAlpha p) * v t - t * P t ^ p
  let u := fun t => -(P t ^ p)
  have hs (t : ℝ) := hasDerivAt_oscillatorScalingMode (hP t) (hv t)
  have hu (t : ℝ) : HasDerivAt u (-(((0 : ℝ) ^ 2 + q t) * v t)) t := by
    simpa only [q, zero_pow two_ne_zero, zero_add] using
      hasDerivAt_oscillator_translation_velocity (p := p) (hP t)
  have hw (t : ℝ) : HasDerivAt w
      (-(((0 : ℝ) ^ 2 + q t) * oscillatorScalingMode p P v t)) t := by
    simpa only [q, zero_pow two_ne_zero, zero_add] using
      hasDerivAt_oscillator_scaling_velocity hp (hP t) (hv t)
  rw [oscillatorNeutralWronskian, (hs x).deriv, (hs 0).deriv, (hv x).deriv, (hv 0).deriv]
  convert hill_wronskian_conserved (u := 0) (W := q) hv hu hs hw x 0 using 1 <;> ring

/-- The denominator in variation of parameters is positive for a nonzero oscillator. -/
theorem oscillator_neutral_wronskian_pos {p : ℕ} {P v : ℝ → ℝ}
    (hp : 1 < p) (hodd : Odd p) (hP : ∀ x, HasDerivAt P (v x) x)
    (hv : ∀ x, HasDerivAt v (-(P x ^ p)) x) (h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0) :
    0 < oscillatorNeutralWronskian p P v :=
  oscillator_wronskian_pos hp hodd hP hv h₀ 0

/-- The variation-of-parameters solution with the scaling coefficient that cancels
the discrepancy across one period. -/
@[expose] noncomputable def oscillatorNeutralPeriodicPart (p : ℕ) (P v F : ℝ → ℝ)
    (T x : ℝ) : ℝ :=
  let s := oscillatorScalingMode p P v
  (s x * ((∫ t in 0..x, v t * F t) + (∫ t in 0..T, s t * F t) / T) -
    v x * (∫ t in 0..x, s t * F t)) / oscillatorNeutralWronskian p P v

/-- The explicit periodic inverse, obtained by removing the translation projection
from the variation-of-parameters solution. -/
@[expose] noncomputable def oscillatorNeutralInverse (p : ℕ) (P v F : ℝ → ℝ)
    (T x : ℝ) : ℝ :=
  let U := oscillatorNeutralPeriodicPart p P v F T
  U x - ((∫ t in 0..T, U t * v t) / (∫ t in 0..T, v t ^ 2)) * v x

private theorem neutral_hasDerivAt_integral {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun y => ∫ t in 0..y, f t) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private theorem neutral_integral_add_period {f : ℝ → ℝ} {T x : ℝ} (hf : Continuous f) :
    (∫ t in 0..x + T, f t) = (∫ t in 0..T, f t) + ∫ t in 0..x, f (t + T) := by
  rw [intervalIntegral.integral_comp_add_right, zero_add]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 T) (hf.intervalIntegrable T (x + T))).symm

variable {p : ℕ} {P v F : ℝ → ℝ} {T : ℝ}

/-- For periodic forcing orthogonal to the translation mode, the scaling
correction makes the formula periodic at every real angle. -/
theorem periodic_oscillatorNeutralPeriodicPart
    (hP : ∀ x, HasDerivAt P (v x) x)
    (hv : ∀ x, HasDerivAt v (-(P x ^ p)) x)
    (hPT : Function.Periodic P T) (hT : T ≠ 0)
    (hF : Continuous F) (hFT : Function.Periodic F T)
    (horth : (∫ t in 0..T, F t * v t) = 0) :
    Function.Periodic (oscillatorNeutralPeriodicPart p P v F T) T := by
  let s := oscillatorScalingMode p P v
  have hs (t : ℝ) : HasDerivAt s _ t := hasDerivAt_oscillatorScalingMode (hP t) (hv t)
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  have hsc : Continuous s := continuous_iff_continuousAt.mpr fun t => (hs t).continuousAt
  have hvT := periodic_of_hasDerivAt hP hPT
  intro x
  have ha : (∫ t in 0..x + T, v t * F t) = ∫ t in 0..x, v t * F t := by
    rw [neutral_integral_add_period (f := fun t => v t * F t) (hvc.mul hF)]
    simp_rw [hvT _, hFT _]
    rw [show (∫ t in 0..T, v t * F t) = 0 by simpa only [mul_comm] using horth, zero_add]
  have hb : (∫ t in 0..x + T, s t * F t) =
      (∫ t in 0..T, s t * F t) + (∫ t in 0..x, s t * F t) + T * ∫ t in 0..x, v t * F t := by
    rw [neutral_integral_add_period (f := fun t => s t * F t) (hsc.mul hF)]
    simp_rw [show ∀ t, s (t + T) = s t + T * v t from
      fun t => oscillatorScalingMode_period_shift hP hPT t, hFT _, add_mul, mul_assoc]
    rw [intervalIntegral.integral_add (f := fun t => s t * F t) (g := fun t => T * (v t * F t)) ((hsc.mul hF).intervalIntegrable _ _)
      ((hvc.mul hF).const_mul T |>.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    ring
  change ((s (x + T) * _ - v (x + T) * _) / _) = ((s x * _ - v x * _) / _)
  rw [ha, hb, hvT x, show s (x + T) = s x + T * v x from
    oscillatorScalingMode_period_shift hP hPT x]
  congr 1
  field_simp [hT]
  ring

/-- The integral of the square of the translation mode is positive over any
positive period of a nonzero oscillator. -/
theorem oscillator_neutral_mass_pos (hodd : Odd p)
    (hP : ∀ x, HasDerivAt P (v x) x) (hv : ∀ x, HasDerivAt v (-(P x ^ p)) x)
    (h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0) (hPT : Function.Periodic P T) (hT : 0 < T) :
    0 < ∫ t in 0..T, v t ^ 2 := by
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  have hvT := periodic_of_hasDerivAt hP hPT
  obtain ⟨x, hx⟩ := exists_oscillator_velocity_ne_zero hodd hv h₀
  let y := toIcoMod hT 0 x
  have hy := toIcoMod_mem_Ico' hT x
  have hvxy : v x = v y := by
    calc
      v x = v (y + toIcoDiv hT 0 x • T) :=
        congrArg v (toIcoMod_add_toIcoDiv_zsmul hT 0 x).symm
      _ = v y := hvT.zsmul _ y
  apply intervalIntegral.integral_pos hT (hvc.pow 2).continuousOn (fun t _ => sq_nonneg (v t))
  exact ⟨y, ⟨hy.1, hy.2.le⟩, sq_pos_of_ne_zero (hvxy ▸ hx)⟩

private theorem neutral_mul_mass (c : ℝ) :
    (∫ t in 0..T, (c * v t) * v t) = c * ∫ t in 0..T, v t ^ 2 := by
  simp_rw [mul_assoc, ← pow_two, intervalIntegral.integral_const_mul]

/-- The inverse formula is periodic and its projection on the translation mode vanishes. -/
theorem oscillator_neutral_inverse_periodic_orthogonal
    (hodd : Odd p) (hP : ∀ x, HasDerivAt P (v x) x)
    (hv : ∀ x, HasDerivAt v (-(P x ^ p)) x) (h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0)
    (hPT : Function.Periodic P T) (hT : 0 < T)
    (hF : Continuous F) (hFT : Function.Periodic F T)
    (horth : (∫ t in 0..T, F t * v t) = 0) :
    Function.Periodic (oscillatorNeutralInverse p P v F T) T ∧
      (∫ t in 0..T, oscillatorNeutralInverse p P v F T t * v t) = 0 := by
  let U := oscillatorNeutralPeriodicPart p P v F T
  let c := (∫ t in 0..T, U t * v t) / (∫ t in 0..T, v t ^ 2)
  have hvT := periodic_of_hasDerivAt hP hPT
  have hU : Function.Periodic U T := periodic_oscillatorNeutralPeriodicPart hP hv hPT hT.ne' hF hFT horth
  constructor
  · intro x
    change U (x + T) - c * v (x + T) = U x - c * v x
    rw [hU x, hvT x]
  · have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
    have hsc : Continuous (oscillatorScalingMode p P v) :=
      continuous_iff_continuousAt.mpr fun t =>
        (hasDerivAt_oscillatorScalingMode (hP t) (hv t)).continuousAt
    have hUc : Continuous U := by
      unfold U oscillatorNeutralPeriodicPart
      exact ((hsc.mul ((intervalIntegral.differentiable_integral_of_continuous
        (hvc.mul hF)).continuous.add continuous_const)).sub
        (hvc.mul (intervalIntegral.differentiable_integral_of_continuous
          (hsc.mul hF)).continuous)).div_const _
    change (∫ t in 0..T, (U t - c * v t) * v t) = 0
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub (f := fun t => U t * v t) (g := fun t => c * v t * v t) ((hUc.mul hvc).intervalIntegrable _ _)
      (((hvc.const_mul c).mul hvc).intervalIntegrable _ _), neutral_mul_mass c]
    dsimp only [c]
    rw [div_mul_cancel₀ _ (oscillator_neutral_mass_pos hodd hP hv h₀ hPT hT).ne', sub_self]

/-- The corrected variation-of-parameters expression solves the inhomogeneous
equation on the whole line, with its first derivative given by differentiating
the two modes while keeping the integral coefficients fixed. -/
theorem oscillator_neutral_periodic_part_hasDerivAt
    (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ x, HasDerivAt P (v x) x) (hv : ∀ x, HasDerivAt v (-(P x ^ p)) x)
    (h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0) (hF : Continuous F) (x : ℝ) :
    let U := oscillatorNeutralPeriodicPart p P v F T
    let s := oscillatorScalingMode p P v
    HasDerivAt U
      ((deriv s x * ((∫ t in 0..x, v t * F t) + (∫ t in 0..T, s t * F t) / T) -
        deriv v x * (∫ t in 0..x, s t * F t)) / oscillatorNeutralWronskian p P v) x ∧
    HasDerivAt (deriv U) (F x - (p : ℝ) * P x ^ (p - 1) * U x) x := by
  let U := oscillatorNeutralPeriodicPart p P v F T
  let s := oscillatorScalingMode p P v
  let w := fun t => (1 + oscillatorAlpha p) * v t - t * P t ^ p
  let u := fun t => -(P t ^ p)
  let W := oscillatorNeutralWronskian p P v
  let a := fun y => (∫ t in 0..y, v t * F t) + (∫ t in 0..T, s t * F t) / T
  let b := fun y => ∫ t in 0..y, s t * F t
  have hs (t : ℝ) : HasDerivAt s (w t) t := hasDerivAt_oscillatorScalingMode (hP t) (hv t)
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  have hsc : Continuous s := continuous_iff_continuousAt.mpr fun t => (hs t).continuousAt
  have ha (t : ℝ) : HasDerivAt a (v t * F t) t :=
    (neutral_hasDerivAt_integral (hvc.mul hF) t).add_const _
  have hb (t : ℝ) : HasDerivAt b (s t * F t) t :=
    neutral_hasDerivAt_integral (hsc.mul hF) t
  have hU (t : ℝ) : HasDerivAt U ((w t * a t - u t * b t) / W) t := by
    change HasDerivAt (fun y => (s y * a y - v y * b y) / W) _ t
    have hv' : HasDerivAt v (u t) t := hv t
    refine ((((hs t).mul (ha t)).sub (hv'.mul (hb t))).div_const W).congr_deriv ?_
    ring
  change HasDerivAt U ((deriv s x * a x - deriv v x * b x) / W) x ∧
    HasDerivAt (deriv U) (F x - (p : ℝ) * P x ^ (p - 1) * U x) x
  refine ⟨by rw [(hs x).deriv, (hv x).deriv]; exact hU x, ?_⟩
  rw [show deriv U = fun y => (w y * a y - u y * b y) / W from
    funext fun t => (hU t).deriv]
  let q := (p : ℝ) * P x ^ (p - 1)
  have hw : HasDerivAt w (-(q * s x)) x :=
    hasDerivAt_oscillator_scaling_velocity hp (hP x) (hv x)
  have hu : HasDerivAt u (-(q * v x)) x :=
    hasDerivAt_oscillator_translation_velocity (hP x)
  refine (((hw.mul (ha x)).sub (hu.mul (hb x))).div_const W).congr_deriv ?_
  have hW : v x * w x - u x * s x = W := by
    have h := oscillator_neutral_wronskian_eq hp hP hv x
    rw [(hs x).deriv, (hv x).deriv] at h
    exact h
  change (_ + _ - (_ + _)) / W = F x - q * ((s x * a x - v x * b x) / W)
  calc
    _ = ((v x * w x - u x * s x) * F x - q * (s x * a x - v x * b x)) / W := by ring
    _ = _ := by
      rw [hW]
      have hW₀ : W ≠ 0 := (oscillator_neutral_wronskian_pos hp hodd hP hv h₀).ne'
      field_simp [hW₀]

/-- The normalized inverse is differentiable, and its derivative satisfies
the forced oscillator equation at every real angle. -/
theorem oscillator_neutral_inverse_hasDerivAt
    (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ x, HasDerivAt P (v x) x) (hv : ∀ x, HasDerivAt v (-(P x ^ p)) x)
    (h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0) (hF : Continuous F) (x : ℝ) :
    let V := oscillatorNeutralInverse p P v F T
    DifferentiableAt ℝ V x ∧
      HasDerivAt (deriv V) (F x - (p : ℝ) * P x ^ (p - 1) * V x) x := by
  let U := oscillatorNeutralPeriodicPart p P v F T
  let V := oscillatorNeutralInverse p P v F T
  let c := (∫ t in 0..T, U t * v t) / (∫ t in 0..T, v t ^ 2)
  have hU (t : ℝ) := oscillator_neutral_periodic_part_hasDerivAt (T := T) hp hodd hP hv h₀ hF t
  have hV (t : ℝ) : HasDerivAt V (deriv U t - c * (-(P t ^ p))) t :=
    (hU t).1.differentiableAt.hasDerivAt.sub ((hv t).const_mul c)
  change DifferentiableAt ℝ V x ∧ _
  refine ⟨(hV x).differentiableAt, ?_⟩
  rw [show deriv V = fun t => deriv U t - c * (-(P t ^ p)) from
    funext fun t => (hV t).deriv]
  refine ((hU x).2.sub ((hasDerivAt_oscillator_translation_velocity (hP x)).const_mul c)
    ).congr_deriv ?_
  change _ = F x - (p : ℝ) * P x ^ (p - 1) * (U x - c * v x)
  ring

/-- The explicit inverse solves the differential equation and both normalization
conditions. Any twice differentiable periodic solution with these conditions
equals the explicit inverse. -/
theorem oscillator_neutral_inverse
    (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ x, HasDerivAt P (v x) x) (hv : ∀ x, HasDerivAt v (-(P x ^ p)) x)
    (h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0) (hPT : Function.Periodic P T) (hT : 0 < T)
    (hF : Continuous F) (hFT : Function.Periodic F T)
    (horth : (∫ t in 0..T, F t * v t) = 0) :
    let V := oscillatorNeutralInverse p P v F T
    Function.Periodic V T ∧ (∫ t in 0..T, V t * v t) = 0 ∧
    (∀ t, DifferentiableAt ℝ V t ∧
      HasDerivAt (deriv V) (F t - (p : ℝ) * P t ^ (p - 1) * V t) t) ∧
    ∀ Y : ℝ → ℝ, Function.Periodic Y T → (∫ t in 0..T, Y t * v t) = 0 →
      (∀ t, DifferentiableAt ℝ Y t ∧
        HasDerivAt (deriv Y) (F t - (p : ℝ) * P t ^ (p - 1) * Y t) t) → Y = V := by
  let V := oscillatorNeutralInverse p P v F T
  obtain ⟨hVT, hVorth⟩ := oscillator_neutral_inverse_periodic_orthogonal
    hodd hP hv h₀ hPT hT hF hFT horth
  have hV (t : ℝ) := oscillator_neutral_inverse_hasDerivAt (T := T) hp hodd hP hv h₀ hF t
  refine ⟨hVT, hVorth, hV, fun Y hYT hYorth hY => ?_⟩
  let Z := fun t => Y t - V t
  let Z' := fun t => deriv Y t - deriv V t
  have hZ (t : ℝ) : HasDerivAt Z (Z' t) t :=
    (hY t).1.hasDerivAt.sub (hV t).1.hasDerivAt
  have hZ' (t : ℝ) : HasDerivAt Z' (-((p : ℝ) * P t ^ (p - 1) * Z t)) t := by
    refine ((hY t).2.sub (hV t).2).congr_deriv ?_
    change _ = -((p : ℝ) * P t ^ (p - 1) * (Y t - V t))
    ring
  have hZT : Function.Periodic Z T := fun t => by
    change Y (t + T) - V (t + T) = Y t - V t
    exact congrArg₂ (· - ·) (hYT t) (hVT t)
  obtain ⟨c, hc⟩ := oscillator_periodic_linearized_eq_smul hp hodd hP hv h₀ hPT hT.ne'
    hZ hZ' hZT
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  have hYc : Continuous Y := continuous_iff_continuousAt.mpr fun t => (hY t).1.continuousAt
  have hVc : Continuous V := continuous_iff_continuousAt.mpr fun t => (hV t).1.continuousAt
  have hZorth : (∫ t in 0..T, Z t * v t) = 0 := by
    change (∫ t in 0..T, (Y t - V t) * v t) = 0
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub (f := fun t => Y t * v t) (g := fun t => V t * v t)
      ((hYc.mul hvc).intervalIntegrable _ _) ((hVc.mul hvc).intervalIntegrable _ _),
      hYorth, hVorth, sub_self]
  simp_rw [hc] at hZorth
  rw [neutral_mul_mass c] at hZorth
  have hc₀ := (mul_eq_zero.mp hZorth).resolve_right
    (oscillator_neutral_mass_pos hodd hP hv h₀ hPT hT).ne'
  exact funext fun t => sub_eq_zero.mp ((hc t).trans (by rw [hc₀, zero_mul]))

/-- A periodic forced solution requires the forcing to have zero translation projection. -/
theorem oscillator_neutral_forcing_orthogonal
    (hP : ∀ x, HasDerivAt P (v x) x) (hv : ∀ x, HasDerivAt v (-(P x ^ p)) x)
    (hPT : Function.Periodic P T) (hF : Continuous F)
    {Y : ℝ → ℝ} (hYT : Function.Periodic Y T)
    (hY : ∀ t, DifferentiableAt ℝ Y t ∧
      HasDerivAt (deriv Y) (F t - (p : ℝ) * P t ^ (p - 1) * Y t) t) :
    (∫ t in 0..T, F t * v t) = 0 := by
  let J := fun t => v t * deriv Y t - (-(P t ^ p)) * Y t
  have hJ (t : ℝ) : HasDerivAt J (F t * v t) t := by
    refine (((hv t).mul (hY t).2).sub
      ((hasDerivAt_oscillator_translation_velocity (p := p) (hP t)).mul
        (hY t).1.hasDerivAt)).congr_deriv ?_
    ring
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  have hJT : Function.Periodic J T := by
    intro t
    have hvT := periodic_of_hasDerivAt hP hPT
    have hdYT := periodic_of_hasDerivAt (fun x => (hY x).1.hasDerivAt) hYT
    change v (t + T) * deriv Y (t + T) - (-(P (t + T) ^ p)) * Y (t + T) = _
    rw [hvT t, hdYT t, hPT t, hYT t]
  have hJend : J T = J 0 := by simpa only [zero_add] using hJT 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := J)
    (fun t _ => hJ t) ((hF.mul hvc).intervalIntegrable _ _), hJend, sub_self]

/-- Continuous forcing yields a twice continuously differentiable inverse. -/
theorem contDiff_oscillatorNeutralInverse
    (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ x, HasDerivAt P (v x) x) (hv : ∀ x, HasDerivAt v (-(P x ^ p)) x)
    (h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0) (hF : Continuous F) :
    ContDiff ℝ 2 (oscillatorNeutralInverse p P v F T) := by
  let V := oscillatorNeutralInverse p P v F T
  have hV (t : ℝ) := oscillator_neutral_inverse_hasDerivAt (T := T) hp hodd hP hv h₀ hF t
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  have hVc : Continuous V := continuous_iff_continuousAt.mpr fun t => (hV t).1.continuousAt
  change ContDiff ℝ (1 + 1) V
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun t => (hV t).1, by simp, contDiff_one_iff_deriv.mpr
    ⟨fun t => (hV t).2.differentiableAt, ?_⟩⟩
  rw [show deriv (deriv V) = fun t => F t - (p : ℝ) * P t ^ (p - 1) * V t from
    funext fun t => (hV t).2.deriv]
  exact hF.sub (((hPc.pow _).const_mul _).mul hVc)

/-- For the normalized oscillator, continuous orthogonal forcing of period 2π
has a unique C² periodic solution orthogonal to the translation mode. The
witness is the explicit variation-of-parameters inverse. -/
theorem existsUnique_oscillator_neutral_inverse_two_pi
    (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ x, HasDerivAt P (v x) x) (hv : ∀ x, HasDerivAt v (-(P x ^ p)) x)
    (hP₀ : 0 < P 0) (hPT : Function.Periodic P (2 * Real.pi))
    (hF : Continuous F) (hFT : Function.Periodic F (2 * Real.pi))
    (horth : (∫ t in 0..2 * Real.pi, F t * v t) = 0) :
    ∃! Y : ℝ → ℝ, ContDiff ℝ 2 Y ∧ Function.Periodic Y (2 * Real.pi) ∧
      (∫ t in 0..2 * Real.pi, Y t * v t) = 0 ∧
      ∀ t, deriv (deriv Y) t + (p : ℝ) * P t ^ (p - 1) * Y t = F t := by
  have h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0 := Or.inl hP₀.ne'
  obtain ⟨hVT, hVorth, hV, huniq⟩ := oscillator_neutral_inverse hp hodd hP hv h₀ hPT
    (mul_pos zero_lt_two Real.pi_pos) hF hFT horth
  refine ⟨oscillatorNeutralInverse p P v F (2 * Real.pi),
    ⟨contDiff_oscillatorNeutralInverse hp hodd hP hv h₀ hF, hVT, hVorth, fun t => ?_⟩, ?_⟩
  · rw [(hV t).2.deriv, sub_add_cancel]
  · rintro Y ⟨hYc, hYT, hYorth, hY⟩
    have hYc' : ContDiff ℝ (1 + 1) Y := hYc
    obtain ⟨hYdiff, _, hY'diff⟩ := contDiff_succ_iff_deriv.mp hYc'
    apply huniq Y hYT hYorth
    intro t
    exact ⟨hYdiff t, ((contDiff_one_iff_deriv.mp hY'diff).1 t).hasDerivAt.congr_deriv
      (eq_sub_of_add_eq (hY t))⟩

end NLW
