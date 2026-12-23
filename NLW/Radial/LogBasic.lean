module

public import NLW.Radial.LogDerivative

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Local calculus for logarithmic radial derivatives -/

public section

open Filter
open scoped ContDiff Topology

namespace NLW

/-- Every iterated logarithmic radial derivative preserves smoothness at a point. -/
theorem radial_log_deriv_contDiffAt (n : ℕ) {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (radialLogDeriv n f) x := by
  induction n with
  | zero => simpa only [radial_log_deriv_zero] using hf
  | succ n ih =>
    change ContDiffAt ℝ ∞ (fun y => y * deriv (radialLogDeriv n f) y) x
    exact ContDiffAt.mul contDiffAt_id (ih.derivWithin (show ∞ + 1 ≤ ∞ from le_rfl))

/-- Logarithmic radial differentiation preserves equality on a neighborhood. -/
theorem radial_log_deriv_eventually_eq (n : ℕ) {f g : ℝ → ℝ} {x : ℝ}
    (h : f =ᶠ[𝓝 x] g) : radialLogDeriv n f =ᶠ[𝓝 x] radialLogDeriv n g := by
  induction n with
  | zero => simpa only [radial_log_deriv_zero] using h
  | succ n ih =>
    filter_upwards [ih.deriv] with y hy
    rw [radial_log_deriv_succ, radial_log_deriv_succ, hy]

/-- The value of a logarithmic radial derivative depends only on the function near the point. -/
theorem radial_log_deriv_congr_of_eventually_eq (n : ℕ) {f g : ℝ → ℝ} {x : ℝ}
    (h : f =ᶠ[𝓝 x] g) : radialLogDeriv n f x = radialLogDeriv n g x :=
  (radial_log_deriv_eventually_eq n h).eq_of_nhds

private theorem radial_log_deriv_apply_first (n : ℕ) (f : ℝ → ℝ) :
    radialLogDeriv n (fun y => y * deriv f y) = radialLogDeriv (n + 1) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext y
    rw [radial_log_deriv_succ, ih, radial_log_deriv_succ]

/-- Logarithmic radial derivatives preserve addition of functions smooth at the point. -/
theorem radial_log_deriv_add_at (n : ℕ) {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    radialLogDeriv n (fun y => f y + g y) x = radialLogDeriv n f x + radialLogDeriv n g x := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have h : (fun y => y * deriv (fun z => f z + g z) y) =ᶠ[𝓝 x]
        (fun y => y * deriv f y + y * deriv g y) := by
      have hf₁ : ContDiffAt ℝ 1 f x := hf.of_le (by simp)
      have hg₁ : ContDiffAt ℝ 1 g x := hg.of_le (by simp)
      filter_upwards [hf₁.eventually (by simp), hg₁.eventually (by simp)] with y hfy hgy
      change y * deriv (f + g) y = y * deriv f y + y * deriv g y
      rw [deriv_add hfy.differentiableAt_one hgy.differentiableAt_one, mul_add]
    have hf' : ContDiffAt ℝ ∞ (fun y => y * deriv f y) x := radial_log_deriv_contDiffAt 1 hf
    have hg' : ContDiffAt ℝ ∞ (fun y => y * deriv g y) x := radial_log_deriv_contDiffAt 1 hg
    simp only [← radial_log_deriv_apply_first]
    exact (radial_log_deriv_congr_of_eventually_eq n h).trans (ih hf' hg')

/-- Real constant factors commute with logarithmic radial differentiation at every point. -/
theorem radial_log_deriv_const_mul_at (n : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    radialLogDeriv n (fun y => c * f y) x = c * radialLogDeriv n f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [radial_log_deriv_succ, radial_log_deriv_succ, funext ih, deriv_const_mul_field, mul_left_comm]

/-- Logarithmic radial derivatives preserve subtraction of functions smooth at the point. -/
theorem radial_log_deriv_sub_at (n : ℕ) {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    radialLogDeriv n (fun y => f y - g y) x = radialLogDeriv n f x - radialLogDeriv n g x := by
  have hg' : ContDiffAt ℝ ∞ (fun y => (-1 : ℝ) * g y) x := ContDiffAt.mul contDiffAt_const hg
  have h := radial_log_deriv_add_at n hf hg'
  rw [radial_log_deriv_const_mul_at] at h
  simpa only [neg_one_mul, sub_eq_add_neg] using h

/-- Every positive-order logarithmic radial derivative of a constant vanishes. -/
@[simp] theorem radial_log_deriv_const_succ_at (n : ℕ) (c x : ℝ) :
    radialLogDeriv (n + 1) (fun _ => c) x = 0 := by
  induction n generalizing x with
  | zero => rw [radial_log_deriv_succ, radial_log_deriv_zero, deriv_const, mul_zero]
  | succ n ih => rw [radial_log_deriv_succ, funext ih, deriv_const, mul_zero]

/-- The identity is fixed by every iterated logarithmic radial derivative. -/
@[simp] theorem radial_log_deriv_id_at (n : ℕ) (x : ℝ) :
    radialLogDeriv n id x = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have h : radialLogDeriv n (id : ℝ → ℝ) = id := funext ih
    rw [radial_log_deriv_succ, h, deriv_id, mul_one]

/-- At a nonzero point, the logarithmic radial derivative of the reciprocal alternates sign. -/
theorem radial_log_deriv_one_div_at (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    radialLogDeriv n (fun y => 1 / y) x = (-1 : ℝ) ^ n / x := by
  simp only [div_eq_mul_inv, one_mul]
  induction n generalizing x with
  | zero => simp only [radial_log_deriv_zero, pow_zero, one_mul]
  | succ n ih =>
    have h : radialLogDeriv n (fun y => y⁻¹) =ᶠ[𝓝 x]
        (fun y => (-1 : ℝ) ^ n * y⁻¹) := (eventually_ne_nhds hx).mono fun _ hy => ih hy
    rw [radial_log_deriv_succ, h.deriv_eq, deriv_const_mul_field, deriv_inv, pow_succ]
    field_simp [hx]
    ring

end NLW
