module

public import NLW.Radial.LogDerivative

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The product rule for logarithmic derivatives

The exponential coordinate identifies `x ∂ₓ` with ordinary differentiation.
-/

public section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NLW

private theorem radial_log_deriv_succ_right (n : ℕ) (f : ℝ → ℝ) :
    radialLogDeriv (n + 1) f = radialLogDeriv n (fun x => x * deriv f x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [radial_log_deriv_succ, radial_log_deriv_succ n, ih]

/-- At `exp s`, the `n`th logarithmic derivative of a locally `C^n` function
is the `n`th ordinary derivative of its exponential pullback at `s`. -/
theorem radial_log_deriv_exp (n : ℕ) {f : ℝ → ℝ} {s : ℝ}
    (hf : ContDiffAt ℝ n f (Real.exp s)) :
    radialLogDeriv n f (Real.exp s) = iteratedDeriv n (fun t => f (Real.exp t)) s := by
  induction n generalizing f with
  | zero => rw [radial_log_deriv_zero, iteratedDeriv_zero]
  | succ n ih =>
    have hderiv : ContDiffAt ℝ n (deriv f) (Real.exp s) :=
      hf.derivWithin (by rw [Nat.cast_succ])
    have hnext : ContDiffAt ℝ n (fun x => x * deriv f x) (Real.exp s) :=
      contDiffAt_id.mul hderiv
    have hchain : (fun t => Real.exp t * deriv f (Real.exp t)) =ᶠ[𝓝 s]
        deriv (fun t => f (Real.exp t)) := by
      filter_upwards [Real.continuous_exp.continuousAt.eventually (hf.eventually (by simp))]
        with t ht
      have hd := (ht.differentiableAt (by simp)).hasDerivAt
      exact (mul_comm _ _).trans (hd.comp t (Real.hasDerivAt_exp t)).deriv.symm
    rw [radial_log_deriv_succ_right, ih hnext, iteratedDeriv_succ']
    exact hchain.iteratedDeriv_eq n

/-- The iterated logarithmic Leibniz rule at a positive point where both factors
are locally `C^n`. -/
theorem radial_log_deriv_mul_of_contDiffAt (n : ℕ) {x : ℝ} {f g : ℝ → ℝ}
    (hx : 0 < x) (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    radialLogDeriv n (fun k => f k * g k) x =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * radialLogDeriv i f x * radialLogDeriv (n - i) g x := by
  rw [← Real.exp_log hx] at hf hg ⊢
  have hf_exp : ContDiffAt ℝ n (fun t => f (Real.exp t)) (Real.log x) :=
    hf.comp _ Real.contDiff_exp.contDiffAt
  have hg_exp : ContDiffAt ℝ n (fun t => g (Real.exp t)) (Real.log x) :=
    hg.comp _ Real.contDiff_exp.contDiffAt
  rw [radial_log_deriv_exp n (hf.mul hg),
    iteratedDeriv_fun_mul hf_exp hg_exp]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [radial_log_deriv_exp i (hf.of_le (Nat.cast_le.mpr hi')),
    radial_log_deriv_exp (n - i) (hg.of_le (Nat.cast_le.mpr (Nat.sub_le n i)))]

/-- The iterated logarithmic Leibniz rule for factors smooth on the positive
half-line. -/
theorem radial_log_deriv_mul (n : ℕ) {x : ℝ} {f g : ℝ → ℝ}
    (hx : 0 < x) (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hg : ContDiffOn ℝ ∞ g (Ioi 0)) :
    radialLogDeriv n (fun k => f k * g k) x =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * radialLogDeriv i f x * radialLogDeriv (n - i) g x := by
  have hmem := Ioi_mem_nhds hx
  exact radial_log_deriv_mul_of_contDiffAt n hx
    (((hf x hx).contDiffAt hmem).of_le (by simp))
    (((hg x hx).contDiffAt hmem).of_le (by simp))

end NLW
