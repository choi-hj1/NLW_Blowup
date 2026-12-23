module

public import NLW.Radial.Asymptotic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Logarithmic differentiation in the scaled radial coordinate

Pulling back by `radialXi` converts each scaled derivative into an ordinary
radius derivative multiplied by `-1 / 2`.
-/

public section

open Filter
open scoped ContDiff Topology

namespace NLW

/-- The `m`-fold application of the operator `f ↦ (fun x => x * deriv f x)`. -/
@[expose] noncomputable def radialLogDeriv : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f => f
  | m + 1, f => fun x => x * deriv (radialLogDeriv m f) x

/-- The zeroth scaled derivative is the original function. -/
@[simp] theorem radial_log_deriv_zero (f : ℝ → ℝ) : radialLogDeriv 0 f = f := rfl

/-- The next scaled derivative is the derivative of the preceding one times the coordinate. -/
theorem radial_log_deriv_succ (m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    radialLogDeriv (m + 1) f x = x * deriv (radialLogDeriv m f) x := rfl

/-- The derivative of the radius with respect to the positive scaled coordinate. -/
theorem hasDerivAt_radial_xi {α L κ : ℝ} (hα : 0 < α) (hL : 0 < L) (hκ : 0 < κ) :
    HasDerivAt (radialXi α L) (-1 / (2 * κ)) κ := by
  have hscale := mul_pos hα hL
  have hlocal : radialXi α L =ᶠ[𝓝 κ] fun x => (-Real.log (α * L) - Real.log x) / 2 := by
    filter_upwards [lt_mem_nhds hκ] with x hx
    have hlog := Real.log_exp (-2 * radialXi α L x)
    rw [← mul_radial_kappa_eq_exp hα.ne' hL.ne', radialKappa_radialXi hα hL hx,
      Real.log_mul hscale.ne' hx.ne'] at hlog
    linarith only [hlog]
  have hd := ((Real.hasDerivAt_log hκ.ne').const_sub (-Real.log (α * L))).div_const 2
  convert hd.congr_of_eventuallyEq hlocal using 1
  simp only [div_eq_mul_inv, mul_inv_rev, neg_mul, one_mul]

/-- The ordinary derivative of the radius at a positive scaled coordinate. -/
theorem deriv_radial_xi {α L κ : ℝ} (hα : 0 < α) (hL : 0 < L) (hκ : 0 < κ) :
    deriv (radialXi α L) κ = -1 / (2 * κ) :=
  (hasDerivAt_radial_xi hα hL hκ).deriv

/-- Repeated scaled differentiation of a smooth pullback gives the corresponding
ordinary radius derivative with one factor of `-1 / 2` per differentiation. -/
theorem radial_log_deriv_comp_radial_xi (m : ℕ) {α L κ : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hg : ContDiff ℝ ∞ g) (hκ : 0 < κ) :
    radialLogDeriv m (fun k => g (radialXi α L k)) κ =
      (-1 / 2 : ℝ) ^ m * iteratedDeriv m g (radialXi α L κ) := by
  induction m generalizing κ with
  | zero => simp only [radial_log_deriv_zero, iteratedDeriv_zero, pow_zero, one_mul]
  | succ m ih =>
    have hlocal : radialLogDeriv m (fun k => g (radialXi α L k)) =ᶠ[𝓝 κ]
        fun k => (-1 / 2 : ℝ) ^ m * iteratedDeriv m g (radialXi α L k) := by
      filter_upwards [lt_mem_nhds hκ] with k hk
      exact ih hk
    have hg' := (hg.differentiable_iteratedDeriv m (by exact_mod_cast ENat.natCast_lt_top m))
      (radialXi α L κ)
    have hcomp := ((hg'.hasDerivAt.comp κ (hasDerivAt_radial_xi hα hL hκ)).const_mul
      ((-1 / 2 : ℝ) ^ m)).congr_of_eventuallyEq hlocal
    rw [radial_log_deriv_succ, hcomp.deriv, iteratedDeriv_succ, pow_succ]
    field_simp [hκ.ne']

/-- The absolute scaled derivative is bounded by the absolute radius derivative. -/
theorem abs_radial_log_deriv_comp_radial_xi_le (m : ℕ) {α L κ : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hg : ContDiff ℝ ∞ g) (hκ : 0 < κ) :
    |radialLogDeriv m (fun k => g (radialXi α L k)) κ| ≤
      |iteratedDeriv m g (radialXi α L κ)| := by
  rw [radial_log_deriv_comp_radial_xi m hα hL hg hκ, abs_mul, abs_pow]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (by norm_num))

end NLW
