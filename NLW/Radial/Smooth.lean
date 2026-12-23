module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Smoothness of solutions to scalar differential equations -/

public section

open scoped ContDiff

namespace NLW

/-- A differentiable solution of a scalar differential equation on an open set is smooth
if the right-hand side is smooth at every point of the solution graph. -/
theorem contDiffOn_of_smooth_scalar_field {s : Set ℝ} (hs : IsOpen s)
    {v : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hv : ∀ t ∈ s, HasDerivAt v (f t (v t)) t)
    (hf : ∀ t ∈ s, ContDiffAt ℝ ∞ (Function.uncurry f) (t, v t)) :
    ContDiffOn ℝ ∞ v s := by
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero =>
      exact contDiffOn_zero.mpr fun t ht => (hv t ht).continuousAt.continuousWithinAt
  | succ n ih =>
      change ContDiffOn ℝ ((n : ℕ∞ω) + 1) v s
      refine (contDiffOn_succ_iff_deriv_of_isOpen hs).mpr ⟨?_, ?_, ?_⟩
      · exact fun t ht => (hv t ht).differentiableAt.differentiableWithinAt
      · intro hn
        exact (WithTop.coe_ne_top hn).elim
      · have hfield : ContDiffOn ℝ n (fun t => f t (v t)) s := by
          intro t ht
          have hgraph : ContDiffWithinAt ℝ n (fun x => (x, v x)) s t :=
            contDiffWithinAt_id.prodMk (ih t ht)
          exact ((contDiffAt_infty.mp (hf t ht)) n).comp_contDiffWithinAt t hgraph
        exact hfield.congr fun t ht => (hv t ht).deriv

end NLW
