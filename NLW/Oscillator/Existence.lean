module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import NLW.Oscillator.Cutoff
import NLW.Oscillator.Global
import NLW.Physical.ConeCutoff

/-!
# Global existence and smoothness for the power oscillator

A compactly supported truncation gives a global phase trajectory. Conservation of
energy keeps it where the cutoff equals one. The phase equations then give smoothness
by induction on the number of derivatives.
-/

public section

namespace NLW

open Metric
open scoped ContDiff

/-- For an odd power, the oscillator with initial position one and initial velocity zero
has a solution on the whole real line. -/
theorem exists_global_oscillator {p : ℕ} (hp : Odd p) :
    ∃ P v : ℝ → ℝ, P 0 = 1 ∧ v 0 = 0 ∧
      (∀ t, HasDerivAt P (v t) t) ∧ (∀ t, HasDerivAt v (-(P t ^ p)) t) := by
  have hsubset : closedBall (0 : ℝ × ℝ) 1 ⊆ ball 0 2 :=
    closedBall_subset_ball one_lt_two
  obtain ⟨χ, hχ, hχsupport, hχone⟩ :=
    exists_smooth_cutoff_near_compact (isCompact_closedBall _ _) isOpen_ball hsubset
  have hχcompact : HasCompactSupport χ :=
    (isCompact_closedBall (0 : ℝ × ℝ) 2).of_isClosed_subset (isClosed_tsupport χ)
      (hχsupport.trans ball_subset_closedBall)
  have hχunit (z : ℝ × ℝ) (hz : ‖z‖ ≤ 1) : χ z = 1 :=
    (hχone z (mem_closedBall_zero_iff.mpr hz)).eq_of_nhds
  let f (z : ℝ × ℝ) : ℝ × ℝ := χ z • (z.2, -(z.1 ^ p))
  have hf : ContDiff ℝ 1 f :=
    (hχ.of_le (by simp)).smul (contDiff_snd.prodMk (contDiff_fst.pow p).neg)
  have hfcompact : HasCompactSupport f :=
    hχcompact.smul_right (f' := fun z => (z.2, -(z.1 ^ p)))
  obtain ⟨u, hu₀, hu⟩ := exists_global_ode_of_contDiff_of_hasCompactSupport hf hfcompact (1, 0)
  let P (t : ℝ) := (u t).1
  let v (t : ℝ) := (u t).2
  have hP₀ : P 0 = 1 := congrArg Prod.fst hu₀
  have hv₀ : v 0 = 0 := congrArg Prod.snd hu₀
  have hP (t : ℝ) : HasDerivAt P (χ (P t, v t) * v t) t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hu t)
  have hv (t : ℝ) : HasDerivAt v (χ (P t, v t) * -(P t ^ p)) t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hu t)
  have hsystem := oscillator_hasDerivAt_of_cutoff hp hχunit hP hv hP₀ hv₀
  exact ⟨P, v, hP₀, hv₀, fun t => (hsystem t).1, fun t => (hsystem t).2⟩

/-- Both components of any solution of the power oscillator system are smooth. -/
theorem oscillator_contDiff {p : ℕ} {P v : ℝ → ℝ}
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t) :
    ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ v := by
  have hPd : Differentiable ℝ P := fun t => (hP t).differentiableAt
  have hvd : Differentiable ℝ v := fun t => (hv t).differentiableAt
  have hPderiv : deriv P = v := funext fun t => (hP t).deriv
  have hvderiv : deriv v = fun t => -(P t ^ p) := funext fun t => (hv t).deriv
  have hfinite (n : ℕ) : ContDiff ℝ n P ∧ ContDiff ℝ n v := by
    induction n with
    | zero => exact ⟨contDiff_zero.mpr hPd.continuous, contDiff_zero.mpr hvd.continuous⟩
    | succ n ih =>
      simp only [Nat.cast_succ]
      have hn : (n : ℕ∞ω) ≠ ω := WithTop.natCast_ne_top n
      constructor
      · refine contDiff_succ_iff_deriv.mpr ⟨hPd, fun h => (hn h).elim, ?_⟩
        exact hPderiv.symm ▸ ih.2
      · refine contDiff_succ_iff_deriv.mpr ⟨hvd, fun h => (hn h).elim, ?_⟩
        exact hvderiv.symm ▸ (ih.1.pow p).neg
  exact ⟨contDiff_infty.mpr fun n => (hfinite n).1, contDiff_infty.mpr fun n => (hfinite n).2⟩

end NLW
