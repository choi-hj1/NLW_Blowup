module

public import NLW.Radial.JoinedLinearBaseBallOde
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # Smooth regular solutions of the mode equation on the ball

Section 5.6. For a ball profile with `A_b` nowhere zero, `T > 0`, every value at the center and
every smooth even source the mode equation has an even solution, smooth on the line, which solves
the equation at all radii in `(0, T)`. It is the solution of the integral equation at the center,
continued by the ordinary equation and cut off beyond `T`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- The equation of a mode on the ball at the radii in `(0, T)`. -/
@[expose] def IsJoinedLinearBaseBallSolution (l : ℕ) (α ν : ℝ) (v : ℝ → ℝ) (T : ℝ) (β w : ℝ → ℂ) :
    Prop :=
  ∀ s ∈ Ioo 0 T, (radialA α (v s) : ℂ) * (deriv (deriv w) s +
    (((2 * l + 2) / s : ℝ) : ℂ) * deriv w s - joinedLinearBaseC₁ l α ν v s * deriv w s -
      joinedLinearBaseC₀ l α ν v s * w s) = β s

variable {l : ℕ} {α ν : ℝ} {v : ℝ → ℝ} {T : ℝ} {β β' w w' : ℝ → ℂ}

/-- Superposition of solutions. -/
theorem IsJoinedLinearBaseBallSolution.add_mul (h : IsJoinedLinearBaseBallSolution l α ν v T β w)
    (h' : IsJoinedLinearBaseBallSolution l α ν v T β' w') (hw : ContDiff ℝ ∞ w)
    (hw' : ContDiff ℝ ∞ w') (a : ℂ) :
    IsJoinedLinearBaseBallSolution l α ν v T (fun s => β s + a * β' s) (fun s => w s + a * w' s) :=
  fun s hs => by
    have hd {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) : Differentiable ℝ u ∧ ContDiff ℝ ∞ (deriv u) :=
      contDiff_infty_iff_deriv.1 hu
    have h₁ : deriv (fun s => w s + a * w' s) = fun s => deriv w s + a * deriv w' s :=
      funext fun s => ((((hd hw).1 s).hasDerivAt).add
        (((hd hw').1 s).hasDerivAt.const_mul a)).deriv
    have h₂ : deriv (fun s => deriv w s + a * deriv w' s) s =
        deriv (deriv w) s + a * deriv (deriv w') s :=
      ((((hd (hd hw).2).1 s).hasDerivAt).add
        (((hd (hd hw').2).1 s).hasDerivAt.const_mul a)).deriv
    rw [h₁, h₂]
    linear_combination h s hs + a * h' s hs

/-- Section 5.6: smooth regular solutions with every value at the center. -/
theorem exists_joinedLinearBaseBallSolution (hv : IsBallProfile v) (hA : ∀ s, radialA α (v s) ≠ 0)
    (l : ℕ) (ν : ℝ) (hT : 0 < T) (hβ : ContDiff ℝ ∞ β) (heven : Function.Even β) (a : ℂ) :
    ∃ w : ℝ → ℂ, ContDiff ℝ ∞ w ∧ Function.Even w ∧ w 0 = a ∧
      IsJoinedLinearBaseBallSolution l α ν v T β w := by
  have hR : 0 < T + 1 := by linarith
  obtain ⟨hc₁, hc₀⟩ := contDiff_joinedLinearBaseCoefficients (l := l) (ν := ν) hv hA
  obtain ⟨hp₁, hp₀⟩ := joinedLinearBaseCoefficients_parity (l := l) (α := α) (ν := ν) hv
  have hA₀ : ContDiff ℝ ∞ fun s => radialA α (v s) :=
    (contDiff_const.sub (contDiff_const.mul (hv.smooth.pow 2))).div
      (contDiff_const.sub (hv.smooth.pow 2)) hv.one_sub_ne
  have hAc : ContDiff ℝ ∞ fun s => (radialA α (v s) : ℂ) := Complex.ofRealCLM.contDiff.comp hA₀
  have hA' (s : ℝ) : (radialA α (v s) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hA s)
  let h : ℝ → ℂ := fun s => (radialA α (v s) : ℂ)⁻¹ * β s
  have hh : ContDiff ℝ ∞ h := (hAc.inv hA').mul hβ
  have hhe : Function.Even h := fun s => by
    change (radialA α (v (-s)) : ℂ)⁻¹ * β (-s) = _
    rw [heven s, radialA, hv.odd s, neg_sq]
    rfl
  obtain ⟨U, V, hs, -⟩ := exists_complexRegularCenterSolution_on_Icc l hR a
    hh.continuous.continuousOn hc₁.continuous.continuousOn hc₀.continuous.continuousOn
  obtain ⟨hU, -⟩ := hs.contDiffOn hR hh.contDiffOn hc₁.contDiffOn hc₀.contDiffOn
  have hpar := hs.parity hR hh.continuous.continuousOn hc₁.continuous.continuousOn
    hc₀.continuous.continuousOn hhe hp₁ hp₀
  let χ : ContDiffBump (0 : ℝ) := ⟨T, T + 1 / 2, hT, by linarith⟩
  have hzero (r : ℝ) (hr : T + 1 / 2 ≤ |r|) : χ r = 0 :=
    χ.zero_of_le_dist (by simpa only [Real.dist_eq, sub_zero] using hr)
  have hone (r : ℝ) (hr : |r| ≤ T) : χ r = 1 := χ.one_of_mem_closedBall (by
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hr)
  have hnear {r : ℝ} (hr : |r| < T + 1) : Icc (-(T + 1)) (T + 1) ∈ 𝓝 r :=
    Icc_mem_nhds (abs_lt.1 hr).1 (abs_lt.1 hr).2
  let w : ℝ → ℂ := fun r => (χ r : ℂ) * U r
  have hwU {s : ℝ} (hs' : s ∈ Ioo 0 T) : w =ᶠ[𝓝 s] U := by
    filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with r hr
    change (χ r : ℂ) * U r = U r
    rw [hone r (abs_le.2 ⟨by linarith [hr.1], hr.2.le⟩), Complex.ofReal_one, one_mul]
  refine ⟨w, contDiff_iff_contDiffAt.2 fun r => ?_, fun r => ?_, ?_, fun s hs' => ?_⟩
  · by_cases hr : |r| < T + 1
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp r χ.contDiff.contDiffAt).mul
        ((hU r (abs_le.1 hr.le)).contDiffAt (hnear hr))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      have h₁ : T + 1 / 2 < |r| := by linarith [not_lt.1 hr]
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h₁)] with t ht
      change (χ t : ℂ) * U t = 0
      rw [hzero t ht.le, Complex.ofReal_zero, zero_mul]
  · change (χ (-r) : ℂ) * U (-r) = (χ r : ℂ) * U r
    rw [χ.neg]
    by_cases hr : |r| < T + 1
    · rw [(hpar r (abs_le.1 hr.le)).1]
    · rw [hzero r (by linarith [not_lt.1 hr]), Complex.ofReal_zero, zero_mul, zero_mul]
  · change (χ 0 : ℂ) * U 0 = a
    rw [hone 0 (by rw [abs_zero]; exact hT.le), Complex.ofReal_one, one_mul, hs.value_zero]
  · have hs₁ : |s| < T + 1 := abs_lt.2 ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    have hd (r : ℝ) (hr : r ∈ Ioo 0 T) : HasDerivAt U (V r) r := by
      have hr₁ : |r| < T + 1 := abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
      exact (hs.hasDerivWithinAt_position r (abs_le.1 hr₁.le)).hasDerivAt (hnear hr₁)
    have hV := (hs.hasDerivWithinAt_velocity s (abs_le.1 hs₁.le) hs'.1.ne').hasDerivAt (hnear hs₁)
    have hdw : deriv w =ᶠ[𝓝 s] V := by
      filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with r hr
      rw [(hwU hr).deriv_eq, (hd r hr).deriv]
    rw [hdw.deriv_eq, hV.deriv, hdw.self_of_nhds, (hwU hs').self_of_nhds,
      complexRegularCenterSource, Complex.real_smul]
    have h₁ : (radialA α (v s) : ℂ) * h s = β s := mul_inv_cancel_left₀ (hA' s) _
    push_cast
    linear_combination h₁

end NLW
