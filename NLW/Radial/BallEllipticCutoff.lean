module

public import NLW.Radial.PhysicalBallSobolevBootstrap

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scaled cutoffs and directional words in the ball charts

Section 5.5 (the elliptic part of (5.44)). The local elliptic estimate is applied on nested balls
whose radii are fixed multiples of a small radius. The cutoffs between two such balls are dilations
of one bump function, so their derivatives cost fixed powers of the radius. The words of constant
directional derivatives are values of the iterated Fréchet derivatives.
-/

public section

open Function Metric Set
open scoped ContDiff

namespace NLW

/-- A word of constant directional derivatives is the value of the iterated
derivative on the word. -/
theorem ballChartJet_eq_iteratedFDeriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ps : List X) {u : X → ℂ} (hu : ContDiff ℝ ∞ u) (x : X) :
    ballChartJet ps u x = iteratedFDeriv ℝ ps.length u x fun i => ps.get i := by
  induction ps generalizing x with
  | nil => simp [ballChartJet]
  | cons p ps ih =>
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ ps.length u) x :=
      (hu.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)) x
    have h₁ : ballChartJet ps u = fun y => iteratedFDeriv ℝ ps.length u y fun i => ps.get i :=
      funext ih
    change fderiv ℝ (ballChartJet ps u) x p = _
    rw [h₁, fderiv_continuousMultilinear_apply_const_apply hd]
    exact (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (n := ps.length) (f := u) (x := x)
      fun i => (p :: ps).get i).symm

/-- A word of directions of norm at most one is bounded by the iterated
derivative of the same order. -/
theorem norm_ballChartJet_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ps : List X} (hp : ∀ p ∈ ps, ‖p‖ ≤ 1) {u : X → ℂ} (hu : ContDiff ℝ ∞ u) (x : X) :
    ‖ballChartJet ps u x‖ ≤ ‖iteratedFDeriv ℝ ps.length u x‖ := by
  rw [ballChartJet_eq_iteratedFDeriv ps hu]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) ?_)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hp _ (List.get_mem ps i)

/-- Cutoffs between balls of radii `a ρ` and `b ρ` with derivatives of order at
most two bounded by a fixed multiple of `ρ⁻¹ ^ 2`. -/
theorem exists_ballElliptic_cutoff {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∃ χ : Space → ℂ, ContDiff ℝ ∞ χ ∧
      tsupport χ ⊆ closedBall 0 (b * ρ) ∧ (∀ x ∈ closedBall (0 : Space) (a * ρ), χ x = 1) ∧
      ∀ ps : List Space, ps.length ≤ 2 → (∀ p ∈ ps, ‖p‖ ≤ 1) → ∀ x,
        ‖ballChartJet ps χ x‖ ≤ C * ρ⁻¹ ^ 2 := by
  let f : ContDiffBump (0 : Space) := ⟨a, b, ha, hab⟩
  let g : Space → ℂ := fun x => (f x : ℂ)
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp f.contDiff
  have hgs : HasCompactSupport g := f.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
  obtain ⟨A, hA₀, hA⟩ := hgs.exists_bound_iteratedFDeriv hg 2
  let C : ℝ := 1 + A
  have hC : 1 ≤ C := le_add_of_nonneg_right hA₀
  refine ⟨C, hC, fun ρ hρ hρ₁ => ⟨fun x => g (ρ⁻¹ • x), ?_, ?_, ?_, ?_⟩⟩
  · exact hg.comp (contDiff_id.const_smul _)
  · refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    have h : ρ⁻¹ • x ∈ support (f : Space → ℝ) := by
      intro h
      exact hx (by change ((f (ρ⁻¹ • x) : ℝ) : ℂ) = 0; rw [h, Complex.ofReal_zero])
    rw [f.support_eq, mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le,
      ← div_eq_inv_mul, div_lt_iff₀ hρ] at h
    exact mem_closedBall_zero_iff.mpr h.le
  · intro x hx
    have h : f (ρ⁻¹ • x) = 1 := by
      refine f.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr ?_)
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, ← div_eq_inv_mul, div_le_iff₀ hρ]
      exact mem_closedBall_zero_iff.mp hx
    change ((f (ρ⁻¹ • x) : ℝ) : ℂ) = 1
    rw [h, Complex.ofReal_one]
  · intro ps hps hp x
    refine (norm_ballChartJet_le hp (hg.comp (contDiff_id.const_smul _)) x).trans ?_
    have h1 : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ).mpr hρ₁
    change ‖iteratedFDeriv ℝ ps.length (fun z : Space => g (ρ⁻¹ • z)) x‖ ≤ _
    rw [iteratedFDeriv_comp_const_smul _ (hg.of_le (by simp)), norm_smul, norm_pow, norm_inv,
      Real.norm_of_nonneg hρ.le, mul_comm]
    exact mul_le_mul ((hA _ hps _).trans (le_add_of_nonneg_left zero_le_one)) (pow_le_pow_right₀ h1 hps) (by positivity)
      (zero_le_one.trans hC)

end NLW
