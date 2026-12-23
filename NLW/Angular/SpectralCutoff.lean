module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.NormNum

/-! # A fixed smooth cutoff for the low spectral modes -/

public section

open scoped ContDiff

namespace NLW

private noncomputable def spectralCutoffBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- A fixed smooth spectral cutoff equal to one through radius one and
vanishing from radius two. -/
noncomputable def spectralCutoff : ℝ → ℝ := spectralCutoffBump

theorem contDiff_spectralCutoff : ContDiff ℝ ∞ spectralCutoff :=
  spectralCutoffBump.contDiff

theorem spectralCutoff_mem_Icc (x : ℝ) : spectralCutoff x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨spectralCutoffBump.nonneg, spectralCutoffBump.le_one⟩

theorem spectralCutoff_eq_one {x : ℝ} (hx : |x| ≤ 1) : spectralCutoff x = 1 :=
  spectralCutoffBump.one_of_mem_closedBall (by
    change x ∈ Metric.closedBall (0 : ℝ) 1
    simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hx)

theorem spectralCutoff_eq_zero {x : ℝ} (hx : 2 ≤ |x|) : spectralCutoff x = 0 :=
  spectralCutoffBump.zero_of_le_dist (by
    change 2 ≤ dist x (0 : ℝ)
    simpa only [dist_zero_right, Real.norm_eq_abs] using hx)

theorem tsupport_spectralCutoff : tsupport spectralCutoff = Set.Icc (-2 : ℝ) 2 := by
  change tsupport (spectralCutoffBump : ℝ → ℝ) = _
  rw [spectralCutoffBump.tsupport_eq]
  ext x
  change x ∈ Metric.closedBall (0 : ℝ) 2 ↔ _
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
  rfl

theorem hasCompactSupport_spectralCutoff : HasCompactSupport spectralCutoff :=
  spectralCutoffBump.hasCompactSupport

private theorem exists_derivative_bounds_through_four {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, |f x| ≤ B ∧ |deriv f x| ≤ B ∧
      |deriv (deriv f) x| ≤ B ∧ |deriv (deriv (deriv f)) x| ≤ B ∧
      |deriv (deriv (deriv (deriv f))) x| ≤ B := by
  obtain ⟨C, _, hC⟩ := hs.exists_bound_iteratedFDeriv hf 4
  refine ⟨max 1 C, le_max_left _ _, fun x => ?_⟩
  have h (j : ℕ) (hj : j ≤ 4) : |iteratedDeriv j f x| ≤ max 1 C := by
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using
      (hC j hj x).trans (le_max_right 1 C)
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  have h₄ := h 4 (by decide)
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h₀ h₁ h₂ h₃ h₄
  exact ⟨h₀, h₁, h₂, h₃, h₄⟩

/-- The fixed cutoff has globally bounded derivatives through fourth order. -/
theorem exists_spectralCutoff_derivative_bounds :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, |spectralCutoff x| ≤ B ∧ |deriv spectralCutoff x| ≤ B ∧
      |deriv (deriv spectralCutoff) x| ≤ B ∧ |deriv (deriv (deriv spectralCutoff)) x| ≤ B ∧
      |deriv (deriv (deriv (deriv spectralCutoff))) x| ≤ B :=
  exists_derivative_bounds_through_four contDiff_spectralCutoff hasCompactSupport_spectralCutoff

theorem contDiff_id_mul_spectralCutoff :
    ContDiff ℝ ∞ (fun x => x * spectralCutoff x) :=
  contDiff_id.mul contDiff_spectralCutoff

theorem id_mul_spectralCutoff_eq_zero {x : ℝ} (hx : 2 ≤ |x|) :
    x * spectralCutoff x = 0 := by rw [spectralCutoff_eq_zero hx, mul_zero]

/-- Multiplying the cutoff by the spectral variable preserves the required
global derivative bounds. -/
theorem exists_id_mul_spectralCutoff_derivative_bounds :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ,
      let f := fun t => t * spectralCutoff t
      |f x| ≤ B ∧ |deriv f x| ≤ B ∧ |deriv (deriv f) x| ≤ B ∧
      |deriv (deriv (deriv f)) x| ≤ B ∧ |deriv (deriv (deriv (deriv f))) x| ≤ B :=
  exists_derivative_bounds_through_four contDiff_id_mul_spectralCutoff
    (hasCompactSupport_spectralCutoff.mul_left (f := id))

end NLW
