module

public import NLW.Angular.SpectralCutoff

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A fixed smooth band for the positive spectral scales -/

public section

open scoped ContDiff

namespace NLW

/-- Difference of the cutoff and its dilation by four. -/
@[expose] noncomputable def spectralBand (x : ℝ) : ℝ :=
  spectralCutoff x - spectralCutoff (4 * x)

theorem contDiff_spectralBand : ContDiff ℝ ∞ spectralBand :=
  contDiff_spectralCutoff.sub
    (contDiff_spectralCutoff.comp (contDiff_const.mul contDiff_id))

theorem spectralBand_eq_zero_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 4) :
    spectralBand x = 0 := by
  have hscaled : |4 * x| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    linarith only [hx]
  rw [spectralBand, spectralCutoff_eq_one (hx.trans (by norm_num)),
    spectralCutoff_eq_one hscaled, sub_self]

theorem spectralBand_eq_zero_of_abs_ge {x : ℝ} (hx : 2 ≤ |x|) :
    spectralBand x = 0 := by
  have hscaled : 2 ≤ |4 * x| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    linarith only [hx]
  rw [spectralBand, spectralCutoff_eq_zero hx, spectralCutoff_eq_zero hscaled, sub_self]

theorem hasCompactSupport_spectralBand : HasCompactSupport spectralBand := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
  intro x hx
  exact abs_le.mp (le_of_not_gt fun h => hx (spectralBand_eq_zero_of_abs_ge h.le))

/-- The fixed spectral band has uniformly bounded derivatives through fourth order. -/
theorem exists_spectralBand_derivative_bounds :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, |spectralBand x| ≤ B ∧ |deriv spectralBand x| ≤ B ∧
      |deriv (deriv spectralBand) x| ≤ B ∧ |deriv (deriv (deriv spectralBand)) x| ≤ B ∧
      |deriv (deriv (deriv (deriv spectralBand))) x| ≤ B := by
  obtain ⟨C, _, hC⟩ := hasCompactSupport_spectralBand.exists_bound_iteratedFDeriv
    contDiff_spectralBand 4
  refine ⟨max 1 C, le_max_left _ _, fun x => ?_⟩
  have h (j : ℕ) (hj : j ≤ 4) : |iteratedDeriv j spectralBand x| ≤ max 1 C := by
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using
      (hC j hj x).trans (le_max_right 1 C)
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  have h₄ := h 4 (by decide)
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h₀ h₁ h₂ h₃ h₄
  exact ⟨h₀, h₁, h₂, h₃, h₄⟩

end NLW
