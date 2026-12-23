module

public import NLW.Oscillator.TransferJetComparison
public import NLW.Oscillator.HillStability
public import NLW.Oscillator.PulseHighTransfer
public import Mathlib.Analysis.Matrix.Normed

import NLW.Oscillator.PulseGeneratorMoments
import Mathlib.Tactic.Positivity

/-! # Frequency derivatives of the actual pulse transfer

Weighted absolute moments give uniform estimates for the regular transfer of
the oscillator pulse and its comparison to the limiting pulse on finite intervals.
-/

public section

open scoped ContDiff Matrix.Norms.Elementwise

namespace NLW

variable {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}

/-- Each entry of the actual pulse transfer is smooth on the whole frequency line. -/
theorem contDiff_pulseHillTransfer_entry (hp : 1 < p) (hη : 0 < η) (hP : Continuous P)
    (hleft : P (-(Real.pi / 2)) = 0) (hright : P (Real.pi / 2) = 0) (i l : Fin 2) :
    ContDiff ℝ ∞ (fun u => pulseHillTransfer u hp hη hP hleft hright i l) := by
  have hL : 0 ≤ Real.pi * η / 2 := (div_pos (mul_pos Real.pi_pos hη) zero_lt_two).le
  exact contDiff_hillTransfer_entry
    (continuous_truncatedScaledPotential_of_endpoint_zeros hp hη hP hleft hright)
    ((neg_nonpos.mpr hL).trans hL) i l

/-- The actual pulse transfer is smooth as a matrix-valued function of frequency. -/
theorem contDiff_pulseHillTransfer (hp : 1 < p) (hη : 0 < η) (hP : Continuous P)
    (hleft : P (-(Real.pi / 2)) = 0) (hright : P (Real.pi / 2) = 0) :
    ContDiff ℝ ∞ (fun u => pulseHillTransfer u hp hη hP hleft hright) :=
  contDiff_pi.mpr fun i => contDiff_pi.mpr fun l =>
    contDiff_pulseHillTransfer_entry hp hη hP hleft hright i l

/-- The actual pulse transfer is even in frequency, including at zero. -/
theorem even_pulseHillTransfer (hp : 1 < p) (hη : 0 < η) (hP : Continuous P)
    (hleft : P (-(Real.pi / 2)) = 0) (hright : P (Real.pi / 2) = 0) :
    Function.Even (fun u => pulseHillTransfer u hp hη hP hleft hright) :=
  hill_transfer_even _

/-- Moving either endpoint through the exterior preserves all entrywise frequency
derivatives of the pulse transfer. -/
theorem iteratedDeriv_hillTransfer_entry_eq_pulseHillTransfer
    (hp : 1 < p) (hη : 0 < η) (hP : Continuous P)
    (hleft : P (-(Real.pi / 2)) = 0) (hright : P (Real.pi / 2) = 0)
    {a b : ℝ} (ha : a ≤ -(Real.pi * η / 2)) (hb : Real.pi * η / 2 ≤ b)
    (j : ℕ) (u : ℝ) (i l : Fin 2) :
    iteratedDeriv j (fun w => hillTransfer w
      (continuous_truncatedScaledPotential_of_endpoint_zeros hp hη hP hleft hright)
      a b i l) u =
    iteratedDeriv j (fun w => pulseHillTransfer w hp hη hP hleft hright i l) u := by
  apply congrArg (fun f : ℝ → ℝ => iteratedDeriv j f u)
  funext w
  rw [hill_transfer_eq_pulseHillTransfer hp hη hP hleft hright ha hb]

/-- At any pair of endpoints enclosing the pulse, one constant depending only on
the maximum order bounds all frequency derivatives of both transfers. The
derivatives of their entrywise difference are bounded by that constant times the
pulse exponent. The endpoints need not be symmetric. -/
theorem exists_pulseHillTransfer_jet_bounds_endpoints (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
      (hp : Odd p) (hp₃ : 3 ≤ p) (hη : 0 < η)
      (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
      (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
      (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
      (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi))
      {a b : ℝ}, a ≤ -(Real.pi * η / 2) → Real.pi * η / 2 ≤ b →
      ∀ j ≤ k, ∀ (u : ℝ) (i l : Fin 2),
        let hp₁ : 1 < p := (by decide : 1 < 3).trans_le hp₃
        let hzeros := oscillator_zero_at_quarter_period_endpoints hp hp₁ hη hscale
          hP hv hP₀ hv₀ hleast
        let F := fun w => pulseHillTransfer w hp₁ hη
          (continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt)
          hzeros.1 hzeros.2 i l
        let G := fun w => hillTransfer w continuous_limiting_pulse a b i l
        |iteratedDeriv j F u| ≤ C ∧ |iteratedDeriv j G u| ≤ C ∧
          |iteratedDeriv j (F - G) u| ≤ C * pulseExponent p := by
  obtain ⟨M, _, hmoment⟩ := exists_pulse_generator_jet_moment_bounds k
  let D := max 0 (hillTransferJetComparisonBound k M)
  let C := max 1 (max (hillTransferJetBound k M) (D * M))
  have hD : 0 ≤ D := le_max_left _ _
  have hDC : D * M ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hBC : hillTransferJetBound k M ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro p P v η hp hp₃ hη hscale hP hv hP₀ hv₀ hleast a b ha hb j hj u i l
  dsimp only
  have hp₁ : 1 < p := (by decide : 1 < 3).trans_le hp₃
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  have hzeros := oscillator_zero_at_quarter_period_endpoints hp hp₁ hη hscale
    hP hv hP₀ hv₀ hleast
  have hW := continuous_truncatedScaledPotential_of_endpoint_zeros hp₁ hη hPc hzeros.1 hzeros.2
  have hL : 0 ≤ Real.pi * η / 2 := (div_pos (mul_pos Real.pi_pos hη) zero_lt_two).le
  have hab : a ≤ b := ha.trans ((neg_nonpos.mpr hL).trans (hL.trans hb))
  have hmom := (hmoment hp hp₃ hη hscale hP hv hP₀ hv₀ hleast).1 (k + 2) le_rfl
  obtain ⟨hA, hB, hE⟩ := hmom.2.2.2 a b
  have h₁ : hillJetMoment k (truncatedScaledPotential p P η) a b ≤ M :=
    (le_abs_self _).trans hA
  have h₂ : hillJetMoment k (fun t : ℝ => 2 / Real.cosh t ^ 2) a b ≤ M :=
    (le_abs_self _).trans hB
  have hδ : hillJetMoment k (truncatedScaledPotential p P η -
        fun t : ℝ => 2 / Real.cosh t ^ 2) a b ≤ M * pulseExponent p := by
    rw [pulseExponent, mul_one_div]
    exact (le_abs_self _).trans hE
  have hsub := abs_sub_iteratedDeriv_hillTransfer_entry_le hW continuous_limiting_pulse
    hab hj h₁ h₂ u i l
  have hδ₀ := hillJetMoment_nonneg k (truncatedScaledPotential p P η -
    fun t : ℝ => 2 / Real.cosh t ^ 2) hab
  have hfreq : 0 ≤ pulseExponent p := by unfold pulseExponent; positivity
  have heq := iteratedDeriv_hillTransfer_entry_eq_pulseHillTransfer
    hp₁ hη hPc hzeros.1 hzeros.2 ha hb j u i l
  have hF := contDiff_pulseHillTransfer_entry hp₁ hη hPc hzeros.1 hzeros.2 i l
  have hG := contDiff_hillTransfer_entry continuous_limiting_pulse hab i l
  refine ⟨?_, (abs_iteratedDeriv_hillTransfer_entry_le continuous_limiting_pulse
    hab hj h₂ u i l).trans hBC, ?_⟩
  · rw [← heq]
    exact (abs_iteratedDeriv_hillTransfer_entry_le hW hab hj h₁ u i l).trans hBC
  · rw [iteratedDeriv_sub (hF.contDiffAt.of_le (by simp)) (hG.contDiffAt.of_le (by simp)), ← heq]
    refine hsub.trans ((mul_le_mul_of_nonneg_right (le_max_right 0 _) hδ₀).trans
      ((mul_le_mul_of_nonneg_left hδ hD).trans ?_))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hDC hfreq

/-- The symmetric finite-cutoff comparison to the actual pulse transfer holds
at every cutoff at least as large as the pulse half-width. -/
theorem exists_pulseHillTransfer_jet_bounds (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
      (hp : Odd p) (hp₃ : 3 ≤ p) (hη : 0 < η)
      (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
      (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
      (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
      (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi))
      (T : ℝ), Real.pi * η / 2 ≤ T →
      ∀ j ≤ k, ∀ (u : ℝ) (i l : Fin 2),
        let hp₁ : 1 < p := (by decide : 1 < 3).trans_le hp₃
        let hzeros := oscillator_zero_at_quarter_period_endpoints hp hp₁ hη hscale
          hP hv hP₀ hv₀ hleast
        let F := fun w => pulseHillTransfer w hp₁ hη
          (continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt)
          hzeros.1 hzeros.2 i l
        let G := fun w => hillTransfer w continuous_limiting_pulse (-T) T i l
        |iteratedDeriv j F u| ≤ C ∧ |iteratedDeriv j G u| ≤ C ∧
          |iteratedDeriv j (F - G) u| ≤ C * pulseExponent p := by
  obtain ⟨C, hC, h⟩ := exists_pulseHillTransfer_jet_bounds_endpoints k
  refine ⟨C, hC, ?_⟩
  intro p P v η hp hp₃ hη hscale hP hv hP₀ hv₀ hleast T hT
  exact h hp hp₃ hη hscale hP hv hP₀ hv₀ hleast (neg_le_neg hT) hT

end NLW
