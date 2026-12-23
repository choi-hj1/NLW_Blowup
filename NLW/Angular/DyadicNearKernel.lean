module

public import NLW.Angular.DyadicSeparation
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

import NLW.Angular.DyadicCutoff
import NLW.Angular.DyadicSymbol
import Mathlib.Tactic.NormNum

/-! # Schwartz kernels for neighboring dyadic shells -/

public section

open MeasureTheory
open scoped ContDiff FourierTransform SchwartzMap

namespace NLW

private theorem tsupport_complex_ofReal (f : Space → ℝ) :
    tsupport (fun ξ ↦ (f ξ : ℂ)) = tsupport f := by
  apply congrArg closure
  ext ξ
  simp only [Function.mem_support]
  exact Complex.ofReal_ne_zero

/-- A smooth symbol of order `d ∈ [-2, 0]` with bounds through derivative three has a
Schwartz kernel agreeing with the symbol in Fourier space on both neighboring shells.
One constant bounds the first absolute moment by `K₀ * C * 2^(m * (d - 1))`
uniformly in the symbol, its order and bound, and the two shell indices. -/
theorem exists_dyadic_near_kernel :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ {A : Space → ℂ}, ContDiff ℝ ∞ A →
      ∀ {d C : ℝ}, -2 ≤ d → d ≤ 0 → 0 ≤ C →
      (∀ j : ℕ, j ≤ 3 → ∀ y : Space, ‖iteratedFDeriv ℝ j A y‖ ≤
        C * Real.sqrt (1 + ‖y‖ ^ 2) ^ (d - (j : ℝ))) →
      ∀ {m l : ℕ}, |(m : ℤ) - (l : ℤ)| ≤ 1 →
        ∃ K : 𝓢(Space, ℂ),
          Set.EqOn A (𝓕 (K : Space → ℂ)) (dyadicShell m ∪ dyadicShell l) ∧
          (∫ x : Space, ‖x‖ * ‖K x‖) ≤ K₀ * C * (2 : ℝ) ^ ((m : ℝ) * (d - 1)) := by
  let χ : Space → ℂ := fun ξ ↦ dyadicCutoff ξ
  let χ₀ : Space → ℂ := fun ξ ↦ dyadicLowCutoff ξ
  have hχ : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp contDiff_dyadicCutoff
  have hχ₀ : ContDiff ℝ ∞ χ₀ := Complex.ofRealCLM.contDiff.comp contDiff_dyadicLowCutoff
  have hχsupp : tsupport χ = tsupport dyadicCutoff := tsupport_complex_ofReal _
  have hχ₀supp : tsupport χ₀ = tsupport dyadicLowCutoff := tsupport_complex_ofReal _
  have hinner : ∀ x ∈ tsupport χ, 1 / 8 ≤ ‖x‖ := by
    rw [hχsupp]
    exact fun _ hx ↦ (tsupport_dyadicCutoff_subset hx).1
  have houter : tsupport χ ⊆ Metric.closedBall (0 : Space) 4 := by
    rw [hχsupp]
    exact fun x hx ↦ Metric.mem_closedBall.mpr
      (by simpa only [dist_zero_right] using (tsupport_dyadicCutoff_subset hx).2)
  have houter₀ : tsupport χ₀ ⊆ Metric.closedBall (0 : Space) 8 := by
    rw [hχ₀supp, tsupport_dyadicLowCutoff]
  obtain ⟨K₀, hK₀, hmoment⟩ :=
    first_moment_fourierInv_near_block_le hχ hχ₀ hinner houter houter₀
  refine ⟨K₀, hK₀, ?_⟩
  intro A hA d C hd₁ hd₂ hC horder m l hnear
  let B : Space → ℂ := if m ≤ 1 then fun ξ ↦ A ξ * χ₀ ξ
    else fun ξ ↦ A ξ * χ ((2 : ℝ) ^ (-(m : ℝ)) • ξ)
  have hscale : (2 : ℝ) ^ (-(m : ℝ)) = ((2 : ℝ) ^ m)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have hBsmooth : ContDiff ℝ ∞ B := by
    dsimp only [B]
    split_ifs
    · exact hA.mul hχ₀
    · exact hA.mul (hχ.comp (contDiff_const_smul _))
  have hBcompact : HasCompactSupport B := by
    dsimp only [B]
    split_ifs
    · have h : HasCompactSupport χ₀ := by
        rw [HasCompactSupport, hχ₀supp]
        exact hasCompactSupport_dyadicLowCutoff
      exact h.mul_left
    · have h : HasCompactSupport χ := by
        rw [HasCompactSupport, hχsupp]
        exact hasCompactSupport_dyadicCutoff
      exact (h.comp_smul (by rw [hscale]; positivity)).mul_left
  let Bₛ : 𝓢(Space, ℂ) := hBcompact.toSchwartzMap hBsmooth
  have hBₛ : (Bₛ : Space → ℂ) = B := rfl
  refine ⟨𝓕⁻ Bₛ, ?_, ?_⟩
  · rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq, hBₛ]
    have hnear' := abs_le.mp hnear
    have hagree {k : ℕ} (hmk : m ≤ k + 1) (hkm : k ≤ m + 1) :
        Set.EqOn A B (dyadicShell k) := by
      intro ξ hξ
      dsimp only [B]
      split_ifs with hm
      · have hcut := dyadicLowCutoff_eq_one (norm_lt_four_of_mem_dyadicShell_near_low hm hkm hξ).le
        simp only [χ₀, hcut, Complex.ofReal_one, mul_one]
      · obtain ⟨hlo, hhi⟩ :=
          norm_scaled_bounds_of_mem_dyadicShell_near (by omega) hmk hkm hξ
        simp only [hscale, χ, dyadicCutoff_eq_one hlo hhi.le, Complex.ofReal_one, mul_one]
    exact (hagree (k := m) (by omega) (by omega)).union
      (hagree (k := l) (by omega) (by omega))
  · rw [SchwartzMap.fourierInv_coe, hBₛ]
    exact (hmoment hA hd₁ hd₂ hC horder m).2

end NLW
