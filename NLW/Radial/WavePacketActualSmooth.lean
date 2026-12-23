module

public import NLW.Radial.JoinedSphericalCore

import all NLW.Angular.WaveMetricCommutator
import NLW.Angular.CommutatorEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Commutators of cone multipliers with smooth coefficients

Lemma B.2, (B.5), for the bound of `[S₀, e] ∂ₓ` in Lemma 5.5. The commutator of a Fourier multiplier
of order `q`, equal to `-2` or `0`, with a bounded smooth coefficient has order `q - 1`, with a
constant linear in the bound of the derivatives of order one to ten of the coefficient.
-/

public section

open MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "S" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "FM" => SchwartzMap.fourierMultiplierCLM ℂ
local notation "CM" => SchwartzMap.smulLeftCLM ℂ
local notation "p" => schwartzWaveSeminorm

private theorem exists_smooth_commutator_le {u q : ℤ} (hu : |u| ≤ 5) (hq : q = -2 ∨ q = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {a : Space → ℂ}, a.HasTemperateGrowth → ∀ {Ka D : ℝ},
      (∀ x, ‖a x‖ ≤ Ka) → 0 ≤ D →
      (∀ j : ℕ, 1 ≤ j → j ≤ 10 → ∀ x : Space, ‖iteratedFDeriv ℝ j a x‖ ≤ D) →
      ∀ {A : Space → ℂ}, A.HasTemperateGrowth → ∀ {C : ℝ}, 0 ≤ C →
      (∀ j : ℕ, j ≤ 3 → ∀ ξ : Space, ‖iteratedFDeriv ℝ j A ξ‖ ≤
        C * Real.sqrt (1 + ‖ξ‖ ^ 2) ^ ((q : ℝ) - (j : ℝ))) → ∀ v : S,
        schwartzSobolevNorm (u - q + 1) (FM A (CM a v) - CM a (FM A v)) ≤
          B * C * D * schwartzSobolevNorm u v := by
  obtain ⟨B, hB, h⟩ := exists_weighted_fourier_eLpNorm_coefficientCommutatorL2_le_of_order hu hq
  refine ⟨B, hB, ?_⟩
  intro a ha Ka D hKa hD hderiv A hA C hC horder v
  have hq₀ : (q : ℝ) ≤ 0 := by rcases hq with hq | hq <;> norm_num [hq]
  have hAb := norm_symbol_le_of_order hq₀ hC horder
  have he : (FM A (CM a v) - CM a (FM A v)).toLp 2 volume =
      coefficientCommutatorL2 (boundedFourierMultiplierL2 A hA.1.continuous.measurable hAb)
        a ha.1.continuous.measurable hKa (v.toLp 2 volume) := by
    change (SchwartzMap.toLpCLM ℂ ℂ 2 volume) (FM A (CM a v) - CM a (FM A v)) = _
    rw [map_sub]
    change (FM A (CM a v)).toLp 2 volume - (CM a (FM A v)).toLp 2 volume = _
    rw [toLp_waveFourierMultiplier hA hAb, toLp_waveCoefficient ha hKa,
      toLp_waveCoefficient ha hKa, toLp_waveFourierMultiplier hA hAb]
    rfl
  have hf := h hA.1 ha.1 hKa hC horder hderiv (v.toLp 2 volume)
  dsimp only at hf
  rw [schwartzSobolevNorm_eq_fourier_eLpNorm (u - q + 1), he]
  rw [fourier_eLpNorm_eq_ofReal_schwartzSobolevNorm] at hf
  have hpos : 0 ≤ B * C * D := by positivity
  rw [← ENNReal.ofReal_mul hpos] at hf
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hf).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hpos (schwartzSobolevNorm_eq_fourier_eLpNorm u v ▸
      ENNReal.toReal_nonneg)))

/-- Lemma B.2, (B.5): the commutator of a multiplier of order `q ∈ {-2, 0}` with a bounded smooth
coefficient gains `1 - q` orders. The constant is linear in the bound `D` of the derivatives of
order one to ten of the coefficient, and does not see its size. -/
theorem exists_waveGainOn_smooth_commutator {q : ℤ} (hq : q = -2 ∨ q = 0) :
    ∃ B ≥ (0 : ℝ), ∀ {a : Space → ℂ}, a.HasTemperateGrowth → ∀ {Ka D : ℝ},
      (∀ x, ‖a x‖ ≤ Ka) → 0 ≤ D →
      (∀ j : ℕ, 1 ≤ j → j ≤ 10 → ∀ x : Space, ‖iteratedFDeriv ℝ j a x‖ ≤ D) →
      ∀ {A : Space → ℂ}, A.HasTemperateGrowth → ∀ {C : ℝ}, 0 ≤ C →
      (∀ j : ℕ, j ≤ 3 → ∀ ξ : Space, ‖iteratedFDeriv ℝ j A ξ‖ ≤
        C * Real.sqrt (1 + ‖ξ‖ ^ 2) ^ ((q : ℝ) - (j : ℝ))) →
      WaveGainOn (-5) 5 (1 - q) (B * C * D)
        ((FM A).toLinearMap * (CM a).toLinearMap - (CM a).toLinearMap * (FM A).toLinearMap) := by
  let I := Finset.Icc (-5 : ℤ) 5
  have hI (s : I) : |(s : ℤ)| ≤ 5 := by
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp s.property
    exact abs_le.mpr ⟨hl, hu⟩
  choose B hB h using fun s : I => exists_smooth_commutator_le (hI s) hq
  refine ⟨∑ s ∈ I.attach, B s, Finset.sum_nonneg (fun s _ => hB s), ?_⟩
  intro a ha Ka D hKa hD hderiv A hA C hC horder s hl hu
  let t : I := ⟨s, Finset.mem_Icc.mpr ⟨hl, hu⟩⟩
  have hBt : B t ≤ ∑ t ∈ I.attach, B t :=
    Finset.single_le_sum (f := B) (fun t _ => hB t) (Finset.mem_attach I t)
  have ht : WaveGainAt s (1 - q) (B t * C * D)
      ((FM A).toLinearMap * (CM a).toLinearMap - (CM a).toLinearMap * (FM A).toLinearMap) := by
    intro v
    have he : s + (1 - q) = s - q + 1 := by omega
    rw [he, schwartzWaveSeminorm_apply, schwartzWaveSeminorm_apply]
    exact h t ha hKa hD hderiv hA hC horder v
  exact ht.mono le_rfl (by gcongr)

end NLW
