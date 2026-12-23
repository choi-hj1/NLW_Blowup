module

public import NLW.Oscillator.PulseHighTransfer

import NLW.Oscillator.HighTransferDerivative
import NLW.Oscillator.PulseLowDerivative
import NLW.Oscillator.PulseLowTransfer
import NLW.Oscillator.TransferSymmetry
import NLW.Oscillator.ZeroSlopeLimit
import Mathlib.Tactic.Positivity

/-! # Uniform transfer estimates across one oscillator pulse -/

public section

namespace NLW

/-- The single-pulse transfer lemma for the normalized odd-power oscillator.
The constants are absolute. The traveling coefficients are differentiable at
zero, and the reflection has an explicit linear term with a uniform cubic
error on the positive unit frequency interval. -/
theorem exists_pulse_hill_transfer_bounds :
    ∃ C c u₀ : ℝ, 0 < C ∧ 0 < c ∧ u₀ ∈ Set.Ioc (0 : ℝ) 1 ∧
      ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
      (hp : Odd p) (hp₃ : 3 ≤ p) (hη : 0 < η)
      (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
      (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
      (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
      (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)),
        let hp₁ : 1 < p := (by decide : 1 < (3 : ℕ)).trans_le hp₃
        let hends := oscillator_zero_at_quarter_period_endpoints hp hp₁ hη hscale
          hP hv hP₀ hv₀ hleast
        let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
        let M := fun u => pulseHillTransfer u hp₁ hη hPc hends.1 hends.2
        let A := fun u => transferA u (M u)
        let B := fun u => transferB u (M u)
        let s := pulseExponent p
        let α := oscillatorAlpha p
        A 0 = -1 ∧ B 0 = 0 ∧ DifferentiableAt ℝ A 0 ∧ DifferentiableAt ℝ B 0 ∧
        (∀ u, 0 ≤ u → ‖deriv A u‖ + ‖deriv B u‖ ≤ C) ∧
        (∀ u, 0 < u → ‖B u‖ ≤ C * s * min u (1 / u)) ∧
        (∀ u, 0 < u → u ≤ u₀ → c * s * u ≤ ‖B u‖) ∧
        (∀ u, 0 < u → u ≤ 1 →
          ‖B u - Complex.I * (Real.pi * η * α ^ 2 * u /
            (2 * (1 + α) * (1 + 2 * α)) : ℝ)‖ ≤ C * s * u ^ 3) := by
  obtain ⟨Clow, hClow, u₀, hu₀, hlow⟩ := exists_pulse_hill_transfer_low_frequency_bounds
  obtain ⟨Chigh, _, hhigh⟩ := exists_pulse_hill_transfer_high_frequency_bounds
  obtain ⟨Dlow, _, hdlow⟩ := exists_pulse_hill_transfer_low_frequency_deriv_bound
  obtain ⟨Dhigh, hDhigh, hdhigh⟩ :=
    exists_norm_deriv_pulseHillTransferA_add_norm_deriv_pulseHillTransferB_le
  let C := max (max Clow Chigh) (max Dlow Dhigh)
  have hClowC : Clow ≤ C := (le_max_left Clow Chigh).trans (le_max_left _ _)
  have hChighC : Chigh ≤ C := (le_max_right Clow Chigh).trans (le_max_left _ _)
  have hDlowC : Dlow ≤ C := (le_max_left Dlow Dhigh).trans (le_max_right _ _)
  have hDhighC : Dhigh ≤ C := (le_max_right Dlow Dhigh).trans (le_max_right _ _)
  refine ⟨C, 1 / 2, u₀, hClow.trans_le hClowC, div_pos zero_lt_one zero_lt_two, hu₀, ?_⟩
  intro p P v η hp hp₃ hη hscale hP hv hP₀ hv₀ hleast hp₁ hends hPc M A B s α
  have hzero : (A 0, B 0) = (-1, 0) :=
    oscillator_pulse_transfer_coeffs_zero hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  have hs : 0 ≤ s := by
    dsimp only [s, pulseExponent]
    positivity
  refine ⟨congrArg Prod.fst hzero, congrArg Prod.snd hzero,
    (pulse_transferA_zero_and_differentiable hp hp₁ hη hscale hP hv hP₀ hv₀ hleast).2,
    (hasDerivAt_pulse_transferB_zero hp hp₁ hη hscale hP hv hP₀ hv₀ hleast).differentiableAt,
    ?_, ?_, ?_, ?_⟩
  · intro u hu
    by_cases hu₁ : u ≤ 1
    · exact (hdlow hp hp₃ hη hscale hP hv hP₀ hv₀ hleast hu hu₁).trans hDlowC
    · have hu₁' : 1 ≤ u := (lt_of_not_ge hu₁).le
      exact (hdhigh hp hp₃ hη hscale hP hv hP₀ hv₀ hleast hu₁').trans
        ((div_le_self hDhigh.le hu₁').trans hDhighC)
  · intro u hu
    by_cases hu₁ : u ≤ 1
    · have hmin : u ≤ 1 / u := hu₁.trans (by
        simpa only [div_one] using one_div_le_one_div_of_le hu hu₁)
      rw [min_eq_left hmin]
      exact (hlow hp hp₃ hη hscale hP hv hP₀ hv₀ hleast hu hu₁).2.1.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hClowC hs) hu.le)
    · have hu₁' : 1 ≤ u := (lt_of_not_ge hu₁).le
      have hmin : 1 / u ≤ u := (div_le_self zero_le_one hu₁').trans hu₁'
      rw [min_eq_right hmin, mul_one_div, mul_div_assoc]
      exact (hhigh hp hp₃ hη hscale hP hv hP₀ hv₀ hleast hu₁').1.trans
        (mul_le_mul_of_nonneg_right hChighC (div_nonneg hs hu.le))
  · intro u hu huu₀
    exact (hlow hp hp₃ hη hscale hP hv hP₀ hv₀ hleast hu (huu₀.trans hu₀.2)).2.2 huu₀
  · intro u hu hu₁
    exact (hlow hp hp₃ hη hscale hP hv hP₀ hv₀ hleast hu hu₁).1.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hClowC hs)
        (pow_nonneg hu.le _))

end NLW
