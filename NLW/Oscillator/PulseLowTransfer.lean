module

public import NLW.Oscillator.PulseHighTransfer

import NLW.Oscillator.PulseContinuity
import NLW.Oscillator.PulseTransferJet
import NLW.Oscillator.ReflectionRemainder
import NLW.Oscillator.TransferSlope
import NLW.Oscillator.ZeroSlopeLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Low-frequency reflection for the normalized oscillator pulse -/

public section

open Filter
open scoped ContDiff

namespace NLW

/-- On the positive unit frequency interval, the actual pulse reflection has the
explicit linear term from the zero-frequency transfer and a uniform cubic error
proportional to the pulse exponent. Its modulus has a uniform linear upper bound
on this interval and a matching lower bound on a smaller absolute interval. -/
theorem exists_pulse_hill_transfer_low_frequency_bounds :
    ∃ C > (0 : ℝ), ∃ u₀ ∈ Set.Ioc (0 : ℝ) 1,
      ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
      (hp : Odd p) (hp₃ : 3 ≤ p) (hη : 0 < η)
      (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
      (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
      (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
      (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)),
      ∀ {u : ℝ}, 0 < u → u ≤ 1 →
        let hp₁ : 1 < p := (by decide : 1 < (3 : ℕ)).trans_le hp₃
        let hzero := oscillator_zero_at_quarter_period_endpoints hp hp₁ hη hscale
          hP hv hP₀ hv₀ hleast
        let M := pulseHillTransfer u hp₁ hη
          (continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt) hzero.1 hzero.2
        let α := oscillatorAlpha p
        ‖transferB u M -
          Complex.I * (Real.pi * η * α ^ 2 * u / (2 * (1 + α) * (1 + 2 * α)) : ℝ)‖ ≤
          C * pulseExponent p * u ^ 3 ∧
        ‖transferB u M‖ ≤ C * pulseExponent p * u ∧
        (u ≤ u₀ → (1 / 2) * pulseExponent p * u ≤ ‖transferB u M‖) := by
  obtain ⟨D, hD, hjet⟩ := exists_pulseHillTransfer_jet_bounds 4
  let u₀ : ℝ := 1 / (2 * (|D| + 1))
  have hden : 0 < 2 * (|D| + 1) := by positivity
  have hu₀ : u₀ ∈ Set.Ioc (0 : ℝ) 1 := by
    refine ⟨div_pos zero_lt_one hden, (div_le_iff₀ hden).2 ?_⟩
    linarith only [abs_nonneg D]
  refine ⟨D + 4, by positivity, u₀, hu₀, ?_⟩
  intro p P v η hp hp₃ hη hscale hP hv hP₀ hv₀ hleast u hu hu₁ hp₁ hzero
  dsimp only
  let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  let M (w : ℝ) := pulseHillTransfer w hp₁ hη hPc hzero.1 hzero.2
  let B (w : ℝ) := transferB w (M w)
  let α := oscillatorAlpha p
  let s := pulseExponent p
  let L (w : ℝ) := Real.pi * η * α ^ 2 * w / (2 * (1 + α) * (1 + 2 * α))
  let A := Real.pi * η * α ^ 2 / ((1 + α) * (1 + 2 * α))
  have hs : 0 ≤ s := by unfold s pulseExponent; positivity
  change ‖B u - Complex.I * (L u : ℂ)‖ ≤ (D + 4) * s * u ^ 3 ∧
    ‖B u‖ ≤ (D + 4) * s * u ∧ (u ≤ u₀ → (1 / 2) * s * u ≤ ‖B u‖)
  have hsmooth (i j : Fin 2) : ContDiff ℝ 4 (fun w => M w i j) :=
    (contDiff_pulseHillTransfer_entry hp₁ hη hPc hzero.1 hzero.2 i j).of_le (by simp)
  have heven : Function.Even M := even_pulseHillTransfer hp₁ hη hPc hzero.1 hzero.2
  have hvanish : M 0 1 0 = 0 := by
    change hillTransfer 0 (continuous_truncatedScaledPotential hp hp₁ hη hscale
      hP hv hP₀ hv₀ hleast) (-(Real.pi * η / 2)) (Real.pi * η / 2) 1 0 = 0
    simpa only [reflectionNumerator_zero] using
      reflectionNumerator_pulse_zero hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  have hlim := tendsto_pulse_reflectionNumerator_div_sq hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  have hcompare : ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, k ≤ 4 → ∀ (i j : Fin 2) (w : ℝ),
      |w| ≤ 1 → |iteratedDeriv k (fun z => M z i j -
        hillTransfer z continuous_limiting_pulse (-T) T i j) w| ≤ D * s := by
    filter_upwards [eventually_ge_atTop (Real.pi * η / 2)] with T hT k hk i j w _
    exact (hjet hp hp₃ hη hscale hP hv hP₀ hv₀ hleast T hT k hk w i j).2.2
  have hdiag : M u 0 0 = M u 1 1 :=
    hill_transfer_diagonal_eq
      (continuous_truncatedScaledPotential_of_endpoint_zeros hp₁ hη hPc hzero.1 hzero.2)
      (div_nonneg (mul_nonneg Real.pi_pos.le hη.le) zero_le_two)
      (fun t _ => even_truncatedScaledPotential_of_oscillator hP hv hv₀ t)
  have hcubic := norm_transferB_sub_linear_le (M := M) (A := A) hsmooth heven hvanish
    hlim hcompare hu hu₁ hdiag
  have hlinear : Complex.I * (A : ℂ) * (u : ℂ) / 2 = Complex.I * (L u : ℂ) := by
    have hreal : L u = A * u / 2 := by
      dsimp only [L, A]
      rw [mul_assoc (2 : ℝ), mul_comm (2 : ℝ), ← div_div]
      ring
    rw [hreal]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have herror : ‖B u - Complex.I * (L u : ℂ)‖ ≤ D * s * u ^ 3 := by
    rw [hlinear] at hcubic
    exact hcubic.trans (mul_le_mul_of_nonneg_right
      (by linarith only [mul_nonneg hD.le hs]) (pow_nonneg hu.le 3))
  have hderiv := hasDerivAt_pulse_transferB_zero hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  have hslope : ‖deriv B 0‖ ≤ 4 * s :=
    (norm_deriv_pulse_transferB_zero_bounds hp hp₁ hη hscale hP hv hP₀ hv₀ hleast hp₃).2
  have hnorm : ‖Complex.I * (L u : ℂ)‖ = ‖deriv B 0‖ * u := by
    have hd : deriv B 0 = Complex.I *
        ((Real.pi * η * α ^ 2 / (2 * (1 + α) * (1 + 2 * α)) : ℝ) : ℂ) :=
      hderiv.deriv
    have hL : L u = Real.pi * η * α ^ 2 / (2 * (1 + α) * (1 + 2 * α)) * u := by
      dsimp only [L]
      rw [mul_div_right_comm]
    rw [hd, hL, Complex.ofReal_mul, ← mul_assoc, norm_mul _ (u : ℂ),
      Complex.norm_of_nonneg hu.le]
  refine ⟨herror.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only) hs) (pow_nonneg hu.le 3)), ?_, ?_⟩
  · have hu₂ : u ^ 2 ≤ 1 :=
      (sq_le_one_iff_abs_le_one u).mpr (by simpa only [abs_of_pos hu] using hu₁)
    have hu₃ : u ^ 3 ≤ u := by
      simpa only [pow_succ _ 2, one_mul] using mul_le_mul_of_nonneg_right hu₂ hu.le
    calc
      ‖B u‖ ≤ ‖Complex.I * (L u : ℂ)‖ + ‖B u - Complex.I * (L u : ℂ)‖ :=
        norm_le_insert' _ _
      _ ≤ (4 * s) * u + D * s * u ^ 3 := by
        rw [hnorm]
        exact add_le_add (mul_le_mul_of_nonneg_right hslope hu.le) herror
      _ ≤ (4 * s) * u + D * s * u :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hu₃ (mul_nonneg hD.le hs))
      _ = (D + 4) * s * u := by ring
  · intro husmall
    apply norm_transfer_ge_of_cubic_error hp₃ (b := B) hu husmall
    have hηeq := oscillator_scale_eq_pulseScale hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
    simpa only [L, α, s, ← hηeq] using herror

end NLW
