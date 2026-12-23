module

public import NLW.Oscillator.PhaseArgument
public import NLW.Oscillator.PulseHighTransfer
public import NLW.Oscillator.StripWidth

import NLW.Oscillator.HighAmplitude
import NLW.Oscillator.StripSufficient

/-! # Reflection at high oscillator phase centers -/

public section

namespace NLW

/-- At every positive integer phase center with `k₀ / η ≥ u₁`, the actual
oscillator reflection is bounded below by `cHigh * s * exp (-2 * (K / η) * k₀)`.
The threshold on `s = pulseExponent p`, the frequency cutoff, and the positive
coefficient are uniform over the oscillators. -/
theorem exists_oscillator_high_center_amplitude_lower_bound :
    ∃ u₁ s₀ cHigh : ℝ, 1 ≤ u₁ ∧ 0 < s₀ ∧ 0 < cHigh ∧
      ∀ {p : ℕ} {P v : ℝ → ℝ} {η η₀ : ℝ} (hη₀ : 0 < η₀)
        (hp : Odd p) (hp₃ : 3 ≤ p) (hlarge : η₀ ≤ η)
        (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
        (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
        (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
        (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)),
        let hp₁ : 1 < p := (by decide : 1 < (3 : ℕ)).trans_le hp₃
        let hη : 0 < η := hη₀.trans_le hlarge
        let hends := oscillator_zero_at_quarter_period_endpoints hp hp₁ hη hscale
          hP hv hP₀ hv₀ hleast
        let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
        let A := fun u => transferA u (pulseHillTransfer u hp₁ hη hPc hends.1 hends.2)
        let F := fun k => k + phaseArgument A (k / η) / Real.pi
        let s := pulseExponent p
        s ≤ s₀ →
        ∀ (n : ℕ) (k₀ : ℝ), 0 < k₀ → F k₀ = n →
          let u := k₀ / η
          let B := transferB u (pulseHillTransfer u hp₁ hη hPc hends.1 hends.2)
          u₁ ≤ u → cHigh * s * Real.exp (-2 * (stripWidth s / η) * k₀) ≤ ‖B‖ := by
  obtain ⟨ε, u₀, C, hε, _, _, hC, hstrip⟩ := exists_oscillator_strip_rescaling_l1_estimates
  obtain ⟨u₁, sHigh, hu₁, _, hsHigh, _, hamplitude⟩ :=
    exists_high_center_amplitude_lower_bound hC u₀
  refine ⟨u₁, min ε sHigh, Real.pi / 2 * Real.exp (-8), hu₁, lt_min hε hsHigh,
    mul_pos (div_pos Real.pi_pos two_pos) (Real.exp_pos _), ?_⟩
  intro p P v η η₀ hη₀ hp hp₃ hlarge hscale hP hv hP₀ hv₀ hleast
    hp₁ hη hends hPc A F s hs n k₀ hk₀ hcenter u B hu
  obtain ⟨W, hW, hperiod, _, htrace, hsides, hest⟩ :=
    hstrip hp hp₁ (hs.trans (min_le_left _ _)) hη hscale hP hv hP₀ hv₀ hleast
  refine hamplitude (W := W) hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
    (hs.trans (min_le_right _ _)) hW hperiod htrace (fun y hy => (hsides y hy).2)
    ?_ hu hcenter
  intro w hw
  obtain ⟨_, _, _, _, ⟨_, herr₀⟩, _, herr⟩ := hest w hw
  exact ⟨herr₀, herr⟩

end NLW
