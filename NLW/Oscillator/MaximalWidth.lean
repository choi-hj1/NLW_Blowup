module

public import NLW.Oscillator.PeriodicAnalytic
public import NLW.Oscillator.PulseProfile
public import NLW.Oscillator.StripWidth

import NLW.Oscillator.GlobalStrip
import NLW.Oscillator.StripMaximal
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.NormNum

/-! # Maximal strip width for the oscillator potential -/

public section

open Filter Set
open scoped Topology

namespace NLW

/-- For all sufficiently large odd powers, the actual angle potential has a
holomorphic continuation of period `π` on the strip of half-width
`stripWidth (pulseExponent p) / η`. Any centered strip carrying its real germ
has at most this half-width. In scaled time the half-width exceeds or equals
`π / 2`, with excess at most `16 * π / (p + 1)`. -/
theorem exists_oscillator_potential_maximal_strip :
    ∃ p₀ : ℕ, ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}, p₀ ≤ p → Odd p → 0 < η →
      η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1) →
      (∀ t, HasDerivAt P (v t) t) → (∀ t, HasDerivAt v (-(P t ^ p)) t) →
      0 < P 0 → v 0 = 0 →
      IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) →
      let a := stripWidth (pulseExponent p) / η
      0 < a ∧ Real.pi / 2 ≤ a * η ∧ a * η - Real.pi / 2 ≤ 16 * Real.pi * pulseExponent p ∧
        ∃ V : ℂ → ℂ, DifferentiableOn ℂ V (horizontalStrip a) ∧
          (∀ t : ℝ, V (t : ℂ) = (↑((p : ℝ) * P t ^ (p - 1)) : ℂ)) ∧
          EqOn (fun z : ℂ => V (z + (Real.pi : ℂ))) V (horizontalStrip a) ∧
          ∀ ⦃R : ℝ⦄ ⦃U : ℂ → ℂ⦄, DifferentiableOn ℂ U (horizontalStrip R) →
            (∀ᶠ t : ℝ in 𝓝 0, U (t : ℂ) = (↑((p : ℝ) * P t ^ (p - 1)) : ℂ)) → R ≤ a := by
  obtain ⟨ρ, C, ε, _, _, _, hε, hεmax, hglobal⟩ :=
    exists_analyticOnNhd_oscillator_globalStrip
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N + 2, ?_⟩
  intro p P v η hp₀ hp hη hscale hP hv hP₀ hv₀ hleast
  dsimp only
  have hp₁ : 1 < p := by omega
  have hpN : (N : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (by omega)
  have hden : 0 < (p : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg p) zero_lt_one
  have hs : 0 ≤ pulseExponent p := one_div_nonneg.mpr hden.le
  have hsmall : pulseExponent p ≤ ε :=
    (one_div_le hden hε).2
      (hN.le.trans (hpN.trans (le_add_of_nonneg_right zero_le_one)))
  have hquarter : pulseExponent p ≤ 1 / 4 :=
    hsmall.trans (hεmax.trans (by norm_num))
  obtain ⟨W, E, E₀, hW, _, hWreal, _⟩ :=
    hglobal hp hp₁ hsmall hη hscale hP hv hP₀ hv₀ hleast
  have hscaled (t : ℝ) :
      W (t : ℂ) = (↑((p : ℝ) * P (t / η) ^ (p - 1) / η ^ 2) : ℂ) := by
    rw [hWreal t, oscillatorDensity_eq_scaled hη hP₀ hscale]
  obtain ⟨ha, hV, hVreal, hVperiod, hmax⟩ :=
    oscillator_potential_maximal_strip hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
      hW.differentiableOn hscaled
  refine ⟨ha, ?_, ?_, _, hV, hVreal, hVperiod, hmax⟩
  · rw [div_mul_cancel₀ _ hη.ne']
    exact pi_div_two_le_stripWidth hs (hquarter.trans_lt (by norm_num))
  · rw [div_mul_cancel₀ _ hη.ne']
    exact stripWidth_sub_pi_div_two_le hs hquarter

end NLW
