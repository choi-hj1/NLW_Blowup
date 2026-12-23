module

public import NLW.Oscillator.GapWithForm
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import NLW.Oscillator.GapUniform

/-! # Frequency derivatives of the oscillator gap form

The canonical centered form on each oscillator gap is smooth in positive
frequency. Its bounds at each frequency derivative order are uniform over
the gap labels and all real angles.
-/

public section

open Set WithLp
open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace NLW

/-- The oscillator gap form uses the sign determined by the reflected amplitude
at the phase center. For each fixed angle it is smooth on the positive frequency
axis, and every frequency derivative has a uniform entrywise maximum norm bound
for `k ≥ 1 / 2`. The constants are chosen before the phase label and center.
On the closed gap the form is symmetric, is `π`-periodic and `C¹` in the actual
angle, and satisfies the covariant lower bound. -/
theorem exists_oscillator_gap_with_frequency_form :
    ∃ c > (0 : ℝ), ∃ (η₀ : ℝ) (hη₀ : 0 < η₀), ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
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
      let V := fun θ => (p : ℝ) * P θ ^ (p - 1)
      let hV : Continuous V := continuous_const.mul (hPc.pow _)
      let A := fun u => transferA u (pulseHillTransfer u hp₁ hη hPc hends.1 hends.2)
      let F := fun k => k + phaseArgument A (k / η) / Real.pi
      let M := fun k => normalizedHillTransfer k hV (-(Real.pi / 2)) (Real.pi / 2)
      ∃ cₚ > (0 : ℝ), ∃ Cₚ > (0 : ℝ), ∃ Dₚ : ℕ → ℝ, (∀ j, 0 < Dₚ j) ∧
        ∀ (n : ℕ) (k₀ : ℝ), 0 < k₀ → F k₀ = n →
          let u := k₀ / η
          let B := transferB u (pulseHillTransfer u hp₁ hη hPc hends.1 hends.2)
          let h := ‖B‖
          0 < h → h ≤ 1 / 10 →
          ∃ σ : ℝ, σ ^ 2 = 1 ∧ (-1 : ℝ) ^ n * σ * h = B.im ∧
            let S := fun k => centeredPeriodicHillForm k σ h hV
            (∀ θ, ContDiffOn ℝ ∞ (fun k => S k θ) (Ioi 0)) ∧
            (∀ (j : ℕ) (k θ : ℝ), 1 / 2 ≤ k →
              ‖iteratedDeriv j (fun q => S q θ) k‖ ≤ Dₚ j) ∧
            ∀ k, |k - k₀| ≤ 4 * c * h →
              1 / 2 ≤ k ∧ (M k).det = 1 ∧ 2 < |(M k).trace| ∧
                ContDiff ℝ 1 (S k) ∧ Function.Periodic (S k) Real.pi ∧
                (∀ θ, (S k θ).IsSymm) ∧
                (∀ θ i j, |S k θ i j| ≤ Cₚ) ∧
                ∀ (θ : ℝ) (x : Fin 2 → ℝ),
                  let Aθ := scaledHillGenerator k (V θ)
                  cₚ * h * ‖toLp 2 x‖ ^ 2 ≤
                    x ⬝ᵥ ((deriv (S k) θ + Aθᵀ * S k θ + S k θ * Aθ) *ᵥ x) := by
  obtain ⟨c, hc, η₀, hη₀, hform⟩ := exists_oscillator_gap_with_form
  refine ⟨c, hc, η₀, hη₀, ?_⟩
  intro p P v η hp hp₃ hlarge hscale hP hv hP₀ hv₀ hleast hp₁ hη hends hPc V hV A F M
  have hper : Function.Periodic V Real.pi :=
    oscillator_hill_potential_periodic hp hP hv hv₀ hends.2
  have hbound (j : ℕ) := exists_norm_iteratedDeriv_centeredPeriodicHillForm_le
    hV hper (show (0 : ℝ) < 1 / 2 by norm_num) j
  obtain ⟨cₚ, hcₚ, Cₚ, hCₚ, hgaps⟩ := hform hp hp₃ hlarge hscale hP hv hP₀ hv₀ hleast
  refine ⟨cₚ, hcₚ, Cₚ, hCₚ, fun j => (hbound j).choose,
    fun j => (hbound j).choose_spec.1, ?_⟩
  intro n k₀ hk₀ hcenter u B h hh hsmall
  obtain ⟨σ, hσ, hsign, hinterval⟩ := hgaps n k₀ hk₀ hcenter hh hsmall
  have hσabs : |σ| = 1 := (abs_pow_eq_one σ (by decide : (2 : ℕ) ≠ 0)).mp (by
    rw [hσ, abs_one])
  refine ⟨σ, hσ, hsign, ?_⟩
  intro S
  exact ⟨contDiffOn_centeredPeriodicHillForm hV hper σ h,
    fun j k θ hk => (hbound j).choose_spec.2 k σ h θ hk hσabs hh.le hsmall,
    hinterval⟩

end NLW
