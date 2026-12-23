module

public import NLW.Oscillator.GapCertificate
public import NLW.Oscillator.PeriodTranslation

import NLW.Oscillator.Normalized
import NLW.Oscillator.PeriodEnergy
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.NormNum

/-! # Periodic quadratic forms on oscillator frequency gaps

The center's reflected amplitude determines one sign on the closed frequency
interval. Energy bounds for the translated Hill evolution give uniform
coercivity and entry bounds for the periodic form in the actual angle.
-/

public section

open WithLp
open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace NLW

/-- A centered transfer with the quantitative gap bounds gives a uniformly
bounded periodic form whose covariant derivative controls the squared
Euclidean norm at every actual angle. -/
theorem centered_periodic_hill_form_bounds {V : ℝ → ℝ} {k σ h C : ℝ}
    (hV : Continuous V) (hper : Function.Periodic V Real.pi)
    (hk : 1 / 2 ≤ k) (hC : ∀ θ, |V θ| ≤ C) (hσ : σ ^ 2 = 1)
    (hh : 0 < h) (hsmall : h ≤ 1 / 10)
    (hgap : let M := normalizedHillTransfer k hV (-(Real.pi / 2)) (Real.pi / 2)
      ∀ x : Fin 2 → ℝ,
        h / 2 * (x 0 ^ 2 + x 1 ^ 2) ≤ x ⬝ᵥ (gapForm σ M *ᵥ x) ∧
          (x 0 ^ 2 + x 1 ^ 2) / 4 ≤ (M *ᵥ x) 0 ^ 2 + (M *ᵥ x) 1 ^ 2 ∧
          (M *ᵥ x) 0 ^ 2 + (M *ᵥ x) 1 ^ 2 ≤ 4 * (x 0 ^ 2 + x 1 ^ 2)) :
    let S := centeredPeriodicHillForm k σ h hV
    (∀ θ i j, |S θ i j| ≤ 8 * Real.exp (4 * Real.pi * C)) ∧
      ∀ (θ : ℝ) (x : Fin 2 → ℝ),
        let A := scaledHillGenerator k (V θ)
        (1 / (160 * Real.exp (4 * Real.pi * C))) * h * ‖toLp 2 x‖ ^ 2 ≤
          x ⬝ᵥ ((deriv S θ + Aᵀ * S θ + S θ * A) *ᵥ x) := by
  let W : ℝ → ℝ := fun t => V (t + -(Real.pi / 2))
  let hW : Continuous W := hV.comp (continuous_id.add continuous_const)
  have hWper : Function.Periodic W Real.pi := hper.add_const (-(Real.pi / 2))
  have hWC (t : ℝ) : |W t| ≤ C := hC _
  have hσabs : |σ| = 1 := (abs_pow_eq_one σ (by decide : (2 : ℕ) ≠ 0)).mp (by
    rw [hσ, abs_one])
  have hM : normalizedHillTransfer k hW 0 Real.pi =
      normalizedHillTransfer k hV (-(Real.pi / 2)) (Real.pi / 2) :=
    normalized_hill_transfer_centered_period hV
  have hWgap (y : Fin 2 → ℝ) :
      h / 2 * ‖toLp 2 y‖ ^ 2 ≤
          y ⬝ᵥ (gapForm σ (normalizedHillTransfer k hW 0 Real.pi) *ᵥ y) ∧
        ‖toLp 2 y‖ ^ 2 / 4 ≤ ‖toLp 2 (normalizedHillTransfer k hW 0 Real.pi *ᵥ y)‖ ^ 2 ∧
        ‖toLp 2 (normalizedHillTransfer k hW 0 Real.pi *ᵥ y)‖ ^ 2 ≤
          4 * ‖toLp 2 y‖ ^ 2 := by
    simpa only [hM, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using hgap y
  dsimp only
  refine ⟨fun θ i j => ?_, fun θ x => ?_⟩
  · exact abs_periodic_hill_form_apply_le hW hWper hk hWC hσabs hh.le hsmall
      (θ + Real.pi / 2) i j
  · have hbound := periodic_hill_form_covariant_quadratic_lower_bound hW hWper hk hWC hh
      (fun y => (hWgap y).1) (fun y => (hWgap y).2.1) (fun y => (hWgap y).2.2)
      (θ + Real.pi / 2) x
    have hWθ : W (θ + Real.pi / 2) = V θ := by
      simp only [W, add_neg_cancel_right]
    have hd : deriv (centeredPeriodicHillForm k σ h hV) θ =
        deriv (periodicHillForm k σ h hW) (θ + Real.pi / 2) :=
      deriv_comp_add_const (periodicHillForm k σ h hW) (Real.pi / 2) θ
    rw [hd, one_div, inv_mul_eq_div]
    rw [hWθ] at hbound
    exact hbound

/-- For every positive integer phase center with reflected modulus
`0 < h ≤ 1/10`, the same center-selected sign gives a symmetric, π-periodic
`C¹` form at each frequency in the closed interval of radius `4 * c * h`.
The absolute period trace exceeds two throughout the interval. The entry
bound and the coefficient of `h` in the covariant lower bound are fixed
before the phase label and center are chosen. -/
theorem exists_oscillator_gap_with_form :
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
      ∃ cₚ > (0 : ℝ), ∃ Cₚ > (0 : ℝ),
        ∀ (n : ℕ) (k₀ : ℝ), 0 < k₀ → F k₀ = n →
          let u := k₀ / η
          let B := transferB u (pulseHillTransfer u hp₁ hη hPc hends.1 hends.2)
          let h := ‖B‖
          0 < h → h ≤ 1 / 10 →
          ∃ σ : ℝ, σ ^ 2 = 1 ∧ (-1 : ℝ) ^ n * σ * h = B.im ∧
            let S := fun k => centeredPeriodicHillForm k σ h hV
            ∀ k, |k - k₀| ≤ 4 * c * h →
              1 / 2 ≤ k ∧ (M k).det = 1 ∧ 2 < |(M k).trace| ∧
                ContDiff ℝ 1 (S k) ∧ Function.Periodic (S k) Real.pi ∧
                (∀ θ, (S k θ).IsSymm) ∧
                (∀ θ i j, |S k θ i j| ≤ Cₚ) ∧
                ∀ (θ : ℝ) (x : Fin 2 → ℝ),
                  let Aθ := scaledHillGenerator k (V θ)
                  cₚ * h * ‖toLp 2 x‖ ^ 2 ≤
                    x ⬝ᵥ ((deriv (S k) θ + Aθᵀ * S k θ + S k θ * Aθ) *ᵥ x) := by
  obtain ⟨c, hc, η₀, hη₀, hcert⟩ := exists_oscillator_gap_certificate
  refine ⟨c, hc, η₀, hη₀, ?_⟩
  intro p P v η hp hp₃ hlarge hscale hP hv hP₀ hv₀ hleast hp₁ hη hends hPc V hV A F M
  let C : ℝ := (p : ℝ) * P 0 ^ (p - 1)
  have hC (θ : ℝ) : |V θ| ≤ C := by
    change |(p : ℝ) * P θ ^ (p - 1)| ≤ C
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg p), abs_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (oscillator_abs_le_initial hp hP hv hP₀.le hv₀ θ) _)
      (Nat.cast_nonneg p)
  have hper : Function.Periodic V Real.pi :=
    oscillator_hill_potential_periodic hp hP hv hv₀ hends.2
  have hE := Real.exp_pos (4 * Real.pi * C)
  refine ⟨1 / (160 * Real.exp (4 * Real.pi * C)),
    div_pos zero_lt_one (mul_pos (by norm_num) hE),
    8 * Real.exp (4 * Real.pi * C), mul_pos (by norm_num) hE, ?_⟩
  intro n k₀ hk₀ hcenter u B h hh hsmall
  obtain ⟨σ, hσ, hsign, hinterval⟩ :=
    hcert hp hp₃ hlarge hscale hP hv hP₀ hv₀ hleast n k₀ hk₀ hcenter hh hsmall
  refine ⟨σ, hσ, hsign, ?_⟩
  intro S k hk
  obtain ⟨hklow, hdet, _, htrace, hgap⟩ := hinterval k hk
  have hkne : k ≠ 0 := ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hklow).ne'
  obtain ⟨hvalue, hcoercive⟩ :=
    centered_periodic_hill_form_bounds hV hper hklow hC hσ hh hsmall hgap
  exact ⟨hklow, hdet, htrace, contDiff_centeredPeriodicHillForm hV hkne hper,
    periodic_centeredPeriodicHillForm k σ h hV, isSymm_centeredPeriodicHillForm k σ h hV,
    hvalue, hcoercive⟩

end NLW
