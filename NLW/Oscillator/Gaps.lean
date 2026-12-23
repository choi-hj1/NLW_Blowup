module

public import NLW.Oscillator.InstabilityIntervals
public import NLW.Oscillator.PulseProfile

import NLW.Oscillator.AngleExistence
import NLW.Oscillator.Existence
import NLW.Oscillator.GapBasis
import NLW.Oscillator.GapMixed
import NLW.Oscillator.TransferLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Instability gaps and their periodic quadratic forms

The same oscillator potential determines the maximal holomorphic strip, the
instability intervals, and the covariant lower bound. The forms have a bound at
every pair of angle and frequency derivative orders on the closed gap intervals.
-/

public section

open Filter Set WithLp
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

namespace NLW

/-- Instability gaps of the normalized odd-power oscillator (Theorem 4). The only oscillator data
are the first-order system, the positive turning point at zero, and the least period `2π`. The
half-width `a` is a positive real number and is maximal even among continuations agreeing with the
real potential only near zero. The same `a` determines the exponential lower bound on the gap
widths.

The sequence `n` starts at index zero. The bounds on its first center, successive
spacings and successive ratios are numerical. Each closed interval `I j` lies
in the maximal open instability interval through its center. The form
`S j k θ` is evaluated at frequency `k` and angle `θ`. The last bound uses the
entrywise maximum norm, with the constant chosen before `j`, `k`, and `θ`.
Taking angle order zero gives the uniform bounds for all frequency derivatives.
-/
theorem exists_oscillator_gaps :
    ∃ M₀ ≥ (4 : ℝ), ∃ p₀ : ℕ, 3 ≤ p₀ ∧
      ∀ {p : ℕ} {P v : ℝ → ℝ}, Odd p → p₀ ≤ p →
        ∀ (hP : ∀ θ, HasDerivAt P (v θ) θ),
        (∀ θ, HasDerivAt v (-(P θ ^ p)) θ) → 0 < P 0 → v 0 = 0 →
        IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) →
        let V := fun θ => (p : ℝ) * P θ ^ (p - 1)
        let hV : Continuous V :=
          continuous_const.mul ((continuous_iff_continuousAt.mpr
            fun θ => (hP θ).continuousAt).pow _)
        let η := Real.sqrt (((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
        let a := stripWidth (pulseExponent p) / η
        ((p : ℝ) + 1) / Real.pi ≤ η ∧ η ≤ ((p : ℝ) + 3) / Real.pi ∧
        ContDiff ℝ ∞ V ∧ Function.Periodic V Real.pi ∧ 0 < a ∧
        (∃ Vℂ : ℂ → ℂ, DifferentiableOn ℂ Vℂ (horizontalStrip a) ∧
          (∀ θ : ℝ, Vℂ (θ : ℂ) = (V θ : ℂ)) ∧
          EqOn (fun z : ℂ => Vℂ (z + (Real.pi : ℂ))) Vℂ (horizontalStrip a) ∧
          ∀ ⦃R : ℝ⦄ ⦃W : ℂ → ℂ⦄, DifferentiableOn ℂ W (horizontalStrip R) →
            (∀ᶠ θ : ℝ in 𝓝 0, W (θ : ℂ) = (V θ : ℂ)) → R ≤ a) ∧
        ∃ (n w : ℕ → ℝ) (S : ℕ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (cₚ Cₚ : ℝ),
          let I := fun j => Icc (n j - 4 * w j) (n j + 4 * w j)
          0 < cₚ ∧ 0 < Cₚ ∧ StrictMono n ∧ n 0 ∈ Icc (2 / 3) 2 ∧
          Tendsto n atTop atTop ∧ Tendsto (fun j => n (j + 1) / n j) atTop (𝓝 1) ∧
          (∀ j, 2 / 3 ≤ n (j + 1) - n j ∧ n (j + 1) / n j ≤ M₀) ∧
          Pairwise (fun i j => Disjoint (I i) (I j)) ∧
          (∀ j,
            0 < w j ∧ cₚ * Real.exp (-2 * a * n j) ≤ w j ∧ w j ≤ Cₚ / n j ∧
            I j ⊆ connectedComponentIn (hillInstabilitySet hV) (n j) ∧
            IsGreatest {J : Set ℝ | IsOpen J ∧ OrdConnected J ∧ n j ∈ J ∧
              J ⊆ hillInstabilitySet hV} (connectedComponentIn (hillInstabilitySet hV) (n j)) ∧
            (∀ θ, ContDiffOn ℝ ∞ (fun k => S j k θ) (Ioi 0)) ∧
            ∀ k ∈ I j,
              Function.Periodic (S j k) Real.pi ∧ (∀ θ, (S j k θ).IsSymm) ∧
              (∀ r : ℕ, ContDiff ℝ ∞ (fun θ =>
                iteratedDeriv r (fun q => S j q θ) k)) ∧
              ∀ (θ : ℝ) (x : Fin 2 → ℝ),
                let A := scaledHillGenerator k (V θ)
                cₚ * w j * ‖toLp 2 x‖ ^ 2 ≤
                  x ⬝ᵥ ((deriv (S j k) θ + Aᵀ * S j k θ + S j k θ * A) *ᵥ x)) ∧
          ∀ m r : ℕ, ∃ D > (0 : ℝ), ∀ j k, k ∈ I j → ∀ θ,
            ‖iteratedDeriv m (fun t => iteratedDeriv r (fun q => S j q t) k) θ‖ ≤
              D * (1 + n j) ^ m := by
  obtain ⟨M₀, hM₀, _, _, N, hN₃, hgaps⟩ := exists_oscillator_instability_intervals
  obtain ⟨C, _, _, hC, _, _, htransfer⟩ := exists_pulse_hill_transfer_bounds
  obtain ⟨Nheight, hNheight⟩ := exists_nat_ge (10 * C)
  refine ⟨M₀, hM₀, max N Nheight, hN₃.trans (le_max_left _ _), ?_⟩
  intro p P v hp hp₀ hP hv hP₀ hv₀ hleast V hV η a
  have hpN : N ≤ p := (le_max_left _ _).trans hp₀
  have hp₃ : 3 ≤ p := hN₃.trans hpN
  have hp₁ : 1 < p := by omega
  have hη : 0 < η := Real.sqrt_pos_of_pos (by positivity)
  have hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1) :=
    Real.sq_sqrt (by positivity)
  obtain ⟨hηlo, hηhi⟩ :=
    oscillator_angle_scale_bounds hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  have hends := oscillator_zero_at_quarter_period_endpoints hp hp₁ hη hscale
    hP hv hP₀ hv₀ hleast
  have hVs : ContDiff ℝ ∞ V := contDiff_const.mul ((oscillator_contDiff hP hv).1.pow _)
  have hper : Function.Periodic V Real.pi :=
    oscillator_hill_potential_periodic hp hP hv hv₀ hends.2
  obtain ⟨ha, hstrip, _, n, w, σ, S, cₚ, Cₚ, _, hcₚ, hCₚ, _, _, hn, _, hn₀, htop,
    hratio, hspacing, hdisjoint, hgap⟩ := hgaps hp hpN hη hscale hP hv hP₀ hv₀ hleast
  let I := fun j => Icc (n j - 4 * w j) (n j + 4 * w j)
  have hnpos (j : ℕ) : (2 : ℝ) / 3 ≤ n j := hn₀.1.trans (hn.monotone (Nat.zero_le j))
  let hPc : Continuous P := continuous_iff_continuousAt.mpr fun θ => (hP θ).continuousAt
  let height (j : ℕ) := ‖transferB (n j / η) (pulseHillTransfer (n j / η) hp₁ hη
    hPc hends.1 hends.2)‖
  have hden : 0 < (p : ℝ) + 1 := by positivity
  have hheight_const : C * pulseExponent p ≤ 1 / 10 := by
    have hNheightp : (Nheight : ℝ) ≤ p :=
      Nat.cast_le.mpr ((le_max_right N Nheight).trans hp₀)
    rw [pulseExponent, mul_one_div, div_le_iff₀ hden]
    linarith only [hNheight.trans hNheightp]
  obtain ⟨_, _, _, _, _, hreflection, _, _⟩ :=
    htransfer hp hp₃ hη hscale hP hv hP₀ hv₀ hleast
  have hheight (j : ℕ) : 0 ≤ height j ∧ height j ≤ 1 / 10 := by
    have hu : 0 < n j / η := div_pos ((by norm_num : (0 : ℝ) < 2 / 3).trans_le (hnpos j)) hη
    have hmin : min (n j / η) (1 / (n j / η)) ≤ 1 := by
      by_cases h : n j / η ≤ 1
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (div_le_self zero_le_one (le_of_not_ge h))
    have hnonneg : 0 ≤ C * pulseExponent p := mul_nonneg hC.le (one_div_nonneg.mpr hden.le)
    refine ⟨norm_nonneg _, (hreflection _ hu).trans ?_⟩
    calc
      _ ≤ C * pulseExponent p * 1 := mul_le_mul_of_nonneg_left hmin hnonneg
      _ ≤ 1 / 10 := (mul_one _).le.trans hheight_const
  have hform (j : ℕ) : |σ j| = 1 ∧
      S j = (fun k => centeredPeriodicHillForm k (σ j) (height j) hV) := by
    obtain ⟨_, _, _, _, _, _, hσ, _, hS, _⟩ := hgap j
    exact ⟨(abs_pow_eq_one (σ j) (by decide : (2 : ℕ) ≠ 0)).mp (by rw [hσ, abs_one]), hS⟩
  refine ⟨hηlo, hηhi, hVs, hper, ha, hstrip, n, w, S, cₚ, Cₚ,
    hcₚ, hCₚ, hn, hn₀, htop, hratio, hspacing, hdisjoint, ?_, ?_⟩
  · intro j
    obtain ⟨_, _, hw, hlo, hhi, hsub, _, _, _, hfreq, _, hinside⟩ := hgap j
    have hcenter : n j ∈ I j := by
      have hrad : 0 ≤ 4 * w j := mul_nonneg (by norm_num) hw.le
      exact ⟨sub_le_self _ hrad, le_add_of_nonneg_right hrad⟩
    refine ⟨hw, hlo, hhi, hsub,
      isGreatest_hillInstabilityInterval hV (connectedComponentIn_subset _ _ (hsub hcenter)),
      hfreq, ?_⟩
    intro k hk
    obtain ⟨hklo, _, _, _, hperiod, hsymm, hcov⟩ := hinside k hk
    refine ⟨hperiod, hsymm, ?_, hcov⟩
    intro r
    rw [(hform j).2]
    exact contDiff_iteratedDeriv_centeredPeriodicHillForm hVs hper
      ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hklo) (hform j).1 (hheight j).1 (hheight j).2 r
  · intro m r
    obtain ⟨D, hD, hbound⟩ :=
      exists_norm_iteratedDeriv_iteratedDeriv_centeredPeriodicHillForm_le hVs hper
        (show (0 : ℝ) < 1 / 2 by norm_num) m r
    refine ⟨D * (1 + 6 * Cₚ) ^ m, by positivity, ?_⟩
    intro j k hk θ
    obtain ⟨_, _, _, _, hwupper, _, _, _, _, _, _, hinside⟩ := hgap j
    have hklo := (hinside k hk).1
    have hw : w j ≤ Cₚ / (2 / 3) :=
      hwupper.trans (div_le_div_of_nonneg_left hCₚ.le (by norm_num) (hnpos j))
    have hkhi : k ≤ n j + 6 * Cₚ := by
      have hright : k ≤ n j + 4 * w j := hk.2
      linarith only [hright, hw]
    have hnnonneg : 0 ≤ n j := (by norm_num : (0 : ℝ) ≤ 2 / 3).trans (hnpos j)
    have hbase : 1 + k ≤ (1 + 6 * Cₚ) * (1 + n j) := by
      nlinarith only [hkhi, mul_nonneg hCₚ.le hnnonneg]
    rw [(hform j).2]
    calc
      _ ≤ D * (1 + k) ^ m :=
        hbound k (σ j) (height j) θ hklo (hform j).1 (hheight j).1 (hheight j).2
      _ ≤ D * ((1 + 6 * Cₚ) * (1 + n j)) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase m) hD.le
      _ = D * (1 + 6 * Cₚ) ^ m * (1 + n j) ^ m := by rw [mul_pow, mul_assoc]

end NLW
