module

public import NLW.Oscillator.InstabilityIntervals
public import NLW.Scalar.CertifiedGapMass

import NLW.Oscillator.AngleExistence
import NLW.Oscillator.Existence
import NLW.Oscillator.TransferLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The gap windows of (2.20)

Theorem 4 and (2.20), in the form used by the gap windows in step 1 of the proof of Proposition 8.1.

The centers `n j` are the centers of the instability intervals (`k_j` in the paper). The widths of
(2.20) satisfy `w j ≤ C_p / n j` with a constant depending on the exponent, so the window widths
used here are the smaller numbers `min (w j) (n j / 4)`. They are positive, they satisfy `w j < n
j`, the bands of radius `2 w j` stay in the instability intervals, and the magnitude ratio of
consecutive windows is bounded by a numerical constant independent of the exponent.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set WithLp
open scoped ContDiff Matrix Topology

namespace NLW

/-- The elementary ratio bound behind the windows in step 1 of the proof of Proposition 8.1: `n' / n
≤ M₀` and widths at most a quarter of the center give a window ratio at most `2 M₀`. -/
theorem vanishCloseGap_window_ratio {n n' w w' M₀ : ℝ} (hn : 0 < n) (hM₀ : 0 ≤ M₀)
    (hratio : n' / n ≤ M₀) (hw : w ≤ n / 4) (hw' : w' ≤ n' / 4) :
    n' + w' ≤ 2 * M₀ * (n - w) := by
  have h : n' ≤ M₀ * n := (div_le_iff₀ hn).mp hratio
  have h₁ : M₀ * w ≤ M₀ * (n / 4) := mul_le_mul_of_nonneg_left hw hM₀
  have h₂ : 0 ≤ M₀ * n := mul_nonneg hM₀ hn.le
  linarith

/-- (2.20) and Theorem 4: for every sufficiently large odd exponent there are window centers and
widths with a numerical ratio bound `M` chosen before the exponent, such that on each band of radius
`2 w j` about `n j` the centered Hill covariance multiplier is uniformly coercive. -/
theorem exists_vanishCloseGap_windows :
    ∃ M : ℝ, 1 ≤ M ∧ ∃ p₀ : ℕ, 3 ≤ p₀ ∧
      ∀ {p : ℕ} {P v : ℝ → ℝ}, Odd p → p₀ ≤ p →
        (∀ t, HasDerivAt P (v t) t) →
        (∀ t, HasDerivAt v (-(P t ^ p)) t) → 0 < P 0 → v 0 = 0 →
        IsLeast {r : ℝ | 0 < r ∧ Periodic P r} (2 * Real.pi) →
        ∀ (hVc : Continuous fun t ↦ (p : ℝ) * P t ^ (p - 1)),
        Periodic (fun t ↦ (p : ℝ) * P t ^ (p - 1)) Real.pi ∧
        ContDiff ℝ ∞ (fun t ↦ (p : ℝ) * P t ^ (p - 1)) ∧
        ∃ n w : ℕ → ℝ, (∀ j, 0 < w j) ∧ (∀ j, 4 * w j ≤ n j) ∧ (∀ j, w j < n j) ∧
          Monotone n ∧ (∀ t, ∃ j, t < n j) ∧ n 0 ∈ Icc (2 / 3) 2 ∧
          (∀ j, n (j + 1) + w (j + 1) ≤ M * (n j - w j)) ∧
          ∀ j, ∃ σ h c : ℝ, σ ^ 2 = 1 ∧ 0 ≤ h ∧ h ≤ 1 / 10 ∧ 0 < c ∧
            ∀ q ∈ Ioo (n j - 2 * w j) (n j + 2 * w j), ∀ (t : ℝ) (z : Fin 2 → ℝ),
              c * ‖toLp 2 z‖ ^ 2 ≤
                z ⬝ᵥ (centeredHillCovarianceMultiplier hVc q σ h t *ᵥ z) := by
  obtain ⟨M₀, hM₀, c₀, hc₀, N, hN₃, hgaps⟩ := exists_oscillator_instability_intervals
  obtain ⟨C, _, _, hC, _, _, htransfer⟩ := exists_pulse_hill_transfer_bounds
  obtain ⟨Nheight, hNheight⟩ := exists_nat_ge (10 * C)
  refine ⟨2 * M₀, by linarith, max N Nheight, hN₃.trans (le_max_left _ _), ?_⟩
  intro p P v hp hp₀ hP hv hP₀ hv₀ hleast hVc
  have hpN : N ≤ p := (le_max_left _ _).trans hp₀
  have hp₃ : 3 ≤ p := hN₃.trans hpN
  have hp₁ : 1 < p := (by decide : 1 < (3 : ℕ)).trans_le hp₃
  set η := Real.sqrt (((p : ℝ) + 1) / 2 * P 0 ^ (p - 1)) with hηdef
  have hη : 0 < η := Real.sqrt_pos_of_pos (by positivity)
  have hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1) :=
    Real.sq_sqrt (by positivity)
  have hends := oscillator_zero_at_quarter_period_endpoints hp hp₁ hη hscale
    hP hv hP₀ hv₀ hleast
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  have hVs : ContDiff ℝ ∞ fun t ↦ (p : ℝ) * P t ^ (p - 1) :=
    contDiff_const.mul ((oscillator_contDiff hP hv).1.pow _)
  have hper : Periodic (fun t ↦ (p : ℝ) * P t ^ (p - 1)) Real.pi :=
    oscillator_hill_potential_periodic hp hP hv hv₀ hends.2
  refine ⟨hper, hVs, ?_⟩
  obtain ⟨_, _, _, k, w, σ, S, cₚ, Cₚ, _, hcₚ, _, _, _, hk, _, hk₀, htop,
    _, hspacing, _, hgap⟩ := hgaps hp hpN hη hscale hP hv hP₀ hv₀ hleast
  have hheight_const : C * pulseExponent p ≤ 1 / 10 := by
    have hden : 0 < (p : ℝ) + 1 := by positivity
    have hNheightp : (Nheight : ℝ) ≤ p :=
      Nat.cast_le.mpr ((le_max_right N Nheight).trans hp₀)
    rw [pulseExponent, mul_one_div, div_le_iff₀ hden]
    linarith only [hNheight.trans hNheightp]
  obtain ⟨_, _, _, _, _, hreflection, _, _⟩ :=
    htransfer hp hp₃ hη hscale hP hv hP₀ hv₀ hleast
  have hkpos (j : ℕ) : 0 < k j :=
    (by norm_num : (0 : ℝ) < 2 / 3).trans_le (hk₀.1.trans (hk.monotone (Nat.zero_le j)))
  have hwpos (j : ℕ) : 0 < w j := (hgap j).2.2.1
  let W (j : ℕ) : ℝ := min (w j) (k j / 4)
  have hWpos (j : ℕ) : 0 < W j := lt_min (hwpos j) (div_pos (hkpos j) (by norm_num))
  have hWk (j : ℕ) : W j ≤ k j / 4 := min_le_right _ _
  have hWw (j : ℕ) : W j ≤ w j := min_le_left _ _
  refine ⟨k, W, hWpos, fun j ↦ by linarith [hWk j], fun j ↦ by linarith [hWk j, hkpos j],
    hk.monotone, fun t ↦ (htop.eventually_gt_atTop t).exists, hk₀, fun j ↦ ?_, fun j ↦ ?_⟩
  · exact vanishCloseGap_window_ratio (hkpos j) (by linarith) (hspacing j).2 (hWk j) (hWk (j + 1))
  obtain ⟨_, hwidth, hw, _, _, _, hσ, _, hS, _, _, hinside⟩ := hgap j
  set h := ‖transferB (k j / η) (pulseHillTransfer (k j / η) hp₁ hη
    hPc hends.1 hends.2)‖ with hhdef
  have hh : 0 < h := by
    change w j = c₀ * h at hwidth
    rw [hwidth] at hw
    exact pos_of_mul_pos_right hw hc₀.le
  have hu : 0 < k j / η := div_pos (hkpos j) hη
  have hmin : min (k j / η) (1 / (k j / η)) ≤ 1 := by
    by_cases hle : k j / η ≤ 1
    · exact (min_le_left _ _).trans hle
    · exact (min_le_right _ _).trans (div_le_self zero_le_one (le_of_not_ge hle))
  have hsmall : h ≤ 1 / 10 := calc
    h ≤ C * pulseExponent p * min (k j / η) (1 / (k j / η)) := hreflection _ hu
    _ ≤ C * pulseExponent p * 1 := mul_le_mul_of_nonneg_left hmin (by
      have hpulse : 0 ≤ pulseExponent p := by unfold pulseExponent; positivity
      exact mul_nonneg hC.le hpulse)
    _ ≤ 1 / 10 := (mul_one _).le.trans hheight_const
  refine ⟨σ j, h, cₚ * w j, hσ, hh.le, hsmall, mul_pos hcₚ hw, fun q hq t z ↦ ?_⟩
  have hqI : q ∈ Icc (k j - 4 * w j) (k j + 4 * w j) :=
    ⟨by linarith [hq.1, hWw j, hw], by linarith [hq.2, hWw j, hw]⟩
  obtain ⟨_, _, _, _, _, _, hbound⟩ := hinside q hqI
  have hz := hbound t z
  rw [hS] at hz
  exact hz

end NLW
