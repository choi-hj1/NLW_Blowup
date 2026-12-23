module

public import NLW.Oscillator.GapLift
public import NLW.Oscillator.StripWidth

import NLW.Oscillator.HighCenters
import NLW.Oscillator.PulseTheorem
import NLW.Oscillator.RetainedBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Quantitative gap sequences for the normalized oscillator -/

public section

open Filter
open scoped Topology

namespace NLW

/-- A numerical ratio bound works for every positive width multiplier. At each
sufficiently large odd power, the normalized oscillator has an increasing sequence
of positive frequencies with increasing integer phase labels starting at two.
The widths are the actual reflected moduli times `c₀`, with a lower bound at the
strip rate and an inverse-frequency upper bound. The closed intervals of radius
four times the width are pairwise disjoint. -/
theorem exists_oscillator_gap_sequence :
    ∃ M₀ : ℝ, 4 ≤ M₀ ∧ ∀ {c₀ : ℝ}, 0 < c₀ →
      ∃ (p₀ : ℕ) (hp₀₃ : 3 ≤ p₀),
        ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
          (hp : Odd p) (hp₀ : p₀ ≤ p) (hη : 0 < η)
          (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
          (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
          (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
          (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)),
          let hp₁ : 1 < p := (by decide : 1 < (3 : ℕ)).trans_le (hp₀₃.trans hp₀)
          let hends := oscillator_zero_at_quarter_period_endpoints hp hp₁ hη hscale
            hP hv hP₀ hv₀ hleast
          let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
          let A := fun u => transferA u (pulseHillTransfer u hp₁ hη hPc hends.1 hends.2)
          let F := fun k => k + phaseArgument A (k / η) / Real.pi
          ((p : ℝ) + 1) / Real.pi ≤ η ∧
          ∃ (n : ℕ → ℕ) (k : ℕ → ℝ) (cₚ Cₚ : ℝ),
            let h := fun j =>
              ‖transferB (k j / η) (pulseHillTransfer (k j / η) hp₁ hη hPc hends.1 hends.2)‖
            let w := fun j => c₀ * h j
            0 < cₚ ∧ 0 < Cₚ ∧ StrictMono n ∧ StrictMono k ∧ n 0 = 2 ∧
            k 0 ∈ Set.Icc (2 / 3) 2 ∧
            (∀ j, 2 ≤ n j ∧ 2 / 3 ≤ k j ∧ F (k j) = (n j : ℝ) ∧
              h j ∈ Set.Ioc (0 : ℝ) (1 / 10) ∧ 0 < w j ∧
              cₚ * Real.exp (-2 * (stripWidth (pulseExponent p) / η) * k j) ≤ w j ∧
              w j ≤ Cₚ / k j) ∧
            (∀ j, 2 / 3 ≤ k (j + 1) - k j ∧ k (j + 1) / k j ≤ M₀) ∧
            (∀ᶠ j in atTop, k (j + 1) - k j ≤ 2) ∧
            Tendsto k atTop atTop ∧ Tendsto (fun j => k (j + 1) / k j) atTop (𝓝 1) ∧
            Pairwise (fun i j => Disjoint (Set.Icc (k i - 4 * w i) (k i + 4 * w i))
              (Set.Icc (k j - 4 * w j) (k j + 4 * w j))) := by
  obtain ⟨u₀, hu₀, hretained⟩ := exists_oscillator_retained_gap_width_bounds
  obtain ⟨u₁, s₀, cHigh, _, hs₀, hcHigh, hhigh⟩ :=
    exists_oscillator_high_center_amplitude_lower_bound
  let uHigh := max u₁ 2
  have h₀₁ : u₀ < uHigh := hu₀.2.trans_lt ((by norm_num : (1 : ℝ) < 2).trans_le
    (le_max_right _ _))
  refine ⟨max 4 (2 * (uHigh / u₀)), le_max_left _ _, ?_⟩
  intro c₀ hc₀
  obtain ⟨pWidth, hpWidth⟩ := hretained hc₀
  obtain ⟨pScale, hpScale⟩ := exists_nat_ge (max (1 / s₀) (Real.pi * max 1 (8 / u₀)))
  let p₀ := max 3 (max pWidth pScale)
  refine ⟨p₀, le_max_left _ _, ?_⟩
  intro p P v η hp hp₀ hη hscale hP hv hP₀ hv₀ hleast hp₁ hends hPc A F
  have hp₃ : 3 ≤ p := (le_max_left 3 (max pWidth pScale)).trans hp₀
  have hpw : pWidth ≤ p := (le_max_left pWidth pScale).trans ((le_max_right _ _).trans hp₀)
  have hps : pScale ≤ p := (le_max_right pWidth pScale).trans ((le_max_right _ _).trans hp₀)
  have hps' : (pScale : ℝ) ≤ p := by exact_mod_cast hps
  have hthreshold := hpScale.trans (hps'.trans (le_add_of_nonneg_right zero_le_one))
  have hsmall : pulseExponent p ≤ s₀ := by
    rw [pulseExponent, div_le_iff₀ (by positivity : 0 < (p : ℝ) + 1), mul_comm s₀]
    exact (div_le_iff₀ hs₀).mp ((le_max_left _ _).trans hthreshold)
  have hscaleLower : ((p : ℝ) + 1) / Real.pi ≤ η := by
    rw [oscillator_scale_eq_pulseScale hp hp₁ hη hscale hP hv hP₀ hv₀ hleast]
    have h := inv_pi_mul_le_pulseScale (s := pulseExponent p) (by
      unfold pulseExponent
      positivity)
    rwa [pulseExponent, mul_one_div, one_div_div] at h
  have hηlarge : max 1 (8 / u₀) ≤ η :=
    ((le_div_iff₀ Real.pi_pos).2 (by
      rw [mul_comm]
      exact (le_max_right _ _).trans hthreshold)).trans hscaleLower
  have hmesh : 8 ≤ η * u₀ := (div_le_iff₀ hu₀.1).mp ((le_max_right _ _).trans hηlarge)
  obtain ⟨hF, hzero, hderiv, hwidth⟩ :=
    hpWidth hp hp₃ hpw hη hscale hP hv hP₀ hv₀ hleast
  let k := retainedGapCenter hF hzero hderiv hη hu₀.1 h₀₁
  let n := retainedGapLabel (Nat.floor (F (η * u₀))) (Nat.ceil (F (η * uHigh)))
  obtain ⟨hnmono, hn, _⟩ := retained_gap_label_spec hF hzero hderiv hη hu₀.1.le h₀₁
  have hcenter (j : ℕ) : 0 < k j ∧ F (k j) = (n j : ℝ) :=
    retained_gap_center_spec hF hzero hderiv hη hu₀.1 h₀₁ j
  have hhighCenter (j : ℕ) (hj : uHigh ≤ k j / η) :=
    hhigh (η₀ := 1) zero_lt_one hp hp₃ ((le_max_left _ _).trans hηlarge)
      hscale hP hv hP₀ hv₀ hleast hsmall (n j) (k j) (hcenter j).1 (hcenter j).2
      ((le_max_left _ _).trans hj)
  obtain ⟨cₚ, hcₚ, Cₚ, hCₚ, hbounds, hdisjoint, hfirst, hspacing, htop, hratio⟩ :=
    hwidth h₀₁ hcHigh hhighCenter
  have hfirstLabel : n 0 = 2 := by
    have hsecant := (gap_phase_sub_bounds hF hderiv le_rfl (mul_pos hη hu₀.1).le).1
    change (η * u₀ - 0) / 2 ≤ F (η * u₀) - F 0 at hsecant
    have hFzero : F 0 = 1 := hzero
    rw [hFzero, sub_zero] at hsecant
    have hfloor : 2 ≤ Nat.floor (F (η * u₀)) :=
      Nat.le_floor (show ((2 : ℕ) : ℝ) ≤ F (η * u₀) by
        push_cast
        linarith only [hmesh, hsecant])
    exact ite_eq_left hfloor
  have hkmono : StrictMono k := strictMono_nat_of_lt_succ fun j => by
    linarith only [(hspacing j).1]
  refine ⟨hscaleLower, n, k, cₚ, Cₚ, hcₚ, hCₚ, hnmono, hkmono, hfirstLabel, hfirst, ?_,
    hspacing, ?_, htop, hratio, hdisjoint⟩
  · intro j
    obtain ⟨hjpos, hjcap, hwpos, hwlo, hwhi⟩ := hbounds j
    exact ⟨hn j, hfirst.1.trans (hkmono.monotone (Nat.zero_le j)), (hcenter j).2,
      ⟨hjpos, hjcap⟩, hwpos, hwlo, hwhi⟩
  · filter_upwards [eventually_ge_atTop (Nat.floor (F (η * u₀)))] with j hj
    exact retained_gap_center_tail_spacing hF hzero hderiv hη hu₀.1 h₀₁
      (hj.trans (Nat.le_succ j))

end NLW
