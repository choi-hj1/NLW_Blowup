module

public import NLW.Oscillator.GapLift
public import NLW.Oscillator.GapRetention

import NLW.Oscillator.GapLowWidth
import Mathlib.Tactic.Linarith

/-! # The retained gap centers of the normalized oscillator -/

public section

namespace NLW

open Filter
open scoped Topology

/-- At fixed positive cutoffs `u₀ < u₁`, the retained centers of the actual oscillator
are enumerated in increasing order, starting at the center with phase label two.
The ratio bound depends only on the cutoffs, and the scale threshold is independent
of the oscillator. The enumeration includes every positive integer-phase center in
either closed frequency band. -/
theorem exists_oscillator_retained_gap_sequence {u₀ u₁ : ℝ}
    (hu₀ : 0 < u₀) (h₀₁ : u₀ < u₁) :
    ∃ η₀ > (0 : ℝ), ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
      (hp : Odd p) (hp₃ : 3 ≤ p) (hη : 0 < η) (hlarge : η₀ ≤ η)
      (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
      (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
      (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
      (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)),
      let hp₁ : 1 < p := (by decide : 1 < (3 : ℕ)).trans_le hp₃
      let hends := oscillator_zero_at_quarter_period_endpoints hp hp₁ hη hscale
        hP hv hP₀ hv₀ hleast
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
      let a := fun u => transferA u (pulseHillTransfer u hp₁ hη hPc hends.1 hends.2)
      let F := fun k => k + phaseArgument a (k / η) / Real.pi
      let label := retainedGapLabel (Nat.floor (F (η * u₀))) (Nat.ceil (F (η * u₁)))
      ∃ k : ℕ → ℝ,
        StrictMono k ∧ StrictMono label ∧ label 0 = 2 ∧ k 0 ∈ Set.Icc (2 / 3) 2 ∧
        Tendsto k atTop atTop ∧ Tendsto (fun j => k (j + 1) / k j) atTop (𝓝 1) ∧
        (∀ j, 2 / 3 ≤ k (j + 1) - k j ∧ k (j + 1) / k j ≤ max 4 (2 * (u₁ / u₀))) ∧
        (∀ j, 2 ≤ label j ∧ 2 / 3 ≤ k j ∧ F (k j) = (label j : ℝ) ∧
          (k j / η ≤ u₀ ∨ u₁ ≤ k j / η) ∧
          Complex.exp ((Real.pi * k j : ℝ) * Complex.I) *
            (a (k j / η) / (‖a (k j / η)‖ : ℂ)) = (-1 : ℂ) ^ label j) ∧
        ∀ x > 0, (∃ j, k j = x) ↔
          (x / η ≤ u₀ ∨ u₁ ≤ x / η) ∧ ∃ n : ℕ, 2 ≤ n ∧ F x = (n : ℝ) := by
  obtain ⟨_, _, ηlift, hηlift, hlift⟩ := exists_pulse_gap_lift
  refine ⟨max ηlift (8 / u₀), hηlift.trans_le (le_max_left _ _), ?_⟩
  intro p P v η hp hp₃ hη hlarge hscale hP hv hP₀ hv₀ hleast hp₁ hends hPc a F label
  obtain ⟨_, _, _, hF, hzero, _, hderiv, hsecant, _, hsign⟩ :=
    hlift hp hp₃ hη ((le_max_left _ _).trans hlarge) hscale hP hv hP₀ hv₀ hleast
  have hd : ∀ x > 0, 1 / 2 ≤ deriv F x ∧ deriv F x ≤ 3 / 2 :=
    fun x hx => hderiv x hx.le
  have hmesh : 8 ≤ η * u₀ :=
    (div_le_iff₀ hu₀).mp ((le_max_right _ _).trans hlarge)
  let k := retainedGapCenter hF hzero hd hη hu₀ h₀₁
  obtain ⟨hmonoLabel, hlabel, _⟩ := retained_gap_label_spec hF hzero hd hη hu₀.le h₀₁
  have hposPhase (j : ℕ) : 0 < k j ∧ F (k j) = (label j : ℝ) :=
    retained_gap_center_spec hF hzero hd hη hu₀ h₀₁ j
  have hlabelZero : label 0 = 2 := by
    have hstep := (hsecant 0 (η * u₀) le_rfl (mul_pos hη hu₀).le).1
    have hFzero : F 0 = 1 := hzero
    change (η * u₀ - 0) / 2 ≤ F (η * u₀) - F 0 at hstep
    rw [hFzero, sub_zero] at hstep
    have hfloor : 2 ≤ Nat.floor (F (η * u₀)) :=
      Nat.le_floor (show ((2 : ℕ) : ℝ) ≤ F (η * u₀) by
        push_cast
        linarith only [hmesh, hstep])
    exact ite_eq_left hfloor
  have hspacing (j : ℕ) : 2 / 3 ≤ k (j + 1) - k j :=
    retained_gap_center_spacing hF hzero hd hη hu₀ h₀₁ j
  have hkmono : StrictMono k := strictMono_nat_of_lt_succ fun j => by
    linarith only [hspacing j]
  have heqCenter {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x) (hphase : F x = (n : ℝ)) :
      x = gapCenter hF hzero hd hn := by
    obtain ⟨hcenter, hlabelCenter⟩ := gap_center_spec hF hzero hd hn
    exact (gap_phase_strictMonoOn hF hd).injOn hx.le hcenter.le (hphase.trans hlabelCenter.symm)
  have hband (j : ℕ) : k j / η ≤ u₀ ∨ u₁ ≤ k j / η := by
    have hj := heqCenter (hlabel j) (hposPhase j).1 (hposPhase j).2
    rw [hj]
    exact (exists_retained_gap_center_iff hF hzero hd hη hu₀ h₀₁ (hlabel j)).mp ⟨j, hj⟩
  refine ⟨k, hkmono, hmonoLabel, hlabelZero,
    retained_gap_center_first_bounds hF hzero hd hη hu₀ h₀₁ hmesh,
    tendsto_retained_gap_center_atTop hF hzero hd hη hu₀ h₀₁,
    tendsto_retained_gap_center_ratio hF hzero hd hη hu₀ h₀₁,
    fun j => ⟨hspacing j, retained_gap_center_ratio_le hF hzero hd hη hu₀ h₀₁ hmesh j⟩,
    fun j => ⟨hlabel j, two_div_three_le_retained_gap_center hF hzero hd hη hu₀ h₀₁ j,
      (hposPhase j).2, hband j, hsign (label j) (k j) (hposPhase j).2⟩, ?_⟩
  intro x hx
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨hband j, label j, hlabel j, (hposPhase j).2⟩
  · rintro ⟨hxband, n, hn, hphase⟩
    rw [heqCenter hn hx hphase] at hxband ⊢
    exact (exists_retained_gap_center_iff hF hzero hd hη hu₀ h₀₁ hn).mpr hxband

end NLW
