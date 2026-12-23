module

public import NLW.Scalar.SmoothSchedule

import NLW.Scalar.CoefficientEstimate

/-! # Coefficient delays for smooth schedules

The coefficient moment constant at stage `j + 1` sets a lower bound on the
left endpoint of transition `j`. Stage zero sets the initial tail bound.
-/

public section

open Filter

namespace NLW

/-- Each stage has a finite time beyond which its coefficient delay holds at
the exponential source scale. -/
theorem exists_time_for_coefficient_delay (i : ℕ) (c M : ℝ) {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) :
    ∃ T : ℝ, ∀ a, T ≤ a →
      let n := 365 + i
      let H := sourceScheduleScale h δ a
      (c ^ (-(n : ℝ)) + c ^ (4 - (n : ℝ))) * M *
        H ^ ((n : ℝ) / 2 - 2 - (i : ℝ) / 32 - 180) ≤ 1 := by
  obtain ⟨ε, hε, hdelay⟩ := exists_scale_for_coefficient_delay i c M
  refine ⟨-Real.log (ε / h) / δ, fun a ha ↦ hdelay (sourceScheduleScale h δ a)
    (mul_pos hh (Real.exp_pos _)) ?_⟩
  have htime := (div_le_iff₀ hδ).mp ha
  rw [mul_comm a δ] at htime
  have hexp : -δ * a ≤ Real.log (ε / h) := by
    simpa only [neg_mul, neg_neg] using neg_le_neg htime
  calc
    sourceScheduleScale h δ a ≤ h * Real.exp (Real.log (ε / h)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hh.le
    _ = ε := by rw [Real.exp_log (div_pos hε.1 hh), mul_comm h, div_mul_cancel₀ _ hh.ne']

/-- A countable sequence of activation bounds and an initial tail bound give
the delay inequality at the actual number of active levels, including zero.
For the residual slice estimate use `c = K₁ / C` and its stage moment constants
as `M`. -/
theorem exists_coefficient_delay_bounds (c : ℝ) (M : ℕ → ℝ) (a₀ : ℝ) {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) :
    ∃ aₛ : ℝ, ∃ b : ℕ → ℝ, a₀ ≤ aₛ ∧
      ∀ (B : ℕ → ℝ) (hB : Tendsto B atTop atTop), Monotone B → (∀ j, b j ≤ B j) →
        ∀ a, aₛ ≤ a →
          let i := (sourceActiveLevels B hB a).card
          let n := 365 + i
          let H := sourceScheduleScale h δ a
          (c ^ (-(n : ℝ)) + c ^ (4 - (n : ℝ))) * M i *
            H ^ ((n : ℝ) / 2 - 2 - (i : ℝ) / 32 - 180) ≤ 1 := by
  choose T hT using fun i ↦ exists_time_for_coefficient_delay i c (M i) hh hδ
  refine ⟨max a₀ (T 0), fun j ↦ T (j + 1), le_max_left _ _, ?_⟩
  intro B hB hmono hb a ha
  dsimp only
  generalize hi : (sourceActiveLevels B hB a).card = i
  cases i with
  | zero => exact hT 0 a ((le_max_right a₀ (T 0)).trans ha)
  | succ j =>
    have hj : j ∈ sourceActiveLevels B hB a := by
      rw [sourceActiveLevels_eq_range hB hmono a, Finset.mem_range, hi]
      exact Nat.lt_succ_self j
    exact hT (j + 1) a ((hb j).trans (mem_sourceActiveLevels.mp hj))

/-- The smooth schedule construction can meet the coefficient delay at every
time on the tail while retaining its stage bounds and any prescribed further
lower bounds on the tail and the transition starts. -/
theorem exists_smooth_schedule_with_coefficient_delay
    (γ c a₀ : ℝ) (M K threshold b τ : ℕ → ℝ) {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hK : ∀ j, 0 ≤ K j)
    (hthreshold : ∀ j, 0 < threshold j) (hτ : ∀ j, 0 < τ j) :
    ∃ (aₛ : ℝ) (t A : ℕ → ℝ), ∃ hB : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop,
      a₀ ≤ aₛ ∧ (∀ j, 0 < t j) ∧ (∀ j, 0 < A j) ∧ StrictMono A ∧ Tendsto A atTop atTop ∧
      (∀ j, A j + t j + 10 ≤ A (j + 1) - Real.sqrt (A (j + 1))) ∧
      (∀ j, b j ≤ A j - Real.sqrt (A j)) ∧
      (∀ j, (K j ^ 16 - Real.log h⁻¹) / δ ≤ A j - Real.sqrt (A j)) ∧
      (∀ j x, (δ / 32) * |deriv (deriv (levelActivation (t j))) x| < τ j) ∧
      (∀ j a, A j - Real.sqrt (A j) ≤ a →
        K j ≤ Real.log (sourceScheduleScale h δ a)⁻¹ ^ (1 / 16 : ℝ) ∧
        sourceScheduleScale h δ a < threshold j ∧
        |deriv (deriv (smoothLevel γ (δ / 32) A t (j + 1))) a| < τ j) ∧
      ∀ a, aₛ ≤ a →
        let i := (sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB a).card
        let n := 365 + i
        let H := sourceScheduleScale h δ a
        (c ^ (-(n : ℝ)) + c ^ (4 - (n : ℝ))) * M i *
          H ^ ((n : ℝ) / 2 - 2 - (i : ℝ) / 32 - 180) ≤ 1 := by
  obtain ⟨aₛ, d, haₛ, hdelay⟩ := exists_coefficient_delay_bounds c M a₀ hh hδ
  obtain ⟨t, A, ht, hA, hmono, hlim, hB, hgap, hb, hcap, hcurv, hstage⟩ :=
    exists_smooth_schedule_delays γ K threshold (fun j ↦ max (b j) (d j)) τ
      hh hδ hK hthreshold hτ
  exact ⟨aₛ, t, A, hB, haₛ, ht, hA, hmono, hlim, hgap,
    (fun j ↦ (le_max_left _ _).trans (hb j)), hcap, hcurv, hstage,
    hdelay _ hB (monotone_smoothStageStart ht hgap)
      (fun j ↦ (le_max_right _ _).trans (hb j))⟩

end NLW
