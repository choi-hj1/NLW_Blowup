module

public import NLW.Scalar.LevelDelay

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Simultaneous delays for regular source schedules

Transition index zero is the first positive stage. A source delay indexed by
active count is imposed at the previous transition's left endpoint, with
count zero paid for by the initial tail time.
-/

public section

namespace NLW

open Filter MeasureTheory Set

/-- Select the frequency thresholds from the unbounded sequence of gap centers
before fixing the source delay or the constants for the time recursion. -/
theorem exists_regular_schedule_thresholds {centers : ℕ → ℝ}
    (hcenters : Tendsto centers atTop atTop) {p : ℕ} {C K₁ : ℝ}
    (hp : 1 ≤ p) (hC : 1 ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ StrictMono (centers ∘ σ) ∧
      Tendsto (centers ∘ σ) atTop atTop ∧
      100 * C < centers (σ 0) ∧ (∀ i, 0 < centers (σ i)) ∧
      (∀ i, K₁ ≤ centers (σ i)) ∧
      ∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * centers (σ i) < centers (σ (i + 1)) := by
  have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hq : (1 : ℝ) ≤ 10 ^ 5 * (p : ℝ) * C ^ 4 := by
    calc
      (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ 10 ^ 5 * (p : ℝ) * C ^ 4 := by
        exact mul_le_mul (mul_le_mul (by norm_num) hp' zero_le_one (by norm_num))
          (one_le_pow₀ hC) zero_le_one
          (mul_nonneg (by norm_num) (zero_le_one.trans hp'))
  obtain ⟨σ, hσ, hK, hlim, hfirst, hpos, hgap⟩ :=
    exists_geometrically_separated_subsequence hcenters (max (100 * C) K₁) _ hq
  exact ⟨σ, hσ, hK, hlim, (le_max_left _ _).trans_lt hfirst, hpos,
    fun i ↦ ((le_max_right _ _).trans hfirst.le).trans (hK.monotone (Nat.zero_le i)),
    hgap⟩

/-- A real time threshold for any positive prescribed bound on the source scale. -/
theorem sourceScheduleScale_le_of_time_ge {h δ ε a : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hε : 0 < ε) (ha : -Real.log (ε / h) / δ ≤ a) :
    sourceScheduleScale h δ a ≤ ε := by
  have htime := (div_le_iff₀ hδ).mp ha
  have hexp : -δ * a ≤ Real.log (ε / h) := by
    rw [neg_mul, mul_comm δ a]
    exact neg_le_of_neg_le htime
  calc
    sourceScheduleScale h δ a ≤ h * Real.exp (Real.log (ε / h)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hh.le
    _ = ε := by rw [Real.exp_log (div_pos hε hh), mul_comm h, div_mul_cancel₀ _ hh.ne']

/-- One sequence of centers and widths works for the separated thresholds, the level reconstruction
and shift bounds, the coefficient moment delay, and any prescribed positive source scale bound at
the actual active count. The constant `K₁` is the frequency lower bound used to choose the source
delay. The stage-zero reconstruction requirement is a condition on the initial scale, obtainable
from `exists_level_delay_initial_scale`. -/
theorem exists_regular_schedule_delays
    (K D E hShift b τ M ε : ℕ → ℝ) (γ c a₀ : ℝ) {h δ K₁ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hK₁ : 0 < K₁) (hK : ∀ i, K₁ ≤ K i)
    (hE : ∀ i, 1 ≤ E i) (hD : 1 ≤ D 0) (hShift_pos : ∀ i, 0 < hShift i)
    (hτ : ∀ i, 0 < τ i) (hε : ∀ i, ε i ∈ Ioc (0 : ℝ) 1)
    (hzero : (levelReconstructionSum D 0) ^ 2 ≤ levelDelayLog h δ 0) :
    ∃ (aₛ : ℝ) (t A : ℕ → ℝ),
      ∃ hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop,
      max a₀ 0 ≤ aₛ ∧
      (∀ i, 0 < t i) ∧ (∀ i, 4 < A i) ∧ StrictMono A ∧ Tendsto A atTop atTop ∧
      (∀ i, A i + t i + 10 < A (i + 1) / 2) ∧
      (∀ i, A i / 2 ≤ A i - Real.sqrt (A i)) ∧
      (∀ i, b i < A i / 2) ∧
      (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) ∧
      (∀ i a, A i - Real.sqrt (A i) ≤ a →
        K i ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ) ∧
        sourceScheduleScale h δ a < hShift i ∧
        E i * sourceScheduleScale h δ a ^ (1 / 4 : ℝ) < (10 ^ 6 : ℝ)⁻¹ ∧
        E i * sourceScheduleScale h δ a ^ (2 : ℕ) < (10 ^ 6 : ℝ)⁻¹ ∧
        |deriv (deriv (smoothLevel γ (δ / 32) A t (i + 1))) a| < τ i ∧
        (a ≤ A i → E i * Real.sqrt (levelDelayLog h δ a) / (Real.sqrt (A i)) ^ 2 <
          (10 ^ 6 : ℝ)⁻¹)) ∧
      let levels := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB
      (∀ a, 0 ≤ a →
        levelDelayLog h δ a ^ (-(1 / 2) : ℝ) * levelReconstructionSum D (levels a).card ≤ 1) ∧
      (∀ a, aₛ ≤ a →
        let i := (levels a).card
        let n := 365 + i
        let H := sourceScheduleScale h δ a
        (c ^ (-(n : ℝ)) + c ^ (4 - (n : ℝ))) * M i *
          H ^ ((n : ℝ) / 2 - 2 - (i : ℝ) / 32 - 180) ≤ 1) ∧
      ∀ a, aₛ ≤ a →
        sourceScheduleScale h δ a ≤ ε (levels a).card ∧
        ∀ j ∈ levels a, K₁ ≤ K j ∧ 0 ≤ smoothStageIncrement A t δ j a ∧
          smoothStageIncrement A t δ j a ≤ Real.log (sourceScheduleScale h δ a)⁻¹ / 32 := by
  let T (i : ℕ) := -Real.log (ε i / h) / δ
  obtain ⟨t, ht, hcurv⟩ := exists_level_delay_widths γ τ hδ hτ
  obtain ⟨A, aₛ, hB, haₛ, hA, hmono, hlim, hgap, hhalf, hb, hlog, hcost, hrec, hcoeff⟩ :=
    exists_level_delays_with_coefficient_delay K D E hShift t
      (fun i ↦ max (b i) (T (i + 1))) M c (max (max a₀ 0) (T 0)) hh hδ hE hD ht hzero
  have hgap' (i : ℕ) : A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)) :=
    (hgap i).le.trans (hhalf (i + 1))
  have hcap (i : ℕ) : K i ^ 16 ≤ levelDelayLog h δ (A i / 2) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (hlog i).le
  have hδscale : h ≤ 1 := by
    have hlog₀ : 0 ≤ Real.log h⁻¹ := by
      simpa only [levelDelayLog_eq hh, mul_zero, zero_add] using
        (sq_nonneg (levelReconstructionSum D 0)).trans hzero
    exact (one_le_inv₀ hh).mp ((Real.log_nonneg_iff (inv_pos.mpr hh)).mp hlog₀)
  refine ⟨aₛ, t, A, hB, (le_max_left _ _).trans haₛ, ht, hA, hmono, hlim,
    hgap, hhalf, (fun i ↦ (le_max_left _ _).trans_lt (hb i)),
    (fun i ↦ level_delay_threshold_time hh hδ (hhalf i) (hcap i)), ?_, hrec, hcoeff, ?_⟩
  · intro i a ha
    obtain ⟨hk, hs, hquarter, hsquare, _, hratio⟩ :=
      level_delay_stage_bounds hh hδ hD (hK₁.le.trans (hK i)) (hE i) (hShift_pos i)
        (hA i) (hhalf i) (hlog i) (hcost i) ha
    exact ⟨hk, hs, hquarter, hsquare, hcurv A hgap' i a ha, hratio⟩
  · intro a ha
    refine ⟨?_, fun j _ ↦ ?_⟩
    · apply sourceScheduleScale_le_of_time_ge hh hδ (hε _).1
      change T _ ≤ a
      generalize hn : (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB a).card = n
      cases n with
      | zero => exact (le_max_right _ _).trans (haₛ.trans ha)
      | succ i =>
          have hi : i ∈ sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB a := by
            rw [sourceActiveLevels_eq_range hB (monotone_smoothStageStart ht hgap') a,
              Finset.mem_range, hn]
            exact Nat.lt_succ_self i
          exact ((le_max_right _ _).trans (hb i).le).trans
            ((hhalf i).trans (mem_sourceActiveLevels.mp hi))
    · have ha₀ : 0 ≤ a := (le_max_right a₀ 0).trans
        ((le_max_left _ _).trans (haₛ.trans ha))
      have hA₀ : 0 ≤ A j := by linarith only [hA j]
      obtain ⟨hnonneg, _, hloginc⟩ := smoothStageIncrement_bounds (ht j) hA₀ hh hδscale hδ.le ha₀
      exact ⟨hK j, hnonneg, hloginc⟩

/-- Convert the pointwise schedule bounds on the chosen tail to the two
almost-everywhere inputs of the regular graph source construction, on that
tail or any later one. -/
theorem ae_regular_graph_source_schedule {μ : Measure ℝ} {aₛ t₀ h δ K₁ : ℝ}
    {levels : ℝ → Finset ℕ} {ε K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ} (ht₀ : aₛ ≤ t₀)
    (hbounds : ∀ a, aₛ ≤ a →
      sourceScheduleScale h δ a ≤ ε (levels a).card ∧
      ∀ j ∈ levels a, K₁ ≤ K j ∧ 0 ≤ Δ j a ∧
        Δ j a ≤ Real.log (sourceScheduleScale h δ a)⁻¹ / 32) :
    (∀ᵐ a ∂μ.restrict (Ioi t₀), sourceScheduleScale h δ a ≤ ε (levels a).card) ∧
    ∀ᵐ a ∂μ.restrict (Ioi t₀), ∀ j ∈ levels a,
      K₁ ≤ K j ∧ Δ j a ≤ Real.log (sourceScheduleScale h δ a)⁻¹ / 32 := by
  have htail : ∀ᵐ a ∂μ.restrict (Ioi t₀), a ∈ Ioi t₀ := ae_restrict_mem measurableSet_Ioi
  exact ⟨htail.mono fun a ha ↦ (hbounds a (ht₀.trans ha.le)).1,
    htail.mono fun a ha j hj ↦
      let hj' := (hbounds a (ht₀.trans ha.le)).2 j hj
      ⟨hj'.1, hj'.2.2⟩⟩

/-- The gap centers supply the frequency schedule before the source delay is
specified. For every such delay, one time schedule gives the level and
coefficient bounds and the two regular graph source inputs on the chosen
tail and on every later tail. -/
theorem exists_regular_graph_source_schedule {centers : ℕ → ℝ}
    (hcenters : Tendsto centers atTop atTop) {p : ℕ} {C K₁ : ℝ}
    (hp : 1 ≤ p) (hC : 1 ≤ C) (hK₁ : 0 < K₁) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      let K := centers ∘ σ
      StrictMono K ∧ Tendsto K atTop atTop ∧ 100 * C < K 0 ∧ (∀ i, K₁ ≤ K i) ∧
      (∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1)) ∧
      ∀ (D E hShift b τ M ε : ℕ → ℝ) (γ c a₀ : ℝ) {h δ : ℝ},
        0 < h → 0 < δ → (∀ i, 1 ≤ E i) → 1 ≤ D 0 → (∀ i, 0 < hShift i) →
        (∀ i, 0 < τ i) → (∀ i, ε i ∈ Ioc (0 : ℝ) 1) →
        (levelReconstructionSum D 0) ^ 2 ≤ levelDelayLog h δ 0 →
        ∃ (aₛ : ℝ) (t A : ℕ → ℝ),
          ∃ hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop,
          max a₀ 0 ≤ aₛ ∧ (∀ i, 0 < t i) ∧ (∀ i, 4 < A i) ∧ StrictMono A ∧
          Tendsto A atTop atTop ∧
          (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) ∧
          (∀ i, b i < A i / 2) ∧
          (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) ∧
          (∀ i a, A i - Real.sqrt (A i) ≤ a →
            K i ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ) ∧
            sourceScheduleScale h δ a < hShift i ∧
            E i * sourceScheduleScale h δ a ^ (1 / 4 : ℝ) < (10 ^ 6 : ℝ)⁻¹ ∧
            E i * sourceScheduleScale h δ a ^ (2 : ℕ) < (10 ^ 6 : ℝ)⁻¹ ∧
            |deriv (deriv (smoothLevel γ (δ / 32) A t (i + 1))) a| < τ i ∧
            (a ≤ A i → E i * Real.sqrt (levelDelayLog h δ a) / (Real.sqrt (A i)) ^ 2 <
              (10 ^ 6 : ℝ)⁻¹)) ∧
          let levels := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB
          (∀ a, 0 ≤ a →
            levelDelayLog h δ a ^ (-(1 / 2) : ℝ) * levelReconstructionSum D (levels a).card ≤ 1) ∧
          (∀ a, aₛ ≤ a →
            let i := (levels a).card
            let n := 365 + i
            let H := sourceScheduleScale h δ a
            (c ^ (-(n : ℝ)) + c ^ (4 - (n : ℝ))) * M i *
              H ^ ((n : ℝ) / 2 - 2 - (i : ℝ) / 32 - 180) ≤ 1) ∧
          ∀ (μ : Measure ℝ) (t₀ : ℝ), aₛ ≤ t₀ →
            (∀ᵐ a ∂μ.restrict (Ioi t₀), sourceScheduleScale h δ a ≤ ε (levels a).card) ∧
            ∀ᵐ a ∂μ.restrict (Ioi t₀), ∀ j ∈ levels a,
              K₁ ≤ K j ∧
              smoothStageIncrement A t δ j a ≤ Real.log (sourceScheduleScale h δ a)⁻¹ / 32 := by
  obtain ⟨σ, hσ, hmonoK, hlimK, hfirst, _, hK, hgapK⟩ :=
    exists_regular_schedule_thresholds (K₁ := K₁) hcenters hp hC
  refine ⟨σ, hσ, hmonoK, hlimK, hfirst, hK, hgapK, ?_⟩
  intro D E hShift b τ M ε γ c a₀ h δ hh hδ hE hD hShift_pos hτ hε hzero
  obtain ⟨aₛ, t, A, hB, haₛ, ht, hA, hmono, hlim, hgap, hhalf, hb, hcap,
    hstage, hrec, hcoeff, hbounds⟩ :=
    exists_regular_schedule_delays (centers ∘ σ) D E hShift b τ M ε γ c a₀
      hh hδ hK₁ hK hE hD hShift_pos hτ hε hzero
  refine ⟨aₛ, t, A, hB, haₛ, ht, hA, hmono, hlim, ?_, hb, hcap, hstage, hrec, hcoeff, ?_⟩
  · exact fun i ↦ (hgap i).le.trans (hhalf (i + 1))
  · exact fun μ _ ht₀ ↦ ae_regular_graph_source_schedule (μ := μ) ht₀ hbounds

end NLW
