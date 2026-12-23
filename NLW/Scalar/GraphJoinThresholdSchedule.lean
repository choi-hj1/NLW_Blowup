module

public import NLW.Acoustic.GraphJoinMetricData
public import NLW.Scalar.LevelScheduleBadOutput
public import NLW.Scalar.WeightedLevelInverse

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Metric thresholds and activation delays for the physical graph join -/

public section

open Filter Set
open scoped ContDiff

namespace NLW

local notation "ST" => ℝ × Space

/-- Ellipticity and uniform entry bounds control the size of a scaled
covector in the physical metric. -/
theorem levelScheduleMetric_magnitude_bounds
    {d : Fin 3 → Fin 3 → ST → ℝ} {a H ell M : ℝ} {x : Space}
    (hH : 0 ≤ H) (hell : 0 < ell) (hM : 0 ≤ M)
    (hlower : ∀ z : Fin 3 → ℝ,
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, d i j (a, x) * (z i * z j))
    (hentry : ∀ i j, |d i j (a, x)| ≤ M) (ξ : Space) :
    Real.sqrt ell * (H * ‖ξ‖) ≤ Real.sqrt (levelMetricSq (levelScheduleMetric d a x) (H • ξ)) ∧
    Real.sqrt (levelMetricSq (levelScheduleMetric d a x) (H • ξ)) ≤
      Real.sqrt (9 * M) * (H * ‖ξ‖) := by
  let z : Space := H • ξ
  have hz : ‖z‖ = H * ‖ξ‖ := by
    change ‖H • ξ‖ = H * ‖ξ‖
    rw [norm_smul, Real.norm_of_nonneg hH]
  have hl : ell * ‖z‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric d a x) z := by
    rw [EuclideanSpace.real_norm_sq_eq, levelScheduleMetric_sq]
    simpa only [mul_assoc] using hlower (fun i ↦ z i)
  have hu : levelMetricSq (levelScheduleMetric d a x) z ≤ (9 * M) * ‖z‖ ^ 2 := by
    rw [levelScheduleMetric_sq]
    calc
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, M * ‖z‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hi : |z i| ≤ ‖z‖ := PiLp.norm_apply_le z i
        have hj : |z j| ≤ ‖z‖ := PiLp.norm_apply_le z j
        calc
          _ ≤ |d i j (a, x) * z i * z j| := le_abs_self _
          _ ≤ M * ‖z‖ ^ 2 := by
            rw [abs_mul, abs_mul, mul_assoc, pow_two]
            exact mul_le_mul (hentry i j)
              (mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hM
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h₁ := Real.sqrt_le_sqrt hl
  have h₂ := Real.sqrt_le_sqrt hu
  rw [Real.sqrt_mul hell.le, Real.sqrt_sq (norm_nonneg z), hz] at h₁
  rw [Real.sqrt_mul (mul_nonneg (by norm_num) hM), Real.sqrt_sq (norm_nonneg z), hz] at h₂
  exact ⟨h₁, h₂⟩

/-- A single factor controls all metric transitions for scales at most one. -/
theorem levelTransition_mem_annulus_of_metric_bounds
    {K width : ℕ → ℝ} {i : ℕ} {C H ell M k : ℝ} {ξ : Space}
    (hK : 1 ≤ K i) (hw : 0 < width i) (hH : 0 ≤ H) (hH₁ : H ≤ 1)
    (hell : 0 < ell) (hC : 10 ≤ C)
    (hCl : 10 * (1 + 2 / Real.sqrt ell) ≤ C)
    (hCu : 20 * Real.sqrt (9 * M) ≤ C)
    (hl : Real.sqrt ell * (H * ‖ξ‖) ≤ k)
    (hu : k ≤ Real.sqrt (9 * M) * (H * ‖ξ‖))
    (hk : k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i)) :
    k ∈ Ioo (K i - 4 * width i) (K i + 4 * width i) ∧
      H * japaneseBracket ξ ∈ Ioo (10 * K i / C) (C * K i / 10) := by
  refine levelTransition_mem_annulus hK hw (fun hlo hhi ↦ ?_) hk
  have hbr₀ : 0 ≤ H * japaneseBracket ξ := mul_nonneg hH (japaneseBracket_pos _).le
  have hbr₁ : H * ‖ξ‖ ≤ H * japaneseBracket ξ :=
    mul_le_mul_of_nonneg_left (norm_le_japaneseBracket ξ) hH
  have hbr₂ : H * japaneseBracket ξ ≤ H + H * ‖ξ‖ := by
    have hbr : japaneseBracket ξ ≤ 1 + ‖ξ‖ := sqrt_one_add_norm_sq_le ξ
    simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left hbr hH
  have hs : 0 < Real.sqrt ell := Real.sqrt_pos.mpr hell
  have hCp : 0 < C := (by norm_num : (0 : ℝ) < 10).trans_le hC
  constructor
  · apply (div_lt_iff₀ hCp).mpr
    have hu' := hu.trans
      (mul_le_mul_of_nonneg_left hbr₁ (Real.sqrt_nonneg _))
    have hmargin := mul_le_mul_of_nonneg_right hCu hbr₀
    linarith only [hlo, hu', hmargin]
  · have hn : H * ‖ξ‖ < (2 * K i) / Real.sqrt ell :=
      (lt_div_iff₀ hs).mpr (by simpa only [mul_comm] using hl.trans_lt hhi)
    have hmargin := mul_le_mul_of_nonneg_right hCl (zero_le_one.trans hK)
    rw [show 2 * K i / Real.sqrt ell = (2 / Real.sqrt ell) * K i by ring] at hn
    linarith only [hbr₂, hn, hH₁, hK, hmargin]

/-- The extended physical graph supplies one threshold factor valid on every
tail beyond the time extension, for every positive gap width. -/
theorem RegularGraphTrial.exists_joinGeometry_threshold_factor
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasureTheory.MeasureSpace G] [BorelSpace G]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure G)]
    {h δ t₀ : ℝ} (graph : RegularGraphTrial h δ t₀) {η : ℝ} (hη : 0 < η)
    (hh : 0 < h) (hH : ∀ a > t₀, sourceScheduleScale h δ a ≤ 1)
    (rate : E) (L : E × ST →L[ℝ] G) {base : G → ℝ} {corr : ℕ → G → ℝ}
    (hphase : graph.ψ = fun q : ST ↦ graphTrialIndependentSmoothedGraph L base corr
      ((q.1 • rate, acousticScale h δ q.1), q))
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ (103 : ℕ) (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ l ≤ 103, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ l (trialGraphCoefficient base corr i) y‖ ≤ C) :
    let d := graphGlobalMatrix t₀ η (zero_lt_one.trans graph.one_lt_joinCoefficientRadius)
      graph.joinCoefficientRadius_lt graph.ψ
    ∃ C : ℝ, 10 ≤ C ∧
      ∀ (K width : ℕ → ℝ) (i : ℕ), 1 ≤ K i → 0 < width i →
      ∀ a > t₀ + 2 * η, ∀ x ξ : Space,
        let H := sourceScheduleScale h δ a
        let k := Real.sqrt (levelMetricSq (levelScheduleMetric d a x) (H • ξ))
        k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i) →
        k ∈ Ioo (K i - 4 * width i) (K i + 4 * width i) ∧
          H * japaneseBracket ξ ∈ Ioo (10 * K i / C) (C * K i / 10) := by
  intro d
  obtain ⟨_, _, _, _, _, _, _, _, M, ell, _, _, hM, hell, _, _, hmetric⟩ :=
    graph.exists_joinGeometry_metric_data hη hh hH rate L hphase hf hbd
  obtain ⟨_, _, _, _, hbase, _, hrem, _, hlower, _, _⟩ :=
    hmetric (a₀ := t₀ + 2 * η) le_rfl
  let C := max 10 (max (10 * (1 + 2 / Real.sqrt ell)) (20 * Real.sqrt (9 * (2 * M))))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro K width i hK hw a ha x ξ H k hk
  have hentry (i j : Fin 3) : |d i j (a, x)| ≤ 2 * M := by
    let b : ℝ := if i = j then 1 else 0
    have hr : ‖d i j (a, x) - b‖ ≤ M := by
      simpa only [norm_iteratedFDeriv_zero] using hrem a ha i j 0 (by decide) x
    have hb : ‖b‖ ≤ M := (hbase a ha i j).1
    rw [← Real.norm_eq_abs, ← sub_add_cancel (d i j (a, x)) b]
    exact (norm_add_le _ _).trans (by linarith only [hr, hb])
  have hH₀ : 0 ≤ H := (mul_pos hh (Real.exp_pos _)).le
  have hH₁ : H ≤ 1 := hH a ((le_add_of_nonneg_right (by linarith only [hη])).trans_lt ha)
  obtain ⟨hl, hu⟩ :=
    levelScheduleMetric_magnitude_bounds hH₀ hell (mul_nonneg (by norm_num) hM)
      (hlower a ha x) hentry ξ
  exact levelTransition_mem_annulus_of_metric_bounds hK hw hH₀ hH₁ hell (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) hl hu hk


/-- Select the gap subsequence at the prescribed threshold factor before
specifying the activation data. The two delay and scale requirements then
hold on the same weighted level schedule, with reconstruction also at count zero. -/
theorem exists_graphJoin_threshold_schedule
    {centers : ℕ → ℝ} (hcenters : Tendsto centers atTop atTop) {p : ℕ} {C K₁ : ℝ}
    (hp : 1 ≤ p) (hC : 1 ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      let K := centers ∘ σ
      StrictMono K ∧ Tendsto K atTop atTop ∧ 100 * C < K 0 ∧
      (∀ i, 1 ≤ K i ∧ K₁ ≤ K i) ∧
      (∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1)) ∧
      (∀ i j, i < j → C ^ 2 * K i ≤ K j ∧ 4 * ((p : ℝ) + 1) * C ^ 2 * K i ≤ K j) ∧
      ∀ (D S hShift b₁ b₂ τ M ε₁ ε₂ : ℕ → ℝ) (γ c a₀ : ℝ) {h δ : ℝ},
        0 < h → 0 < δ → (∀ i, 1 ≤ S i) → 1 ≤ D 0 → (∀ i, 0 < hShift i) →
        (∀ i, 0 < τ i) → (∀ i, 0 < ε₁ i) → (∀ i, 0 < ε₂ i) →
        (levelReconstructionSum D 0) ^ 2 ≤ levelDelayLog h δ 0 →
        ∃ (aₛ : ℝ) (t A : ℕ → ℝ)
          (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
          max a₀ 0 ≤ aₛ ∧ (∀ i, 0 < t i) ∧ (∀ i, 4 < A i) ∧
          StrictMono A ∧ Tendsto A atTop atTop ∧
          (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) ∧
          (∀ i, A i / 2 ≤ A i - Real.sqrt (A i)) ∧
          (∀ i, b₁ i < A i / 2 ∧ b₂ i < A i / 2) ∧
          (∀ i, max (max (K i ^ 16) ((levelReconstructionSum D (i + 1)) ^ 2))
            (max (Real.log (1 / hShift i)) (4 * Real.log (10 ^ 6 * S i))) <
              levelDelayLog h δ (A i / 2)) ∧
          (∀ i, S i * Real.sqrt (levelDelayLog h δ (A i)) / A i < (10 ^ 6 : ℝ)⁻¹) ∧
          (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) ∧
          (∀ i a, A i - Real.sqrt (A i) ≤ a →
            K i ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ) ∧
            sourceScheduleScale h δ a < hShift i ∧
            sourceScheduleScale h δ a < ε₁ (i + 1) ∧ sourceScheduleScale h δ a < ε₂ (i + 1) ∧
            S i * sourceScheduleScale h δ a ^ (1 / 4 : ℝ) < (10 ^ 6 : ℝ)⁻¹ ∧
            S i * sourceScheduleScale h δ a ^ (2 : ℕ) < (10 ^ 6 : ℝ)⁻¹ ∧
            |deriv (deriv (smoothLevel γ (δ / 32) A t (i + 1))) a| < τ i ∧
            (a ≤ A i → S i * Real.sqrt (levelDelayLog h δ a) / (Real.sqrt (A i)) ^ 2 <
              (10 ^ 6 : ℝ)⁻¹)) ∧
          let N := delayedLevelCount A hB
          (∀ a, 0 ≤ a → levelDelayLog h δ a ^ (-(1 / 2) : ℝ) * levelReconstructionSum D (N a) ≤ 1) ∧
          (∀ a, aₛ ≤ a →
            let i := N a
            let n := 365 + i
            let H := sourceScheduleScale h δ a
            (c ^ (-(n : ℝ)) + c ^ (4 - (n : ℝ))) * M i *
              H ^ ((n : ℝ) / 2 - 2 - (i : ℝ) / 32 - 180) ≤ 1) ∧
          (∀ a, aₛ ≤ a → sourceScheduleScale h δ a < ε₁ (N a) ∧
            sourceScheduleScale h δ a < ε₂ (N a)) ∧
          ∀ a, 0 < N a →
            K (N a - 1) ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ) ∧
            sourceScheduleScale h δ a < ε₁ (N a) ∧ sourceScheduleScale h δ a < ε₂ (N a) := by
  obtain ⟨σ, hσ, hKmono, hKlim, hKfirst, hKpos, hKbound, hKgap⟩ :=
    exists_regular_schedule_thresholds (K₁ := max 1 K₁) hcenters hp hC
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  refine ⟨σ, hσ, hKmono, hKlim, hKfirst,
    fun i ↦ ⟨(le_max_left _ _).trans (hKbound i), (le_max_right _ _).trans (hKbound i)⟩,
    hKgap, fun i j hij ↦ threshold_separations_of_succ hC hp' (fun k ↦ (hKpos k).le) hKgap hij, ?_⟩
  intro D S hShift b₁ b₂ τ M ε₁ ε₂ γ c a₀ h δ hh hδ hS hD hShift_pos hτ hε₁ hε₂ hzero
  let ε (i : ℕ) := min (ε₁ i) (ε₂ i) / 2
  let T (i : ℕ) := -Real.log (ε i / h) / δ
  let b (i : ℕ) := max (max (b₁ i) (b₂ i)) (T (i + 1))
  have hε (i : ℕ) : 0 < ε i := half_pos (lt_min (hε₁ i) (hε₂ i))
  have hεlt (i : ℕ) : ε i < ε₁ i ∧ ε i < ε₂ i := by
    have hm := lt_min (hε₁ i) (hε₂ i)
    have hlt : ε i < min (ε₁ i) (ε₂ i) := by dsimp only [ε]; linarith only [hm]
    exact ⟨hlt.trans_le (min_le_left _ _), hlt.trans_le (min_le_right _ _)⟩
  obtain ⟨aₛ, t, A, hB, haₛ, ht, hA, hmono, hlim, hgap, hhalf, hb, hlog, hcost,
    hcurv, hcoeff, hscale⟩ :=
    exists_regular_schedule_weighted_level_delays (centers ∘ σ) D S hShift b τ M ε γ c a₀
      hh hδ hS hD hτ hε hzero
  have hstage i a (ha : A i - Real.sqrt (A i) ≤ a) :=
    level_delay_stage_bounds hh hδ hD (hKpos i).le (hS i) (hShift_pos i) (hA i)
      (hhalf i) (hlog i) (hcost i) ha
  have hsmall i a (ha : A i - Real.sqrt (A i) ≤ a) :
      sourceScheduleScale h δ a < ε₁ (i + 1) ∧ sourceScheduleScale h δ a < ε₂ (i + 1) := by
    have hT : T (i + 1) ≤ a :=
      ((le_max_right _ _).trans (hb i).le).trans ((hhalf i).trans ha)
    have hs := sourceScheduleScale_le_of_time_ge hh hδ (hε (i + 1)) hT
    exact ⟨hs.trans_lt (hεlt (i + 1)).1, hs.trans_lt (hεlt (i + 1)).2⟩
  refine ⟨aₛ, t, A, hB, haₛ, ht, hA, hmono, hlim, hgap, hhalf, ?_, hlog, hcost,
    ?_, ?_, ?_, hcoeff, ?_, ?_⟩
  · intro i
    have hb' := (le_max_left _ _).trans_lt (hb i)
    exact ⟨(le_max_left _ _).trans_lt hb', (le_max_right _ _).trans_lt hb'⟩
  · intro i
    exact level_delay_threshold_time hh hδ (hhalf i)
      (((le_max_left _ _).trans (le_max_left _ _)).trans (hlog i).le)
  · intro i a ha
    obtain ⟨hk, hs, hquarter, hsquare, _, hratio⟩ := hstage i a ha
    obtain ⟨hs₁, hs₂⟩ := hsmall i a ha
    exact ⟨hk, hs, hs₁, hs₂, hquarter, hsquare, hcurv i a ha, hratio⟩
  · intro a ha
    apply level_reconstruction_bound_at_active_count hh hδ.le hD ht hB hgap hzero _ ha
    intro i
    have hlogmono : levelDelayLog h δ (A i / 2) ≤ levelDelayLog h δ (A i - Real.sqrt (A i)) := by
      rw [levelDelayLog_eq hh, levelDelayLog_eq hh]
      exact add_le_add (mul_le_mul_of_nonneg_left (hhalf i) hδ.le) le_rfl
    exact ((le_max_right _ _).trans (le_max_left _ _)).trans
      ((hlog i).le.trans hlogmono)
  · intro a ha
    exact ⟨(hscale a ha).trans_lt (hεlt _).1, (hscale a ha).trans_lt (hεlt _).2⟩
  · intro a hnpos
    obtain ⟨i, hn⟩ := Nat.exists_eq_succ_of_ne_zero hnpos.ne'
    have hi : i ∈ sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB a := by
      rw [sourceActiveLevels_eq_range hB (monotone_smoothStageStart ht hgap) a, Finset.mem_range]
      change i < delayedLevelCount A hB a
      rw [hn]
      exact Nat.lt_succ_self i
    have ha := mem_sourceActiveLevels.mp hi
    rw [hn, Nat.succ_sub_one]
    exact ⟨(hstage i a ha).1, hsmall i a ha⟩

end NLW
