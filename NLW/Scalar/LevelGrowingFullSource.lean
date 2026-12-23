module

public import NLW.Scalar.LevelFullSource
public import NLW.Scalar.LevelGrowingSupport

import NLW.Scalar.LevelGlobal
import NLW.Scalar.BackwardWaveOutput
import NLW.Scalar.BackwardWaveRange
import NLW.Scalar.WeightedFourierPhysical
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

/-! # Full source estimates for growing frequency cutoffs

Each cutoff has its own scaled frequency ball. The complementary-source
constants use only a finite union of balls at any given stage.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "KS" => ST × Space
local notation "norm₂" f:arg => lpNorm f 2 (volume : Measure Space)

/-- The scaled-frequency supports through cutoff `n`, including the cutoff
on the upper side of the level-`n` difference. -/
@[expose] def levelStageFrequencySet (K width : ℕ → ℝ) (c : ℝ) (n : ℕ) : Set Space :=
  ⋃ i ∈ Finset.range (n + 1), levelScaledFrequencySet K width c i

/-- The supports needed at a single stage have compact union. -/
theorem isCompact_levelStageFrequencySet (K width : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    IsCompact (levelStageFrequencySet K width c n) :=
  (Finset.range (n + 1)).isCompact_biUnion fun i _ ↦ isCompact_levelScaledFrequencySet K width c i

/-- The stage union contains the support of every cutoff through its upper index. -/
theorem levelScaledFrequencySet_subset_levelStageFrequencySet
    {K width : ℕ → ℝ} {c : ℝ} {i n : ℕ} (hi : i ≤ n) :
    levelScaledFrequencySet K width c i ⊆ levelStageFrequencySet K width c n := by
  intro ξ hξ
  change ξ ∈ ⋃ k ∈ Finset.range (n + 1), levelScaledFrequencySet K width c k
  exact mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), hξ⟩

/-- Enlarging a scaled support leaves all frequency seminorm bounds unchanged. -/
theorem LevelScaledFrequencyBounds.mono_support
    {S S' : Set Space} {H B a : ℝ} {d : ℕ} {p : KS → ℝ}
    (hp : LevelScaledFrequencyBounds S H B a d p) (hS : S ⊆ S') :
    LevelScaledFrequencyBounds S' H B a d p :=
  ⟨fun x ↦ (hp.support x).trans hS, hp.jet⟩

/-- Reversing the sign of the remainder preserves the bounds for the same
exterior profile. -/
theorem LevelWeylSymbolBounds.neg_remainder
    {S : Set Space} {H K C B : ℝ} {d : ℕ} {p : Space → ℂ} {b : Space → Space → ℂ}
    (hb : LevelWeylSymbolBounds S H K C B d p b) :
    LevelWeylSymbolBounds S H K C B d p (fun x ξ ↦ -b x ξ) := by
  refine ⟨hb.profile_zero, hb.measurable.neg, fun ξ ↦ (hb.smooth ξ).neg, ?_, ?_, ?_⟩
  · intro ξ
    change tsupport (-(fun x ↦ b x ξ)) ⊆ S
    rw [tsupport_neg]
    exact hb.spatial_support ξ
  · intro x ξ hξ
    rw [hb.frequency_support x ξ hξ, neg_zero]
  · intro k hk x ξ
    change ‖iteratedFDeriv ℝ k (-(fun y ↦ b y ξ)) x‖ ≤ _
    rw [iteratedFDeriv_neg_apply, norm_neg]
    exact hb.derivative_bound k hk x ξ

/-- The exterior of the metric complement gives the Fourier data, annulus
bounds, and exterior vanishing required by the complementary source estimate. -/
theorem weightedLevel_complement_source_data_of_symbol_jets
    {S : Set Space} (hS : IsCompact S) {xExterior : Space}
    {K width : ℕ → ℝ} {i d : ℕ} {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    {a c M C Cb E : ℝ} (hd : 4 ≤ 2 * d) (hH : ContDiff ℝ ∞ H)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hHa : 0 < H a) (hH₁ : H a ≤ 1)
    (hc : 0 < c) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c) (hC : 100 * M ≤ 2 * C)
    (hCb : 2 * C < Cb) (hK : 1 ≤ K i) (hw : 0 < width i) (hE : 0 ≤ E)
    (hell : ∀ x z, c * ‖z‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) z)
    (hupp : ∀ x z, levelMetricSq (levelScheduleMetric g a x) z ≤ M ^ 2 * ‖z‖ ^ 2)
    (hext : ∀ x ∉ S, ∀ j k, g j k (a, x) = g j k (a, xExterior)) :
    let p := physicalLevelMetricComplement H g (levelTransitionLo K width i)
      (levelTransitionHi K width i)
    let ext := fun ξ ↦ (p ((a, xExterior), ξ) : ℂ)
    let rem := fun x ξ ↦ (p ((a, x), ξ) : ℂ) - ext ξ
    LevelScaledFrequencyBounds (levelScaledFrequencySet K width c i) (H a) E a d p →
    (∀ k ≤ 2 * d, ∀ x ξ, ‖iteratedFDeriv ℝ k (fun y ↦ (p ((a, y), ξ) : ℂ)) x‖ ≤
      E * H a ^ (-(d : ℤ))) →
    (∀ ξ, ‖ext ξ‖ ≤ 1) ∧
      (∀ ξ, Cb * K i ≤ H a * japaneseBracket ξ → ext ξ = 0) ∧
      LevelMidpointFourierData ext rem ∧
      LevelWeylSymbolBounds S (H a) (K i) (2 * C) (2 * E) d (fun ξ ↦ 1 - ext ξ) rem := by
  intro p ext rem hfreq hspace
  have hp : ContDiff ℝ ∞ p := contDiff_physicalLevelMetricComplement hH hg _ _
  have hpext (x : Space) (hx : x ∉ S) (ξ : Space) : p ((a, x), ξ) = p ((a, xExterior), ξ) := by
    simp only [p, physicalLevelMetricComplement, hext x hx]
  obtain ⟨hf, _⟩ :=
    levelMidpointFourierData_of_levelScaledFrequencyBounds hS hd hHa hH₁ hE hp hfreq xExterior hpext
  have hW := levelWeylSymbolBounds_physicalLevelMetricComplement (i := i) (width := width)
    hS.isClosed hH hg hHa hH₁ hc hM hcM hC hK hw hE hell hupp hext hspace
  obtain ⟨_, hhigh⟩ := physicalLevelMetricComplement_level_plateaus
    (i := i) (width := width) hHa hH₁ hc hM hcM hC hK hw hell hupp
  refine ⟨?_, ?_, hf, ?_⟩
  · intro ξ
    rw [Complex.norm_real]
    change |1 - Real.smoothTransition _| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
    exact sub_le_self _ (Real.smoothTransition.nonneg _)
  · intro ξ hξ
    have hCK : (2 * C / 2) * K i < Cb * K i :=
      mul_lt_mul_of_pos_right (by linarith only [hC, hM, hCb]) (zero_lt_one.trans_le hK)
    exact Complex.ofReal_eq_zero.mpr (hhigh xExterior ξ (hCK.trans_le hξ))
  · simpa only [neg_neg] using hW.neg_remainder

/-- The source uses the undifferentiated cutoff at each observation time.
Freezing the scale at that time gives the same slice and makes these stage
seminorm constants independent of the time evolution of the scale. -/
theorem exists_stage_levelGrowing_source_symbol_bounds
    {K width Djet : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hK : ∀ i, 0 < K i) (hw : ∀ i, 0 < width i) (hDjet : ∀ n, 1 ≤ Djet n) :
    ∃ E : ℕ → ℝ, (∀ n, 0 ≤ E n) ∧
      ∀ (n : ℕ) (g : Fin 3 → Fin 3 → ST → ℝ) (_hg : ∀ i j, ContDiff ℝ ∞ (g i j))
        (H : ℝ → ℝ) (a : ℝ), 0 < H a → H a ≤ 1 →
        let B := levelScheduleMetric g
        let b := fun x (j : Fin 3) ↦ iteratedDeriv (j : ℕ) (fun t ↦ B t x) a
        (∀ x, ContDiff ℝ 2 (fun t ↦ B t x)) →
        (∀ x z, c * ‖z‖ ^ 2 ≤ levelMetricSq (B a x) z) →
        ContDiff ℝ ∞ b →
        (∀ k ≤ 2 * (n + 11), ∀ x,
          ‖iteratedFDeriv ℝ k b x‖ ≤ Djet n ^ k * Djet n / Real.sqrt (H a) ^ k) →
        ∀ i ≤ n,
          let p := physicalLevelMetricComplement H g (levelTransitionLo K width i)
            (levelTransitionHi K width i)
          LevelScaledFrequencyBounds (levelScaledFrequencySet K width c i) (H a) (E n) a
            (n + 11) p ∧
          ∀ k ≤ 2 * (n + 11), ∀ x ξ,
            ‖iteratedFDeriv ℝ k (fun y ↦ (p ((a, y), ξ) : ℂ)) x‖ ≤
              E n * H a ^ (-(↑(n + 11) : ℤ)) := by
  let lo := levelTransitionLo K width
  let hi := levelTransitionHi K width
  have hlo (i : ℕ) : 0 ≤ lo i :=
    (half_pos (hK i)).le.trans (levelTransition_bounds (hK i) (hw i)).1.le
  have hhi (i : ℕ) : lo i < hi i :=
    let bounds := levelTransition_bounds (hK i) (hw i)
    bounds.2.1.trans bounds.2.2.1
  let R := fun i ↦ hi i / Real.sqrt c
  have hR (i : ℕ) : 0 ≤ R i := div_nonneg ((hlo i).trans (hhi i).le) (Real.sqrt_nonneg _)
  have hRad (i : ℕ) : hi i ^ 2 ≤ c * R i ^ 2 := by
    dsimp only [R]
    rw [div_pow, Real.sq_sqrt hc.le, mul_div_cancel₀ _ hc.ne']
  choose J hJ hjet using fun (n i : ℕ) ↦ exists_physical_level_schedule_jet_bounds
    (hlo i) (hhi i) hc (hR i) (hRad i) (hDjet n) 0 (n + 11)
  let E (n : ℕ) := ∑ i ∈ Finset.range (n + 1), J n i
  refine ⟨E, fun n ↦ Finset.sum_nonneg fun i _ ↦ hJ n i, ?_⟩
  intro n g hg H a hHa hH₁ B b htime hell hb hmetric i hi' p
  have hH₀ : sourceScheduleScale (H a) 0 a = H a := by
    simp only [sourceScheduleScale, neg_zero, zero_mul, Real.exp_zero, mul_one]
  have hH₀₁ : sourceScheduleScale (H a) 0 a ≤ 1 := by rw [hH₀]; exact hH₁
  obtain ⟨hf, hs⟩ := hjet n i g hg (H a) a hHa hH₀₁
    htime hell hb (by simpa only [hH₀] using hmetric) false
  simp only [scheduleSymbolJet, Bool.false_eq_true, ite_false, hH₀] at hf hs
  have hslice (x ξ : Space) :
      physicalLevelMetricComplement (sourceScheduleScale (H a) 0) g (lo i) (hi i) ((a, x), ξ) =
        p ((a, x), ξ) := by
    simp only [p, lo, hi, physicalLevelMetricComplement, hH₀]
  have hJE : J n i ≤ E n :=
    Finset.single_le_sum (fun k _ ↦ hJ n k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi'))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x
    simpa only [hslice, levelScaledFrequencySet, R, hi] using hf.support x
  · intro k hk x ξ
    exact (by simpa only [hslice] using hf.jet k hk x ξ :
      ‖iteratedFDeriv ℝ k (fun η ↦ (p ((a, x), (H a)⁻¹ • η) : ℂ)) ξ‖ ≤ J n i).trans hJE
  · intro k hk x ξ
    apply le_trans _ (mul_le_mul_of_nonneg_right hJE (zpow_nonneg hHa.le _))
    simpa only [hslice] using hs k hk x ξ

private theorem le_of_mem_levelSource_neighbors {i j : ℕ}
    (hi : i ∈ ({j - 1, j} : Finset ℕ)) : i ≤ j := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact Nat.sub_le _ _
  · exact le_rfl

/-- Metric jet bounds and an exterior reference point yield the adjacent
symbol data on every stage. The same stage constants work for any smooth
scale whose value at the observation time lies in `(0, 1]`. -/
theorem exists_stage_weightedLevel_growing_source_data
    {S : Set Space} (hS : IsCompact S) {K width Djet : ℕ → ℝ} {c M C Cb : ℝ}
    (hc : 0 < c) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c)
    (hC : 100 * M ≤ 2 * C) (hCb : 2 * C < Cb)
    (hK : ∀ i, 1 ≤ K i) (hw : ∀ i, 0 < width i) (hDjet : ∀ n, 1 ≤ Djet n) :
    ∃ E : ℕ → ℝ, (∀ n, 0 ≤ E n) ∧
      ∀ (n : ℕ) (g : Fin 3 → Fin 3 → ST → ℝ) (_hg : ∀ i j, ContDiff ℝ ∞ (g i j))
        (H : ℝ → ℝ), ContDiff ℝ ∞ H → ∀ (a : ℝ), 0 < H a → H a ≤ 1 →
        ∀ xExterior : Space,
        let B := levelScheduleMetric g
        let b := fun x (j : Fin 3) ↦ iteratedDeriv (j : ℕ) (fun t ↦ B t x) a
        (∀ x, ContDiff ℝ 2 (fun t ↦ B t x)) →
        (∀ x z, c * ‖z‖ ^ 2 ≤ levelMetricSq (B a x) z) →
        (∀ x z, levelMetricSq (B a x) z ≤ M ^ 2 * ‖z‖ ^ 2) →
        (∀ x ∉ S, ∀ i k, g i k (a, x) = g i k (a, xExterior)) →
        ContDiff ℝ ∞ b →
        (∀ k ≤ 2 * (n + 11), ∀ x,
          ‖iteratedFDeriv ℝ k b x‖ ≤ Djet n ^ k * Djet n / Real.sqrt (H a) ^ k) →
        ∀ j ≤ n, ∃ (ext : ℕ → Space → ℂ) (Mext : ℕ → ℝ),
          ∀ i ∈ ({j - 1, j} : Finset ℕ),
            (∀ ξ, ‖ext i ξ‖ ≤ Mext i) ∧
            (∀ ξ, Cb * K i ≤ H a * japaneseBracket ξ → ext i ξ = 0) ∧
            let p := physicalLevelMetricComplement H g (levelTransitionLo K width i)
              (levelTransitionHi K width i)
            let rem := fun x ξ ↦ (p ((a, x), ξ) : ℂ) - ext i ξ
            LevelMidpointFourierData (ext i) rem ∧
            LevelWeylSymbolBounds S (H a) (K i) (2 * C) (2 * E n) (n + 11)
              (fun ξ ↦ 1 - ext i ξ) rem ∧
            LevelScaledFrequencyBounds (levelScaledFrequencySet K width c i)
              (H a) (E n) a (n + 11) p := by
  obtain ⟨E, hE, hjet⟩ := exists_stage_levelGrowing_source_symbol_bounds
    hc (fun i ↦ zero_lt_one.trans_le (hK i)) hw hDjet
  refine ⟨E, hE, ?_⟩
  intro n g hg H hH a hHa hH₁ xExterior B b htime hell hupp hext hb hmetric j hj
  refine ⟨fun i ξ ↦ (physicalLevelMetricComplement H g (levelTransitionLo K width i)
    (levelTransitionHi K width i) ((a, xExterior), ξ) : ℂ), fun _ ↦ 1, ?_⟩
  intro i hi
  obtain ⟨hf, hs⟩ :=
    hjet n g hg H a hHa hH₁ htime hell hb hmetric i ((le_of_mem_levelSource_neighbors hi).trans hj)
  obtain ⟨hMext, hzero, hFourier, hWeyl⟩ := weightedLevel_complement_source_data_of_symbol_jets
    hS (by omega) hH hg hHa hH₁ hc hM hcM hC hCb (hK i) (hw i) (hE n) hell hupp hext hf hs
  exact ⟨hMext, hzero, hFourier, hWeyl, hf⟩

private theorem compact_ofReal {u : ST → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (fun z ↦ (u z : ℂ)) :=
  hu.mono fun _ hx hz ↦ hx (Complex.ofReal_eq_zero.mpr hz)

private theorem smooth_ofReal {u : ST → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun z ↦ (u z : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hu

private theorem memLp_compactFourier {u : ST → ℝ} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) (a₀ : ℝ) :
    MemLp (weightedLevelTestFourier u) 2 (sourceTailMeasure a₀) := by
  have h := memLp_weighted_spatial_fourier_wave (smooth_ofReal hu) (compact_ofReal huc)
    a₀ (w := fun _ ↦ 1) measurable_const continuousOn_const (j := 0) (by norm_num)
  have hm : backwardSourceMeasure a₀ = sourceTailMeasure a₀ := by
    rw [backwardSourceMeasure, sourceTailMeasure, Measure.volume_eq_prod,
      Measure.restrict_prod_eq_prod_univ]
  change MemLp (fun q : ST ↦ 𝓕 (fun x : Space ↦ (u (q.1, x) : ℂ)) q.2) 2 (sourceTailMeasure a₀)
  simpa only [hm, zpow_zero, mul_one, one_smul] using h

private theorem memLp_slice_ae {Y : ST → ℂ} {μ : Measure ℝ} [SFinite μ]
    (hY : MemLp Y 2 (μ.prod volume)) :
    ∀ᵐ a ∂μ, MemLp (fun ξ ↦ Y (a, ξ)) 2 volume := by
  filter_upwards [hY.aestronglyMeasurable.prodMk_left,
    (hY.integrable_norm_pow two_ne_zero).prod_right_ae] with a hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).2 hi

private theorem lpNorm_tail_le_of_slice_le {p Y : ST → ℂ} {a₀ L : ℝ}
    (hL : 0 ≤ L) (hp : MemLp p 2 (sourceTailMeasure a₀))
    (hY : MemLp Y 2 (sourceTailMeasure a₀))
    (hle : ∀ᵐ a ∂volume.restrict (Ioi a₀),
      norm₂ (fun ξ ↦ p (a, ξ)) ≤ L * norm₂ (fun ξ ↦ Y (a, ξ))) :
    lpNorm p 2 (sourceTailMeasure a₀) ≤ L * lpNorm Y 2 (sourceTailMeasure a₀) := by
  obtain ⟨hpi, hpEq⟩ := integrable_lpNorm_two_sq_and_integral_eq hp
  obtain ⟨hYi, hYEq⟩ := integrable_lpNorm_two_sq_and_integral_eq hY
  have hsq := integral_mono_ae hpi (hYi.const_mul (L ^ 2))
    (hle.mono fun a ha ↦ by
      dsimp only
      rw [← mul_pow]
      exact pow_le_pow_left₀ lpNorm_nonneg ha 2)
  rw [integral_const_mul, hpEq, hYEq] at hsq
  change ‖hp.toLp p‖ ^ 2 ≤ L ^ 2 * ‖hY.toLp Y‖ ^ 2 at hsq
  rw [Lp.norm_toLp, Lp.norm_toLp, toReal_eLpNorm, toReal_eLpNorm, ← mul_pow] at hsq
  exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (mul_nonneg hL lpNorm_nonneg) hsq

private theorem contDiff_scheduleScale (h δ : ℝ) :
    ContDiff ℝ ∞ (sourceScheduleScale h δ) :=
  contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

/-- On one schedule with cutoff-dependent frequency supports, the full forcing of every compact level test,
including levels zero and one, is controlled by the inverse-weighted source.
The scale thresholds are selected from the symbol seminorm budgets before
the start times are chosen. At stage `n`, only the scaled supports through
cutoff `n` enter the complementary estimate. The norm inequality holds on
the entire source tail for every cutoff difference. -/
theorem exists_weightedLevel_full_source_bound_growing
    {S : Set Space} (hS : IsCompact S)
    {K width : ℕ → ℝ} {r c D C Cb ε : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hD : 0 ≤ D) (hK : ∀ i, 0 < K i)
    (hKm : Monotone K) (hwidth : ∀ i, 0 < width i) (hC : 1 ≤ C)
    (hCb : 2 * C < Cb) (hε : 0 < ε) (Bnd Err : ℕ → ℝ)
    (hBnd : ∀ n, 0 ≤ Bnd n) (hErr : ∀ n, 0 ≤ Err n) :
    ∃ L : ℕ → ℝ, (∀ j, 0 ≤ L j) ∧
      ∃ η : ℕ → ℝ, (∀ n, 0 < η n ∧ η n ≤ 1) ∧
      ∃ hMax : ℝ, 0 < hMax ∧
      ∀ {h δ γ : ℝ}, 0 < h → h ≤ hMax → 0 < δ → |δ| ≤ D →
      ∀ (Drec Cost τ extra : ℕ → ℝ), (∀ i, 1 ≤ Cost i) → (∀ i, 0 < τ i) →
      ∃ A t : ℕ → ℝ, ∃ hstart : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop,
        (∀ i, 0 < t i) ∧ (∀ i, 4 < A i) ∧ StrictMono A ∧
        (∀ i, A i + t i + 10 < A (i + 1) / 2) ∧
        (∀ i, extra i < A i / 2 ∧ levelEstimateStart A i < A i - Real.sqrt (A i)) ∧
        (∀ i, max (K i ^ 16) ((levelReconstructionSum Drec (i + 1)) ^ 2) <
          levelDelayLog h δ (A i / 2)) ∧
        (∀ i, Cost i * Real.sqrt (levelDelayLog h δ (A i)) / A i < (10 ^ 6 : ℝ)⁻¹) ∧
        (∀ i a, levelEstimateStart A i ≤ a →
          sourceScheduleScale h δ a < η (i + 1) ∧
          |deriv (deriv (smoothLevel γ (δ / 32) A t (i + 1))) a| < τ i) ∧
        ∀ {a₀ R : ℝ} {x₀ : Space} {T : Set ℝ}, 0 ≤ a₀ → IsCompact T →
        ∀ (B : Fin 3 → ST → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ) (V : ST → ℝ),
        (∀ i, ContDiff ℝ ∞ (B i)) → (∀ i k, ContDiff ℝ ∞ (g i k)) →
        ContDiff ℝ ∞ V →
        (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k) →
        (∀ a i k x, |g i k (a, x)| ≤ D) →
        (∀ a i k x, |deriv (fun b ↦ g i k (b, x)) a| ≤ D) →
        let H := sourceScheduleScale h δ
        let lo := levelTransitionLo K width
        let hi := levelTransitionHi K width
        let N := fun a ↦ (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hstart a).card
        (∀ a ≥ a₀, ∀ j ≤ N a, ∃ (ext : ℕ → Space → ℂ) (M : ℕ → ℝ),
          ∀ i ∈ ({j - 1, j} : Finset ℕ),
            (∀ ξ, ‖ext i ξ‖ ≤ M i) ∧
            (∀ ξ, Cb * K i ≤ H a * japaneseBracket ξ → ext i ξ = 0) ∧
            let p := physicalLevelMetricComplement H g (lo i) (hi i)
            let b := fun x ξ ↦ (p ((a, x), ξ) : ℂ) - ext i ξ
            LevelMidpointFourierData (ext i) b ∧
            LevelWeylSymbolBounds S (H a) (K i) (2 * C) (Bnd (N a)) (N a + 11)
              (fun ξ ↦ 1 - ext i ξ) b ∧
            LevelScaledFrequencyBounds (levelScaledFrequencySet K width c i)
              (H a) (Err (N a)) a (N a + 11) p) →
        ∀ (b : ℝ) (w : weightedLevelCompactTests (T ×ˢ Metric.closedBall x₀ R)) (j : ℕ),
        let u := physicalLevelOperator B g V b w
        let Y := fun z ↦ (weightedLevelFrequencyWeight hstart t K γ h δ Cb z)⁻¹ •
          weightedLevelTestFourier u z
        let p := weightedLevelTestFourier (physicalLevelWeightedTest
          (smoothLevel γ (δ / 32) A t j) (physicalLevelCutoffDifference r H g lo hi A j u))
        MemLp Y 2 (sourceTailMeasure a₀) ∧ MemLp p 2 (sourceTailMeasure a₀) ∧
          lpNorm p 2 (sourceTailMeasure a₀) ≤ (L j + ε) * lpNorm Y 2 (sourceTailMeasure a₀) := by
  have hlo (i : ℕ) : 0 ≤ levelTransitionLo K width i :=
    (half_pos (hK i)).le.trans (levelTransition_bounds (hK i) (hwidth i)).1.le
  have hhi (i : ℕ) : levelTransitionLo K width i < levelTransitionHi K width i :=
    (levelTransition_bounds (hK i) (hwidth i)).2.1.trans
      (levelTransition_bounds (hK i) (hwidth i)).2.2.1
  obtain ⟨L, hL, hrestrict⟩ := exists_weightedLevel_restricted_source_slice_bound hlo hhi hc hD
  choose Cmain Cerr hCmain hCerr hcomp using fun n : ℕ ↦
    exists_weightedLevel_complement_source_slice_bound (n := n) hS
      (isCompact_levelStageFrequencySet K width c n) hr hlo hhi hc hD hK hKm hC hCb
  let budget (n : ℕ) := ∑ j ∈ Finset.range (n + 1), (Cmain n j * Bnd n + Cerr n j * Err n)
  have hterm (n j : ℕ) : 0 ≤ Cmain n j * Bnd n + Cerr n j * Err n :=
    add_nonneg (mul_nonneg (hCmain n j) (hBnd n)) (mul_nonneg (hCerr n j) (hErr n))
  have hbudget (n : ℕ) : 0 ≤ budget n := Finset.sum_nonneg fun j _ ↦ hterm n j
  let η (n : ℕ) := min 1 (ε / (1 + budget n))
  have hden (n : ℕ) : 0 < 1 + budget n := add_pos_of_pos_of_nonneg zero_lt_one (hbudget n)
  have hη (n : ℕ) : 0 < η n := lt_min zero_lt_one (div_pos hε (hden n))
  refine ⟨L, hL, η, fun n ↦ ⟨hη n, min_le_left _ _⟩, min (Real.exp (-1)) (η 0), lt_min (Real.exp_pos _) (hη 0), ?_⟩
  intro h δ γ hh hhMax hδ hδD Drec Cost τ extra hCost hτ
  obtain ⟨t, A, ht, hA, hAmono, hstart, hgap, hextra, hlog, hcost, _, hdelay⟩ :=
    exists_levelEstimate_delays K Drec Cost (fun i ↦ η (i + 1)) τ extra
      (γ := γ) hh hδ hCost (fun i ↦ hη (i + 1)) hτ
  refine ⟨A, t, hstart, ht, hA, hAmono, hgap, hextra, fun i ↦
    (le_max_left _ _).trans_lt (hlog i), hcost, hdelay, ?_⟩
  intro a₀ R x₀ T ha₀ hT B g V hB hg hV hEll hg₀ hg₁ H lo hi N hData b w j u Y p
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hAp (i : ℕ) : 0 < A i := (by norm_num : (0 : ℝ) < 4).trans (hA i)
  have hh₁ : h ≤ 1 := hhMax.trans ((min_le_left _ _).trans
    (Real.exp_le_one_iff.mpr (by norm_num)))
  have horder := monotone_smoothStageStart ht
    (fun i ↦ (hgap i).le.trans ((levelEstimateStart_mem_Ioo (hA (i + 1))).1.le.trans
      (levelEstimateStart_mem_Ioo (hA (i + 1))).2.le))
  obtain ⟨hu, hus⟩ := physicalLevelOperator_test hB hg hV b w.property.1
  have huc := w.property.2.1.of_isClosed_subset (isClosed_tsupport _) hus
  have hus' := hus.trans w.property.2.2
  let F := smoothLevel γ (δ / 32) A t j
  let k := physicalLevelCutoffDifference r H g lo hi A j u
  obtain ⟨hk, hkc, _⟩ := physicalLevelCutoffDifference_test hr hT
    (contDiff_scheduleScale h δ) hHp hg hc hEll hlo hhi hu huc hus' j
  have hp : MemLp p 2 (sourceTailMeasure a₀) :=
    memLp_compactFourier ((contDiff_smoothLevel γ (δ / 32) A t j).neg.exp.comp
      contDiff_fst |>.mul hk)
      (hkc.of_isClosed_subset (isClosed_tsupport _) (tsupport_mul_subset_right)) a₀
  have hY : MemLp Y 2 (sourceTailMeasure a₀) := by
    have hm := physical_level_adjoint_memLp (γ := γ) (h := h) (s := Cb) (K := K)
      hstart ht (fun i ↦ (hAp i).le) hδ.le ha₀ hB hg hV b w
    rw [physicalLevelAdjoint_apply] at hm
    exact hm
  refine ⟨hY, hp, lpNorm_tail_le_of_slice_le (add_nonneg (hL j) hε.le) hp hY ?_⟩
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi,
    memLp_slice_ae (μ := volume.restrict (Ioi a₀)) hY] with a ha hYa
  have haa : a₀ ≤ a := (show a₀ < a from ha).le
  have haPos := ha₀.trans haa
  have hHa : H a ≤ h :=
    mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hδ.le) haPos))
  have hsmall : H a ≤ Real.exp (-1) := hHa.trans (hhMax.trans (min_le_left _ _))
  have hnRange : sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hstart a =
      Finset.range (N a) := sourceActiveLevels_eq_range hstart horder a
  by_cases hj : j ≤ N a
  · have hηa : H a ≤ η (N a) := by
      generalize hn : N a = n at hnRange ⊢
      cases n with
      | zero => exact hHa.trans (hhMax.trans (min_le_right _ _))
      | succ i =>
        have hiMem : i ∈ sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hstart a := by
          rw [hnRange]
          exact Finset.mem_range.mpr (Nat.lt_succ_self i)
        exact (hdelay i a ((hextra i).2.le.trans (mem_sourceActiveLevels.mp hiMem))).1.le
    let U := fun ξ ↦ weightedLevelTestFourier u (a, ξ)
    let W := fun ξ ↦ weightedLevelFrequencyWeight hstart t K γ h δ Cb (a, ξ)
    have hUm : Measurable U :=
      (measurable_backwardWaveSpatialFourier (smooth_ofReal hu) (compact_ofReal huc)).comp
        (measurable_const.prodMk measurable_id)
    obtain ⟨ext, M, hd⟩ := hData a haa j hj
    have hinc (i : ℕ) (_ : i ∈ sourceActiveLevels
        (fun i ↦ A i - Real.sqrt (A i)) hstart a) :
        smoothStageIncrement A t δ i a ≤ Real.log (H a)⁻¹ / 32 :=
      (smoothStageIncrement_bounds (ht i) (hAp i).le hh hh₁ hδ.le haPos).2.2
    obtain ⟨hR, hTR, hRn⟩ :=
      hrestrict hstart ht K γ h δ Cb r g hh hδD hg hEll a (hg₀ a) (hg₁ a) j hYa
    obtain ⟨hP, hTP, hPn⟩ :=
      hcomp (N a) hstart hAmono.monotone hAp ht hh hδ.le hδD γ g hg hEll a (hg₀ a)
        (hg₁ a) hsmall rfl hinc j (hBnd _) (hErr _) ext M
        (fun i hi ↦ (hd i hi).1) (fun i hi ↦ (hd i hi).2.1)
        (fun i hiMem ↦ by
          obtain ⟨hFourier, hWeyl, hFreq⟩ := (hd i hiMem).2.2
          exact ⟨hFourier, hWeyl, hFreq.mono_support
            (levelScaledFrequencySet_subset_levelStageFrequencySet
              (le_trans (le_of_mem_levelSource_neighbors hiMem) hj))⟩) hUm hYa
    obtain ⟨_, _, hTU, hsum⟩ :=
      weightedLevel_source_slice_sum_bound hlo hhi hc hD A r h δ g hh hδD hg hEll a
        (hg₀ a) (hg₁ a) j W (F a) U hR hP
    have hcoeff : (Cmain (N a) j * Bnd (N a) + Cerr (N a) j * Err (N a)) * H a ^ 3 ≤ ε := by
      have h₁ : H a ≤ 1 := hηa.trans (min_le_left _ _)
      have hpow : H a ^ 3 ≤ H a := by
        calc
          H a ^ 3 = H a ^ 2 * H a := by ring
          _ ≤ 1 ^ 2 * H a := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (hHp a).le h₁ 2) (hHp a).le
          _ = H a := by simp
      have hsingle : Cmain (N a) j * Bnd (N a) + Cerr (N a) j * Err (N a) ≤ budget (N a) :=
        Finset.single_le_sum (fun i _ ↦ hterm (N a) i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      calc
        _ ≤ (1 + budget (N a)) * H a := mul_le_mul
          (hsingle.trans (le_add_of_nonneg_left zero_le_one)) hpow (pow_nonneg (hHp a).le _) (hden _).le
        _ ≤ (1 + budget (N a)) * (ε / (1 + budget (N a))) :=
          mul_le_mul_of_nonneg_left (hηa.trans (min_le_right _ _)) (hden _).le
        _ = ε := mul_div_cancel₀ ε (hden (N a)).ne'
    have hU : MemLp U 2 volume :=
      levelRestrictedSourceSlice_add_complement W (F a) U ▸ hR.add hP
    rw [physicalLevelWeightedSource_slice_norm r H F g A lo hi j a hu huc hk hkc hU hTU]
    exact hsum.trans ((add_le_add hRn (hPn.trans (mul_le_mul_of_nonneg_right
      hcoeff lpNorm_nonneg))).trans_eq (add_mul _ _ _).symm)
  · have hj' : N a < j := lt_of_not_ge hj
    cases j with
    | zero => exact (Nat.not_lt_zero _ hj').elim
    | succ i =>
      have hiInactive : i ∉ sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hstart a := by
        rw [hnRange, Finset.mem_range]
        exact Nat.not_lt.mpr (Nat.le_of_lt_succ hj')
      have hz : ∀ x : Space, physicalLevelWeightedTest F k (a, x) = 0 := by
        intro x
        by_contra h
        have hz := tsupport_physicalLevelWeightedTest_cutoffDifference_late r H F g lo hi A
          i u (hAp i) (hAp (i + 1)) (horder (Nat.le_succ i))
          (subset_tsupport _ h)
        exact hiInactive (mem_sourceActiveLevels.mpr hz)
      have hzero : (fun ξ ↦ p (a, ξ)) = 0 := by
        have hfield : (fun x : Space ↦ (physicalLevelWeightedTest F k (a, x) : ℂ)) = 0 :=
          funext fun x ↦ Complex.ofReal_eq_zero.mpr (hz x)
        change 𝓕 (fun x : Space ↦ (physicalLevelWeightedTest F k (a, x) : ℂ)) = 0
        rw [hfield]
        funext ξ
        simp only [Real.fourier_eq, Pi.zero_apply, smul_zero, integral_zero]
      rw [hzero, lpNorm_zero]
      exact mul_nonneg (add_nonneg (hL _) hε.le) lpNorm_nonneg

end NLW
