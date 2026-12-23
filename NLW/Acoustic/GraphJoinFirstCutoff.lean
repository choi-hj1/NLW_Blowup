module

public import NLW.Acoustic.GraphJoinReconstructionOrder
public import NLW.Scalar.OscillatorCycleThresholds

public import NLW.Scalar.LevelGrowingFullSource
public import NLW.Scalar.LevelCommonRadiusRamp

import NLW.Acoustic.GraphJoinScheduledInverse
import NLW.Scalar.LevelCutoffConsistency
import NLW.Scalar.BackwardWaveOutput
import NLW.Scalar.WeightedFourierPhysical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Initial scale for the first physical graph-join cutoff -/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff FourierTransform Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "κ" => (2 * Real.pi)

/-- The first reconstruction bound at the graph-join shift uses the common
physical basic constant and the restricted force bound plus one. -/
theorem graphJoin_levelTestReconstructionConstant_zero_le
    {basic Cbasic restricted force δ : ℝ} {large : ℕ → ℝ}
    (hδ : 0 ≤ δ) (hbasic : 0 ≤ basic) (hbasic' : basic ≤ Cbasic)
    (hforce : 0 ≤ force) (hforce' : force ≤ restricted + 1) :
    levelTestReconstructionConstant (levelTestCoercivityConstant basic large (100 * δ) δ 0)
      force ≤ max 1 (3 * (1 + 100 * δ) * Cbasic * (restricted + 1)) := by
  calc
    _ ≤ levelTestReconstructionConstant ((1 + |100 * δ|) * Cbasic) (restricted + 1) :=
      levelTestReconstructionConstant_zero_le hbasic hbasic' hforce hforce'
    _ = _ := by
      rw [levelTestReconstructionConstant, abs_of_nonneg (mul_nonneg (by norm_num) hδ)]
      congr 1
      ring

/-- The exact initial logarithmic requirement propagates to every sequence
whose first reconstruction coefficient lies below the chosen bound. -/
theorem graphJoin_levelReconstructionSum_zero_sq_le_log
    {D : ℕ → ℝ} {C h δ : ℝ} (hh : 0 < h) (hD : 0 ≤ D 0)
    (hD' : D 0 ≤ C) (hlog : (4 * C) ^ 4 ≤ Real.log (1 / h)) :
    (levelReconstructionSum D 0) ^ 2 ≤ levelDelayLog h δ 0 := by
  apply (levelReconstructionSum_zero_sq_le hD hD').trans
  rw [levelReconstructionSum_zero_sq, levelReconstructionWeight, levelDelayLog_eq hh,
    mul_zero, zero_add, inv_div, ← one_div h]
  convert hlog using 2 <;> norm_num
  ring

/-- The initial scale can satisfy the trial and physical coercivity caps
as well as the first reconstruction logarithm. -/
theorem exists_graphJoin_firstCutoff_scale
    {hTrial hBasic δ t₀ bScale : ℝ} (hTrial₀ : 0 < hTrial)
    (hBasic₀ : 0 < hBasic) (hδ : 0 < δ) (hbScale : 0 < bScale) (C : ℝ) :
    ∃ h, 0 < h ∧ h < hTrial ∧ h < hBasic ∧ h ≤ Real.exp (-1) ∧
      sourceScheduleScale h δ t₀ ≤ min 1 bScale ∧
      (4 * C) ^ 4 ≤ Real.log (1 / h) ∧ ∀ s > t₀, sourceScheduleScale h δ s ≤ 1 := by
  have hcap : 0 < min (min hTrial hBasic)
      (min (Real.exp (-1)) (min 1 bScale * Real.exp (δ * t₀))) :=
    lt_min (lt_min hTrial₀ hBasic₀)
      (lt_min (Real.exp_pos _) (mul_pos (lt_min zero_lt_one hbScale) (Real.exp_pos _)))
  obtain ⟨h, hh, hlt, _, hlog⟩ := exists_level_delay_initial_scale (fun _ ↦ C) δ hcap
  have hsmall : sourceScheduleScale h δ t₀ ≤ min 1 bScale := by
    rw [sourceScheduleScale, show -δ * t₀ = -(δ * t₀) by ring, Real.exp_neg]
    exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr
      (hlt.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hlog' : (4 * C) ^ 4 ≤ Real.log (1 / h) := by
    rw [levelReconstructionSum_zero_sq, levelReconstructionWeight, levelDelayLog_eq hh,
      mul_zero, zero_add, inv_div, ← one_div h] at hlog
    convert hlog using 2 <;> norm_num
    ring
  refine ⟨h, hh, hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
    hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _)),
    hlt.le.trans ((min_le_right _ _).trans (min_le_left _ _)), hsmall, hlog', ?_⟩
  intro s hs
  refine le_trans ?_ (hsmall.trans (min_le_left _ _))
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs.le (neg_nonpos.mpr hδ.le))) hh.le

/-- A single frequency factor controls both the cycle annulus and the
complementary-source separation for every metric in the bounded family. -/
theorem exists_graphJoin_firstCutoff_threshold_factor {c D M : ℝ}
    (hc : 0 < c) (hD : 0 ≤ D) :
    ∃ Cb : ℝ, 10 ≤ Cb ∧ 6 * M < Cb ∧
      ∀ {g : Fin 3 → Fin 3 → ST → ℝ} {a H : ℝ} {x ξ : Space}
        {K width : ℕ → ℝ} {i : ℕ},
        H ∈ Icc (0 : ℝ) 1 → 1 ≤ K i → 0 < width i →
        (∀ z : Space, c * ‖z‖ ^ 2 ≤ ∑ j, ∑ k, g j k (a, x) * z j * z k) →
        (∀ j k, |g j k (a, x)| ≤ D) →
        let k := Real.sqrt (levelMetricSq (levelScheduleMetric g a x) (H • ξ))
        k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i) →
        H * japaneseBracket ξ ∈ Ioo (10 * K i / Cb) (Cb * K i / 10) := by
  let Cb := max 10 (max (6 * M + 1) (max (10 * (1 + 2 / Real.sqrt c)) (20 * Real.sqrt (9 * D))))
  have hCb : 10 ≤ Cb := le_max_left _ _
  have hsep : 6 * M < Cb :=
    (lt_add_one _).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have hl : 10 * (1 + 2 / Real.sqrt c) ≤ Cb :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hu : 20 * Real.sqrt (9 * D) ≤ Cb :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨Cb, hCb, hsep, ?_⟩
  intro g a H x ξ K width i hH hK hw hell hentry k hk
  have hell' (z : Fin 3 → ℝ) :
      c * (∑ j, z j ^ 2) ≤ ∑ j, ∑ k, g j k (a, x) * (z j * z k) := by
    simpa only [EuclideanSpace.real_norm_sq_eq, mul_assoc]
      using hell (WithLp.toLp 2 z)
  obtain ⟨hlo, hhi⟩ := levelScheduleMetric_magnitude_bounds hH.1 hc hD hell' hentry ξ
  exact (levelTransition_mem_annulus_of_metric_bounds hK hw hH.1 hH.2 hc hCb hl hu hlo hhi hk).2

local notation "norm₂" f:arg => lpNorm f 2 (volume : Measure Space)

private theorem memLp_compact_fourier {u : ST → ℝ} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) (a₀ : ℝ) :
    MemLp (weightedLevelTestFourier u) 2 (sourceTailMeasure a₀) := by
  have h := memLp_weighted_spatial_fourier_wave (show ContDiff ℝ ∞ (fun z ↦ (u z : ℂ)) from Complex.ofRealCLM.contDiff.comp hu)
    (huc.comp_left Complex.ofReal_zero) a₀ (w := fun _ ↦ 1) measurable_const continuousOn_const
    (j := 0) (by norm_num)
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

private theorem le_of_mem_source_neighbors {i j : ℕ}
    (hi : i ∈ ({j - 1, j} : Finset ℕ)) : i ≤ j := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact Nat.sub_le _ _
  · exact le_rfl

private theorem fourier_weighted_test (F : ℝ → ℝ) (w : ST → ℝ) (z : ST) :
    weightedLevelTestFourier (physicalLevelWeightedTest F w) z =
      Real.exp (-F z.1) • weightedLevelTestFourier w z := by
  simp only [weightedLevelTestFourier, physicalLevelWeightedTest, Real.fourier_eq,
    Complex.ofReal_mul, ← Complex.real_smul, smul_comm _ (Real.exp (-F z.1)), integral_smul]

private theorem source_complement_plateaus
    {K width : ℕ → ℝ} {i : ℕ} {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    {a c M : ℝ} (hH : 0 < H a) (hH₁ : H a ≤ 1) (hc : 0 < c)
    (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c) (hK : 1 ≤ K i) (hw : 0 < width i)
    (hell : ∀ x z, c * ‖z‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) z)
    (hupp : ∀ x z, levelMetricSq (levelScheduleMetric g a x) z ≤ M ^ 2 * ‖z‖ ^ 2) :
    let p := physicalLevelMetricComplement H g (levelTransitionLo K width i)
      (levelTransitionHi K width i)
    (∀ x ξ, H a * japaneseBracket ξ < K i / (3 * M) → p ((a, x), ξ) = 1) ∧
      (∀ x ξ, 3 * M * K i < H a * japaneseBracket ξ → p ((a, x), ξ) = 0) := by
  intro p
  let lo := levelTransitionLo K width i
  let hi := levelTransitionHi K width i
  have hKp := zero_lt_one.trans_le hK
  have hMp := zero_lt_one.trans_le hM
  obtain ⟨hloK, hKmid, hmidhi, hhiK, _⟩ := levelTransition_bounds hKp hw
  have hlo : 0 ≤ lo := (half_pos hKp).le.trans hloK.le
  have hhi : lo < hi := hKmid.trans hmidhi
  have hquad (x ξ : Space) :
      H a ^ 2 * (∑ j, ∑ k, g j k (a, x) * ξ j * ξ k) =
        levelMetricSq (levelScheduleMetric g a x) (H a • ξ) := by
    simp only [levelScheduleMetric_sq, Finset.mul_sum, PiLp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  constructor
  · intro x ξ hξ
    have hn : ‖H a • ξ‖ ≤ H a * japaneseBracket ξ := by
      rw [norm_smul, Real.norm_of_nonneg hH.le]
      exact mul_le_mul_of_nonneg_left (norm_le_japaneseBracket ξ) hH.le
    have hcut : M * ‖H a • ξ‖ ≤ lo := by
      calc
        _ ≤ M * (K i / (3 * M)) := mul_le_mul_of_nonneg_left (hn.trans hξ.le) hMp.le
        _ = K i / 3 := by field_simp [hMp.ne']
        _ ≤ lo := by linarith only [hloK, hKp]
    apply physicalLevelMetricComplement_eq_one hlo hhi
    rw [hquad]
    refine (hupp x _).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hMp.le (norm_nonneg _)) hcut 2
  · intro x ξ hξ
    have hn : H a * japaneseBracket ξ ≤ 1 + ‖H a • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg hH.le]
      exact (mul_le_mul_of_nonneg_left (sqrt_one_add_norm_sq_le ξ) hH.le).trans
        (by rw [mul_add, mul_one]; exact add_le_add hH₁ le_rfl)
    have hrad : hi / Real.sqrt c ≤ M * hi := by
      apply (div_le_iff₀ (Real.sqrt_pos.mpr hc)).mpr
      rw [mul_right_comm]
      exact le_mul_of_one_le_left (hlo.trans hhi.le) hcM
    have hcut : hi / Real.sqrt c < ‖H a • ξ‖ := by
      have hsum : 1 + hi / Real.sqrt c ≤ 3 * M * K i := by
        have hmK := one_le_mul_of_one_le_of_one_le hM hK
        have hmhi := mul_le_mul_of_nonneg_left hhiK.le hMp.le
        linarith only [hrad, hmK, hmhi]
      linarith only [hξ, hn, hsum]
    have hsq := pow_le_pow_left₀ (hlo.trans hhi.le)
      ((div_lt_iff₀ (Real.sqrt_pos.mpr hc)).mp hcut).le 2
    rw [mul_pow, Real.sq_sqrt hc.le, mul_comm] at hsq
    apply physicalLevelMetricComplement_eq_zero hlo hhi
    rw [hquad]
    exact hsq.trans (hell x _)

private theorem source_complement_weyl_bound
    {S : Set Space} {H K M B : ℝ} {d : ℕ} {p : Space → Space → ℂ} {xExterior : Space}
    (hK : 0 ≤ K) (hM : 0 < M)
    (hlo : ∀ x ξ, H * japaneseBracket ξ < K / (3 * M) → p x ξ = 1)
    (hhi : ∀ x ξ, 3 * M * K < H * japaneseBracket ξ → p x ξ = 0)
    (hW : LevelWeylSymbolBounds S H K (100 * M) B d (fun ξ ↦ 1 - p xExterior ξ)
      (fun x ξ ↦ p x ξ - p xExterior ξ)) :
    LevelWeylSymbolBounds S H K (2 * (3 * M)) B d (fun ξ ↦ 1 - p xExterior ξ)
      (fun x ξ ↦ p x ξ - p xExterior ξ) := by
  have hden : 0 < 3 * M := mul_pos (by norm_num) hM
  refine ⟨?_, hW.measurable, hW.smooth, hW.spatial_support, ?_, hW.derivative_bound⟩
  · intro ξ hξ
    have h := div_le_div_of_nonneg_left hK hden (by linarith : 3 * M ≤ 2 * (3 * M))
    exact sub_eq_zero.mpr (hlo xExterior ξ (hξ.trans_le h)).symm
  · intro x ξ hξ
    change ¬ (K / (2 * (3 * M) / 2) ≤ H * japaneseBracket ξ ∧
      H * japaneseBracket ξ ≤ (2 * (3 * M) / 2) * K) at hξ
    rw [show 2 * (3 * M) / 2 = 3 * M by ring] at hξ
    rcases not_and_or.mp hξ with hl | hu
    · rw [hlo x ξ (lt_of_not_ge hl), hlo xExterior ξ (lt_of_not_ge hl), sub_self]
    · rw [hhi x ξ (lt_of_not_ge hu), hhi xExterior ξ (lt_of_not_ge hu), sub_self]

/-- Fix the restricted forcing constants before specifying the spatial jet
constants. The complementary force is absorbed into one extra unit by
delaying each positive count. -/
theorem exists_physical_level_common_schedule_source_bound_before_jets
    {S : Set Space} (hS : IsCompact S)
    {K width : ℕ → ℝ} {r c D M Cb : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hD : 0 ≤ D) (hM : 1 ≤ M)
    (hcM : 1 ≤ M * Real.sqrt c) (hCb : 6 * M < Cb)
    (hK : ∀ i, 1 ≤ K i) (hKm : Monotone K) (hw : ∀ i, 0 < width i) :
    ∃ L : ℕ → ℝ, (∀ j, 0 ≤ L j) ∧
      ∀ (Djet : ℕ → ℝ), (∀ n, 1 ≤ Djet n) →
      ∃ η : ℕ → ℝ, (∀ n, 0 < η n ∧ η n ≤ 1) ∧
      ∀ {A t : ℕ → ℝ} (_ht : ∀ i, 0 < t i) (_hA : ∀ i, 1 ≤ A i)
        (_hgap : ∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)))
        (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
        {h δ γ b a₀ R : ℝ} {x₀ xExterior : Space}
        (_hh : 0 < h) (_hh₁ : h ≤ Real.exp (-1)) (_hδ : 0 ≤ δ) (_hδD : |δ| ≤ D) (_ha₀ : 0 ≤ a₀)
        {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
        (_hB : ∀ i, ContDiff ℝ ∞ (B i)) (_hg : ∀ i k, ContDiff ℝ ∞ (g i k))
        (_hV : ContDiff ℝ ∞ V)
        (_hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
        (_hupp : ∀ (z : ST) (ξ : Space), ∑ i, ∑ k, g i k z * ξ i * ξ k ≤ M ^ 2 * ‖ξ‖ ^ 2)
        (_hg₀ : ∀ a i k x, |g i k (a, x)| ≤ D)
        (_hg₁ : ∀ a i k x, |deriv (fun s ↦ g i k (s, x)) a| ≤ D)
        (_hext : ∀ a x, x ∉ S → ∀ i k, g i k (a, x) = g i k (a, xExterior))
        (_htime : ∀ x, ContDiff ℝ 2 (fun a ↦ levelScheduleMetric g a x)),
      let H := sourceScheduleScale h δ
      let N := delayedLevelCount A hs
      (∀ i a, A i - Real.sqrt (A i) ≤ a → H a ≤ η (i + 1)) →
      (∀ a ≥ a₀, let jet := fun x (k : Fin 3) ↦
          iteratedDeriv (k : ℕ) (fun s ↦ levelScheduleMetric g s x) a
        ContDiff ℝ ∞ jet ∧ ∀ k ≤ 2 * (N a + 11), ∀ x,
          ‖iteratedFDeriv ℝ k jet x‖ ≤ Djet (N a) ^ k * Djet (N a) / Real.sqrt (H a) ^ k) →
      ∀ (v : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall x₀ R)) (j : ℕ),
      let u := physicalLevelOperator B g V b v
      let Y := fun z ↦ (weightedLevelFrequencyWeight hs t K γ h δ Cb z)⁻¹ •
        weightedLevelTestFourier u z
      let p := weightedLevelTestFourier (physicalLevelWeightedTest
        (smoothLevel γ (δ / 32) A t j)
        (physicalLevelCutoffDifference r H g (levelTransitionLo K width)
          (levelTransitionHi K width) A j u))
      let q := physicalLevelTestPairs H A
        (levelPhysicalCutoffKernels r H g (levelTransitionLo K width) (levelTransitionHi K width)) u
      (∀ z : ST, (Real.exp (-(smoothLevel γ (δ / 32) A t j z.1)) •
          (q j z.1 z.2 - q (j + 1) z.1 z.2)).fst = japaneseBracket z.2 • p z) ∧
      MemLp Y 2 (sourceTailMeasure a₀) ∧ MemLp p 2 (sourceTailMeasure a₀) ∧
        lpNorm p 2 (sourceTailMeasure a₀) ≤ (L j + 1) * lpNorm Y 2 (sourceTailMeasure a₀) := by
  let lo := levelTransitionLo K width
  let hi := levelTransitionHi K width
  let C := 3 * M
  have hC : 1 ≤ C := by dsimp only [C]; linarith only [hM]
  have hCCb : 2 * C < Cb := by dsimp only [C]; linarith only [hCb]
  have hKp (i : ℕ) := zero_lt_one.trans_le (hK i)
  have hlo (i : ℕ) : 0 ≤ lo i :=
    (half_pos (hKp i)).le.trans (levelTransition_bounds (hKp i) (hw i)).1.le
  have hhi (i : ℕ) : lo i < hi i :=
    let bounds := levelTransition_bounds (hKp i) (hw i)
    bounds.2.1.trans bounds.2.2.1
  obtain ⟨L, hL, hrestrict⟩ := exists_weightedLevel_restricted_source_slice_bound hlo hhi hc hD
  refine ⟨L, hL, ?_⟩
  intro Djet hDjet
  obtain ⟨E, hE, hData⟩ := exists_stage_levelGrowing_source_symbol_bounds
    hc hKp hw hDjet
  choose Cmain Cerr hCmain hCerr hcomp using fun n : ℕ ↦
    exists_weightedLevel_complement_source_slice_bound (n := n) hS
      (isCompact_levelStageFrequencySet K width c n) hr hlo hhi hc hD hKp hKm hC hCCb
  let cost (n j : ℕ) := Cmain n j * (2 * E n) + Cerr n j * E n
  have hcost (n j : ℕ) : 0 ≤ cost n j :=
    add_nonneg (mul_nonneg (hCmain n j) (mul_nonneg (by norm_num) (hE n)))
      (mul_nonneg (hCerr n j) (hE n))
  let budget (n : ℕ) := 1 + ∑ j ∈ Finset.range (n + 1), cost n j
  have hbudget (n : ℕ) : 1 ≤ budget n :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hcost n j)
  let η (n : ℕ) := (budget n)⁻¹
  refine ⟨η,
    fun n ↦ ⟨inv_pos.mpr (zero_lt_one.trans_le (hbudget n)),
      (inv_le_one₀ (zero_lt_one.trans_le (hbudget n))).mpr (hbudget n)⟩, ?_⟩
  intro A t ht hA hgap hs h δ γ b a₀ R x₀ xExterior hh hh₁ hδ hδD ha₀
    B g V hB hg hV hell hupp hg₀ hg₁ hext htime H N hactive hjet v j u Y p q
  have hHs : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hhOne := hh₁.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hAp (i : ℕ) := zero_lt_one.trans_le (hA i)
  have horder := monotone_smoothStageStart ht hgap
  have hAmono : Monotone A := monotone_nat_of_le_succ fun i ↦ by
    have hsqrt := Real.sqrt_nonneg (A (i + 1))
    linarith only [hgap i, ht i, hsqrt]
  let T := Prod.fst '' tsupport (v : ST → ℝ)
  have hT : IsCompact T := v.property.2.1.image continuous_fst
  obtain ⟨hu, hus⟩ := physicalLevelOperator_test hB hg hV b v.property.1
  have huc : HasCompactSupport u := v.property.2.1.of_isClosed_subset (isClosed_tsupport _) hus
  have hus' : tsupport u ⊆ T ×ˢ Metric.closedBall x₀ R := fun z hz ↦
    ⟨⟨z, hus hz, rfl⟩, (v.property.2.2 (hus hz)).2⟩
  let F := smoothLevel γ (δ / 32) A t j
  let k := physicalLevelCutoffDifference r H g lo hi A j u
  obtain ⟨hk, hkc, _⟩ :=
    physicalLevelCutoffDifference_test hr hT hHs hHp hg hc hell hlo hhi hu huc hus' j
  have hp : MemLp p 2 (sourceTailMeasure a₀) :=
    memLp_compact_fourier ((contDiff_smoothLevel γ (δ / 32) A t j).neg.exp.comp
      contDiff_fst |>.mul hk)
      (hkc.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right) a₀
  have hY : MemLp Y 2 (sourceTailMeasure a₀) := by
    have hm := physical_level_adjoint_memLp (γ := γ) (h := h) (s := Cb) (K := K)
      hs ht (fun i ↦ (hAp i).le) hδ ha₀ hB hg hV b v
    rw [physicalLevelAdjoint_apply] at hm
    exact hm
  have hpair := (physicalLevelCutoffDifference_conjugation_testPairs (A := A) (t := t)
    (γ := γ) (ν := δ / 32) (V := V) hr hT hHs hHp hB hg hc hell hlo hhi
    (div_nonneg hδ (by norm_num)) hu huc hus' b a₀ j).2.1
  refine ⟨fun z ↦ congrArg (fun x : WithLp 2 (ℂ × ℂ) ↦ x.fst) (hpair z),
    hY, hp, lpNorm_tail_le_of_slice_le (add_nonneg (hL j) zero_le_one) hp hY ?_⟩
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi,
    memLp_slice_ae (μ := volume.restrict (Ioi a₀)) hY] with a ha hYa
  have haa : a₀ ≤ a := (show a₀ < a from ha).le
  have haPos := ha₀.trans haa
  have hsmall : H a ≤ Real.exp (-1) :=
    (mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) haPos))).trans hh₁
  have hH₁ : H a ≤ 1 := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hnRange : sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs a =
      Finset.range (N a) := sourceActiveLevels_eq_range hs horder a
  by_cases hj : j ≤ N a
  · by_cases hn₀ : N a = 0
    · have hj₀ : j = 0 := Nat.eq_zero_of_le_zero (hn₀ ▸ hj)
      subst j
      have him : 0 ∉ sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs a := by
        rw [hnRange, hn₀, Finset.range_zero]
        exact Finset.notMem_empty _
      have haStart : a < A 0 - Real.sqrt (A 0) :=
        lt_of_not_ge (fun hle ↦ him (mem_sourceActiveLevels.mpr hle))
      have hk₀ (x : Space) : k (a, x) = u (a, x) := by
        change u (a, x) - physicalLevelLocalizedTest (A 0)
          (levelMidpointLowKernel r H g (lo 0) (hi 0)) u (a, x) = _
        change u (a, x) - levelRamp (A 0) (Real.sqrt (A 0)) a * _ = _
        rw [levelRamp_eq_zero (Real.sqrt_pos.mpr (hAp 0)) haStart.le, zero_mul, sub_zero]
      have hEq : (fun ξ ↦ p (a, ξ)) = fun ξ ↦ Y (a, ξ) := by
        funext ξ
        change weightedLevelTestFourier (physicalLevelWeightedTest F k) (a, ξ) =
          (weightedLevelFrequencyWeight hs t K γ h δ Cb (a, ξ))⁻¹ •
            weightedLevelTestFourier u (a, ξ)
        have hn₀' : delayedLevelCount A hs a = 0 := hn₀
        rw [fourier_weighted_test, weightedLevelFrequencyWeight_eq_stage ht hgap hs,
          hn₀', thresholdWeight]
        have hempty : Finset.Icc (1 : ℕ) 0 = ∅ :=
          Finset.Icc_eq_empty_of_lt Nat.zero_lt_one
        have hFourier : weightedLevelTestFourier k (a, ξ) = weightedLevelTestFourier u (a, ξ) :=
          congrFun (congrArg (fun f : Space → ℂ ↦ 𝓕 f)
            (funext fun x ↦ congrArg Complex.ofReal (hk₀ x))) ξ
        rw [hFourier]
        simp only [hempty, thresholdLevels, Finset.filter_empty, Finset.sum_empty,
          add_zero, F, smoothLevel_zero, Real.exp_neg]
      rw [hEq]
      exact le_mul_of_one_le_left lpNorm_nonneg (le_add_of_nonneg_left (hL 0))
    have hηa : H a ≤ η (N a) := by
      generalize hn : N a = n at hnRange ⊢
      cases n with
      | zero => exact (hn₀ hn).elim
      | succ i =>
        have hiMem : i ∈ sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs a := by
          rw [hnRange]
          exact Finset.mem_range.mpr (Nat.lt_succ_self i)
        exact hactive i a (mem_sourceActiveLevels.mp hiMem)
    let U := fun ξ ↦ weightedLevelTestFourier u (a, ξ)
    let W := fun ξ ↦ weightedLevelFrequencyWeight hs t K γ h δ Cb (a, ξ)
    have hUm : Measurable U :=
      (measurable_backwardWaveSpatialFourier (show ContDiff ℝ ∞ (fun z ↦ (u z : ℂ)) from
        Complex.ofRealCLM.contDiff.comp hu) (huc.comp_left Complex.ofReal_zero)).comp (measurable_const.prodMk measurable_id)
    have hEll (x ξ : Space) : c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ := by
      rw [levelScheduleMetric_sq]
      exact hell (a, x) ξ
    have hUpper (x ξ : Space) : levelMetricSq (levelScheduleMetric g a x) ξ ≤ M ^ 2 * ‖ξ‖ ^ 2 := by
      rw [levelScheduleMetric_sq]
      exact hupp (a, x) ξ
    let p := fun i ↦ physicalLevelMetricComplement H g (lo i) (hi i)
    let ext := fun i ξ ↦ (p i ((a, xExterior), ξ) : ℂ)
    have hd (i : ℕ) (hiMem : i ∈ ({j - 1, j} : Finset ℕ)) :
        (∀ ξ, ‖ext i ξ‖ ≤ 1) ∧
        (∀ ξ, Cb * K i ≤ H a * japaneseBracket ξ → ext i ξ = 0) ∧
        LevelMidpointFourierData (ext i) (fun x ξ ↦ (p i ((a, x), ξ) : ℂ) - ext i ξ) ∧
        LevelWeylSymbolBounds S (H a) (K i) (2 * C) (2 * E (N a)) (N a + 11)
          (fun ξ ↦ 1 - ext i ξ) (fun x ξ ↦ (p i ((a, x), ξ) : ℂ) - ext i ξ) ∧
        LevelScaledFrequencyBounds (levelStageFrequencySet K width c (N a))
          (H a) (E (N a)) a (N a + 11) (p i) := by
      have hiN := (le_of_mem_source_neighbors hiMem).trans hj
      obtain ⟨hfreq, hsp⟩ := hData (N a) g hg H a (hHp a) hH₁ htime hEll
        (hjet a haa).1 (hjet a haa).2 i hiN
      have hsep : 2 * (50 * M) < 100 * M + 1 := by linarith
      obtain ⟨hExt, _, hFourier, hWeyl⟩ := weightedLevel_complement_source_data_of_symbol_jets
        (i := i) (width := width) (xExterior := xExterior) hS (by omega) hHs hg
        (hHp a) hH₁ hc hM hcM (show 100 * M ≤ 2 * (50 * M) by linarith)
        hsep (hK i) (hw i) (hE _) hEll hUpper (hext a) hfreq hsp
      obtain ⟨hl, hu⟩ := source_complement_plateaus (i := i) (width := width)
        (hHp a) hH₁ hc hM hcM (hK i) (hw i) hEll hUpper
      have hWeyl' : LevelWeylSymbolBounds S (H a) (K i) (100 * M) (2 * E (N a)) (N a + 11)
          (fun ξ ↦ 1 - ext i ξ) (fun x ξ ↦ (p i ((a, x), ξ) : ℂ) - ext i ξ) := by
        convert hWeyl using 1
        ring
      refine ⟨hExt, ?_, hFourier, source_complement_weyl_bound (hKp i).le (zero_lt_one.trans_le hM)
        (fun x ξ hξ ↦ Complex.ofReal_eq_one.mpr (hl x ξ hξ))
        (fun x ξ hξ ↦ Complex.ofReal_eq_zero.mpr (hu x ξ hξ)) hWeyl',
        hfreq.mono_support (levelScaledFrequencySet_subset_levelStageFrequencySet hiN)⟩
      intro ξ hξ
      exact Complex.ofReal_eq_zero.mpr (hu xExterior ξ
        ((mul_lt_mul_of_pos_right (by linarith only [hCb, hM] : 3 * M < Cb) (hKp i)).trans_le hξ))
    have hinc (i : ℕ) (_ : i ∈ sourceActiveLevels
        (fun i ↦ A i - Real.sqrt (A i)) hs a) :
        smoothStageIncrement A t δ i a ≤ Real.log (H a)⁻¹ / 32 :=
      (smoothStageIncrement_bounds (ht i) (hAp i).le hh hhOne hδ haPos).2.2
    obtain ⟨hR, _, hRn⟩ :=
      hrestrict hs ht K γ h δ Cb r g hh hδD hg hell a (hg₀ a) (hg₁ a) j hYa
    obtain ⟨hP, _, hPn⟩ :=
      hcomp (N a) hs hAmono hAp ht hh hδ hδD γ g hg hell a (hg₀ a)
        (hg₁ a) hsmall rfl hinc j (B := 2 * E (N a)) (E := E (N a))
        (mul_nonneg (by norm_num) (hE _)) (hE _) ext (fun _ ↦ 1)
        (fun i hi ↦ (hd i hi).1) (fun i hi ↦ (hd i hi).2.1)
        (fun i hi ↦ (hd i hi).2.2) hUm hYa
    obtain ⟨_, _, hTU, hsum⟩ :=
      weightedLevel_source_slice_sum_bound hlo hhi hc hD A r h δ g hh hδD hg hell a
        (hg₀ a) (hg₁ a) j W (F a) U hR hP
    have hcoeff : cost (N a) j * H a ^ 3 ≤ 1 := by
      have hpow : H a ^ 3 ≤ H a := by
        calc
          H a ^ 3 = H a ^ 2 * H a := by ring
          _ ≤ 1 ^ 2 * H a := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (hHp a).le hH₁ 2) (hHp a).le
          _ = H a := by rw [one_pow, one_mul]
      have hsingle : cost (N a) j ≤ budget (N a) :=
        (Finset.single_le_sum (fun i _ ↦ hcost (N a) i)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_add_of_nonneg_left zero_le_one)
      calc
        _ ≤ budget (N a) * H a :=
          mul_le_mul hsingle hpow (pow_nonneg (hHp a).le _) (zero_le_one.trans (hbudget _))
        _ ≤ budget (N a) * η (N a) :=
          mul_le_mul_of_nonneg_left hηa (zero_le_one.trans (hbudget _))
        _ = 1 := mul_inv_cancel₀ (zero_lt_one.trans_le (hbudget _)).ne'
    have hU : MemLp U 2 volume :=
      levelRestrictedSourceSlice_add_complement W (F a) U ▸ hR.add hP
    rw [physicalLevelWeightedSource_slice_norm r H F g A lo hi j a hu huc hk hkc hU hTU]
    exact hsum.trans ((add_le_add hRn (hPn.trans (mul_le_mul_of_nonneg_right
      hcoeff lpNorm_nonneg))).trans_eq (add_mul _ _ _).symm)
  · have hj' : N a < j := lt_of_not_ge hj
    cases j with
    | zero => exact (Nat.not_lt_zero _ hj').elim
    | succ i =>
      have hiInactive : i ∉ sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs a := by
        rw [hnRange, Finset.mem_range]
        exact Nat.not_lt.mpr (Nat.le_of_lt_succ hj')
      have hz : ∀ x : Space, physicalLevelWeightedTest F k (a, x) = 0 := by
        intro x
        by_contra h
        have hlate := tsupport_physicalLevelWeightedTest_cutoffDifference_late r H F g lo hi A
          i u (hAp i) (hAp (i + 1)) (horder (Nat.le_succ i)) (subset_tsupport _ h)
        exact hiInactive (mem_sourceActiveLevels.mpr hlate)
      have hzero : (fun ξ ↦ p (a, ξ)) = 0 := by
        have hfield : (fun x : Space ↦ (physicalLevelWeightedTest F k (a, x) : ℂ)) = 0 :=
          funext fun x ↦ Complex.ofReal_eq_zero.mpr (hz x)
        change 𝓕 (fun x : Space ↦ (physicalLevelWeightedTest F k (a, x) : ℂ)) = 0
        rw [hfield]
        funext ξ
        simp only [Real.fourier_eq, Pi.zero_apply, smul_zero, integral_zero]
      rw [hzero, lpNorm_zero]
      exact mul_nonneg (add_nonneg (hL _) zero_le_one) lpNorm_nonneg

/-- Fix the physical cutoff sequence and its forcing constants before choosing
the trial scale. Higher spatial jet bounds and the positive-level coercivity
and delay constants may depend on that scale. -/
theorem exists_graphJoin_firstCutoff_schedule
    {p : ℕ} (hp : 1 ≤ p) {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop)
    {strip cGap ε : ℝ} (hcGap : 0 < cGap) (hε : 0 < ε)
    (hw : ∀ i, cGap * Real.exp (-2 * strip * n i) ≤ w i)
    {S : Set Space} (hS : IsCompact S)
    {r c D M δ t₀ bScale hTrial hBasic Cbasic : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c)
    (hδ : 0 < δ) (hδD : |δ| ≤ D) (hbScale : 0 < bScale)
    (hTrial₀ : 0 < hTrial) (hBasic₀ : 0 < hBasic) (hCbasic : 0 < Cbasic)
    {B : ℝ → Fin 3 → ST → ℝ} {g : ℝ → Fin 3 → Fin 3 → ST → ℝ}
    {V : ℝ → ST → ℝ} {Ω : Set ST}
    (hbasic : ∀ h, 0 < h → h < hBasic → ∀ u : weightedLevelCompactTests Ω,
      adjointBracketNorm (levelCoordinateTest u) +
        adjointTruncatedTimeNorm (sourceScheduleScale h δ) (levelCoordinateTest u) ≤
        Cbasic * scalarL2Norm (fun q ↦
          (physicalLevelOperator (B h) (g h) (V h) (graphTrialDensityRate p δ + 100 * δ)
            u (levelPhysicalCoordinates q) : ℂ)))
    (hmetric : ∀ h, 0 < h → h < hTrial →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g h i j z * ξ i * ξ j) ∧
      (∀ z (ξ : Space), ∑ i, ∑ j, g h i j z * ξ i * ξ j ≤ M ^ 2 * ‖ξ‖ ^ 2) ∧
      (∀ a i j x, |g h i j (a, x)| ≤ D) ∧
      (∀ a i j x, |deriv (fun s ↦ g h i j (s, x)) a| ≤ D)) :
    ∃ (Cb : ℝ) (σ : ℕ → ℕ) (restricted : ℕ → ℝ),
      let K := fun i ↦ n (σ i) / κ
      let width := fun i ↦ w (σ i) / κ
      let D₀ := max 1 (3 * (1 + 100 * δ) * Cbasic * (restricted 0 + 1))
      10 ≤ Cb ∧ StrictMono σ ∧ StrictMono K ∧ Tendsto K atTop atTop ∧
      100 * Cb < K 0 ∧ (∀ i, 1 ≤ K i ∧ 0 < width i) ∧
      (∀ i, 10 ^ 5 * (p : ℝ) * Cb ^ 4 * K i < K (i + 1)) ∧
      (∀ i j, i < j → Cb ^ 2 * K i ≤ K j ∧ 4 * ((p : ℝ) + 1) * Cb ^ 2 * K i ≤ K j) ∧
      (∀ i k, k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i) →
        κ * k ∈ Icc (n (σ i) - w (σ i) / 2) (n (σ i) + w (σ i) / 2)) ∧
      (∀ j, 0 ≤ restricted j) ∧
      ∃ h, 0 < h ∧ h < hTrial ∧ h < hBasic ∧ h ≤ Real.exp (-1) ∧
        sourceScheduleScale h δ t₀ ≤ min 1 bScale ∧
        (∀ s > t₀, sourceScheduleScale h δ s ≤ 1) ∧ (4 * D₀) ^ 4 ≤ Real.log (1 / h) ∧
        (∀ u : weightedLevelCompactTests Ω,
          adjointBracketNorm (levelCoordinateTest u) +
            adjointTruncatedTimeNorm (sourceScheduleScale h δ) (levelCoordinateTest u) ≤
            Cbasic * scalarL2Norm (fun q ↦
              (physicalLevelOperator (B h) (g h) (V h) (graphTrialDensityRate p δ + 100 * δ)
                u (levelPhysicalCoordinates q) : ℂ))) ∧
        (∀ a > t₀, ∀ x ξ : Space, ∀ i,
          let H := sourceScheduleScale h δ a
          let k := Real.sqrt (levelMetricSq (levelScheduleMetric (g h) a x) (H • ξ))
          k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i) →
          H * japaneseBracket ξ ∈ Ioo (10 * K i / Cb) (Cb * K i / 10)) ∧
        ∀ (Djet Clarge cost hShift delay₁ delay₂ τ Mcoef εcoef : ℕ → ℝ)
          (aRequested : ℝ),
          (∀ i, 1 ≤ Djet i) → (∀ i, 1 ≤ cost i) → (∀ i, 0 < hShift i) →
          (∀ i, 0 < τ i) → (∀ i, 0 < εcoef i) →
          let H := sourceScheduleScale h δ
          let γ := 100 * δ
          let Drec := fun j ↦ levelTestReconstructionConstant
            (levelTestCoercivityConstant Cbasic Clarge γ δ j) (restricted j + 1)
          Drec 0 ≤ D₀ ∧
          ∃ (aₛ : ℝ) (t A : ℕ → ℝ)
            (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
            (max aRequested (max t₀ 0) ≤ aₛ ∧ (∀ i, 0 < t i) ∧
              (∀ i, 4 < A i) ∧ StrictMono A ∧ Tendsto A atTop atTop ∧
              (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) ∧
              (∀ i, A i / 2 ≤ A i - Real.sqrt (A i)) ∧
              (∀ i, delay₁ i < A i / 2 ∧ delay₂ i < A i / 2) ∧
              (∀ i, max (max (n (σ i) ^ 16) ((levelReconstructionSum Drec (i + 1)) ^ 2))
                (max (Real.log (1 / hShift i)) (4 * Real.log (10 ^ 6 * cost i))) <
                  levelDelayLog h δ (A i / 2)) ∧
              (∀ i, cost i * Real.sqrt (levelDelayLog h δ (A i)) / A i < (10 ^ 6 : ℝ)⁻¹)) ∧
            (∀ i a, A i - Real.sqrt (A i) ≤ a →
              K i ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ) ∧
              n (σ i) ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ) ∧
              (width i)⁻¹ ≤ (κ * cGap⁻¹) * H a ^ (-ε) ∧
              H a < hShift i ∧ H a < εcoef (i + 1) ∧
              cost i * H a ^ (1 / 4 : ℝ) < (10 ^ 6 : ℝ)⁻¹ ∧
              cost i * H a ^ (2 : ℕ) < (10 ^ 6 : ℝ)⁻¹ ∧
              |deriv (deriv (smoothLevel γ (δ / 32) A t (i + 1))) a| < τ i ∧
              (a ≤ A i → cost i * Real.sqrt (levelDelayLog h δ a) / (Real.sqrt (A i)) ^ 2 <
                (10 ^ 6 : ℝ)⁻¹)) ∧
            let N := delayedLevelCount A hs
            (∀ a, 0 ≤ a → levelDelayLog h δ a ^ (-(1 / 2) : ℝ) *
              levelReconstructionSum Drec (N a) ≤ 1) ∧
            (∀ a, aₛ ≤ a →
              let m := 365 + N a
              (c ^ (-(m : ℝ)) + c ^ (4 - (m : ℝ))) * Mcoef (N a) *
                H a ^ ((m : ℝ) / 2 - 2 - (N a : ℝ) / 32 - 180) ≤ 1) ∧
            (∀ a, aₛ ≤ a → H a < εcoef (N a)) ∧
            (∀ a, 0 < N a → H a < εcoef (N a)) ∧
            ∀ {a₀ R : ℝ} {x₀ xExterior : Space}, aₛ ≤ a₀ →
              (∀ i, ContDiff ℝ ∞ (B h i)) → (∀ i k, ContDiff ℝ ∞ (g h i k)) →
              ContDiff ℝ ∞ (V h) →
              (∀ a x, x ∉ S → ∀ i k, g h i k (a, x) = g h i k (a, xExterior)) →
              (∀ x, ContDiff ℝ 2 (fun a ↦ levelScheduleMetric (g h) a x)) →
              (∀ a ≥ a₀, let jet := fun x (k : Fin 3) ↦
                iteratedDeriv (k : ℕ) (fun s ↦ levelScheduleMetric (g h) s x) a
                ContDiff ℝ ∞ jet ∧ ∀ k ≤ 2 * (N a + 11), ∀ x,
                  ‖iteratedFDeriv ℝ k jet x‖ ≤
                    Djet (N a) ^ k * Djet (N a) / Real.sqrt (H a) ^ k) →
              ∀ (v : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall x₀ R)) (j : ℕ),
                let u := physicalLevelOperator (B h) (g h) (V h) (graphTrialDensityRate p δ) v
                let Y := fun z ↦ (weightedLevelFrequencyWeight hs t K γ h δ Cb z)⁻¹ •
                  weightedLevelTestFourier u z
                let f := weightedLevelTestFourier (physicalLevelWeightedTest
                  (smoothLevel γ (δ / 32) A t j)
                  (physicalLevelCutoffDifference r H (g h) (levelTransitionLo K width)
                    (levelTransitionHi K width) A j u))
                let q := physicalLevelTestPairs H A
                  (levelPhysicalCutoffKernels r H (g h) (levelTransitionLo K width)
                    (levelTransitionHi K width)) u
                (∀ z : ST, (Real.exp (-(smoothLevel γ (δ / 32) A t j z.1)) •
                  (q j z.1 z.2 - q (j + 1) z.1 z.2)).fst = japaneseBracket z.2 • f z) ∧
                MemLp Y 2 (sourceTailMeasure a₀) ∧ MemLp f 2 (sourceTailMeasure a₀) ∧
                  lpNorm f 2 (sourceTailMeasure a₀) ≤
                    (restricted j + 1) * lpNorm Y 2 (sourceTailMeasure a₀) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans hδD
  have hkappa : 0 < κ := mul_pos zero_lt_two Real.pi_pos
  obtain ⟨Cb, hCb, hCbM, hgeometry⟩ :=
    exists_graphJoin_firstCutoff_threshold_factor (M := M) hc hD
  let lower := max (κ * (100 * Cb + 1)) (2 * strip / ε)
  obtain ⟨σ, hσ, hωmono, hωtop, _, hωmin, hωgap, hωsep, hschedule⟩ :=
    exists_graphJoin_threshold_schedule (K₁ := lower) hn hp
      ((by norm_num : (1 : ℝ) ≤ 10).trans hCb)
  let K := fun i ↦ n (σ i) / κ
  let width := fun i ↦ w (σ i) / κ
  have hmargin (i : ℕ) : 100 * Cb + 1 ≤ K i := by
    apply (le_div_iff₀ hkappa).mpr
    exact (mul_comm _ κ).le.trans ((le_max_left _ _).trans (hωmin i).2)
  have hK (i : ℕ) : 1 ≤ K i := by linarith only [hmargin i, hCb]
  have hKmono : StrictMono K := fun i j hij ↦
    (div_lt_div_iff_of_pos_right hkappa).mpr (hωmono hij)
  have hwp (i : ℕ) : 0 < width i :=
    div_pos ((mul_pos hcGap (Real.exp_pos _)).trans_le (hw (σ i))) hkappa
  have hcenter (i : ℕ) : 2 * strip * n (σ i) ≤ ε * n (σ i) ^ 16 := by
    have hle : 2 * strip ≤ ε * n (σ i) :=
      ((div_le_iff₀ hε).mp ((le_max_right _ _).trans (hωmin i).2)).trans_eq (mul_comm _ _)
    calc
      _ ≤ (ε * n (σ i)) * n (σ i) :=
        mul_le_mul_of_nonneg_right hle (zero_le_one.trans (hωmin i).1)
      _ = ε * n (σ i) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hωmin i).1 (by decide)) hε.le
  have hgap (i : ℕ) : 10 ^ 5 * (p : ℝ) * Cb ^ 4 * K i < K (i + 1) := by
    dsimp only [K]
    rw [← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right hkappa).mpr (hωgap i)
  have hsep (i j : ℕ) (hij : i < j) :
      Cb ^ 2 * K i ≤ K j ∧ 4 * ((p : ℝ) + 1) * Cb ^ 2 * K i ≤ K j := by
    dsimp only [K]
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hkappa,
      div_le_div_iff_of_pos_right hkappa]
    exact hωsep i j hij
  obtain ⟨restricted, hrestricted, hsourceBudget⟩ :=
    exists_physical_level_common_schedule_source_bound_before_jets hS hr hc hD hM hcM hCbM
      hK hKmono.monotone hwp
  let D₀ := max 1 (3 * (1 + 100 * δ) * Cbasic * (restricted 0 + 1))
  obtain ⟨h, hh, hhTrial, hhBasic, hhexp, hscale₀, hlog, hscale⟩ :=
    exists_graphJoin_firstCutoff_scale hTrial₀ hBasic₀ hδ hbScale D₀
  obtain ⟨hell, hupp, hentry, hderiv⟩ := hmetric h hh hhTrial
  refine ⟨Cb, σ, restricted, hCb, hσ, hKmono, tendsto_cycle_centers_atTop hωtop,
    by linarith only [hmargin 0], fun i ↦ ⟨hK i, hwp i⟩, hgap, hsep,
    fun i _ hk ↦ levelTransition_cycles_mem_angular_plateau (n ∘ σ) (w ∘ σ) i hk,
    hrestricted,
    h, hh, hhTrial, hhBasic, hhexp, hscale₀, hscale, hlog, hbasic h hh hhBasic, ?_, ?_⟩
  · intro a ha x ξ i H k hk
    exact hgeometry (g := g h) (a := a) (x := x) (ξ := ξ) (K := K) (width := width) (i := i)
      ⟨(mul_pos hh (Real.exp_pos _)).le, hscale a ha⟩ (hK i) (hwp i) (hell (a, x)) (fun j k ↦ hentry a j k x) hk
  intro Djet Clarge cost hShift delay₁ delay₂ τ Mcoef εcoef aRequested
    hDjet hcost hshift hτ hεcoef H γ Drec
  have hrec₁ : 1 ≤ Drec 0 := le_max_left _ _
  have hrec' : Drec 0 ≤ D₀ :=
    graphJoin_levelTestReconstructionConstant_zero_le hδ.le hCbasic.le le_rfl
      (add_nonneg (hrestricted 0) zero_le_one) le_rfl
  refine ⟨hrec', ?_⟩
  obtain ⟨η, hη, hsource⟩ := hsourceBudget Djet hDjet
  obtain ⟨aₛ, t, A, hs, haₛ, ht, hA, hAmono, hAtop, hspace, hhalf, hdelays, hlogs,
    hcostA, hcap, hstage, hrecon, hcoef, hsmall, hlast⟩ :=
    hschedule Drec cost hShift delay₁ delay₂ τ Mcoef εcoef η γ c
      (max aRequested (max t₀ 0)) hh hδ hcost hrec₁ hshift hτ hεcoef
      (fun i ↦ (hη i).1)
      (graphJoin_levelReconstructionSum_zero_sq_le_log hh (zero_le_one.trans hrec₁) hrec' hlog)
  have hwidth (i : ℕ) (a : ℝ) (hia : A i - Real.sqrt (A i) ≤ a) :
      (width i)⁻¹ ≤ (κ * cGap⁻¹) * H a ^ (-ε) := by
    have hωwidth : (w (σ i))⁻¹ ≤ cGap⁻¹ * H a ^ (-ε) := by
      apply inv_width_le_rpow_of_threshold_log (mul_pos hh (Real.exp_pos _))
        hcGap hε.le (hw (σ i)) (hcenter i)
      change n (σ i) ^ 16 ≤ levelDelayLog h δ a
      rw [levelDelayLog_eq hh]
      have hangular := (div_le_iff₀ hδ).mp ((hcap i).trans hia)
      change n (σ i) ^ 16 - Real.log h⁻¹ ≤ a * δ at hangular
      linarith only [hangular]
    calc
      _ = κ * (w (σ i))⁻¹ := by rw [show width i = w (σ i) / κ from rfl, inv_div, div_eq_mul_inv]
      _ ≤ κ * (cGap⁻¹ * H a ^ (-ε)) := mul_le_mul_of_nonneg_left hωwidth hkappa.le
      _ = _ := by ring
  refine ⟨aₛ, t, A, hs,
    ⟨(le_max_left _ _).trans haₛ, ht, hA, hAmono, hAtop, hspace, hhalf, hdelays, hlogs, hcostA⟩,
    ?_, hrecon, hcoef, fun a ha ↦ (hsmall a ha).1, fun a ha ↦ (hlast a ha).2.1, ?_⟩
  · intro i a ha
    obtain ⟨hω, hshift', hcoef', _, hquarter, hsquare, hcurv, hrate⟩ := hstage i a ha
    have hk : K i ≤ n (σ i) :=
      div_le_self (zero_le_one.trans (hωmin i).1) (by linarith only [Real.one_le_pi_div_two])
    exact ⟨hk.trans hω, hω, hwidth i a ha, hshift', hcoef', hquarter, hsquare, hcurv, hrate⟩
  · intro a₀ R x₀ xExterior ha₀ hB hg hV hext htime hjet
    have ha₀' : 0 ≤ a₀ :=
      (le_max_right t₀ 0).trans ((le_max_right aRequested _).trans
        ((le_max_left _ _).trans (haₛ.trans ha₀)))
    exact hsource ht (fun i ↦ (by norm_num : (1 : ℝ) ≤ 4).trans (hA i).le)
      hspace hs hh hhexp hδ.le hδD ha₀' hB hg hV hell hupp hentry hderiv hext htime
      (fun i a ha ↦ (hstage i a ha).2.2.2.1.le) hjet

end NLW
