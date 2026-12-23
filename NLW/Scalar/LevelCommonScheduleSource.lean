module

public import NLW.Scalar.LevelGrowingFullSource
public import NLW.Scalar.LevelTestBudget
public import NLW.Scalar.LevelCommonRadiusRamp

import NLW.Acoustic.GraphJoinScheduledInverse
import NLW.Scalar.LevelCutoffConsistency
import NLW.Scalar.BackwardWaveOutput
import NLW.Scalar.WeightedFourierPhysical
import Mathlib.Tactic.Linarith

/-! # Physical forcing on a fixed level schedule -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform

namespace NLW

local notation "ST" => ℝ × Space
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

/-- Fix forcing constants and scale thresholds for all level differences at
one kernel radius. The level count, both activated neighbors, and the source
weight use the supplied schedule. The positive-stage scale threshold can be
included in the scheduler's shift budget. At count zero the sole active
level difference is the identity and the source weight is the base weight. -/
theorem exists_physical_level_common_schedule_source_bound
    {S : Set Space} (hS : IsCompact S)
    {K width Djet : ℕ → ℝ} {r c D M Cb : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hD : 0 ≤ D) (hM : 1 ≤ M)
    (hcM : 1 ≤ M * Real.sqrt c) (hCb : 6 * M < Cb)
    (hK : ∀ i, 1 ≤ K i) (hKm : Monotone K) (hw : ∀ i, 0 < width i)
    (hDjet : ∀ n, 1 ≤ Djet n) :
    ∃ L η : ℕ → ℝ, (∀ j, 1 ≤ L j) ∧ (∀ n, 0 < η n ∧ η n ≤ 1) ∧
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
        lpNorm p 2 (sourceTailMeasure a₀) ≤ L j * lpNorm Y 2 (sourceTailMeasure a₀) := by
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
  obtain ⟨E, hE, hData⟩ := exists_stage_levelGrowing_source_symbol_bounds
    hc hKp hw hDjet
  obtain ⟨L, hL, hrestrict⟩ := exists_weightedLevel_restricted_source_slice_bound hlo hhi hc hD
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
  refine ⟨fun j ↦ L j + 1, η, fun j ↦ le_add_of_nonneg_left (hL j),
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

/-- The Fourier norm of the commutator of the physical level difference is
bounded by the spacetime norm of its neighboring ramp difference and the
Fourier norm of its neighboring annular commutator difference. Both use the
same proper kernel, with a zero left contribution at level zero. -/
theorem physical_level_commutator_norm_le_ramp_add_gap
    {r R c b γ δ a₀ : ℝ} {x₀ : Space} {T : Set ℝ} {H : ℝ → ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V w : ST → ℝ}
    {K width A t : ℕ → ℝ}
    (hr : 0 < r) (hT : IsCompact T) (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i k, ContDiff ℝ ∞ (g i k)) (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hK : ∀ i, 0 < K i) (hwid : ∀ i, 0 < width i)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hV : ContDiff ℝ ∞ V)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ T ×ˢ Metric.closedBall x₀ R) (j : ℕ) :
    let lo := levelTransitionLo K width
    let hi := levelTransitionHi K width
    let kernels := levelPhysicalCutoffKernels r H g lo hi
    let P := physicalLevelOperator B g V b
    let cutoff := physicalLevelCutoffDifference r H g lo hi A j
    let F := smoothLevel γ (δ / 32) A t j
    let Q := fun i (v : ST → ℝ) ↦ v - physicalLevelKernelTest (kernels i) v
    let ramp := fun i ↦ physicalLevelKernelRampCommutator (A i) (Real.sqrt (A i)) B g V b (kernels i) w
    let gap := fun i (z : ST) ↦ levelRamp (A i) (Real.sqrt (A i)) z.1 *
      (P (Q i w) z - Q i (P w) z)
    let rampPart := (if j = 0 then 0 else ramp (j - 1)) - ramp j
    let gapPart := (if j = 0 then 0 else gap (j - 1)) - gap j
    let μ := sourceTailMeasure a₀
    lpNorm (weightedLevelTestFourier (physicalLevelWeightedTest F (P (cutoff w) - cutoff (P w))))
      2 μ ≤ lpNorm (fun z : ST ↦ Real.exp (-F z.1) • (rampPart z : ℂ)) 2 μ +
      lpNorm (weightedLevelTestFourier (physicalLevelWeightedTest F gapPart)) 2 μ := by
  intro lo hi kernels P cutoff F Q ramp gap rampPart gapPart μ
  have hlo (i : ℕ) : 0 ≤ lo i :=
    (half_pos (hK i)).le.trans (levelTransition_bounds (hK i) (hwid i)).1.le
  have hhi (i : ℕ) : lo i < hi i :=
    let bounds := levelTransition_bounds (hK i) (hwid i)
    bounds.2.1.trans bounds.2.2.1
  have hrampEq (i : ℕ) : ramp i =
      physicalLevelRampCommutator r (A i) (Real.sqrt (A i)) H g (lo i) (hi i) B V b w :=
    physicalLevelKernelRampCommutator_levelPhysicalCutoffKernels
      r (A i) (Real.sqrt (A i)) H g lo hi i B V b w
  have hsplit : P (cutoff w) - cutoff (P w) = rampPart + gapPart := by
    have h := physical_level_cutoffDifference_commutator_split (A := A) (b := b) hr hT hH hHp
      hg hc hell hB hV hw hwc hws hlo hhi j
    change P (cutoff w) - cutoff (P w) =
      (if j = 0 then 0 else
        physicalLevelRampCommutator r (A (j - 1)) (Real.sqrt (A (j - 1))) H g
          (lo (j - 1)) (hi (j - 1)) B V b w + gap (j - 1)) -
        (physicalLevelRampCommutator r (A j) (Real.sqrt (A j)) H g
          (lo j) (hi j) B V b w + gap j) at h
    simp_rw [← hrampEq] at h
    rw [h]
    dsimp only [rampPart, gapPart]
    split_ifs <;> abel
  have hrt (i : ℕ) : ContDiff ℝ ∞ (ramp i) ∧ HasCompactSupport (ramp i) := by
    rw [hrampEq]
    obtain ⟨hs, hsupp⟩ := physicalLevelRampCommutator_test hr hT hH hHp hg hc hell
      (hlo i) (hhi i) hB hV hw hwc hws
    exact ⟨hs, (hT.prod (isCompact_closedBall _ _)).of_isClosed_subset
      (isClosed_tsupport _) hsupp⟩
  have hrt' : ContDiff ℝ ∞ rampPart ∧ HasCompactSupport rampPart := by
    by_cases hj : j = 0
    · rw [show rampPart = -ramp 0 by simp only [rampPart, hj, ite_true, zero_sub]]
      exact ⟨(hrt 0).1.neg, (hrt 0).2.neg⟩
    · rw [show rampPart = ramp (j - 1) - ramp j by simp only [rampPart, hj, ite_false]]
      exact ⟨(hrt (j - 1)).1.sub (hrt j).1, (hrt (j - 1)).2.sub (hrt j).2⟩
  obtain ⟨hPw, hPws⟩ := physicalLevelOperator_test hB hg hV b hw
  obtain ⟨hcut, hcutc, _⟩ := physicalLevelCutoffDifference_test hr hT hH hHp hg hc hell
    hlo hhi hw hwc hws j
  obtain ⟨hcutP, hcutPc, _⟩ := physicalLevelCutoffDifference_test hr hT hH hHp hg hc hell
    hlo hhi hPw (hwc.of_isClosed_subset (isClosed_tsupport _) hPws) (hPws.trans hws) j
  obtain ⟨hPcut, hPcuts⟩ := physicalLevelOperator_test hB hg hV b hcut
  have hgapEq : gapPart = P (cutoff w) - cutoff (P w) - rampPart := by
    rw [hsplit, add_sub_cancel_left]
  have hPcutc : HasCompactSupport (P (cutoff w)) :=
    hcutc.of_isClosed_subset (isClosed_tsupport _) hPcuts
  have hgt : ContDiff ℝ ∞ gapPart ∧ HasCompactSupport gapPart := by
    rw [hgapEq]
    exact ⟨(hPcut.sub hcutP).sub hrt'.1, (hPcutc.sub hcutPc).sub hrt'.2⟩
  let Rw := physicalLevelWeightedTest F rampPart
  let Gw := physicalLevelWeightedTest F gapPart
  have hFs : ContDiff ℝ ∞ F := contDiff_smoothLevel γ (δ / 32) A t j
  have hwgt : ContDiff ℝ ∞ (fun z : ST ↦ Real.exp (-F z.1)) :=
    hFs.neg.exp.comp contDiff_fst
  have hRw : ContDiff ℝ ∞ Rw := hwgt.mul hrt'.1
  have hGw : ContDiff ℝ ∞ Gw := hwgt.mul hgt.1
  have hRwc : HasCompactSupport Rw := hrt'.2.mul_left
  have hGwc : HasCompactSupport Gw := hgt.2.mul_left
  have hFourier : weightedLevelTestFourier
      (physicalLevelWeightedTest F (rampPart + gapPart)) =
      weightedLevelTestFourier Rw + weightedLevelTestFourier Gw := by
    have hW : physicalLevelWeightedTest F (rampPart + gapPart) = Rw + Gw := by
      funext z
      exact mul_add _ _ _
    rw [hW]
    funext z
    simp only [weightedLevelTestFourier, Real.fourier_eq, Pi.add_apply, Complex.ofReal_add, smul_add]
    exact integral_add
      ((Real.fourierIntegral_convergent_iff z.2).2 (physical_level_slice_integrable hRw hRwc z.1))
      ((Real.fourierIntegral_convergent_iff z.2).2 (physical_level_slice_integrable hGw hGwc z.1))
  rw [hsplit, hFourier]
  have hnorm := graphJoin_commonRadiusRamp_fourier_norm (A := A) (b := b) (a₀ := a₀)
    hr hT hH hHp hg hc hell hK hwid hB hV hw hwc hws hFs j
  change lpNorm (weightedLevelTestFourier Rw) 2 μ = _ at hnorm
  exact (lpNorm_add_le (memLp_compact_fourier hRw hRwc a₀) (by norm_num)).trans_eq
    (congrArg (fun x ↦ x + lpNorm (weightedLevelTestFourier Gw) 2 μ) hnorm)

/-- The squared coercivity estimate with the source coefficient inserted
and the ramp and low-output densities paid by the stage budget. The norm
of the annular commutator is the remaining contribution. -/
theorem level_test_sq_le_add_gap_of_budget
    {μ : Measure ℝ} {B k L Y gap ramp low : ℝ} {eRamp eLow error : ℝ → ℝ}
    (hB : 0 ≤ B) (hk : 0 ≤ k) (hL : 0 ≤ L)
    (hcoercive : B ≤ k * (L * Y + gap + ramp + low))
    (hr : Integrable eRamp μ) (hl : Integrable eLow μ) (he : Integrable error μ)
    (hramp : ramp ^ 2 ≤ ∫ a, eRamp a ∂μ) (hlow : low ^ 2 ≤ ∫ a, eLow a ∂μ)
    (hbudget : ∀ᵐ a ∂μ, 6 * k ^ 2 * (eRamp a + eLow a) ≤ error a) :
    B ^ 2 ≤ levelTestReconstructionConstant k L ^ 2 * Y ^ 2 +
      (∫ a, error a ∂μ) + 6 * k ^ 2 * gap ^ 2 := by
  have hp : B ≤ k * (L * Y + gap + 0 + ramp + 0 + low) := by
    simpa only [add_zero] using hcoercive
  have hs := level_test_sq_le_of_component_norms hB hk hL hp le_rfl
  simp only [zero_pow (by decide : 2 ≠ (0 : ℕ)), add_zero] at hs
  have hb : 6 * k ^ 2 * (ramp ^ 2 + low ^ 2) ≤ ∫ a, error a ∂μ := by
    calc
      _ ≤ 6 * k ^ 2 * ((∫ a, eRamp a ∂μ) + (∫ a, eLow a ∂μ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hramp hlow) (by positivity)
      _ = ∫ a, 6 * k ^ 2 * (eRamp a + eLow a) ∂μ := by rw [integral_const_mul, integral_add hr hl]
      _ ≤ _ := integral_mono_ae ((hr.add hl).const_mul _) he hbudget
  calc
    _ ≤ levelTestReconstructionConstant k L ^ 2 * Y ^ 2 +
        6 * k ^ 2 * (gap ^ 2 + ramp ^ 2 + low ^ 2) := hs
    _ = levelTestReconstructionConstant k L ^ 2 * Y ^ 2 +
        6 * k ^ 2 * (ramp ^ 2 + low ^ 2) + 6 * k ^ 2 * gap ^ 2 := by ring
    _ ≤ _ := add_le_add (add_le_add le_rfl hb) le_rfl

/-- The low-output power fits within the same delayed error as the
common-radius ramp. The ramp budget retains its time-localized term. -/
theorem level_ramp_low_density_le_delayed_error
    {A S rampCost : ℕ → ℝ} {h δ a k low ρ : ℝ} {n : ℕ}
    (hH : 0 < sourceScheduleScale h δ a) (hH₁ : sourceScheduleScale h δ a ≤ 1)
    (hlow : 0 ≤ low) (hρ : 0 ≤ ρ)
    (hbudget : 6 * k ^ 2 * (rampCost (n - 1) + low) ≤ S (n - 1)) :
    6 * k ^ 2 * (delayedLevelError A rampCost h δ n a * ρ +
      low * sourceScheduleScale h δ a ^ (6 : ℕ) * ρ) ≤ delayedLevelError A S h δ n a * ρ := by
  let H := sourceScheduleScale h δ a
  let rate := if a ≤ A (n - 1) then Real.sqrt (levelDelayLog h δ a) /
    (Real.sqrt (A (n - 1))) ^ 2 else 0
  have hrate : 0 ≤ rate := by
    unfold rate
    split_ifs
    · exact div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    · exact le_rfl
  have hpow : H ^ (6 : ℕ) ≤ H ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hH hH₁ (by norm_num)
  have he (T : ℕ → ℝ) : delayedLevelError A T h δ n a =
      T (n - 1) * (H ^ (1 / 4 : ℝ) + rate) := by
    unfold delayedLevelError rate H
    split_ifs <;> ring
  rw [he rampCost, he S]
  have hsmall := hpow.trans (le_add_of_nonneg_right hrate)
  have he₀ : 0 ≤ H ^ (1 / 4 : ℝ) + rate := add_nonneg (Real.rpow_nonneg hH.le _) hrate
  calc
    _ ≤ 6 * k ^ 2 * (rampCost (n - 1) * (H ^ (1 / 4 : ℝ) + rate) * ρ +
        low * (H ^ (1 / 4 : ℝ) + rate) * ρ) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall hlow) hρ))
        (by positivity)
    _ = (6 * k ^ 2 * (rampCost (n - 1) + low)) * (H ^ (1 / 4 : ℝ) + rate) * ρ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbudget he₀) hρ

/-- Apply the ramp and low-output bounds on the active time set using the
scheduler's delayed error. A bound on the physical annular commutator
norm then supplies the final term of the squared level estimate. -/
theorem level_test_sq_le_add_gap_of_schedule_budget
    {h δ a₀ B k L Y gap ramp low : ℝ} {A S rampCost lowCost : ℕ → ℝ} {ρ : ℝ → ℝ}
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop) (j : ℕ)
    (hB : 0 ≤ B) (hk : 0 ≤ k) (hL : 0 ≤ L)
    (hcoercive : B ≤ k * (L * Y + gap + ramp + low)) :
    let N := delayedLevelCount A hs
    let μ := (volume : Measure ℝ).restrict (Ioi a₀)
    let active := {a | max j 1 ≤ N a}
    let eRamp := fun a ↦ delayedLevelError A rampCost h δ (N a) a * ρ a
    let eLow := fun a ↦ lowCost (N a) * sourceScheduleScale h δ a ^ (6 : ℕ) * ρ a
    let error := fun a ↦ delayedLevelError A S h δ (N a) a * ρ a
    IntegrableOn eRamp active μ → IntegrableOn eLow active μ → IntegrableOn error active μ →
    ramp ^ 2 ≤ (∫ a in active, eRamp a ∂μ) → low ^ 2 ≤ (∫ a in active, eLow a ∂μ) →
    (∀ᵐ a ∂μ.restrict active,
      0 < sourceScheduleScale h δ a ∧ sourceScheduleScale h δ a ≤ 1 ∧
      0 ≤ lowCost (N a) ∧ 0 ≤ ρ a ∧
      6 * k ^ 2 * (rampCost (N a - 1) + lowCost (N a)) ≤ S (N a - 1)) →
    B ^ 2 ≤ levelTestReconstructionConstant k L ^ 2 * Y ^ 2 +
      (∫ a in active, error a ∂μ) + 6 * k ^ 2 * gap ^ 2 := by
  intro N μ active eRamp eLow error hr hl he hramp hlow hbudget
  exact level_test_sq_le_add_gap_of_budget hB hk hL hcoercive hr hl he hramp hlow
    (hbudget.mono fun a ⟨hH, hH₁, hlow₀, hρ, hb⟩ ↦
      level_ramp_low_density_le_delayed_error hH hH₁ hlow₀ hρ hb)

/-- Reduce the compact test estimate to the physical annular commutator
after inserting the source bound into local coercivity. The pair, forcing
weight, ramp terms and delayed density all use the supplied schedule. -/
theorem physical_level_common_schedule_pair_sq_le_add_gap
    {r R c b γ δ h a₀ Cb k L : ℝ} {x₀ : Space} {T : Set ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V w : ST → ℝ}
    {K width A t S rampCost lowCost : ℕ → ℝ}
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hh : 0 < h) (hr : 0 < r) (hT : IsCompact T)
    (hg : ∀ i k, ContDiff ℝ ∞ (g i k)) (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hK : ∀ i, 0 < K i) (hwid : ∀ i, 0 < width i)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hV : ContDiff ℝ ∞ V)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ T ×ˢ Metric.closedBall x₀ R)
    (hk : 0 ≤ k) (hL : 0 ≤ L) (j : ℕ) :
    let H := sourceScheduleScale h δ
    let N := delayedLevelCount A hs
    let lo := levelTransitionLo K width
    let hi := levelTransitionHi K width
    let kernels := levelPhysicalCutoffKernels r H g lo hi
    let q := physicalLevelTestPairs H A kernels w
    let P := physicalLevelOperator B g V b
    let F := smoothLevel γ (δ / 32) A t j
    let cutoff := physicalLevelCutoffDifference r H g lo hi A j
    let Q := fun i (v : ST → ℝ) ↦ v - physicalLevelKernelTest (kernels i) v
    let ramp := fun i ↦ physicalLevelKernelRampCommutator (A i) (Real.sqrt (A i)) B g V b (kernels i) w
    let gap := fun i (z : ST) ↦ levelRamp (A i) (Real.sqrt (A i)) z.1 *
      (P (Q i w) z - Q i (P w) z)
    let rampPart := (if j = 0 then 0 else ramp (j - 1)) - ramp j
    let gapPart := (if j = 0 then 0 else gap (j - 1)) - gap j
    let μ := sourceTailMeasure a₀
    let ν := (volume : Measure ℝ).restrict (Ioi a₀)
    let active := {a | max j 1 ≤ N a}
    let Y := fun z ↦ (weightedLevelFrequencyWeight hs t K γ h δ Cb z)⁻¹ •
      weightedLevelTestFourier (P w) z
    let X := fun z : ST ↦ levelWeightedOutput (levelDelayLog h δ z.1)
      (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hs t K γ h δ Cb⁻¹ (z.1, ξ)))
      (q 0 z.1) z.2
    let ρ := fun a ↦ norm₂ (fun ξ ↦ X (a, ξ)) ^ 2 + norm₂ (fun ξ ↦ Y (a, ξ)) ^ 2
    let Qj := fun z : ST ↦ Real.exp (-F z.1) • (q j z.1 z.2 - q (j + 1) z.1 z.2)
    let pair := lpNorm (fun z ↦ (Qj z).fst) 2 μ + lpNorm (fun z ↦ (Qj z).snd) 2 μ
    let low := if j = 0 then 0 else adjointLowNorm H (levelCoordinateTest
      (physicalLevelWeightedTest F (cutoff w)))
    let comm := weightedLevelTestFourier (physicalLevelWeightedTest F
      (P (cutoff w) - cutoff (P w)))
    let eRamp := fun a ↦ delayedLevelError A rampCost h δ (N a) a * ρ a
    let eLow := fun a ↦ lowCost (N a) * H a ^ (6 : ℕ) * ρ a
    let error := fun a ↦ delayedLevelError A S h δ (N a) a * ρ a
    pair ≤ k * (L * lpNorm Y 2 μ + lpNorm comm 2 μ + low) →
    IntegrableOn eRamp active ν → IntegrableOn eLow active ν → IntegrableOn error active ν →
    lpNorm (fun z : ST ↦ Real.exp (-F z.1) • (rampPart z : ℂ)) 2 μ ^ 2 ≤
      (∫ a in active, eRamp a ∂ν) →
    low ^ 2 ≤ (∫ a in active, eLow a ∂ν) →
    (∀ᵐ a ∂ν.restrict active, H a ≤ 1 ∧ 0 ≤ lowCost (N a) ∧
      6 * k ^ 2 * (rampCost (N a - 1) + lowCost (N a)) ≤ S (N a - 1)) →
    pair ^ 2 ≤ levelTestReconstructionConstant k L ^ 2 * lpNorm Y 2 μ ^ 2 +
      (∫ a in active, error a ∂ν) +
      6 * k ^ 2 * lpNorm (weightedLevelTestFourier (physicalLevelWeightedTest F gapPart)) 2 μ ^ 2 := by
  intro H N lo hi kernels q P F cutoff Q ramp gap rampPart gapPart μ ν active Y X ρ Qj
    pair low comm eRamp eLow error hcoercive hrI hlI heI hramp hlow hbudget
  have hHs : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hcomm := physical_level_commutator_norm_le_ramp_add_gap (A := A) (t := t)
    (b := b) (γ := γ) (δ := δ) (a₀ := a₀) hr hT hHs hHp hg hc hell hK hwid hB hV hw hwc hws j
  let Rnorm := lpNorm (fun z : ST ↦ Real.exp (-F z.1) • (rampPart z : ℂ)) 2 μ
  let Gnorm := lpNorm (weightedLevelTestFourier (physicalLevelWeightedTest F gapPart)) 2 μ
  have hlocal : pair ≤ k * (L * lpNorm Y 2 μ + Gnorm + Rnorm + low) := by
    change lpNorm comm 2 μ ≤ Rnorm + Gnorm at hcomm
    rw [add_comm Rnorm Gnorm] at hcomm
    rw [add_assoc (L * lpNorm Y 2 μ) Gnorm Rnorm]
    refine hcoercive.trans (mul_le_mul_of_nonneg_left ?_ hk)
    exact add_le_add (add_le_add le_rfl hcomm) le_rfl
  exact level_test_sq_le_add_gap_of_schedule_budget hs j
    (add_nonneg lpNorm_nonneg lpNorm_nonneg) hk hL hlocal hrI hlI heI hramp hlow
    (hbudget.mono fun a ⟨hH₁, hl, hb⟩ ↦
      ⟨hHp a, hH₁, hl, add_nonneg (sq_nonneg _) (sq_nonneg _), hb⟩)

end NLW
