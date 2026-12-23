module

public import NLW.Acoustic.GraphTrialTestedEndpoint
public import NLW.Acoustic.GraphJoinFirstCutoff
import NLW.Scalar.LevelCommonScheduleSource
import NLW.Scalar.LevelCutoffConsistency
import NLW.Scalar.BackwardWaveOutput
import NLW.Scalar.WeightedFourierPhysical
import NLW.Scalar.LevelGrowingLowOutput
import all NLW.Scalar.LevelPhysicalTests
import all NLW.Scalar.LevelCommonRadiusRamp
import all NLW.Scalar.LevelCutoffOperatorBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Graph reconstruction from a common source estimate
The stage-zero reconstruction budget and the eventual inverse use the same
restricted forcing constants, kernel radius, and frequency transitions.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "norm₂" f:arg => lpNorm f 2 (volume : Measure Space)
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "J[" a "]" => jointConjReflection (ν[a])

private theorem delayedLevelError_eq_mul {A S : ℕ → ℝ} {h δ a : ℝ} {n : ℕ} :
    delayedLevelError A S h δ n a = S (n - 1) *
      (sourceScheduleScale h δ a ^ (1 / 4 : ℝ) +
        if a ≤ A (n - 1) then
          Real.sqrt (levelDelayLog h δ a) / (Real.sqrt (A (n - 1))) ^ 2 else 0) := by
  unfold delayedLevelError
  split_ifs <;> ring

private theorem graph_join_unified_eventually_tested_inverse_of_closed_ball
    {B B₀ : ST → Space} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hB₀ : ContDiff ℝ ∞ B₀)
    (hB_eq : ∀ z i, B₀ z i = B z i)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hV : ContDiff ℝ ∞ V)
    {b h δ a₀ R R₀ : ℝ} (hR : R ≤ R₀)
    (plus minus : ST → ℝ) (S₀ : E[a₀] →L[ℝ] E[a₀])
    (hS₀ : ‖S₀‖ ≤ 1) (hJ₀ : ∀ f, S₀ (J[a₀] f) = J[a₀] (S₀ f))
    (hpair : ∀ (test : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall (0 : Space) R₀)) f,
      let adj := weightedLevelWaveAdjoint (V := V) (Ioi a₀ ×ˢ Metric.closedBall (0 : Space) R₀)
        hB₀ (contDiff_backwardHalfDivergenceShift hB₀ (-b)) hg
      let l := fun z ↦ ((minus z)⁻¹ • S₀ f z) * conj (weightedLevelTestFourier (adj test) z)
      let r := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) plus z • f z) *
        conj (weightedLevelTestFourier (test : ST → ℝ) z)
      Integrable l (sourceTailMeasure a₀) ∧ Integrable r (sourceTailMeasure a₀) ∧
        (∫ z, (l z).re ∂sourceTailMeasure a₀) = ∫ z, (r z).re ∂sourceTailMeasure a₀) :
    ∀ᶠ a in atTop,
      ∃ S : E[a] →L[ℝ] E[a], ‖S‖ ≤ 1 ∧ (∀ f, S (J[a] f) = J[a] (S f)) ∧
        ∀ f (test : weightedLevelCompactTests (Ioi a ×ˢ Metric.ball (0 : Space) R)),
          let adj := weightedLevelWaveAdjoint (V := V) (Ioi a ×ˢ Metric.ball (0 : Space) R)
            hB (contDiff_backwardHalfDivergenceShift hB (-b)) hg
          let l := fun z ↦ ((minus z)⁻¹ • S f z) * conj (weightedLevelTestFourier (adj test) z)
          let r := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) plus z • f z) *
            conj (weightedLevelTestFourier (test : ST → ℝ) z)
          Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
            (∫ z, (l z).re ∂sourceTailMeasure a) = ∫ z, (r z).re ∂sourceTailMeasure a := by
  have hB_fun : (fun i z ↦ B₀ z i) = (fun i z ↦ B z i) := by
    funext i z
    exact hB_eq z i
  apply graphJoin_eventually_tested_inverse_of_one_tail (V := V) (Ω := Metric.ball (0 : Space) R)
    hB hg b hV (h := h) (δ := δ) plus minus S₀ hS₀ hJ₀
  intro f test l r
  let test₀ : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall (0 : Space) R₀) :=
    ⟨test, test.property.1, test.property.2.1,
      test.property.2.2.trans (Set.prod_mono subset_rfl
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hR)))⟩
  have hadj :
      weightedLevelWaveAdjoint (V := V) (Ioi a₀ ×ˢ Metric.closedBall (0 : Space) R₀)
        hB₀ (contDiff_backwardHalfDivergenceShift hB₀ (-b)) hg test₀ =
      weightedLevelWaveAdjoint (V := V) (Set.prod (Ioi a₀) (Metric.ball (0 : Space) R))
        hB (contDiff_backwardHalfDivergenceShift hB (-b)) hg test := by
    rw [weightedLevelWaveAdjoint_eq_physicalLevelOperator hB₀ hg b,
      weightedLevelWaveAdjoint_eq_physicalLevelOperator hB hg b, hB_fun]
  have htest : (test₀ : ST → ℝ) = (test : ST → ℝ) := rfl
  dsimp only [l, r]
  rw [← hadj, ← htest]
  exact hpair test₀ f

private theorem unified_memLp_compact_fourier {u : ST → ℝ} (hu : ContDiff ℝ ∞ u)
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

private theorem unified_memLp_slice_ae {Y : ST → ℂ} {μ : Measure ℝ} [SFinite μ]
    (hY : MemLp Y 2 (μ.prod volume)) :
    ∀ᵐ a ∂μ, MemLp (fun ξ ↦ Y (a, ξ)) 2 volume := by
  filter_upwards [hY.aestronglyMeasurable.prodMk_left,
    (hY.integrable_norm_pow two_ne_zero).prod_right_ae] with a hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).2 hi

private theorem unified_lpNorm_tail_le_of_slice_le {p Y : ST → ℂ} {a₀ L : ℝ}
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

private theorem unified_le_of_mem_source_neighbors {i j : ℕ}
    (hi : i ∈ ({j - 1, j} : Finset ℕ)) : i ≤ j := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact Nat.sub_le _ _
  · exact le_rfl

private theorem unified_fourier_weighted_test (F : ℝ → ℝ) (w : ST → ℝ) (z : ST) :
    weightedLevelTestFourier (physicalLevelWeightedTest F w) z =
      Real.exp (-F z.1) • weightedLevelTestFourier w z := by
  simp only [weightedLevelTestFourier, physicalLevelWeightedTest, Real.fourier_eq,
    Complex.ofReal_mul, ← Complex.real_smul, smul_comm _ (Real.exp (-F z.1)), integral_smul]

private theorem unified_source_complement_plateaus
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

private theorem unified_source_complement_weyl_bound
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

/-- Extend the witnessed restricted-source slice inequality to the full forcing term.
The complementary source contributes one extra unit, after the positive-level jet
delays, with the same kernels and weights as the restricted estimate. -/
theorem exists_graph_join_source_budget_of_restricted_slice
    {S : Set Space} (hS : IsCompact S)
    {K width : ℕ → ℝ} {r c D M Cb : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hD : 0 ≤ D) (hM : 1 ≤ M)
    (hcM : 1 ≤ M * Real.sqrt c) (hCb : 6 * M < Cb)
    (hK : ∀ i, 1 ≤ K i) (hKm : Monotone K) (hw : ∀ i, 0 < width i)
    {restricted : ℕ → ℝ} (hL : ∀ j, 0 ≤ restricted j)
    (hrestrict :
      ∀ {A t : ℕ → ℝ}
      (hstart : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
      (_ht : ∀ i, 0 < t i) (γ h δ : ℝ)
      (g : Fin 3 → Fin 3 → ST → ℝ),
      0 < h → |δ| ≤ D → (∀ i j, ContDiff ℝ ∞ (g i j)) →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j) →
      ∀ a, (∀ i j x, |g i j (a, x)| ≤ D) →
      (∀ i j x, |deriv (fun b ↦ g i j (b, x)) a| ≤ D) →
      ∀ j {U : Space → ℂ},
      let W := fun ξ ↦ weightedLevelFrequencyWeight hstart t K γ h δ Cb (a, ξ)
      let F := smoothLevel γ (δ / 32) A t j a
      let Y := fun ξ ↦ (W ξ)⁻¹ • U ξ
      MemLp Y 2 volume →
      let V := levelRestrictedSourceSlice W F U
      ∃ hV : MemLp V 2 volume,
        let u := (𝓕⁻ (hV.toLp V) : Lp ℂ 2 (volume : Measure Space))
        let Q := levelMidpointActivatedSlice r (sourceScheduleScale h δ) g A (levelTransitionLo K width) (levelTransitionHi K width) a u
        let Tu := Q j - Q (j + 1)
        ∃ hTu : MemLp Tu 2 volume,
          ‖Real.exp (-F) • 𝓕 (hTu.toLp Tu)‖ ≤ restricted j * lpNorm Y 2 volume) :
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
        lpNorm p 2 (sourceTailMeasure a₀) ≤ (restricted j + 1) * lpNorm Y 2 (sourceTailMeasure a₀) := by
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
    unified_memLp_compact_fourier ((contDiff_smoothLevel γ (δ / 32) A t j).neg.exp.comp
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
    hY, hp, unified_lpNorm_tail_le_of_slice_le (add_nonneg (hL j) zero_le_one) hp hY ?_⟩
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi,
    unified_memLp_slice_ae (μ := volume.restrict (Ioi a₀)) hY] with a ha hYa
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
        rw [unified_fourier_weighted_test, weightedLevelFrequencyWeight_eq_stage ht hgap hs,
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
      have hiN := (unified_le_of_mem_source_neighbors hiMem).trans hj
      obtain ⟨hfreq, hsp⟩ := hData (N a) g hg H a (hHp a) hH₁ htime hEll
        (hjet a haa).1 (hjet a haa).2 i hiN
      have hsep : 2 * (50 * M) < 100 * M + 1 := by linarith
      obtain ⟨hExt, _, hFourier, hWeyl⟩ := weightedLevel_complement_source_data_of_symbol_jets
        (i := i) (width := width) (xExterior := xExterior) hS (by omega) hHs hg
        (hHp a) hH₁ hc hM hcM (show 100 * M ≤ 2 * (50 * M) by linarith)
        hsep (hK i) (hw i) (hE _) hEll hUpper (hext a) hfreq hsp
      obtain ⟨hl, hu⟩ := unified_source_complement_plateaus (i := i) (width := width)
        (hHp a) hH₁ hc hM hcM (hK i) (hw i) hEll hUpper
      have hWeyl' : LevelWeylSymbolBounds S (H a) (K i) (100 * M) (2 * E (N a)) (N a + 11)
          (fun ξ ↦ 1 - ext i ξ) (fun x ξ ↦ (p i ((a, x), ξ) : ℂ) - ext i ξ) := by
        convert hWeyl using 1
        ring
      refine ⟨hExt, ?_, hFourier, unified_source_complement_weyl_bound (hKp i).le (zero_lt_one.trans_le hM)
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
      hrestrict hs ht γ h δ g hh hδD hg hell a (hg₀ a) (hg₁ a) j hYa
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

private theorem AdjointProfiles.exists_level_test_pair_coercivity_on_tail
    {P : ℝ} (F : AdjointProfiles 3 P)
    {δ Ωε J b γ Cbasic : ℝ} {Ω : Fin 2 → ℝ} {U : Set (Fin 3 → ℝ)}
    {η Clarge : ℕ → ℝ}
    (hδ : 0 < δ) (hF : F.EnergyBounds δ Ω Ωε J)
    (hbasic : 0 ≤ Cbasic) (hlarge : ∀ i, 0 < Clarge i)
    (frozen : ∀ i, ∀ h > 0, ∀ θ c,
      c ∈ Icc (b + γ) (b + γ + (i + 1 : ℕ) * (δ / 32)) → ∀ u : CT → ℂ,
      IsAdjointTest U u → (∀ x ∈ tsupport u, carrierScale h δ x.1 < η i) →
      adjointLargeNorm (carrierScale h δ) u ≤
        Clarge i * (scalarL2Norm (F.operator δ Ω Ωε h θ c u) +
          adjointLowNorm (carrierScale h δ) u)) :
    ∃ τ : ℕ → ℝ, (∀ i, 0 < τ i) ∧
      ∀ {h r R outer c a₀ : ℝ} {x₀ : Space} {T : Set ℝ} {K width A t : ℕ → ℝ}
        (θ : Fin 2 → AddCircle P),
      0 < h → 0 < r → R + r < outer → 0 ≤ a₀ → IsCompact T → T ⊆ Ioi a₀ →
      (∀ x : CT, (levelPhysicalCoordinates x).2 ∈ Metric.ball x₀ outer → x.2 ∈ U) →
      (∀ v : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall x₀ (R + r)),
        adjointBracketNorm (levelCoordinateTest v) +
          adjointTruncatedTimeNorm (carrierScale h δ) (levelCoordinateTest v) ≤
          Cbasic * scalarL2Norm (F.operator δ Ω Ωε h θ (b + γ) (levelCoordinateTest v))) →
      (∀ i, 0 < K i) → (∀ i, 0 < width i) → (∀ i, 0 < A i) → (∀ i, 0 < t i) →
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) →
      (∀ i a, A i - Real.sqrt (A i) ≤ a → sourceScheduleScale h δ a < η i) →
      (∀ i a, A i - Real.sqrt (A i) ≤ a →
        |deriv (deriv (smoothLevel γ (δ / 32) A t (i + 1))) a| < τ i) →
      0 < c →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤
        ∑ k, ∑ l, F.b δ Ω Ωε h θ k l (levelPhysicalCoordinates.symm z) * ξ k * ξ l) →
      (ContDiff ℝ ∞ (fun z : ST ↦
        (carrierScale h δ (levelPhysicalCoordinates.symm z).1)⁻¹ ^ 2 *
          F.V₀ δ h (levelPhysicalCoordinates.symm z).1 +
          F.W₀ δ Ω Ωε h θ (levelPhysicalCoordinates.symm z))) →
      ∀ (w : weightedLevelCompactTests (T ×ˢ Metric.closedBall x₀ R)) (j : ℕ),
      let H := sourceScheduleScale h δ
      let B := fun k ↦ F.B δ Ω Ωε h θ k ∘ levelPhysicalCoordinates.symm
      let g := fun k l ↦ F.b δ Ω Ωε h θ k l ∘ levelPhysicalCoordinates.symm
      let V := fun z : ST ↦ (carrierScale h δ (levelPhysicalCoordinates.symm z).1)⁻¹ ^ 2 *
        F.V₀ δ h (levelPhysicalCoordinates.symm z).1 +
        F.W₀ δ Ω Ωε h θ (levelPhysicalCoordinates.symm z)
      let f := smoothLevel γ (δ / 32) A t j
      let cutoff := physicalLevelCutoffDifference r H g (levelTransitionLo K width)
        (levelTransitionHi K width) A j
      let u := levelCoordinateTest (physicalLevelWeightedTest f (cutoff w))
      let q := physicalLevelTestPairs H A
        (levelPhysicalCutoffKernels r H g (levelTransitionLo K width)
          (levelTransitionHi K width)) w
      let Q := fun z : ST ↦ Real.exp (-f z.1) • (q j z.1 z.2 - q (j + 1) z.1 z.2)
      let adj := physicalLevelOperator B g V b
      let force := weightedLevelTestFourier (physicalLevelWeightedTest f (cutoff (adj w)))
      let comm := weightedLevelTestFourier
        (physicalLevelWeightedTest f (adj (cutoff w) - cutoff (adj w)))
      let μ := sourceTailMeasure a₀
      lpNorm (fun z ↦ (Q z).fst) 2 μ + lpNorm (fun z ↦ (Q z).snd) 2 μ ≤
        levelTestCoercivityConstant Cbasic Clarge γ δ j *
          (lpNorm force 2 μ + lpNorm comm 2 μ +
            if j = 0 then 0 else adjointLowNorm H u) := by
  choose τ hτ hestimate using fun i ↦ F.level_succ_large_coercivity_of_start_gap
    U i hδ hF (hlarge i) (frozen i)
  refine ⟨τ, hτ, ?_⟩
  intro h r R outer c a₀ x₀ T K width A t θ hh hr hmargin ha₀ hT hTime hball
    basic hK hwid hA ht hgap hscale hcurv hc hEll hV w j H B g V f cutoff u q Q adj force comm μ
  have hV' : ContDiff ℝ ∞ V := hV
  have hball' (x : CT) (hx : (levelPhysicalCoordinates x).2 ∈ Metric.closedBall x₀ (R + r)) :
      x.2 ∈ U := hball x (Metric.closedBall_subset_ball hmargin hx)
  have hTime' : T ⊆ Ioi 0 := fun a ha ↦ ha₀.trans_lt (hTime ha)
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hB (i : Fin 3) : ContDiff ℝ ∞ (B i) :=
    (hF.smooth_drift h hh θ i).comp levelPhysicalCoordinates.symm.contDiff
  have hg (i k : Fin 3) : ContDiff ℝ ∞ (g i k) :=
    (hF.smooth_metric h hh θ i k).comp levelPhysicalCoordinates.symm.contDiff
  obtain ⟨hpair, hpairLarge⟩ := physicalLevelTransition_testPairs_norm_le
    (γ := γ) (δ := δ) (A := A) (t := t) hr hT hTime hH hHp hg hc hEll hK hwid hδ.le w j
  have hforce : scalarL2Norm (F.variableOperator δ Ω Ωε h θ (fun a ↦ b + deriv f a) u) ≤
      lpNorm force 2 μ + lpNorm comm 2 μ := by
    have hnorm := (physicalLevelTransition_adjoint_forcing_norm_of_support
      (γ := γ) (δ := δ) (b := b) (A := A) (t := t)
      hr hT hTime hH hHp hB hg hV' hc hEll hK hwid w j).2
    have hBe : (fun i ↦ B i ∘ levelPhysicalCoordinates) = F.B δ Ω Ωε h θ := by
      funext i x
      simp only [B, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    have hge : (fun i k ↦ g i k ∘ levelPhysicalCoordinates) = F.b δ Ω Ωε h θ := by
      funext i k x
      simp only [g, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    have hVe : V ∘ levelPhysicalCoordinates = fun x : CT ↦
        (carrierScale h δ x.1)⁻¹ ^ 2 * F.V₀ δ h x.1 + F.W₀ δ Ω Ωε h θ x := by
      funext x
      simp only [V, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    change scalarL2Norm (scalarTimeShiftedOperator (fun i ↦ B i ∘ levelPhysicalCoordinates)
      (fun i k ↦ g i k ∘ levelPhysicalCoordinates) (V ∘ levelPhysicalCoordinates)
      (fun a ↦ b + deriv f a) u) ≤ _ at hnorm
    rw [hBe, hge, hVe] at hnorm
    exact hnorm
  have hfactor : 0 ≤ 1 + (|γ| + j * (δ / 32)) := by positivity
  cases j with
  | zero =>
    have hbds (i : ℕ) := levelTransition_bounds (hK i) (hwid i)
    obtain ⟨hu, huc, hus⟩ := physicalLevelWeightedTest_cutoffDifference_test
      (A := A) hr hT hH hHp hg hc hEll
      (fun i ↦ (half_pos (hK i)).le.trans (hbds i).1.le)
      (fun i ↦ (hbds i).2.1.trans (hbds i).2.2.1)
      (contDiff_smoothLevel γ (δ / 32) A t 0) w.property.1 w.property.2.1 w.property.2.2 0
    let v : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall x₀ (R + r)) :=
      ⟨physicalLevelWeightedTest f (cutoff w), hu, huc,
        hus.trans (Set.prod_mono hTime subset_rfl)⟩
    have hshift : (fun a ↦ b + deriv f a) = fun _ ↦ b + γ := by
      funext a
      simp only [f, deriv_smoothLevel, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    have hest : adjointBracketNorm u + adjointTruncatedTimeNorm H u ≤
        Cbasic * scalarL2Norm (F.variableOperator δ Ω Ωε h θ (fun a ↦ b + deriv f a) u) := by
      rw [hshift, AdjointProfiles.variableOperator, scalarTimeShiftedOperator_const]
      exact basic v
    refine hpair.trans (mul_le_mul_of_nonneg_left
      (hest.trans (mul_le_mul_of_nonneg_left hforce hbasic)) hfactor |>.trans_eq ?_)
    simp only [levelTestCoercivityConstant, ite_true, add_zero, mul_assoc]
  | succ i =>
    have hest := hestimate i θ hh hr hT hTime' hball' hK hwid hA ht hgap (hscale i)
      (hcurv i) hc hEll w.property.1 w.property.2.1 w.property.2.2
    refine hpairLarge.trans (mul_le_mul_of_nonneg_left
      (hest.trans (mul_le_mul_of_nonneg_left (add_le_add hforce le_rfl)
        (mul_nonneg (by norm_num) (hlarge i).le))) hfactor |>.trans_eq ?_)
    simp only [levelTestCoercivityConstant, Nat.succ_ne_zero, ite_false,
      Nat.succ_sub_one, mul_assoc]
    rfl


/-- With the cycle centers, widths, and kernel radius fixed, choose the restricted-source
constants and then choose the initial scale using their exact stage-zero budget. The
witnessed inequality is available for the later choice of metric jets and activation times. -/
theorem exists_graph_join_initial_scale_of_restricted_source
    {K width : ℕ → ℝ} {r c D Cb Cbasic δ t₀ hTrial hBasic bScale : ℝ}
    (hK : ∀ i, 1 ≤ K i) (hwid : ∀ i, 0 < width i)
    (hc : 0 < c) (hD : 0 ≤ D) (hδ : 0 < δ)
    (hTrial_pos : 0 < hTrial) (hBasic_pos : 0 < hBasic) (hbScale : 0 < bScale) :
    ∃ restricted : ℕ → ℝ, (∀ j, 0 ≤ restricted j) ∧
    (∀ {A t : ℕ → ℝ}
      (hstart : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
      (_ht : ∀ i, 0 < t i) (γ h δ : ℝ)
      (g : Fin 3 → Fin 3 → ST → ℝ),
      0 < h → |δ| ≤ D → (∀ i j, ContDiff ℝ ∞ (g i j)) →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j) →
      ∀ a, (∀ i j x, |g i j (a, x)| ≤ D) →
      (∀ i j x, |deriv (fun b ↦ g i j (b, x)) a| ≤ D) →
      ∀ j {U : Space → ℂ},
      let W := fun ξ ↦ weightedLevelFrequencyWeight hstart t K γ h δ Cb (a, ξ)
      let F := smoothLevel γ (δ / 32) A t j a
      let Y := fun ξ ↦ (W ξ)⁻¹ • U ξ
      MemLp Y 2 volume →
      let V := levelRestrictedSourceSlice W F U
      ∃ hV : MemLp V 2 volume,
        let u := (𝓕⁻ (hV.toLp V) : Lp ℂ 2 (volume : Measure Space))
        let Q := levelMidpointActivatedSlice r (sourceScheduleScale h δ) g A (levelTransitionLo K width) (levelTransitionHi K width) a u
        let Tu := Q j - Q (j + 1)
        ∃ hTu : MemLp Tu 2 volume,
          ‖Real.exp (-F) • 𝓕 (hTu.toLp Tu)‖ ≤ restricted j * lpNorm Y 2 volume) ∧
    ∃ h, 0 < h ∧ h < hTrial ∧ h < hBasic ∧ h ≤ Real.exp (-1) ∧
      sourceScheduleScale h δ t₀ ≤ min 1 bScale ∧
      (4 * max 1 (3 * (1 + 100 * δ) * Cbasic * (restricted 0 + 1))) ^ 4 ≤ Real.log (1 / h) ∧
      ∀ s > t₀, sourceScheduleScale h δ s ≤ 1 := by
  have hbds (i : ℕ) := levelTransition_bounds (zero_lt_one.trans_le (hK i)) (hwid i)
  obtain ⟨restricted, hrestricted, hrestrict⟩ :=
    exists_weightedLevel_restricted_source_slice_bound
      (fun i ↦ (half_pos (zero_lt_one.trans_le (hK i))).le.trans (hbds i).1.le)
      (fun i ↦ (hbds i).2.1.trans (hbds i).2.2.1) hc hD
  refine ⟨restricted, hrestricted, ?_, ?_⟩
  · intro A t hs ht γ h δ g hh hδD hg hell a hg₀ hg₁ j U
    exact hrestrict hs ht K γ h δ Cb r g hh hδD hg hell a hg₀ hg₁ j
  · exact exists_graphJoin_firstCutoff_scale hTrial_pos hBasic_pos hδ hbScale
      (max 1 (3 * (1 + 100 * δ) * Cbasic * (restricted 0 + 1)))

/-- Select the cycle transitions from the frozen angular centers and widths.
The normalized kernel radius and the restricted-source witness are used together
when selecting the scale. -/
theorem exists_graph_join_first_cutoff_with_restricted_source
    {p : ℕ} (hp : 1 ≤ p) {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop)
    {strip cGap ε : ℝ} (hcGap : 0 < cGap) (hε : 0 < ε)
    (hw : ∀ i, cGap * Real.exp (-2 * strip * n i) ≤ w i)
    {radius c D M δ t₀ bScale hTrial hBasic Cbasic : ℝ} (hradius : 1 < radius)
    (hc : 0 < c) (hδ : 0 < δ) (hδD : |δ| ≤ D)
    (hbScale : 0 < bScale) (hTrial_pos : 0 < hTrial) (hBasic_pos : 0 < hBasic) :
    ∃ (Cb : ℝ) (σ : ℕ → ℕ),
      let K := fun i ↦ n (σ i) / (2 * Real.pi)
      let width := fun i ↦ w (σ i) / (2 * Real.pi)
      let r := (radius - 1) / 160
      0 < r ∧ 10 ≤ Cb ∧ 100 * M ≤ Cb ∧ StrictMono σ ∧ StrictMono K ∧ Tendsto K atTop atTop ∧
      100 * Cb < K 0 ∧ (∀ i, 1 ≤ K i ∧ 0 < width i ∧ 2 < K i / Cb) ∧
      (∀ i, 2 * strip * n (σ i) ≤ ε * n (σ i) ^ 16) ∧
      (∀ i, 10 ^ 5 * (p : ℝ) * Cb ^ 4 * K i < K (i + 1)) ∧
      (∀ i j, i < j → Cb ^ 2 * K i ≤ K j ∧ 4 * ((p : ℝ) + 1) * Cb ^ 2 * K i ≤ K j) ∧
      (∀ i k, k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i) →
        (2 * Real.pi) * k ∈ Icc (n (σ i) - w (σ i) / 2) (n (σ i) + w (σ i) / 2)) ∧
      (∀ {g : Fin 3 → Fin 3 → ST → ℝ} {a H : ℝ} {x ξ : Space} {i : ℕ},
        H ∈ Icc (0 : ℝ) 1 →
        (∀ z : Space, c * ‖z‖ ^ 2 ≤ ∑ j, ∑ k, g j k (a, x) * z j * z k) →
        (∀ j k, |g j k (a, x)| ≤ D) →
        let k := Real.sqrt (levelMetricSq (levelScheduleMetric g a x) (H • ξ))
        k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i) →
        H * japaneseBracket ξ ∈ Ioo (10 * K i / Cb) (Cb * K i / 10)) ∧
      ∃ restricted : ℕ → ℝ, (∀ j, 0 ≤ restricted j) ∧
      (∀ {A t : ℕ → ℝ}
      (hstart : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
      (_ht : ∀ i, 0 < t i) (γ h δ : ℝ)
      (g : Fin 3 → Fin 3 → ST → ℝ),
      0 < h → |δ| ≤ D → (∀ i j, ContDiff ℝ ∞ (g i j)) →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j) →
      ∀ a, (∀ i j x, |g i j (a, x)| ≤ D) →
      (∀ i j x, |deriv (fun b ↦ g i j (b, x)) a| ≤ D) →
      ∀ j {U : Space → ℂ},
      let W := fun ξ ↦ weightedLevelFrequencyWeight hstart t K γ h δ Cb (a, ξ)
      let F := smoothLevel γ (δ / 32) A t j a
      let Y := fun ξ ↦ (W ξ)⁻¹ • U ξ
      MemLp Y 2 volume →
      let V := levelRestrictedSourceSlice W F U
      ∃ hV : MemLp V 2 volume,
        let u := (𝓕⁻ (hV.toLp V) : Lp ℂ 2 (volume : Measure Space))
        let Q := levelMidpointActivatedSlice r (sourceScheduleScale h δ) g A (levelTransitionLo K width) (levelTransitionHi K width) a u
        let Tu := Q j - Q (j + 1)
        ∃ hTu : MemLp Tu 2 volume,
          ‖Real.exp (-F) • 𝓕 (hTu.toLp Tu)‖ ≤ restricted j * lpNorm Y 2 volume) ∧
      ∃ h, 0 < h ∧ h < hTrial ∧ h < hBasic ∧ h ≤ Real.exp (-1) ∧
        sourceScheduleScale h δ t₀ ≤ min 1 bScale ∧
        (4 * max 1 (3 * (1 + 100 * δ) * Cbasic * (restricted 0 + 1))) ^ 4 ≤ Real.log (1 / h) ∧
        ∀ s > t₀, sourceScheduleScale h δ s ≤ 1 := by
  let κ := 2 * Real.pi
  have hκ : 0 < κ := mul_pos zero_lt_two Real.pi_pos
  have hD : 0 ≤ D := (abs_nonneg _).trans hδD
  obtain ⟨Cb, hCb, hCbM, hgeometry⟩ :=
    exists_graphJoin_firstCutoff_threshold_factor (M := (100 * M) / 6) hc hD
  let lower := max (κ * (100 * Cb + 1)) (2 * strip / ε)
  obtain ⟨σ, hσ, hωmono, hωtop, _, hωmin, hωgap, hωsep, _⟩ :=
    exists_graphJoin_threshold_schedule (K₁ := lower) hn hp
      ((by norm_num : (1 : ℝ) ≤ 10).trans hCb)
  let K := fun i ↦ n (σ i) / κ
  let width := fun i ↦ w (σ i) / κ
  have hmargin (i : ℕ) : 100 * Cb + 1 ≤ K i := by
    apply (le_div_iff₀ hκ).mpr
    exact (mul_comm _ κ).le.trans ((le_max_left _ _).trans (hωmin i).2)
  have hK (i : ℕ) : 1 ≤ K i := by linarith only [hmargin i, hCb]
  have hKmono : StrictMono K := fun i j hij ↦
    (div_lt_div_iff_of_pos_right hκ).mpr (hωmono hij)
  have hwp (i : ℕ) : 0 < width i :=
    div_pos ((mul_pos hcGap (Real.exp_pos _)).trans_le (hw (σ i))) hκ
  have hsep (i : ℕ) : 2 < K i / Cb := by
    apply (lt_div_iff₀ ((by norm_num : (0 : ℝ) < 10).trans_le hCb)).mpr
    linarith only [hmargin i, hCb]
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
    exact (div_lt_div_iff_of_pos_right hκ).mpr (hωgap i)
  have hseparation (i j : ℕ) (hij : i < j) :
      Cb ^ 2 * K i ≤ K j ∧ 4 * ((p : ℝ) + 1) * Cb ^ 2 * K i ≤ K j := by
    dsimp only [K]
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hκ,
      div_le_div_iff_of_pos_right hκ]
    exact hωsep i j hij
  refine ⟨Cb, σ, div_pos (sub_pos.mpr hradius) (by norm_num), hCb, by linarith only [hCbM],
    hσ, hKmono, tendsto_cycle_centers_atTop hωtop,
    by linarith only [hmargin 0], fun i ↦ ⟨hK i, hwp i, hsep i⟩, hcenter, hgap, hseparation,
    (fun i _ hk ↦ levelTransition_cycles_mem_angular_plateau (n ∘ σ) (w ∘ σ) i hk), ?_, ?_⟩
  · intro g a H x ξ i hH hell hentry k hk
    exact hgeometry hH (hK i) (hwp i) hell hentry hk
  · exact exists_graph_join_initial_scale_of_restricted_source hK hwp hc hD hδ
      hTrial_pos hBasic_pos hbScale

/-- Choose the widths before the centers, and postpone the starting tail to accommodate
the count-zero coefficient tolerance. Each positive count meets the two lower time
bounds, the level-pair shift and curvature thresholds, and both coefficient tolerances. -/
theorem exists_graph_join_delayed_reconstruction_schedule
    {h δ c Cbasic aRequested : ℝ}
    {K restricted Drec budget shift τ delay₁ delay₂ Mcoef ε₁ ε₂ : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hK : ∀ i, 0 ≤ K i)
    (hDrec : 1 ≤ Drec 0)
    (hDrec₀ : Drec 0 = max 1 (3 * (1 + 100 * δ) * Cbasic * (restricted 0 + 1)))
    (hlog₀ : (4 * max 1 (3 * (1 + 100 * δ) * Cbasic * (restricted 0 + 1))) ^ 4 ≤
      Real.log (1 / h))
    (hbudget : ∀ i, 1 ≤ budget i) (hshift : ∀ i, 0 < shift i)
    (hτ : ∀ i, 0 < τ i) (hε₁ : ∀ i, 0 < ε₁ i) (hε₂ : ∀ i, 0 < ε₂ i) :
    ∃ (aₛ : ℝ) (t A : ℕ → ℝ)
      (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
      max aRequested 0 ≤ aₛ ∧ (∀ i, 0 < t i) ∧ (∀ i, 4 < A i) ∧
      StrictMono A ∧ Tendsto A atTop atTop ∧
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) ∧
      (∀ i, A i / 2 ≤ A i - Real.sqrt (A i)) ∧
      (∀ i, delay₁ i < A i / 2 ∧ delay₂ i < A i / 2) ∧
      (∀ i, max (max (K i ^ 16) ((levelReconstructionSum Drec (i + 1)) ^ 2))
        (max (Real.log (1 / shift i)) (4 * Real.log (10 ^ 6 * budget i))) <
          levelDelayLog h δ (A i / 2)) ∧
      (∀ i, budget i * Real.sqrt (levelDelayLog h δ (A i)) / A i < (10 ^ 6 : ℝ)⁻¹) ∧
      (∀ i a, A i - Real.sqrt (A i) ≤ a →
        K i ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ) ∧
        sourceScheduleScale h δ a < shift i ∧
        sourceScheduleScale h δ a < ε₁ (i + 1) ∧ sourceScheduleScale h δ a < ε₂ (i + 1) ∧
        budget i * sourceScheduleScale h δ a ^ (1 / 4 : ℝ) < (10 ^ 6 : ℝ)⁻¹ ∧
        budget i * sourceScheduleScale h δ a ^ (2 : ℕ) < (10 ^ 6 : ℝ)⁻¹ ∧
        |deriv (deriv (smoothLevel (100 * δ) (δ / 32) A t (i + 1))) a| < τ i) ∧
      let N := delayedLevelCount A hs
      (∀ a, 0 ≤ a → levelDelayLog h δ a ^ (-(1 / 2) : ℝ) *
        levelReconstructionSum Drec (N a) ≤ 1) ∧
      (∀ a, 0 < N a →
        sourceScheduleScale h δ a < ε₁ (N a) ∧ sourceScheduleScale h δ a < ε₂ (N a)) ∧
      (∀ a, aₛ ≤ a →

        let m := 365 + N a
        (c ^ (-(m : ℝ)) + c ^ (4 - (m : ℝ))) * Mcoef (N a) *
          sourceScheduleScale h δ a ^ ((m : ℝ) / 2 - 2 - (N a : ℝ) / 32 - 180) ≤ 1) ∧
      (∀ a, aₛ ≤ a →
        sourceScheduleScale h δ a < ε₁ (N a) ∧ sourceScheduleScale h δ a < ε₂ (N a)) := by
  let ε (i : ℕ) := min (ε₁ i) (ε₂ i) / 2
  let T (i : ℕ) := -Real.log (ε i / h) / δ
  let delay (i : ℕ) := max (max (delay₁ i) (delay₂ i)) (T (i + 1))
  have hε (i : ℕ) : 0 < ε i := half_pos (lt_min (hε₁ i) (hε₂ i))
  have hεlt (i : ℕ) : ε i < ε₁ i ∧ ε i < ε₂ i := by
    have hlt : ε i < min (ε₁ i) (ε₂ i) := half_lt_self (lt_min (hε₁ i) (hε₂ i))
    exact ⟨hlt.trans_le (min_le_left _ _), hlt.trans_le (min_le_right _ _)⟩
  have hzero := graphJoin_levelReconstructionSum_zero_sq_le_log (δ := δ) hh
    (zero_le_one.trans hDrec) hDrec₀.le hlog₀
  obtain ⟨aₛ, t, A, hs, hstart, ht, hA, hmono, hlim, hgap, hhalf, hdelay, hlog,
    hcost, hcurv, hcoef, htail⟩ :=
    exists_regular_schedule_weighted_level_delays K Drec budget shift delay τ Mcoef ε
      (100 * δ) c aRequested hh hδ hbudget hDrec hτ hε hzero
  refine ⟨aₛ, t, A, hs, hstart, ht, hA, hmono, hlim, hgap, hhalf, ?_,
    hlog, hcost, ?_, ?_, ?_, hcoef, ?_⟩
  · intro i
    exact ⟨((le_max_left _ _).trans (le_max_left _ _)).trans_lt (hdelay i),
      ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (hdelay i)⟩
  · intro i a ha
    obtain ⟨hk, hsh, hquarter, hsquare, _, _⟩ := level_delay_stage_bounds hh hδ hDrec
      (hK i) (hbudget i) (hshift i) (hA i) (hhalf i) (hlog i) (hcost i) ha
    have hT : T (i + 1) ≤ a :=
      ((le_max_right _ _).trans (hdelay i).le).trans ((hhalf i).trans ha)
    have hsmall := sourceScheduleScale_le_of_time_ge hh hδ (hε (i + 1)) hT
    exact ⟨hk, hsh, hsmall.trans_lt (hεlt (i + 1)).1, hsmall.trans_lt (hεlt (i + 1)).2,
      hquarter, hsquare, hcurv i a ha⟩
  · intro a ha
    refine level_reconstruction_bound_at_active_count hh hδ.le hDrec ht hs hgap hzero
      (fun i ↦ ?_) ha
    refine (((le_max_right _ _).trans (le_max_left _ _)).trans (hlog i).le).trans ?_
    simp only [levelDelayLog_eq hh]
    exact add_le_add (mul_le_mul_of_nonneg_left (hhalf i) hδ.le) le_rfl
  · intro a ha
    have hcount : 0 < (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs a).card := ha
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hcount.ne'
    have hmem : i ∈ sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs a := by
      rw [sourceActiveLevels_eq_range hs (monotone_smoothStageStart ht hgap), Finset.mem_range, hi]
      exact Nat.lt_succ_self i
    have hT : T (i + 1) ≤ a :=
      ((le_max_right _ _).trans (hdelay i).le).trans ((hhalf i).trans (mem_sourceActiveLevels.mp hmem))
    have hsmall := sourceScheduleScale_le_of_time_ge hh hδ (hε (i + 1)) hT
    change sourceScheduleScale h δ a < ε₁ (sourceActiveLevels _ hs a).card ∧
      sourceScheduleScale h δ a < ε₂ (sourceActiveLevels _ hs a).card
    rw [hi]
    exact ⟨hsmall.trans_lt (hεlt _).1, hsmall.trans_lt (hεlt _).2⟩
  · intro a ha
    exact ⟨(htail a ha).trans_lt (hεlt _).1, (htail a ha).trans_lt (hεlt _).2⟩
/-- A witnessed source bound for the fixed physical cutoffs determines the reconstruction
sequence, the positive-level budgets and scale thresholds, and the eventual graph tested
contraction. Its stage-zero entry is the constant used to choose the initial scale.
The kernel margin is spatial, and passage to later tails preserves the Fourier pairing. -/
theorem AdjointProfiles.exists_graph_join_tested_inverse_of_restricted_source
    {P δ Ωε J b Cbasic Cb c M D Dβ r R outer : ℝ} {p : ℕ} (F : AdjointProfiles 3 P)
    {Ω : Fin 2 → ℝ} {U : Set (Fin 3 → ℝ)} {Ssp : Set Space} {xExterior : Space}
    {K width : ℕ → ℝ}
    (hδ : 0 < δ) (hF : F.EnergyBounds δ Ω Ωε J) (hbasic : 0 ≤ Cbasic)
    (hSsp : IsCompact Ssp)
    (hc : 0 < c) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c)
    (hCb : 100 * M ≤ Cb) (hr : 0 < r) (hmargin : R + r < outer)
    (hball : ∀ x : ScalarCoordinates 3,
      (levelPhysicalCoordinates x).2 ∈ Metric.ball (0 : Space) outer → x.2 ∈ U)
    (hK : ∀ i, 1 ≤ K i) (hKm : Monotone K) (hwid : ∀ i, 0 < width i)
    (hsep : ∀ i, 2 < K i / Cb) (hδD : δ ≤ D) (hDβ : 0 ≤ Dβ)
    {restricted : ℕ → ℝ} (hrestricted : ∀ j, 0 ≤ restricted j)
    (hrestrict :
      ∀ {A t : ℕ → ℝ}
      (hstart : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
      (_ht : ∀ i, 0 < t i) (γ h δ : ℝ)
      (g : Fin 3 → Fin 3 → ST → ℝ),
      0 < h → |δ| ≤ D → (∀ i j, ContDiff ℝ ∞ (g i j)) →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j) →
      ∀ a, (∀ i j x, |g i j (a, x)| ≤ D) →
      (∀ i j x, |deriv (fun b ↦ g i j (b, x)) a| ≤ D) →
      ∀ j {U : Space → ℂ},
      let W := fun ξ ↦ weightedLevelFrequencyWeight hstart t K γ h δ Cb (a, ξ)
      let F := smoothLevel γ (δ / 32) A t j a
      let Y := fun ξ ↦ (W ξ)⁻¹ • U ξ
      MemLp Y 2 volume →
      let V := levelRestrictedSourceSlice W F U
      ∃ hV : MemLp V 2 volume,
        let u := (𝓕⁻ (hV.toLp V) : Lp ℂ 2 (volume : Measure Space))
        let Q := levelMidpointActivatedSlice r (sourceScheduleScale h δ) g A (levelTransitionLo K width) (levelTransitionHi K width) a u
        let Tu := Q j - Q (j + 1)
        ∃ hTu : MemLp Tu 2 volume,
          ‖Real.exp (-F) • 𝓕 (hTu.toLp Tu)‖ ≤ restricted j * lpNorm Y 2 volume) :
    let Drec₀ := max 1 (3 * (1 + 100 * δ) * Cbasic * (restricted 0 + 1))
      ∀ (Djet η Clarge GapCost : ℕ → ℝ), (∀ i, 1 ≤ Djet i) → (∀ i, 0 < η i) →
        (∀ i, 0 < Clarge i) → (∀ i, 0 ≤ GapCost i) →
        (∀ i, ∀ h > 0, ∀ θ s,
          s ∈ Icc (b + 100 * δ) (b + 100 * δ + (i + 1 : ℕ) * (δ / 32)) →
          ∀ u : ScalarCoordinates 3 → ℂ,
          IsAdjointTest U u → (∀ x ∈ tsupport u, carrierScale h δ x.1 < η i) →
          adjointLargeNorm (carrierScale h δ) u ≤
            Clarge i * (scalarL2Norm (F.operator δ Ω Ωε h θ s u) +
              adjointLowNorm (carrierScale h δ) u)) →
      ∃ (Drec budget shift τ : ℕ → ℝ),
        (∀ i, 1 ≤ Drec i) ∧ Drec 0 = Drec₀ ∧
        (∀ j, Drec j = levelTestReconstructionConstant
          (levelTestCoercivityConstant Cbasic Clarge (100 * δ) δ j) (restricted j + 1)) ∧
        (∀ i, 1 ≤ budget i) ∧
        (∀ i, 0 < shift i) ∧ (∀ i, 0 < τ i) ∧
      ∀ {h : ℝ} (θ : Fin 2 → AddCircle P),
        0 < h → h ≤ Real.exp (-1) →
        (4 * Drec₀) ^ 4 ≤ Real.log (1 / h) →
        ∀ (delay₁ delay₂ Mcoef ε₁ ε₂ : ℕ → ℝ) (aRequested : ℝ),
          (∀ i, 0 < ε₁ i) → (∀ i, 0 < ε₂ i) →
        ∃ (aₛ : ℝ) (t A : ℕ → ℝ)
          (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
          max aRequested 0 ≤ aₛ ∧ (∀ i, 0 < t i) ∧ (∀ i, 4 < A i) ∧
          StrictMono A ∧ Tendsto A atTop atTop ∧
          (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) ∧
          (∀ i, A i / 2 ≤ A i - Real.sqrt (A i)) ∧
          (∀ i, delay₁ i < A i / 2 ∧ delay₂ i < A i / 2) ∧
          (∀ i, max (max (K i ^ 16) ((levelReconstructionSum Drec (i + 1)) ^ 2))
            (max (Real.log (1 / shift i)) (4 * Real.log (10 ^ 6 * budget i))) <
              levelDelayLog h δ (A i / 2)) ∧
          (∀ i, budget i * Real.sqrt (levelDelayLog h δ (A i)) / A i < (10 ^ 6 : ℝ)⁻¹) ∧
          (∀ i a, A i - Real.sqrt (A i) ≤ a →
            K i ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ) ∧
            sourceScheduleScale h δ a < shift i ∧
            sourceScheduleScale h δ a < ε₁ (i + 1) ∧ sourceScheduleScale h δ a < ε₂ (i + 1) ∧
            budget i * sourceScheduleScale h δ a ^ (1 / 4 : ℝ) < (10 ^ 6 : ℝ)⁻¹ ∧
            budget i * sourceScheduleScale h δ a ^ (2 : ℕ) < (10 ^ 6 : ℝ)⁻¹ ∧
            |deriv (deriv (smoothLevel (100 * δ) (δ / 32) A t (i + 1))) a| < τ i) ∧
          (∀ a, 0 ≤ a → levelDelayLog h δ a ^ (-(1 / 2) : ℝ) *
            levelReconstructionSum Drec (delayedLevelCount A hs a) ≤ 1) ∧
          (∀ a, 0 < delayedLevelCount A hs a → let N := delayedLevelCount A hs
            sourceScheduleScale h δ a < ε₁ (N a) ∧ sourceScheduleScale h δ a < ε₂ (N a)) ∧
          (∀ a, aₛ ≤ a →
            let N := delayedLevelCount A hs
            let m := 365 + N a
            (c ^ (-(m : ℝ)) + c ^ (4 - (m : ℝ))) * Mcoef (N a) *
              sourceScheduleScale h δ a ^ ((m : ℝ) / 2 - 2 - (N a : ℝ) / 32 - 180) ≤ 1) ∧
          (∀ a, aₛ ≤ a → let N := delayedLevelCount A hs
            sourceScheduleScale h δ a < ε₁ (N a) ∧ sourceScheduleScale h δ a < ε₂ (N a)) ∧
        ∀ {a₀ : ℝ}, aₛ ≤ a₀ →
      let H := sourceScheduleScale h δ
      let N := delayedLevelCount A hs
      let B := fun i ↦ F.B δ Ω Ωε h θ i ∘ levelPhysicalCoordinates.symm
      let g := fun i l ↦ F.b δ Ω Ωε h θ i l ∘ levelPhysicalCoordinates.symm
      let V := fun z : ST ↦ (carrierScale h δ (levelPhysicalCoordinates.symm z).1)⁻¹ ^ 2 *
        F.V₀ δ h (levelPhysicalCoordinates.symm z).1 +
        F.W₀ δ Ω Ωε h θ (levelPhysicalCoordinates.symm z)
      (∀ v : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall (0 : Space) (R + r)),
        adjointBracketNorm (levelCoordinateTest v) +
          adjointTruncatedTimeNorm (carrierScale h δ) (levelCoordinateTest v) ≤
          Cbasic * scalarL2Norm (F.operator δ Ω Ωε h θ (b + 100 * δ) (levelCoordinateTest v))) →
      ∀ _hV : ContDiff ℝ ∞ V,
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ l, g i l z * ξ i * ξ l) →
      (∀ (z : ST) (ξ : Space), ∑ i, ∑ l, g i l z * ξ i * ξ l ≤ M ^ 2 * ‖ξ‖ ^ 2) →
      (∀ a x, x ∉ Ssp → ∀ i l, g i l (a, x) = g i l (a, xExterior)) →
      (∀ x, ContDiff ℝ 2 (fun a ↦ levelScheduleMetric g a x)) →
      (∀ a i l x, |g i l (a, x)| ≤ D) →
      (∀ a i l x, |deriv (fun s ↦ g i l (s, x)) a| ≤ D) →
      (∀ a > a₀,
        (∀ m : Fin 3, ∀ i l x,
          |deriv (fun s : ℝ ↦ g i l (a, x + s • levelRampSpatialDirection m)) 0| ≤ D) ∧
        (∀ i x, |B i (a, x)| ≤ Dβ) ∧
        (∀ x, |levelRampZerothCoefficient B b (a, x)| ≤ Dβ)) →
      (∀ a ≥ 0, let jet := fun x (k : Fin 3) ↦
          iteratedDeriv (k : ℕ) (fun s ↦ levelScheduleMetric g s x) a
        ContDiff ℝ ∞ jet ∧ ∀ k ≤ 2 * (N a + 13), ∀ x,
          ‖iteratedFDeriv ℝ k jet x‖ ≤ Djet (N a) ^ k * Djet (N a) / Real.sqrt (H a) ^ k) →
      let kernels := levelPhysicalCutoffKernels r H g (levelTransitionLo K width)
        (levelTransitionHi K width)
      let Popp := physicalLevelOperator B g V b
      let Q := fun i (v : ST → ℝ) ↦ v - physicalLevelKernelTest (kernels i) v
      let Wplus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb⁻¹
      let Wminus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb
      (∀ (w : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall (0 : Space) R)) (j : ℕ),
        let q := physicalLevelTestPairs H A kernels w
        let X := fun z : ST ↦ levelWeightedOutput (levelDelayLog h δ z.1)
          (fun ξ ↦ Real.log (Wplus (z.1, ξ))) (q 0 z.1) z.2
        let Y := fun z ↦ (Wminus z)⁻¹ • weightedLevelTestFourier (Popp w) z
        let gap := fun i (z : ST) ↦ levelRamp (A i) (Real.sqrt (A i)) z.1 *
          (Popp (Q i w) z - Q i (Popp w) z)
        let G := (if j = 0 then 0 else gap (j - 1)) - gap j
        lpNorm (weightedLevelTestFourier
          (physicalLevelWeightedTest (smoothLevel (100 * δ) (δ / 32) A t j) G))
          2 (sourceTailMeasure a₀) ^ 2 ≤
          ∫ a in {a | max j 1 ≤ N a}, GapCost (N a - 1) * H a ^ (1 / 4 : ℝ) *
            (lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 +
              lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2) ∂ν[a₀]) →
      ∀ {t₀ ηcut : ℝ} (graph : RegularGraphTrial h δ t₀) (hηcut : 0 < ηcut),
        let hr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
        let hrR := graph.joinCoefficientRadius_lt
        let Bg := graphGlobalDrift t₀ ηcut hr hrR graph.ψ
        let dg := graphGlobalMatrix t₀ ηcut hr hrR graph.ψ
        let P₀ := fun s ↦ graph.P (1 / (δ * H s))
        let W := graphGlobalPotential t₀ ηcut hr hrR p graph.ψ graph.V H P₀
        let Vpot := fun z : ST ↦ W z + H z.1 ^ (-2 : ℤ) * ((p : ℝ) * P₀ z.1 ^ (p - 1))
        (∀ q i, F.B δ Ω Ωε h θ i q = Bg (levelPhysicalCoordinates q) i) →
        (∀ q i j, F.b δ Ω Ωε h θ i j q = dg i j (levelPhysicalCoordinates q)) →
        (∀ a, F.V₀ δ h a = (p : ℝ) * P₀ a ^ (p - 1)) →
        (∀ q, F.W₀ δ Ω Ωε h θ q = W (levelPhysicalCoordinates q)) →
        b = graphTrialDensityRate p δ →
        graph.joinCoefficientRadius ≤ R →
        ∀ᶠ a in atTop,
          let hB := (graph.joinGeometry_metric_smooth hηcut).1
          let hd := (graph.joinGeometry_metric_smooth hηcut).2
          let Ωtrial := Ioi a ×ˢ Metric.ball (0 : Space) graph.joinCoefficientRadius
          let adj := weightedLevelWaveAdjoint (V := Vpot) Ωtrial hB
            (contDiff_backwardHalfDivergenceShift hB (-graphTrialDensityRate p δ)) hd
          ∃ S : E[a] →L[ℝ] E[a], ‖S‖ ≤ 1 ∧ (∀ f, S (J[a] f) = J[a] (S f)) ∧
            ∀ f (test : weightedLevelCompactTests Ωtrial),
              let l := fun z ↦ ((Wminus z)⁻¹ • S f z) * conj (weightedLevelTestFourier (adj test) z)
              let r := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) Wplus z • f z) *
                conj (weightedLevelTestFourier (test : ST → ℝ) z)
              Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
                (∫ z, (l z).re ∂sourceTailMeasure a) = ∫ z, (r z).re ∂sourceTailMeasure a := by
  have hD : 0 ≤ D := hδ.le.trans hδD
  have hCbp : 0 < Cb := by linarith only [hM, hCb]
  have hKp (i : ℕ) : 0 < K i := zero_lt_one.trans_le (hK i)
  have hsep' (i : ℕ) : 1 ≤ K i / (2 * Cb) := by
    rw [le_div_iff₀ (mul_pos zero_lt_two hCbp), one_mul]
    exact ((lt_div_iff₀ hCbp).mp (hsep i)).le
  intro Drec₀
  let L := fun j ↦ restricted j + 1
  have hL (j : ℕ) : 1 ≤ L j := le_add_of_nonneg_left (hrestricted j)
  intro Djet η Clarge GapCost hDjet hη hlarge hGapCost frozen
  obtain ⟨τ, hτ, hcoercive⟩ := F.exists_level_test_pair_coercivity_on_tail
    hδ hF hbasic hlarge frozen
  obtain ⟨Bad, hBad, hEncoding⟩ := exists_graphJoin_scheduled_midpoint_encoding
    hSsp hc hM hcM hCb hδ.le hr hK hKm hwid hDjet
  obtain ⟨ηsrc, hηsrc, hsource⟩ :=
    exists_graph_join_source_budget_of_restricted_slice hSsp hr hc hD hM hcM
      (show 6 * M < Cb by linarith only [hM, hCb]) hK hKm hwid hrestricted hrestrict Djet hDjet
  obtain ⟨Low, hLow, hlow⟩ := exists_physical_level_transition_adjointLowNorm_sq_le
    (C := Cb) hSsp hc hM hcM hCb hr hδ.le hK hwid hsep hDjet
  obtain ⟨Ramp, hRamp, hramp⟩ := exists_graphJoin_stagewise_ramp_budget
    hSsp hc hK hwid hsep' hM hcM hCb (fun i ↦ hDjet (i + 1)) hδ.le hD hDβ hr hmargin
  let k := levelTestCoercivityConstant Cbasic Clarge (100 * δ) δ
  have hk (j : ℕ) : 0 ≤ k j := by
    unfold k levelTestCoercivityConstant
    apply mul_nonneg (by positivity)
    split_ifs
    · exact hbasic
    · exact mul_nonneg (by norm_num) (hlarge _).le
  let Drec := fun j ↦ levelTestReconstructionConstant (k j) (L j)
  have hDrec (j : ℕ) : 1 ≤ Drec j := one_le_graphJoin_level_reconstruction_constant _ _
  have hDrec₀ : Drec 0 = Drec₀ := by
    simp only [Drec, Drec₀, L, k, levelTestReconstructionConstant, levelTestCoercivityConstant,
      Nat.cast_zero, zero_mul, add_zero, eq_self, ite_true, mul_assoc,
      abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 100) hδ.le)]
  let shift := fun i ↦ min (η i) (ηsrc (i + 1))
  have hshift (i : ℕ) : 0 < shift i := lt_min (hη i) (hηsrc (i + 1)).1
  obtain ⟨S, hS, hReconstruction, hStage⟩ := exists_graphJoin_level_error_budget (k := k)
    (C := Bad) (fun n ↦ zero_le_one.trans (hLow n)) hRamp hGapCost
  let budget := fun i ↦ S i + Ramp i
  have hSB (i : ℕ) : S i ≤ budget i := le_add_of_nonneg_right (hRamp i)
  have hRB (i : ℕ) : Ramp i ≤ budget i := le_add_of_nonneg_left (zero_le_one.trans (hS i))
  refine ⟨Drec, budget, shift, τ, hDrec, hDrec₀, (fun _ ↦ rfl), (fun i ↦ (hS i).trans (hSB i)), hshift,
    hτ, ?_⟩
  intro h θ hh hhsmall hlogZero delay₁ delay₂ Mcoef ε₁ ε₂ aRequested hε₁ hε₂
  have hBbudget (i : ℕ) : 1 ≤ budget i := (hS i).trans (hSB i)
  obtain ⟨aₛ, t, A, hs, hstart, ht, hA, hmono, hlim, hgap, hhalf, hdelay, hlog,
    hcost, hstage, hrecon, hactive, hcoef, htail⟩ :=
    exists_graph_join_delayed_reconstruction_schedule (restricted := restricted)
      (K := K) (c := c) (delay₁ := delay₁) (delay₂ := delay₂) (Mcoef := Mcoef)
      hh hδ (fun i ↦ (hKp i).le) (hDrec 0) hDrec₀ hlogZero hBbudget hshift hτ hε₁ hε₂
  refine ⟨aₛ, t, A, hs, hstart, ht, hA, hmono, hlim, hgap, hhalf, hdelay, hlog,
    hcost, hstage, hrecon, hactive, hcoef, htail, ?_⟩
  have hcurv (i : ℕ) (a : ℝ) (ha : A i - Real.sqrt (A i) ≤ a) :=
    (hstage i a ha).2.2.2.2.2.2
  intro a₀ hlate H N B g V
    basic hV hell hupp hext htime hg₀ hg₁ hcoeff hjet kernels Popp Q Wplus Wminus hPhysicalGap
    t₀ ηcut graph hηcut hr' hrR Bg dg P₀ W Vpot hBcoords hgcoords hRapid hSlow hb hR
  have ha₀ : 0 ≤ a₀ := (le_max_right aRequested 0).trans (hstart.trans hlate)
  have hzero := graphJoin_levelReconstructionSum_zero_sq_le_log (δ := δ) hh
    (zero_le_one.trans (hDrec 0)) hDrec₀.le hlogZero
  have hh₁ : h < 1 := hhsmall.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hA₁ (i : ℕ) : 1 ≤ A i := (by norm_num : (1 : ℝ) ≤ 4).trans (hA i).le
  have hbs (i : Fin 3) : ContDiff ℝ ∞ (B i) :=
    (hF.smooth_drift h hh θ i).comp levelPhysicalCoordinates.symm.contDiff
  have hg (i l : Fin 3) : ContDiff ℝ ∞ (g i l) :=
    (hF.smooth_metric h hh θ i l).comp levelPhysicalCoordinates.symm.contDiff
  let Bvec := fun z : ST ↦ WithLp.toLp 2 (fun i ↦ B i z)
  have hBvec : ContDiff ℝ ∞ Bvec :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr hbs)
  let hcs := contDiff_backwardHalfDivergenceShift hBvec (-b)
  have hscale (i : ℕ) (a : ℝ) (ha : A i - Real.sqrt (A i) ≤ a) :
      H a < η i ∧ H a < ηsrc (i + 1) :=
    graphJoin_scale_pair_lt_of_half_log hh hδ (hη i) (hηsrc (i + 1)).1 (hA i)
      (((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hlog i)) ha
  have hjetSmall (a : ℝ) (ha : 0 ≤ a) :
      let jet := fun x (k : Fin 3) ↦ iteratedDeriv (k : ℕ) (fun s ↦ levelScheduleMetric g s x) a
      ContDiff ℝ ∞ jet ∧ ∀ k ≤ 2 * (N a + 11), ∀ x,
        ‖iteratedFDeriv ℝ k jet x‖ ≤ Djet (N a) ^ k * Djet (N a) / Real.sqrt (H a) ^ k :=
    ⟨(hjet a ha).1, fun m hm ↦ (hjet a ha).2 m (by omega)⟩
  have hbudget (a : ℝ) (ha : 0 < N a) :=
    (graphJoin_level_budget_at_active_stage hs hh hδ ht (hDrec 0)
      (fun i ↦ (hKp i).le) hBbudget hshift hA hhalf hgap hlog hcost ha).2.2
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  let adjoint := weightedLevelWaveAdjoint (V := V) (Ioi a₀ ×ˢ Metric.closedBall (0 : Space) R) hBvec hcs hg
  have hAdj (w : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall (0 : Space) R)) :
      adjoint w = Popp w :=
    weightedLevelWaveAdjoint_eq_physicalLevelOperator hBvec hg b w
  obtain ⟨S, hS, _, _, hJ, _, hPair⟩ :=
    exists_weighted_level_wave_inverse hs ha₀ hh hh₁ hδ ht hDrec (fun i ↦ (hKp i).le) hBbudget
      hshift (fun i ↦ (hReconstruction i).trans (hSB i)) hA hhalf hgap hzero hlog hcost
      (Metric.closedBall (0 : Space) R) hBvec hcs hg hV (by
    intro w Uw
    have hUw : Uw = weightedLevelTestFourier (Popp w) :=
      congrArg weightedLevelTestFourier (hAdj w)
    let q := physicalLevelTestPairs H A kernels w
    let X := fun z : ST ↦ levelWeightedOutput (levelDelayLog h δ z.1)
      (fun ξ ↦ Real.log (Wplus (z.1, ξ))) (q 0 z.1) z.2
    let Y := fun z : ST ↦ (Wminus z)⁻¹ • weightedLevelTestFourier (Popp w) z
    obtain ⟨Tmax, hTmax, hfst, hqZero, hUZero, hInactive, hq, hX, hPairs, hBadOut⟩ :=
      hEncoding ht hA₁ hgap hs (γ := 100 * δ) (b := b) hh hhsmall ha₀ hbs hg hV hext
        htime hell hupp hjetSmall w
    refine ⟨Tmax, q, hTmax, hfst, hqZero, ?_, hInactive, hq, hX,
      (fun j _ ↦ hPairs j), ?_, ?_⟩
    · rw [hUw]
      exact hUZero
    · rw [hUw]
      exact hBadOut
    intro j _
    let T := Prod.fst '' tsupport (w : ST → ℝ)
    have hT : IsCompact T := w.property.2.1.image continuous_fst
    have hTime : T ⊆ Ioi a₀ := fun _ ⟨z, hz, hx⟩ ↦ hx ▸ (w.property.2.2 hz).1
    let wT : weightedLevelCompactTests (T ×ˢ Metric.closedBall (0 : Space) R) :=
      ⟨w, w.property.1, w.property.2.1, fun z hz ↦ ⟨⟨z, hz, rfl⟩, (w.property.2.2 hz).2⟩⟩
    have hws : tsupport (w : ST → ℝ) ⊆ T ×ˢ Metric.closedBall (0 : Space) R := wT.property.2.2
    obtain ⟨_, hY, _, hForce⟩ :=
      hsource ht hA₁ hgap hs (γ := 100 * δ) (b := b) hh hhsmall hδ.le
        (by rwa [abs_of_pos hδ]) ha₀ hbs hg hV hell hupp hg₀ hg₁ hext htime
        (fun i a ha ↦ (hscale i a ha).2.le)
        (fun a ha ↦ hjetSmall a (ha₀.trans ha)) w j
    have hSlices := graphJoin_annular_slices_of_level_coordinates hs ht hgap hh hh₁.le hδ.le
      ha₀ g (levelTransitionLo K width) (levelTransitionHi K width) w
      (weightedLevelTestFourier (Popp w)) hX hY
    let annX := fun a ↦ annularTailX (Finset.Icc 1 (N a)) (fun l ↦ K (l - 1))
      (fun l ↦ smoothStageIncrement A t δ (l - 1) a) ((100 * δ) * a) Cb (H a)
      (fun ξ ↦ weightedLevelTestFourier w (a, ξ))
      (fun ξ ↦ weightedLevelTestFourier (physicalLevelTimeDerivative w) (a, ξ))
    let annY := fun a ↦ annularTailY (Finset.Icc 1 (N a)) (fun l ↦ K (l - 1))
      (fun l ↦ smoothStageIncrement A t δ (l - 1) a) ((100 * δ) * a) Cb (H a)
      (fun ξ ↦ weightedLevelTestFourier (Popp w) (a, ξ))
    have hAnnX : annX =ᵐ[ν[a₀]] fun a ↦ lpNorm (fun ξ ↦ X (a, ξ)) 2 volume :=
      hSlices.mono fun a ha ↦ ha.2.2.2.1.symm
    have hAnnY : annY =ᵐ[ν[a₀]] fun a ↦ lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume :=
      hSlices.mono fun a ha ↦ ha.2.2.2.2.symm
    have memSliceNorm {E : Type} [NormedAddCommGroup E] {v : ST → E}
        (hv : MemLp v 2 (sourceTailMeasure a₀)) :
        MemLp (fun a ↦ lpNorm (fun ξ ↦ v (a, ξ)) 2 volume) 2 (ν[a₀]) := by
      have hi := (integrable_lpNorm_two_sq_and_integral_eq hv).1
      have hm := Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable
      simp only [Real.sqrt_sq lpNorm_nonneg] at hm
      apply (memLp_two_iff_integrable_sq_norm hm).2
      simpa only [Real.norm_of_nonneg lpNorm_nonneg] using hi
    have hannX : MemLp annX 2 (ν[a₀]) := MemLp.ae_eq hAnnX.symm (memSliceNorm hX)
    have hannY : MemLp annY 2 (ν[a₀]) := MemLp.ae_eq hAnnY.symm (memSliceNorm hY)
    have hco := hcoercive θ hh hr hmargin ha₀ hT hTime hball basic hKp hwid
      (fun i ↦ zero_lt_one.trans_le (hA₁ i)) ht hgap
      (fun i a ha ↦ (hscale i a ha).1) hcurv hc hell hV wT j
    have hcomm := physical_level_commutator_norm_le_ramp_add_gap (A := A) (t := t)
      (δ := δ) (γ := 100 * δ) (b := b) (a₀ := a₀) hr hT hH hHp hg hc hell hKp hwid hbs hV
      w.property.1 w.property.2.1 hws j
    have hUTime (a : ℝ) (ha : a ∉ T) (ξ : Space) :
        weightedLevelTestFourier (Popp w) (a, ξ) = 0 := by
      have hsupp := (physicalLevelOperator_test hbs hg hV b w.property.1).2
      have hz : (fun x : Space ↦ ((Popp w) (a, x) : ℂ)) = 0 := by
        funext x
        apply Complex.ofReal_eq_zero.mpr
        by_contra hn
        exact ha ⟨(a, x), hsupp (subset_tsupport _ hn), rfl⟩
      change (𝓕 (fun x : Space ↦ ((Popp w) (a, x) : ℂ))) ξ = 0
      rw [hz, Real.fourier_eq]
      simp only [Pi.zero_apply, smul_zero, integral_zero]
    have hlo := hlow (γ := 100 * δ) (U := weightedLevelTestFourier (Popp w))
      hh hhsmall ha₀ hA ht hgap hs hT hTime hg hext htime hell hupp
      w.property.1 w.property.2.1 hws j hjetSmall
      (hSlices.mono fun _ ha _ ↦ ⟨ha.1, ha.2.1, ha.2.2.1⟩) hannX hannY hUTime
    let active := {a | max j 1 ≤ N a}
    have hann (a : ℝ) (ha : a₀ < a) :
        0 ≤ a := ha₀.trans ha.le
    have hcoeff' (i : ℕ) (a : ℝ) (_ : a ∈ Icc (A i - Real.sqrt (A i)) (A i))
        (ha : a₀ < a) :
        |deriv H a / H a| ≤ D ∧ (∀ k l x, |g k l (a, x)| ≤ D) ∧
        (∀ k l x, |deriv (fun s ↦ g k l (s, x)) a| ≤ D) ∧
        (∀ m : Fin 3, ∀ k l x,
          |deriv (fun s : ℝ ↦ g k l (a, x + s • levelRampSpatialDirection m)) 0| ≤ D) ∧
        (∀ k x, |B k (a, x)| ≤ Dβ) ∧ (∀ x, |levelRampZerothCoefficient B b (a, x)| ≤ Dβ) := by
      refine ⟨?_, hg₀ a, hg₁ a, hcoeff a ha⟩
      change |deriv (sourceScheduleScale h δ) a / sourceScheduleScale h δ a| ≤ D
      rw [sourceScheduleScale_deriv_div hh, abs_neg, abs_of_pos hδ]
      exact hδD
    have hRampBudget (a : ℝ) (ha : 0 < N a) :
        0 ≤ delayedLevelError A Ramp h δ (N a) a ∧
        delayedLevelError A Ramp h δ (N a) a ≤ 2 * (10 ^ 6 : ℝ)⁻¹ := by
      rw [delayedLevelError_eq_mul]
      have hn : 0 ≤ H a ^ (1 / 4 : ℝ) +
          (if a ≤ A (N a - 1) then Real.sqrt (levelDelayLog h δ a) /
            (Real.sqrt (A (N a - 1))) ^ 2 else 0) := by
        split_ifs
        · exact add_nonneg (Real.rpow_nonneg (hHp a).le _)
            (div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
        · exact add_nonneg (Real.rpow_nonneg (hHp a).le _) le_rfl
      refine ⟨mul_nonneg (hRamp _) hn, ?_⟩
      have hu := (hbudget a ha).2
      rw [delayedLevelError_eq_mul] at hu
      exact (mul_le_mul_of_nonneg_right (hRB _) hn).trans hu
    have hRampInt := graphJoin_delayedLevelError_integrableOn hs hX hY hRampBudget j
    have hAeX := ae_mono (Measure.restrict_le_self (s := active) (μ := ν[a₀])) hAnnX
    have hAeY := ae_mono (Measure.restrict_le_self (s := active) (μ := ν[a₀])) hAnnY
    have hRampInt' : IntegrableOn (fun a ↦ delayedLevelError A Ramp h δ (N a) a *
        (annX a ^ 2 + annY a ^ 2)) active (ν[a₀]) := by
      refine hRampInt.congr ?_
      filter_upwards [hAeX, hAeY] with a hx hy
      rw [hx, hy]
    have hramps := hramp (budget := Ramp) (fun _ ↦ le_rfl) hA₁ ht hgap hs
      (γ := 100 * δ) (b := b) (U := weightedLevelTestFourier (Popp w)) hh hhsmall ha₀ hT hg hell
      (fun a x y hx hy i l ↦ (hext a x hx i l).trans (hext a y hy i l).symm)
      hbs hV w.property.1 w.property.2.1 hws hcoeff'
      (fun i a ha hLate ↦ by
        have hN : N a = i + 1 := (level_ramp_stage_weights ht hgap hs ha.1 ha.2 (100 * δ) δ).1
        obtain ⟨hm, hb⟩ := hjet a (hann a hLate)
        rw [hN] at hb
        exact ⟨htime, fun x ξ ↦ (levelScheduleMetric_sq g a x ξ).symm ▸ hupp (a, x) ξ, hm, hb⟩)
      (fun _ ↦ hSlices.mono fun _ ha _ ↦ ⟨ha.1, ha.2.1, ha.2.2.1⟩) hannX hannY
    have hRampNorm := ((hramps.2 j) hRampInt').2
    have hGapNorm := hPhysicalGap w j
    have hDens {f : ℝ → ℝ} :
        (∫ a in active, f a * (annX a ^ 2 + annY a ^ 2) ∂ν[a₀]) =
        ∫ a in active, f a * (lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 +
          lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2) ∂ν[a₀] := by
      apply integral_congr_ae
      filter_upwards [hAeX, hAeY] with a hx hy
      rw [hx, hy]
    rw [hDens] at hRampNorm
    have hLowNorm : (if j = 0 then 0 else
      adjointLowNorm H (levelCoordinateTest (physicalLevelWeightedTest
        (smoothLevel (100 * δ) (δ / 32) A t j)
        (physicalLevelCutoffDifference r H g (levelTransitionLo K width)
          (levelTransitionHi K width) A j w)))) ^ 2 ≤
      ∫ a in active, Low (N a) * H a ^ (6 : ℕ) *
        (lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 +
          lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2) ∂ν[a₀] := by
      rw [max_comm 1 j, hDens] at hlo
      split_ifs with hj
      · simpa only [hj, ite_true, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hlo
      · simpa only [hj, ite_false] using hlo
    have hco' := hco.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl (hcomm.trans_eq (add_comm _ _))) le_rfl) (hk j))
    simp only [← add_assoc] at hco'
    rw [Lp.norm_toLp, hUw]
    have hresult := graphJoin_level_sq_le_of_delayed_ramp hs hh hh₁.le hδ.le ha₀ hX hY hbudget
      (fun n ↦ zero_le_one.trans (hLow n)) hRamp hGapCost j
      (add_nonneg lpNorm_nonneg lpNorm_nonneg) (hk j) (zero_le_one.trans (hL j))
      (fun i hi ↦ (hStage i j hi).trans (hSB i))
      hco' hForce hGapNorm hRampNorm hLowNorm
    rw [Lp.norm_toLp] at hresult
    exact hresult)
  have hBvec_eq' : ∀ z i, Bvec z i = Bg z i := fun z i ↦
    by simpa only [Bvec, WithLp.ofLp_toLp, B, Function.comp_apply,
      levelPhysicalCoordinates.apply_symm_apply] using hBcoords (levelPhysicalCoordinates.symm z) i
  have hVcoords (q : ScalarCoordinates 3) :
      (carrierScale h δ q.1)⁻¹ ^ 2 * F.V₀ δ h q.1 + F.W₀ δ Ω Ωε h θ q =
        Vpot (levelPhysicalCoordinates q) :=
    graphJoin_adjointProfiles_endpoint_potential F Ω θ hRapid hSlow q
  have hg_eq : g = dg := (graphJoin_adjointProfiles_physical_coefficients
    F Ω θ hBcoords hgcoords hVcoords).2.1
  have hV_eq : V = Vpot := (graphJoin_adjointProfiles_physical_coefficients
    F Ω θ hBcoords hgcoords hVcoords).2.2
  have hd := (graph.joinGeometry_metric_smooth hηcut).2
  have hBg := (graph.joinGeometry_metric_smooth hηcut).1
  have hVpot : ContDiff ℝ ∞ Vpot := hV_eq ▸ hV
  apply graph_join_unified_eventually_tested_inverse_of_closed_ball hBg hBvec hBvec_eq' hd hVpot
    hR Wplus Wminus S hS hJ
  intro test f
  have hAdj :
      weightedLevelWaveAdjoint (V := V) (Ioi a₀ ×ˢ Metric.closedBall (0 : Space) R)
        hBvec (contDiff_backwardHalfDivergenceShift hBvec (-b)) hg test =
      weightedLevelWaveAdjoint (V := Vpot) (Ioi a₀ ×ˢ Metric.closedBall (0 : Space) R)
        hBvec (contDiff_backwardHalfDivergenceShift hBvec (-graphTrialDensityRate p δ)) hd test := by
    rw [weightedLevelWaveAdjoint_eq_physicalLevelOperator hBvec hg b,
      weightedLevelWaveAdjoint_eq_physicalLevelOperator hBvec hd (graphTrialDensityRate p δ)]
    change physicalLevelOperator (fun i z ↦ Bvec z i) g V b test =
      physicalLevelOperator (fun i z ↦ Bvec z i) dg Vpot (graphTrialDensityRate p δ) test
    rw [hg_eq, hV_eq, hb]
  simpa only [hAdj] using hPair test f

/-- With the prescribed kernel radius there is room for an enlarged test ball
within the original graph. The intermediate radius can be fixed from the trial
radius alone, before selecting the scale or the time tail. -/
theorem RegularGraphTrial.join_spatial_reconstruction_margin {h δ t₀ : ℝ}
    (graph : RegularGraphTrial h δ t₀) :
    graph.joinCoefficientRadius + (graph.r - 1) / 160 <
      graph.r - (graph.r - 1) / 16 ∧ graph.r - (graph.r - 1) / 16 < graph.r := by
  unfold joinCoefficientRadius
  constructor <;> linarith only [graph.radius_gt_one]

/-- A delay for the angular center controls the reciprocal cycle width from the
ramp start onward. The angular logarithmic requirement can be included among
the prescribed lower time bounds when choosing the same level-pair schedule. -/
theorem graph_join_inv_cycle_width_le_of_angular_delay
    {h δ A n w strip cGap ε a : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (hcGap : 0 < cGap) (hε : 0 ≤ ε)
    (hw : cGap * Real.exp (-2 * strip * n) ≤ w)
    (hcenter : 2 * strip * n ≤ ε * n ^ 16)
    (hdelay : (n ^ 16 - Real.log h⁻¹) / δ ≤ A / 2)
    (hhalf : A / 2 ≤ A - Real.sqrt A) (ha : A - Real.sqrt A ≤ a) :
    (w / (2 * Real.pi))⁻¹ ≤ (2 * Real.pi * cGap⁻¹) * sourceScheduleScale h δ a ^ (-ε) := by
  have hlog : n ^ 16 ≤ levelDelayLog h δ a := by
    have htime := (div_le_iff₀ hδ).mp (hdelay.trans (hhalf.trans ha))
    rw [levelDelayLog_eq hh]
    linarith only [htime]
  have hH : 0 < sourceScheduleScale h δ a := mul_pos hh (Real.exp_pos _)
  have hwidth : w⁻¹ ≤ cGap⁻¹ * sourceScheduleScale h δ a ^ (-ε) :=
    inv_width_le_rpow_of_threshold_log hH hcGap hε hw hcenter hlog
  rw [inv_div, div_eq_mul_inv]
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left hwidth (mul_nonneg zero_le_two Real.pi_pos.le)

end NLW
