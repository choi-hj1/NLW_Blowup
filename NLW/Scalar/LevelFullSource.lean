module

public import NLW.Scalar.LevelComplementSource
public import NLW.Scalar.LevelStartBounds

import NLW.Scalar.LevelGlobal
import NLW.Scalar.BackwardWaveOutput
import NLW.Scalar.BackwardWaveRange
import NLW.Scalar.WeightedFourierPhysical
import Mathlib.MeasureTheory.Function.L2Space

/-! # The forcing term of a compact level test

The Fourier source restrictions are combined on the same activated physical
cutoff, then integrated in time on the source tail.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "L₂" => Lp ℂ 2 (volume : Measure Space)
local notation "norm₂" f:arg => lpNorm f 2 (volume : Measure Space)

private theorem compact_ofReal {u : ST → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (fun z ↦ (u z : ℂ)) :=
  hu.mono fun _ hx hz ↦ hx (Complex.ofReal_eq_zero.mpr hz)

private theorem smooth_ofReal {u : ST → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun z ↦ (u z : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hu

private theorem activatedSlice_congr_ae (r : ℝ) (H : ℝ → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (A lo hi : ℕ → ℝ) (a : ℝ)
    {u v : Space → ℂ} (h : u =ᵐ[volume] v) (j : ℕ) :
    levelMidpointActivatedSlice r H g A lo hi a u j =ᵐ[volume]
      levelMidpointActivatedSlice r H g A lo hi a v j := by
  cases j with
  | zero => exact h
  | succ i =>
    filter_upwards [h] with x hx
    have hI : (∫ y, (levelMidpointLowKernel r H g (lo i) (hi i) ((a, x), y) : ℂ) * u y) =
        ∫ y, (levelMidpointLowKernel r H g (lo i) (hi i) ((a, x), y) : ℂ) * v y :=
      integral_congr_ae (h.mono fun y hy ↦ congrArg (_ * ·) hy)
    simp only [levelMidpointActivatedSlice, Pi.smul_apply, levelMidpointHighCutoffSlice, hx, hI]

private theorem fourier_weightedTest (F : ℝ → ℝ) (u : ST → ℝ) (z : ST) :
    weightedLevelTestFourier (physicalLevelWeightedTest F u) z =
      Real.exp (-F z.1) • weightedLevelTestFourier u z := by
  simp only [weightedLevelTestFourier, physicalLevelWeightedTest, Real.fourier_eq,
    Complex.ofReal_mul, ← Complex.real_smul, smul_comm _ (Real.exp (-F z.1)), integral_smul]

/-- The weighted proper cutoff on a smooth compact source agrees with the
Fourier operator obtained by taking its inverse and forward transforms in L². -/
theorem physicalLevelWeightedSource_slice_norm
    (r : ℝ) (H F : ℝ → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ) (A lo hi : ℕ → ℝ)
    (j : ℕ) (a : ℝ) {u : ST → ℝ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hk : ContDiff ℝ ∞ (physicalLevelCutoffDifference r H g lo hi A j u))
    (hkc : HasCompactSupport (physicalLevelCutoffDifference r H g lo hi A j u))
    (hU : MemLp (fun ξ ↦ weightedLevelTestFourier u (a, ξ)) 2 volume)
    (hS : let v := (𝓕⁻ (hU.toLp _) : L₂)
          let Q := levelMidpointActivatedSlice r H g A lo hi a v
          MemLp (Q j - Q (j + 1)) 2 volume) :
    let v := (𝓕⁻ (hU.toLp _) : L₂)
    let Q := levelMidpointActivatedSlice r H g A lo hi a v
    norm₂ (fun ξ ↦ weightedLevelTestFourier (physicalLevelWeightedTest F
      (physicalLevelCutoffDifference r H g lo hi A j u)) (a, ξ)) =
      ‖Real.exp (-F a) • 𝓕 (hS.toLp (Q j - Q (j + 1)))‖ := by
  intro v Q
  let f := weightedPhysicalTestSlice _ (smooth_ofReal hu) (compact_ofReal huc) a
  have hUeq : hU.toLp _ = (𝓕 f).toLp 2 := by
    apply Lp.ext
    exact hU.coeFn_toLp.trans
      (((𝓕 f).coeFn_toLp (by norm_num) volume).trans
        (.of_forall fun ξ ↦ by rw [SchwartzMap.fourier_coe]; rfl)).symm
  have hv : v = f.toLp 2 := by
    dsimp only [v]
    rw [hUeq, ← SchwartzMap.toLp_fourier_eq, FourierTransform.fourierInv_fourier_eq]
  have hae : (v : Space → ℂ) =ᵐ[volume] fun x ↦ (u (a, x) : ℂ) :=
    hv ▸ f.coeFn_toLp (by norm_num) volume
  have hcut : Q j - Q (j + 1) =ᵐ[volume]
      fun x ↦ (physicalLevelCutoffDifference r H g lo hi A j u (a, x) : ℂ) := by
    rw [physicalLevelCutoffDifference_ofReal_eq_activatedSlice_sub]
    exact (activatedSlice_congr_ae r H g A lo hi a hae j).sub
      (activatedSlice_congr_ae r H g A lo hi a hae (j + 1))
  have he : norm₂ (Q j - Q (j + 1)) = norm₂ (fun x ↦
      (physicalLevelCutoffDifference r H g lo hi A j u (a, x) : ℂ)) := by
    unfold lpNorm
    rw [eLpNorm_congr_ae hcut]
  rw [norm_smul, Lp.norm_fourier_eq, Lp.norm_toLp, toReal_eLpNorm, he]
  simp_rw [fourier_weightedTest]
  change norm₂ (Real.exp (-F a) • 𝓕 (fun x ↦
    (physicalLevelCutoffDifference r H g lo hi A j u (a, x) : ℂ))) = _
  rw [lpNorm_const_smul]
  congr 1
  -- The classical Fourier transform and its L² extension coincide on the cut test.
  let k := weightedPhysicalTestSlice _ (smooth_ofReal hk) (compact_ofReal hkc) a
  have hkn : norm₂ (𝓕 (k : Space → ℂ)) = ‖(𝓕 k).toLp 2‖ := by
    rw [← SchwartzMap.fourier_coe]
    rw [SchwartzMap.norm_toLp, toReal_eLpNorm]
  change norm₂ (𝓕 (k : Space → ℂ)) = norm₂ (k : Space → ℂ)
  rw [hkn, ← SchwartzMap.toLp_fourier_eq, Lp.norm_fourier_eq]
  rw [SchwartzMap.norm_toLp, toReal_eLpNorm]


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

/-- On one common schedule the full forcing of every compact level test,
including levels zero and one, is controlled by the inverse-weighted source.
The scale thresholds are selected from the symbol seminorm budgets before
the start times are chosen. At stage `n` the threshold controls the
complementary source simultaneously for every active level. The two
Fourier restrictions recover the full differential adjoint source. -/
theorem exists_weightedLevel_full_source_bound
    {S Sf : Set Space} (hS : IsCompact S) (hSf : IsCompact Sf)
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
            LevelScaledFrequencyBounds Sf (H a) (Err (N a)) a (N a + 11) p) →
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
    exists_weightedLevel_complement_source_slice_bound (n := n) hS hSf hr hlo hhi
      hc hD hK hKm hC hCb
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
        (fun i hi ↦ (hd i hi).2.2) hUm hYa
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

/-- For the compact adjoint test at a scheduled level, the shifted
differential operator splits into the weighted forcing and commutator.
The cutoff of the original differential adjoint is exactly the forcing
profile bounded by the full-source estimate. -/
theorem physicalLevelTransition_adjoint_forcing
    {r R c γ δ b : ℝ} {x₀ : Space} {T : Set ℝ} {H : ℝ → ℝ}
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    {K width A t : ℕ → ℝ} {U : Set (Fin 3 → ℝ)}
    (hr : 0 < r) (hT : IsCompact T) (hTpos : T ⊆ Ioi (0 : ℝ))
    (hball : ∀ x : ScalarCoordinates 3,
      (levelPhysicalCoordinates x).2 ∈ Metric.closedBall x₀ (R + r) → x.2 ∈ U)
    (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i k, ContDiff ℝ ∞ (g i k)) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hK : ∀ i, 0 < K i) (hwidth : ∀ i, 0 < width i)
    (hA : ∀ i, 4 < A i) (ht : ∀ i, 0 < t i)
    (hgap : ∀ i, A i + t i + 10 < A (i + 1) / 2)
    (w : weightedLevelCompactTests (T ×ˢ Metric.closedBall x₀ R)) (j : ℕ) :
    let F := smoothLevel γ (δ / 32) A t j
    let cutoff := physicalLevelCutoffDifference r H g (levelTransitionLo K width)
      (levelTransitionHi K width) A j
    let P := physicalLevelOperator B g V b
    let v := physicalLevelWeightedTest F (cutoff w)
    IsAdjointTest U (levelCoordinateTest v) ∧
    (∀ i, j = i + 1 → tsupport v ⊆ Prod.fst ⁻¹' Ioi (levelEstimateStart A i)) ∧
    scalarTimeShiftedOperator (fun i ↦ B i ∘ levelPhysicalCoordinates)
      (fun i k ↦ g i k ∘ levelPhysicalCoordinates) (V ∘ levelPhysicalCoordinates)
      (fun a ↦ b + deriv F a) (levelCoordinateTest v) =
        levelCoordinateTest (physicalLevelWeightedTest F (cutoff (P w))) +
          levelCoordinateTest (physicalLevelWeightedTest F (P (cutoff w) - cutoff (P w))) := by
  intro F cutoff P v
  obtain ⟨hv, hvc, hvs, hvlate⟩ := physicalLevelWeightedTest_transition_test
    (γ := γ) (ν := δ / 32) hr hT hH hHp hg hc hEll hK hwidth hA ht hgap
      w.property.1 w.property.2.1 w.property.2.2 j
  refine ⟨isAdjointTest_levelCoordinateTest hTpos hball hv hvc hvs, hvlate, ?_⟩
  have hlo (i : ℕ) : 0 ≤ levelTransitionLo K width i :=
    (half_pos (hK i)).le.trans (levelTransition_bounds (hK i) (hwidth i)).1.le
  have hhi (i : ℕ) : levelTransitionLo K width i < levelTransitionHi K width i :=
    (levelTransition_bounds (hK i) (hwidth i)).2.1.trans
      (levelTransition_bounds (hK i) (hwidth i)).2.2.1
  obtain ⟨hk, _, _⟩ := physicalLevelCutoffDifference_test hr hT hH hHp hg hc hEll hlo hhi
    w.property.1 w.property.2.1 w.property.2.2 j
  have hop := scalarTimeShiftedOperator_weightedLevelCoordinateTest (V := V) hB hg
    (contDiff_smoothLevel γ (δ / 32) A t j) hk b
  calc
    _ = levelCoordinateTest (physicalLevelWeightedTest F (P (cutoff w))) := hop
    _ = _ := by
      funext x
      simp only [levelCoordinateTest, physicalLevelWeightedTest, Pi.add_apply, Pi.sub_apply,
        Complex.ofReal_mul, Complex.ofReal_sub]
      ring

end NLW
