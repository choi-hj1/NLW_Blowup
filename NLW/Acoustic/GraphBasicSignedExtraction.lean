module

public import NLW.Acoustic.GraphBasicTransportLimit
public import NLW.Acoustic.GraphJoinMeasureExclusion
import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.GraphJoinMeasureExclusion
import all NLW.Scalar.LevelPhysicalTests
import all NLW.Scalar.LevelTimeCutoff
import all NLW.Acoustic.GraphJoinRealizedSigned
import all NLW.Scalar.FreeFrequency
import all NLW.Scalar.WeylLimitPositivity
import all NLW.Scalar.AdjointWeightedPairing
import all NLW.Scalar.AdjointLowSpacetime
import NLW.Scalar.JoinCycles

/-! # The transpose correction for basic graph-join tests

The shifted paired balance can be expressed using the cutoff of the input
transport, or equivalently the commutator of transport and the ramped cutoff.
For normalized forward tests, a saturated carrier estimate gives compactness
of the actual high transport component together with the full displacement
bracket, and hence positive sign measures on the two closed frequency faces.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexOrder ContDiff FourierTransform Topology

namespace NLW

local notation "ST" => ℝ × Space

/-- Half-divergence transport in the physical chart. -/
@[expose] def graphBasicPhysicalTransport (B : Fin 3 → ST → ℝ) (w : ST → ℝ) : ST → ℝ :=
  scalarTransport (fun i ↦ B i ∘ levelPhysicalCoordinates)
    (w ∘ levelPhysicalCoordinates) ∘ levelPhysicalCoordinates.symm

private theorem graphBasicPhysicalTransport_test {B : Fin 3 → ST → ℝ} {w : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    ContDiff ℝ ∞ (graphBasicPhysicalTransport B w) ∧
      tsupport (graphBasicPhysicalTransport B w) ⊆ tsupport w := by
  let e := levelPhysicalCoordinates
  have ht := isTest_transport (fun i ↦ (hB i).comp e.contDiff)
    (show IsTest (w ∘ e) from ⟨hw.comp e.contDiff, hwc.comp_homeomorph e.toHomeomorph⟩)
  refine ⟨ht.1.comp e.symm.contDiff, ?_⟩
  change tsupport (scalarTransport (fun i ↦ B i ∘ e) (w ∘ e) ∘ e.symm.toHomeomorph) ⊆ tsupport w
  rw [tsupport_comp_eq_preimage]
  intro z hz
  change e.symm z ∈ tsupport (scalarTransport (fun i ↦ B i ∘ e) (w ∘ e)) at hz
  by_contra hn
  have hn' : e.symm z ∉ tsupport (w ∘ e.toHomeomorph) := by
    rw [tsupport_comp_eq_preimage]
    change e (e.symm z) ∉ tsupport w
    rwa [e.apply_symm_apply]
  have hw₀ : w ∘ e =ᶠ[𝓝 (e.symm z)] 0 := notMem_tsupport_iff_eventuallyEq.mp hn'
  have hd := hw₀.fderiv (𝕜 := ℝ)
  have hm (i : Fin 3) : fderiv ℝ ((B i ∘ e) • (w ∘ e)) =ᶠ[𝓝 (e.symm z)]
      fderiv ℝ (0 : ScalarCoordinates 3 → ℝ) :=
    (show (B i ∘ e) • (w ∘ e) =ᶠ[𝓝 (e.symm z)] 0 from hw₀.mono fun y hy ↦ by
      change (B i ∘ e) y • (w ∘ e) y = 0
      change (w ∘ e) y = 0 at hy
      rw [hy, smul_zero]).fderiv
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
  filter_upwards [hd, eventually_all.mpr hm] with y hy hmul
  simp only [fderiv_zero, smul_eq_mul] at hy hmul
  simp [scalarTransport, scalarSkewDirection, hy, hmul]

private theorem integral_graphBasicPhysicalTransport_mul_eq_neg
    {B : Fin 3 → ST → ℝ} {u w : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    (∫ z, graphBasicPhysicalTransport B u z * w z) = -(∫ z, u z * graphBasicPhysicalTransport B w z) := by
  let e := levelPhysicalCoordinates
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [← levelPhysicalCoordinates_measurePreserving.integral_comp he
    (fun z ↦ graphBasicPhysicalTransport B u z * w z),
    ← levelPhysicalCoordinates_measurePreserving.integral_comp he
      (fun z ↦ u z * graphBasicPhysicalTransport B w z)]
  have h := integral_scalarTransport_pair_eq_neg (ContinuousLinearMap.mul ℝ ℝ)
    (fun i ↦ (hB i).comp e.contDiff) (hu.comp e.contDiff) (huc.comp_homeomorph e.toHomeomorph)
    (hw.comp e.contDiff) (hwc.comp_homeomorph e.toHomeomorph)
  change (∫ x, scalarTransport (fun i ↦ B i ∘ e) (u ∘ e) x * w (e x)) =
    -(∫ x, u (e x) * scalarTransport (fun i ↦ B i ∘ e) (w ∘ e) x) at h
  simpa only [graphBasicPhysicalTransport, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    using h

/-- In a pairing as in (8.21), with the ramp of the formal proof: the transpose correction can be
 paired against the cutoff of the actual transport velocity, without a bound on the full velocity.
 Equivalently it is `2c` times (`c` is the shift) the paired first-order commutator. -/
theorem integral_ramped_transport_eq_cutoff_velocity_and_commutator
    {r A R lo hi c radius : ℝ} {H : ℝ → ℝ} {T : Set ℝ} {x₀ : Space}
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {w : ST → ℝ}
    (hr : 0 < r) (hT : IsCompact T) (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ T ×ˢ Metric.closedBall x₀ radius) :
    let S (u : ST → ℝ) (z : ST) := levelRamp A R z.1 * levelMidpointHighCutoff r H g lo hi u z
    let D := graphBasicPhysicalTransport B
    (∫ z, D (S w) z * w z) = -(∫ z, S (D w) z * w z) ∧
      (∫ z, (D (S w) z - S (D w) z) * w z) = 2 * (∫ z, D (S w) z * w z) := by
  intro S D
  have hS {u : ST → ℝ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
      (hus : tsupport u ⊆ T ×ˢ Metric.closedBall x₀ radius) :
      ContDiff ℝ ∞ (S u) ∧ HasCompactSupport (S u) := by
    refine ⟨((contDiff_levelRamp A R).comp contDiff_fst).mul
      (levelMidpointHighCutoff_test hr hT.isClosed hH hHp hg hc hell hlo hhi hu huc hus).1, ?_⟩
    exact (hasCompactSupport_levelMidpointHighCutoff hr hT hus
      (H := H) (g := g) (lo := lo) (hi := hi)).mul_left
  obtain ⟨hSw, hSwc⟩ := hS hw hwc hws
  obtain ⟨hDw, hDws⟩ := graphBasicPhysicalTransport_test hB hw hwc
  have hDwc := hwc.of_isClosed_subset (isClosed_tsupport _) hDws
  have hDs := integral_graphBasicPhysicalTransport_mul_eq_neg hB hSw hSwc hw hwc
  have hsym := integral_ramped_midpoint_mul_comm (A := A) (R := R) hr hT hH hHp hg hc hell hlo hhi
    hw hDw hwc hDwc hws (hDws.trans hws)
  change (∫ z, S w z * D w z) = ∫ z, S (D w) z * w z at hsym
  rw [hsym] at hDs
  refine ⟨hDs, ?_⟩
  have h₁ : Integrable (fun z ↦ D (S w) z * w z) :=
    ((graphBasicPhysicalTransport_test hB hSw hSwc).1.continuous.mul hw.continuous).integrable_of_hasCompactSupport
      hwc.mul_left
  have h₂ : Integrable (fun z ↦ S (D w) z * w z) :=
    (((hS hDw hDwc (hDws.trans hws)).1.continuous).mul hw.continuous).integrable_of_hasCompactSupport
      hwc.mul_left
  simp only [sub_mul]
  rw [integral_sub h₁ h₂, hDs]
  ring

/-- For the bound of `Π₁ D w` in Lemma 8.8: the cutoff used in the large-shift Fourier fields also
bounds the basic time velocity, using only the truncated time norm. It does not require a uniform
bound on the uncut time derivative. -/
theorem lpNorm_graph_join_basic_high_time_velocity_le
    {H : ℝ → ℝ} (hH : Measurable H) (hHp : ∀ a, 0 ≤ H a)
    {v : ScalarCoordinates 3 → ℂ} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) :
    let Y (z : ST) := graphJoinSignedCutoff (H z.1) z.2 • scalarSpatialFourier (scalarTimeDeriv v) z
    Measurable Y ∧ MemLp Y 2 volume ∧ lpNorm Y 2 volume ≤ adjointTruncatedTimeNorm H v := by
  intro Y
  let U := scalarSpatialFourier (scalarTimeDeriv v)
  let W (z : ST) := min 1 (H z.1 * scalarBracketFrequency z.2) • U z
  have hdt : ContDiff ℝ ∞ (scalarTimeDeriv v) :=
    (hv.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdtc : HasCompactSupport (scalarTimeDeriv v) :=
    hvc.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ (1, 0))
  have hUm : Measurable U := measurable_scalarSpatialFourier hdt.continuous
  have hU : MemLp U 2 volume := memLp_scalarSpatialFourier_test hdt hdtc
  have hQ : Measurable (fun z : ST ↦ graphJoinSignedCutoff (H z.1) z.2) :=
    continuous_graph_join_signed_cutoff.measurable.comp ((hH.comp measurable_fst).prodMk measurable_snd)
  have hbr : Continuous (fun z : ST ↦ scalarBracketFrequency z.2) := by
    unfold scalarBracketFrequency
    fun_prop
  have hWm : Measurable W :=
    (measurable_const.min ((hH.comp measurable_fst).mul hbr.measurable)).smul hUm
  have hnonneg (z : ST) : 0 ≤ min 1 (H z.1 * scalarBracketFrequency z.2) :=
    le_min zero_le_one (mul_nonneg (hHp _) (Real.sqrt_nonneg _))
  have hW : MemLp W 2 volume := by
    apply hU.mono hWm.aestronglyMeasurable
    exact .of_forall fun z ↦ by
      change ‖min 1 (H z.1 * scalarBracketFrequency z.2) • U z‖ ≤ ‖U z‖
      rw [norm_smul, Real.norm_of_nonneg (hnonneg z)]
      exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)
  have hdom (z : ST) : ‖Y z‖ ≤ ‖W z‖ := by
    change ‖graphJoinSignedCutoff (H z.1) z.2 • U z‖ ≤ _
    by_cases hz : H z.1 * scalarBracketFrequency z.2 ≤ 1
    · rw [graph_join_signed_cutoff_zero hz, zero_smul, norm_zero]
      exact norm_nonneg _
    · change _ ≤ ‖min 1 (H z.1 * scalarBracketFrequency z.2) • U z‖
      rw [min_eq_left (le_of_not_ge hz), one_smul, norm_smul,
        Real.norm_of_nonneg (graph_join_signed_cutoff_mem _ _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (graph_join_signed_cutoff_mem _ _).2
  refine ⟨hQ.smul hUm, hW.mono (hQ.smul hUm).aestronglyMeasurable (.of_forall hdom), ?_⟩
  rw [show adjointTruncatedTimeNorm H v = lpNorm W 2 volume from
    scalarL2Norm_eq_lpNorm hWm.aestronglyMeasurable]
  exact (lpNorm_mono_real hW.norm hdom).trans_eq (lpNorm_norm hWm.aestronglyMeasurable 2)

/-- The large-shift estimate at the basic shift can only rule out a basic
normalized obstruction if there is additional control of its low residual
row. In fact it forces a positive lower bound on that row. -/
theorem eventually_graph_join_basic_lowNorm_ge_of_large_estimate
    {H : ℕ → ℝ → ℝ} {v : ℕ → ScalarCoordinates 3 → ℂ} {f : ℕ → ℝ} {C : ℝ}
    (hC : 0 < C) (hn : ∀ n, adjointBracketNorm (v n) = 1)
    (hf : Tendsto f atTop (𝓝 0))
    (hlarge : ∀ᶠ n in atTop,
      adjointLargeNorm (H n) (v n) ≤ C * (f n + adjointLowNorm (H n) (v n))) :
    ∀ᶠ n in atTop, 1 / (2 * C) ≤ adjointLowNorm (H n) (v n) := by
  have hc : 0 < 1 / (2 * C) := by positivity
  filter_upwards [hlarge, hf.eventually_lt_const hc] with n hle hsmall
  have h₁ : 1 ≤ adjointLargeNorm (H n) (v n) := by
    unfold adjointLargeNorm
    rw [hn n]
    exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have h₂ := (div_le_iff₀ hC).2 (by simpa only [mul_comm C] using h₁.trans hle)
  have he : 1 / C = 2 * (1 / (2 * C)) := by field_simp
  rw [he] at h₂
  linarith only [h₂, hsmall]

local notation "CT" => ScalarCoordinates 3
local notation "mST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

/-- Lemma B.9, for the second component in Lemma 8.8: the actual cutoff transport component
satisfies both tightness conditions for Weyl extraction. The input is a saturated carrier bound,
rather than the full transport norm of the large-shift tests. -/
theorem graph_join_basic_high_transport_tightness
    {r δ : ℝ} (hδ : 0 ≤ δ) {h : ℕ → ℝ} (hh : ∀ n, h n ∈ Ioc (0 : ℝ) 1)
    (hh₀ : Tendsto h atTop (𝓝 0)) {v : ℕ → CT → ℂ}
    (hv : ∀ n, IsAdjointTest (graphJoinTestBall r) (v n))
    {B : ℕ → Fin 3 → CT → ℝ} (hB : ∀ n i, ContDiff ℝ ∞ (B n i))
    (κ : SchwartzMap Space ℂ) (hκ : ∀ x ∈ Metric.ball (0 : Space) r, κ x = 1) :
    let H n := carrierScale (h n) δ
    let D n := scalarTransport (B n) (v n)
    let χ (t : ℝ) := Real.smoothTransition (t - 1)
    let W n (z : ST) := carrierR (H n z.1) (adjointAngularFrequency z.2) • scalarSpatialFourier (D n) z
    let Y n (z : ST) := carrierP χ (H n z.1) z.2 • scalarSpatialFourier (D n) z
    (∃ M, ∀ n, lpNorm (W n) 2 mST ≤ M) →
    (∀ n, Measurable (Y n)) ∧ free_of_bounded_frequencies mST Y ∧
    Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
      (fun p : ℝ × Space × Space ↦ FourierTransform.fourier (κ : Space → ℂ) p.2.1) (Y n) - Y n)
      2 mST) atTop (𝓝 0) := by
  intro H D χ W Y hM
  let s n := compactDriftVelocitySlice (hB n) (hv n).1 (hv n).2.1
  have hsm n := measurable_compactDriftVelocitySlice (hB n) (hv n).1 (hv n).2.1
  have hd n := isTest_transport (hB n) (show IsTest (v n) from ⟨(hv n).1, (hv n).2.1⟩)
  have hF (n : ℕ) (z : ST) : (FourierTransform.fourier (s n z.1) : SchwartzMap Space ℂ) z.2 =
      scalarSpatialFourier (D n) z := by
    rw [SchwartzMap.fourier_coe]
    change FourierTransform.fourier (s n z.1 : Space → ℂ) z.2 =
      FourierTransform.fourier (D n ∘ scalarSliceMap z.1) z.2
    rw [show (s n z.1 : Space → ℂ) = D n ∘ scalarSliceMap z.1 from
      funext (compactDriftVelocitySlice_apply (hB n) (hv n).1 (hv n).2.1 z.1)]
  have hHs n := (scale_continuous (h n) δ).measurable
  have hspos (n : ℕ) (t : ℝ) (ht : s n t ≠ 0) : 0 < H n t ∧ H n t ≤ 1 ∧ H n t ≤ h n := by
    have ht₀ : 0 ≤ t := by
      by_contra hn
      apply ht
      ext y
      rw [compactDriftVelocitySlice_apply, zero_apply]
      apply image_eq_zero_of_notMem_tsupport
      exact fun hy ↦ hn ((hv n).2.2 _ (tsupport_scalarTransport_subset (B n) (v n) hy)).1.le
    have he := (carrierScale_mem_Icc (hh n).1.le hδ ht₀).2
    exact ⟨scale_pos (hh n).1 δ t, he.trans (hh n).2, he⟩
  have hsp (n : ℕ) : ∀ᵐ t ∂(volume : Measure ℝ), ∀ y, κ y * s n t y = s n t y := by
    exact .of_forall (mul_compactDriftVelocitySlice_of_eq_one (hB n) (hv n).1 (hv n).2.1 κ
      (fun t y hy ↦ hκ y (by
        have hy' := ((hv n).2.2 _ hy).2
        change (levelPhysicalCoordinates (0, (scalarSliceMap t y).2)).2 ∈ Metric.ball (0 : Space) r at hy'
        simpa only [scalarSliceMap, levelPhysicalCoordinates, ContinuousLinearEquiv.prodCongr_apply,
          ContinuousLinearEquiv.refl_apply, PiLp.continuousLinearEquiv_symm_apply,
          WithLp.toLp_ofLp] using hy')))
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hχb (t : ℝ) : χ t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ₀ (t : ℝ) (ht : t ≤ 1) : χ t = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)
  have hχ₁ (t : ℝ) (ht : 2 ≤ t) : χ t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith only [ht])
  obtain ⟨hχg, L, hχL⟩ := hasTemperateGrowth_and_exists_lipschitzWith_highCutoff hχs hχb hχ₀ hχ₁
  let U n (z : ST) := carrierR (H n z.1) z.2 • (FourierTransform.fourier (s n z.1) : SchwartzMap Space ℂ) z.2
  have hm (n : ℕ) : Measurable (U n) := by
    have hJ := lipschitzWith_japaneseBracket.continuous.measurable.comp
      (measurable_snd : Measurable (Prod.snd : ST → Space))
    have hH' := (hHs n).comp (measurable_fst : Measurable (Prod.fst : ST → ℝ))
    have hR : Measurable (fun z : ST ↦ carrierR (H n z.1) z.2) :=
      hH'.mul (hJ.div (Real.continuous_sqrt.measurable.comp
        (measurable_const.add ((hH'.mul hJ).pow_const 2))))
    change Measurable (fun z : ST ↦ carrierR (H n z.1) z.2 •
      (FourierTransform.fourier (s n z.1) : SchwartzMap Space ℂ) z.2)
    simp_rw [hF]
    exact hR.smul (show Measurable (scalarSpatialFourier (D n)) from
      measurable_scalarSpatialFourier (hd n).1.continuous)
  have hWm (n : ℕ) : MemLp (W n) 2 mST := by
    rw [← Measure.volume_eq_prod]
    exact (memLp_adjoint_carrierR_physical (hHs n) (fun a ↦ (scale_pos (hh n).1 δ a).le)
      (memLp_scalarSpatialFourier_test (hd n).1 (hd n).2)).1
  have hbound (n : ℕ) (z : ST) : ‖U n z‖ ≤ Real.sqrt 2 * ‖W n z‖ := by
    have hpos := (scale_pos (hh n).1 δ z.1).le
    have h1 := carrierR_compare hpos z.2
    have h2 := carrierR_compare hpos (adjointAngularFrequency z.2)
    have hJ : japaneseBracket z.2 ≤ japaneseBracket (adjointAngularFrequency z.2) := by
      rw [japaneseBracket_adjointAngularFrequency]
      exact japaneseBracket_le_scalarBracketFrequency _
    have hcomp := h1.2.trans ((min_le_min_left 1 (mul_le_mul_of_nonneg_left hJ hpos)).trans h2.1)
    have hnn₁ := (le_min zero_le_one (mul_nonneg hpos (japaneseBracket_pos z.2).le)).trans h1.1
    have hnn₂ := (le_min zero_le_one (mul_nonneg hpos (japaneseBracket_pos _).le)).trans h2.1
    have hnn₁' : 0 ≤ carrierR (H n z.1) z.2 := nonneg_of_mul_nonneg_right hnn₁ (by positivity)
    have hnn₂' : 0 ≤ carrierR (H n z.1) (adjointAngularFrequency z.2) :=
      nonneg_of_mul_nonneg_right hnn₂ (by positivity)
    simp only [U, W, hF, norm_smul, Real.norm_of_nonneg hnn₁', Real.norm_of_nonneg hnn₂', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcomp (norm_nonneg _)
  have hUL (n : ℕ) := memLp_and_lpNorm_le_of_bound (hm n).aestronglyMeasurable (hWm n)
    (Real.sqrt_nonneg 2) (hbound n)
  obtain ⟨M, hM⟩ := hM
  have hUM : ∃ M', ∀ n, lpNorm (U n) 2 mST ≤ M' :=
    ⟨Real.sqrt 2 * M, fun n ↦ (hUL n).2.trans (mul_le_mul_of_nonneg_left (hM n) (Real.sqrt_nonneg _))⟩
  let u n t := highVelocitySlice χ (H n t) (s n t)
  obtain ⟨hum, _, he, helim, hfree⟩ := highVelocitySlice_tightness hχg hχL hχb hχ₀ zero_lt_one
    (fun n ↦ (hh n).1.le) hh₀ hHs hspos hsm κ hsp (fun n ↦ (hUL n).1) hUM
  have hY (n : ℕ) (z : ST) : (FourierTransform.fourier (u n z.1) : SchwartzMap Space ℂ) z.2 = Y n z :=
    (fourier_highVelocitySlice hχg _ _ _).trans (congrArg (_ • ·) (hF n z))
  have hYm (n : ℕ) : Measurable (Y n) := by
    have h := measurable_spatialFourierSlices (hum n)
    convert h using 1
    funext z
    rw [← hY, SchwartzMap.fourier_coe]
    rfl
  change free_of_bounded_frequencies mST
    (fun n (z : ST) ↦ (FourierTransform.fourier (u n z.1) : SchwartzMap Space ℂ) z.2) at hfree
  simp_rw [hY] at hfree
  refine ⟨hYm, hfree, ?_⟩
  let d n t := u n t - SchwartzMap.smulLeftCLM ℂ (κ : Space → ℂ) (u n t)
  have hd' (n : ℕ) (z : ST) : d n z.1 z.2 = (1 - κ z.2) * u n z.1 z.2 := by
    simp only [d, sub_apply, SchwartzMap.smulLeftCLM_apply_apply κ.hasTemperateGrowth,
      smul_eq_mul, sub_mul, one_mul]
  have hdmeas (n : ℕ) : Measurable (fun z : ST ↦ d n z.1 z.2) := by
    simp_rw [hd']
    exact (measurable_const.sub (κ.continuous.measurable.comp measurable_snd)).mul (hum n)
  have hdn (n : ℕ) := (lpNorm_spatialFourierSlices_schwartz (d n) (hdmeas n) (by
    simp_rw [hd']; exact he n)).2
  have heq (n : ℕ) (z : ST) : spatialFourierSlices (fun p : ST ↦ d n p.1 p.2) z =
      (Y n - timeWeylShiftIntegral volume
        (fun p : ℝ × Space × Space ↦ FourierTransform.fourier (κ : Space → ℂ) p.2.1) (Y n)) z := by
    change FourierTransform.fourier (d n z.1 : Space → ℂ) z.2 = _
    rw [← SchwartzMap.fourier_coe]
    simp only [d, FourierTransform.fourier_sub, sub_apply, hY, Pi.sub_apply]
    congr 1
    rw [SchwartzMap.fourier_coe, show (SchwartzMap.smulLeftCLM ℂ (κ : Space → ℂ) (u n z.1) : Space → ℂ) =
      (fun x ↦ κ x * u n z.1 x) from funext fun x ↦ by
        rw [SchwartzMap.smulLeftCLM_apply_apply κ.hasTemperateGrowth, smul_eq_mul],
      fourier_schwartz_mul_eq_complexConvolution]
    unfold complexConvolution timeWeylShiftIntegral weylShiftIntegral
    apply integral_congr_ae
    exact .of_forall fun x ↦ by
      change (𝓕 (κ : Space → ℂ)) x * (𝓕 (u n z.1 : Space → ℂ)) (z.2 - x) =
        (𝓕 (κ : Space → ℂ)) x * Y n (z.1, z.2 - x)
      rw [← hY n (z.1, z.2 - x), SchwartzMap.fourier_coe]
  have hnorm (n : ℕ) : lpNorm (timeWeylShiftIntegral volume
      (fun p : ℝ × Space × Space ↦ FourierTransform.fourier (κ : Space → ℂ) p.2.1) (Y n) - Y n) 2 mST =
      lpNorm (fun p : ST ↦ (1 - κ p.2) * u n p.1 p.2) 2 mST := by
    rw [← lpNorm_neg, neg_sub, ← funext (heq n), hdn]
    simp_rw [hd']
  simpa only [hnorm] using helim

/-- Lemma 8.5, for the basic sequences of Section 8.11: extraction of the basic normalized tests
with an actual high transport component. The displacement bracket keeps its full unit mass; it is
not localized to the large-shift high-frequency region. The conclusion is compactness and the signed
current formula, not transport stationarity of that current. -/
theorem exists_graph_join_basic_signed_limit
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) {h : ℕ → ℝ}
    (hh : ∀ n, h n ∈ Ioc (0 : ℝ) 1) (hh₀ : Tendsto h atTop (𝓝 0))
    {v : ℕ → CT → ℂ} (hv : ∀ n, IsAdjointTest (graphJoinTestBall r) (v n))
    (hb : ∀ n, adjointBracketNorm (v n) = 1)
    (hz : Tendsto (fun n ↦ scalarL2Norm (v n)) atTop (𝓝 0))
    {D : ℕ → Fin 3 → CT → ℝ} (hD : ∀ n i, ContDiff ℝ ∞ (D n i))
    (rate : ℝ × ℝ) (L₁ L₂ : ℝ)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {c : ℝ}
    (hc : 0 < c) (hB : ContDiff ℝ ∞ B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y x, c * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x)) :
    let H n := carrierScale (h n) δ
    let phase := fun _ : ℕ ↦ graphJoinLargeRebasedPhase rate L₁ L₂ 0
    let Z n (z : ST) := scalarBracketFrequency z.2 • scalarSpatialFourier (v n) z
    let T n := scalarSpatialFourier (scalarTransport (D n) (v n))
    let Y n (z : ST) := carrierP (fun t ↦ Real.smoothTransition (t - 1)) (H n z.1) z.2 • T n z
    (∃ M, ∀ n, lpNorm (fun z : ST ↦ carrierR (H n z.1) (adjointAngularFrequency z.2) • T n z)
      2 mST ≤ M) → GraphJoinMetricSignedLimit r hr B phase H Z Y := by
  intro H phase Z T Y hM
  let χ := graphSourceCutoff hr (lt_add_one r)
  let ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x
  let N n a := max 1 (Real.log (1 / H n a))
  obtain ⟨hχs, hχc, hχK, hχb, hχ₁⟩ := graph_source_cutoff_spec hr (lt_add_one r)
  obtain ⟨hρs, _, hρK, hρb, hρ₁⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  let χ₁ (x : Space) : ℂ := χ x
  have hχ₁c : HasCompactSupport χ₁ := hχc.mono (fun x hx hz ↦ hx (by
    change (graphSourceCutoff hr (lt_add_one r) x : ℂ) = 0
    rw [hz, Complex.ofReal_zero]))
  let κ := hχ₁c.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hχs)
  have hκ (x : Space) : κ x = (χ x : ℂ) := rfl
  have hκ₁ (x : Space) (hx : x ∈ Metric.ball (0 : Space) r) : κ x = 1 := by
    rw [hκ]
    change (graphSourceCutoff hr (lt_add_one r) x : ℂ) = 1
    rw [hχ₁ x (Metric.ball_subset_closedBall hx), Complex.ofReal_one]
  have hρs' : ContDiff ℝ ∞ ρ := contDiff_const.sub hρs
  have hρb' (x : Space) : |ρ x| ≤ 1 := by
    have hx := hρb x
    change |1 - graphSourceCutoff zero_lt_one one_lt_two x| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
    exact sub_le_self 1 hx.1
  have hlo (x : Space) (hx : ‖x‖ < 1) : ρ x = 0 := by
    change 1 - graphSourceCutoff zero_lt_one one_lt_two x = 0
    rw [hρ₁ x (mem_closedBall_zero_iff.mpr hx.le), sub_self]
  have hhi (x : Space) (hx : 2 ≤ ‖x‖) : ρ x = 1 := by
    change 1 - graphSourceCutoff zero_lt_one one_lt_two x = 1
    have hx' : x ∉ tsupport (graphSourceCutoff zero_lt_one one_lt_two) :=
      fun hy ↦ (not_lt_of_ge hx) (mem_ball_zero_iff.mp (hρK hy))
    rw [image_eq_zero_of_notMem_tsupport hx', sub_zero]
  have hZm (n : ℕ) : Measurable (Z n) :=
    (show Continuous (fun z : ST ↦ scalarBracketFrequency z.2) by
      unfold scalarBracketFrequency
      fun_prop).measurable.smul (measurable_scalarSpatialFourier (hv n).1.continuous)
  have hZ := graph_join_large_bracket_escape hv (fun n ↦ (hb n).le) hz
  have hZl := graph_join_large_bracket_localized hv hz κ hκ₁
  obtain ⟨hYm, hYf, hYl⟩ := graph_join_basic_high_transport_tightness hδ hh hh₀ hv hD κ hκ₁ hM
  have hp (n : ℕ) : Measurable (phase n) := by
    apply Continuous.measurable
    unfold phase graphJoinLargeRebasedPhase
    fun_prop
  have hHm (n : ℕ) : Measurable (H n) := (scale_continuous (h n) δ).measurable
  have hNm (n : ℕ) : Measurable (N n) := measurable_const.max ((measurable_const.div (hHm n)).log)
  have hloc (j : Fin 2) :
      let f := (![Z, Y] : Fin 2 → ℕ → ST → ℂ) j
      Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
        (fun z : ℝ × Space × Space ↦ 𝓕 (κ : Space → ℂ) z.2.1) (f n) - f n) 2 mST) atTop (𝓝 0) := by
    obtain hj | hj : j = 0 ∨ j = 1 := by omega
    · simpa only [hj, Matrix.cons_val_zero] using hZl
    · simpa only [hj, Matrix.cons_val_one, Matrix.cons_val_zero] using hYl
  obtain ⟨R, _, hR, _⟩ := exists_weylPolynomialBox (r + 1)
  obtain ⟨σ, μ, E, hσ, _, hfin, hreg, hpsd, htrace, hlim, hpair⟩ :=
    exists_subseq_weylLp_matrix_measure (τ := (volume : Measure ℝ)) (r := r + 1) (R := R)
      hR hc hEll hB hχs (fun x ↦ (hχb x).1) (fun x hx ↦ Metric.ball_subset_closedBall (hχK hx))
      hρs' hρb' zero_lt_one zero_le_two hlo hhi hp
      (fun n a ↦ graph_join_large_rebased_phase_mem rate L₁ L₂ 0 a) hHm
      (fun n a ↦ (scale_pos (hh n).1 δ a).le) hNm
      (fun n a ↦ zero_lt_one.trans_le (le_max_left 1 (Real.log (1 / H n a))))
      κ hκ hZm hYm hZ hYf hloc
  have hZn (n : ℕ) : lpNorm (Z n) 2 mST = 1 := by
    rw [← Measure.volume_eq_prod, ← scalarL2Norm_eq_lpNorm (hZm n).aestronglyMeasurable]
    exact hb n
  have hE : 0 < E := zero_lt_one.trans_le (ge_of_tendsto hlim (.of_forall fun n ↦ by
    rw [hZn, one_pow]; exact le_add_of_nonneg_right (sq_nonneg _)))
  let : ∀ j, IsFiniteMeasure (μ j) := hfin
  obtain ⟨p, m, hpf, hmf, hp, hm, hmass, _, hj⟩ :=
    exists_graph_join_metric_signed_trace_split μ hpsd hE htrace
  exact ⟨σ, μ, E, p, m, hσ, hE, hfin, hreg, hpsd, htrace, hlim, hpair, hpf, hmf, hp, hm, hmass, hj⟩

/-- Lemma 8.5, for the basic sequences of Section 8.11: the signed basic extraction is carried by
both closed frequency faces, with no deletion of their common corner. The input components need only
vanish before the forward starting time. -/
theorem GraphJoinMetricSignedLimit.exists_forward_two_scale_support
    {r δ : ℝ} {hr : 0 < r} (hδ : 0 ≤ δ) {h : ℕ → ℝ}
    (hh : ∀ n, 0 < h n) (hh₀ : Tendsto h atTop (𝓝 0))
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {phase : ℕ → ℝ → WeylPhaseAmbient} {Z Y : ℕ → ST → ℂ}
    (hZ : ∀ n a, a ≤ 0 → ∀ ξ, Z n (a, ξ) = 0)
    (hY : ∀ n a, a ≤ 0 → ∀ ξ, Y n (a, ξ) = 0) :
    let H n := carrierScale (h n) δ
    let S := weylPolynomialTestSet (r + 1) (Metric.closedBall (0 : Space) 1)
    GraphJoinMetricSignedLimit r hr B phase H Z Y →
    ∃ (σ : ℕ → ℕ) (μ : Fin 4 → Measure S) (E : ℝ) (p m : Measure S),
      StrictMono σ ∧ 0 < E ∧ (∀ j, IsFiniteMeasure (μ j)) ∧ (∀ j, (μ j).Regular) ∧
      (∀ A, MeasurableSet A → (weylMatrixMeasure μ A).PosSemidef) ∧
      (Matrix.trace (weylMatrixMeasure μ univ)).re = E ∧
      (∀ j {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
        Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B
          (graphSourceCutoff hr (lt_add_one r))
          (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q (phase (σ n))
          (H (σ n)) (fun a ↦ max 1 (Real.log (1 / H (σ n) a)))
          (weylLpPolarization (Z (σ n)) (Y (σ n)) j)) atTop (𝓝 (∫ x : S, q x ∂μ j))) ∧
      IsFiniteMeasure p ∧ IsFiniteMeasure m ∧ p + m = (1 / 2 : NNReal) • (μ 0 + μ 1) ∧
      p.real univ + m.real univ = E / 2 ∧
      (∀ A, p.real A - m.real A = -((weylMatrixMeasure μ A) 0 1).im) ∧
      (∀ j, ∀ᵐ x ∂μ j, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) ∧
      (∀ᵐ x ∂(p + m), x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) := by
  intro H S hlim
  obtain ⟨σ, μ, E, p, m, hσ, hE, hfin, hreg, hpsd, htr, _, hpair, hpf, hmf, _, hm, hmass, hj⟩ := hlim
  let H' n a := H (σ n) (max 0 a)
  have hHp n a : 0 < H' n a := scale_pos (hh _) δ _
  have hN (R : ℝ) : ∀ᶠ n in atTop, ∀ a, R ≤ max 1 (Real.log (1 / H' n a)) := by
    filter_upwards [(hh₀.comp hσ.tendsto_atTop).eventually_lt_const (Real.exp_pos (-R))] with n hn a
    have hle := (carrierScale_mem_Icc (hh (σ n)).le hδ (le_max_left 0 a)).2
    have hl := Real.log_le_log (hHp n a) (hle.trans hn.le)
    rw [Real.log_exp] at hl
    rw [one_div, Real.log_inv]
    exact le_max_of_le_right (by linarith only [hl])
  have hfaces (j : Fin 4) : ∀ᵐ x ∂μ j, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1 := by
    let := hfin j
    apply ae_two_scale_faces_of_evaluatedWeylPairing_limits (μ j) (fun n a ↦ (hHp n a).le) hN
    intro q hq
    refine (hpair j hq).congr fun n ↦ evaluatedPairing_max_zero _ _ _ _ _ _ _ ?_
    intro a ha ξ
    fin_cases j <;> simp [weylLpPolarization, hZ _ _ ha, hY _ _ ha]
  refine ⟨σ, μ, E, p, m, hσ, hE, hfin, hreg, hpsd, htr, hpair, hpf, hmf, hm, hmass, hj, hfaces, ?_⟩
  rw [hm]
  exact Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨hfaces 0, hfaces 1⟩) _

/-- The saturated velocity in the basic Weyl extraction is exactly the
`carrierQ` velocity bounded by the uniform physical carrier estimate.
The equality acts on the fields, not only on their norms. -/
theorem graph_join_basic_saturated_transport_eq_carrierQ
    (H : ℝ → ℝ) (D : Fin 3 → CT → ℝ) (v : CT → ℂ) :
    (fun z : ST ↦ carrierR (H z.1) (adjointAngularFrequency z.2) •
      scalarSpatialFourier (scalarTransport D v) z) =
    (fun z : ST ↦ carrierQ (H z.1) (adjointAngularFrequency z.2) •
      scalarSpatialFourier (scalarTimeWeight H (scalarTransport D v)) z) := by
  funext z
  have h := congrFun (spatial_fourier_time_smul H (scalarTransport D v)) z
  change scalarSpatialFourier (scalarTimeWeight H (scalarTransport D v)) z = _ at h
  rw [h, smul_smul, carrierR, mul_comm (H z.1)]

/-- The two inputs to the basic matrix vanish on every nonpositive time
slice. This permits clipping the scale there in the two-face argument. -/
theorem graph_join_basic_signed_fields_zero_before
    {r : ℝ} {v : CT → ℂ} (hv : IsAdjointTest (graphJoinTestBall r) v)
    {D : Fin 3 → CT → ℝ} (hD : ∀ i, ContDiff ℝ ∞ (D i))
    (H : ℝ → ℝ) {a : ℝ} (ha : a ≤ 0) (ξ : Space) :
    scalarBracketFrequency ξ • scalarSpatialFourier v (a, ξ) = 0 ∧
    carrierP (fun t ↦ Real.smoothTransition (t - 1)) (H a) ξ •
      scalarSpatialFourier (scalarTransport D v) (a, ξ) = 0 := by
  have hd := isTest_transport hD (show IsTest v from ⟨hv.1, hv.2.1⟩)
  have hd' : IsAdjointTest (graphJoinTestBall r) (scalarTransport D v) :=
    ⟨hd.1, hd.2, fun x hx ↦ hv.2.2 x (tsupport_scalarTransport_subset D v hx)⟩
  exact ⟨(congrArg (_ • ·) (graph_join_signed_fourier_zero hv (z := (a, ξ)) ha)).trans (smul_zero _),
    (congrArg (_ • ·) (graph_join_signed_fourier_zero hd' (z := (a, ξ)) ha)).trans (smul_zero _)⟩

end NLW
