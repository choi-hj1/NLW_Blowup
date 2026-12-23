module

public import NLW.Acoustic.AcousticTubeLimit
import NLW.Radial.WeakPairing
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Exhaustion of the acoustic cylinder by time segments

A single weak limit of the time-zero-extended jets preserves the global
Sobolev bound. Each compact test fits inside a sufficiently long time
segment, including tests that meet the lateral boundary.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

private theorem restrict_acousticMeasure (I : Set ℝ) (B : Set Space) (hI : MeasurableSet I) :
    (volume.restrict ((univ : Set ℝ) ×ˢ B)).restrict (I ×ˢ (univ : Set Space)) =
      volume.restrict (I ×ˢ B) := by
  rw [Measure.restrict_restrict (hI.prod MeasurableSet.univ)]
  congr 1
  ext z
  simp

/-- Restrict an entry of the full-time cylinder to a measurable time segment. -/
noncomputable def acousticRestrictLp {p : ℝ≥0∞} {I : Set ℝ} {B : Set Space}
    (hI : MeasurableSet I) (u : Lp ℝ p (volume.restrict ((univ : Set ℝ) ×ˢ B))) :
    Lp ℝ p (volume.restrict (I ×ˢ B)) :=
  (show MemLp u p (volume.restrict (I ×ˢ B)) from by
    rw [← restrict_acousticMeasure I B hI]
    exact (Lp.memLp u).restrict _).toLp u

/-- Restriction preserves the original representative almost everywhere on the segment. -/
theorem acousticRestrictLp_coeFn {p : ℝ≥0∞} {I : Set ℝ} {B : Set Space}
    (hI : MeasurableSet I) (u : Lp ℝ p (volume.restrict ((univ : Set ℝ) ×ˢ B))) :
    acousticRestrictLp hI u =ᵐ[volume.restrict (I ×ˢ B)] u :=
  MemLp.coeFn_toLp _

/-- Restrict each entry of the full-time Sobolev jet to the given time segment. -/
noncomputable def acousticRestrictJet {k : ℕ} {I : Set ℝ} {B : Set Space}
    (hI : MeasurableSet I) (u : AcousticSegmentJet k univ B) : AcousticSegmentJet k I B :=
  WithLp.toLp 2 fun α ↦ acousticRestrictLp hI (u α)

/-- Each restricted jet entry agrees almost everywhere with the full-time entry. -/
theorem acousticRestrictJet_apply_ae {k : ℕ} {I : Set ℝ} {B : Set Space}
    (hI : MeasurableSet I) (u : AcousticSegmentJet k univ B) (α : AcousticMultiIndex k) :
    acousticRestrictJet hI u α =ᵐ[volume.restrict (I ×ˢ B)] u α :=
  acousticRestrictLp_coeFn hI (u α)

/-- The square-sum norm is nonincreasing upon restriction in time. -/
theorem norm_acousticRestrictJet_le {k : ℕ} {I : Set ℝ} {B : Set Space}
    (hI : MeasurableSet I) (u : AcousticSegmentJet k univ B) :
    ‖acousticRestrictJet hI u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun α _ ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ?_
  change ‖acousticRestrictLp hI (u α)‖ ≤ ‖u α‖
  rw [acousticRestrictLp, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top (u α))
    (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (prod_mono (subset_univ _) Subset.rfl)))

private theorem memLp_acoustic_timeIndicator {I : Set ℝ} {B : Set Space}
    (hI : MeasurableSet I) (u : Lp ℝ 2 (volume.restrict (I ×ˢ B))) :
    MemLp ((I ×ˢ (univ : Set Space)).indicator u) 2
      (volume.restrict ((univ : Set ℝ) ×ˢ B)) := by
  rw [memLp_indicator_iff_restrict (hI.prod MeasurableSet.univ).nullMeasurableSet,
    restrict_acousticMeasure I B hI]
  exact Lp.memLp u

private noncomputable def acousticZeroExtendLp {I : Set ℝ} {B : Set Space}
    (hI : MeasurableSet I) (u : Lp ℝ 2 (volume.restrict (I ×ˢ B))) :
    Lp ℝ 2 (volume.restrict ((univ : Set ℝ) ×ˢ B)) :=
  (memLp_acoustic_timeIndicator hI u).toLp _

private theorem acousticZeroExtendLp_coeFn {I : Set ℝ} {B : Set Space}
    (hI : MeasurableSet I) (u : Lp ℝ 2 (volume.restrict (I ×ˢ B))) :
    acousticZeroExtendLp hI u =ᵐ[volume.restrict ((univ : Set ℝ) ×ˢ B)]
      (I ×ˢ (univ : Set Space)).indicator u :=
  MemLp.coeFn_toLp _

/-- Extend each segment entry by zero in time into the common full-time
product of scalar `L²` spaces. -/
noncomputable def acousticZeroExtendJet {k : ℕ} {I : Set ℝ} {B : Set Space}
    (hI : MeasurableSet I) (u : AcousticSegmentJet k I B) : AcousticSegmentJet k univ B :=
  WithLp.toLp 2 fun α ↦ acousticZeroExtendLp hI (u α)

/-- Each extended entry is the corresponding segment entry on its time interval
and zero outside the interval. -/
theorem acousticZeroExtendJet_apply_ae {k : ℕ} {I : Set ℝ} {B : Set Space}
    (hI : MeasurableSet I) (u : AcousticSegmentJet k I B) (α : AcousticMultiIndex k) :
    acousticZeroExtendJet hI u α =ᵐ[volume.restrict ((univ : Set ℝ) ×ˢ B)]
      (I ×ˢ (univ : Set Space)).indicator (u α) :=
  acousticZeroExtendLp_coeFn hI (u α)

/-- Time-zero extension preserves the square-sum Sobolev norm. -/
theorem norm_acousticZeroExtendJet {k : ℕ} {I : Set ℝ} {B : Set Space}
    (hI : MeasurableSet I) (u : AcousticSegmentJet k I B) :
    ‖acousticZeroExtendJet hI u‖ = ‖u‖ := by
  have hn (α : AcousticMultiIndex k) : ‖acousticZeroExtendLp hI (u α)‖ = ‖u α‖ := by
    rw [acousticZeroExtendLp, Lp.norm_toLp,
      eLpNorm_indicator_eq_eLpNorm_restrict (hI.prod MeasurableSet.univ).nullMeasurableSet,
      restrict_acousticMeasure I B hI, Lp.norm_def]
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun α _ ↦ congrArg (· ^ 2) (hn α))

private theorem integral_acousticZeroExtendLp_mul {I : Set ℝ} {B : Set Space}
    (hI : MeasurableSet I) (u : Lp ℝ 2 (volume.restrict (I ×ˢ B))) (φ : ℝ × Space → ℝ) :
    (∫ z, acousticZeroExtendLp hI u z * φ z ∂volume.restrict ((univ : Set ℝ) ×ˢ B)) =
      ∫ z, u z * φ z ∂volume.restrict (I ×ˢ B) := by
  calc
    _ = ∫ z, (I ×ˢ (univ : Set Space)).indicator (fun z ↦ u z * φ z) z
        ∂volume.restrict ((univ : Set ℝ) ×ˢ B) := by
      apply integral_congr_ae
      filter_upwards [acousticZeroExtendLp_coeFn hI u] with z hz
      rw [hz, Set.indicator_mul_left]
    _ = _ := by
      rw [integral_indicator (hI.prod MeasurableSet.univ), restrict_acousticMeasure I B hI]

/-- The nested open time intervals used to exhaust the acoustic cylinder. -/
@[expose] def acousticExhaustionInterval (n : ℕ) : Set ℝ :=
  Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1)

/-- Each exhaustion interval is measurable. -/
theorem measurableSet_acousticExhaustionInterval (n : ℕ) :
    MeasurableSet (acousticExhaustionInterval n) :=
  measurableSet_Ioo

/-- A compact spacetime set eventually fits between the two time endpoints,
regardless of its location relative to the lateral boundary. -/
theorem eventually_subset_acousticExhaustionInterval {K : Set (ℝ × Space)}
    (hK : IsCompact K) :
    ∀ᶠ n in atTop, K ⊆ acousticExhaustionInterval n ×ˢ (univ : Set Space) := by
  obtain ⟨R, hR⟩ := (hK.image continuous_fst).isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt R
  filter_upwards [eventually_ge_atTop N] with n hn z hz
  have hzR : |z.1| ≤ R := by
    simpa [Real.dist_eq] using hR (mem_image_of_mem Prod.fst hz)
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have ht : |z.1| < (n : ℝ) + 1 := by linarith
  exact ⟨abs_lt.mp ht, mem_univ _⟩

private theorem tendsto_acoustic_test {ι : Type*} {g : Filter ι} {B : Set Space}
    {u : ι → Lp ℝ 2 (volume.restrict ((univ : Set ℝ) ×ˢ B))}
    {x : Lp ℝ 2 (volume.restrict ((univ : Set ℝ) ×ˢ B))}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) g (𝓝 (toWeakSpace ℝ _ x)))
    {φ : ℝ × Space → ℝ} (hφ : MemLp φ 2 (volume.restrict ((univ : Set ℝ) ×ˢ B))) :
    Tendsto (fun n ↦ ∫ z, u n z * φ z ∂volume.restrict ((univ : Set ℝ) ×ˢ B)) g
      (𝓝 (∫ z, x z * φ z ∂volume.restrict ((univ : Set ℝ) ×ˢ B))) := by
  have hpair (v : Lp ℝ 2 (volume.restrict ((univ : Set ℝ) ×ˢ B))) :
      ⟪hφ.toLp φ, v⟫_ℝ = ∫ z, v z * φ z ∂volume.restrict ((univ : Set ℝ) ×ˢ B) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hφ] with z hz
    simp only [hz, RCLike.inner_apply, conj_trivial]
  simpa only [hpair] using tendsto_weakSpace_iff_inner.mp hu (hφ.toLp φ)

private theorem acousticSegmentIBP_of_exhaustion {g : Filter ℕ} [g.NeBot]
    (hg : g ≤ atTop) {k : ℕ} {B D : Set Space}
    {u : ∀ n, AcousticSegmentJet k (acousticExhaustionInterval n) B}
    {x : AcousticSegmentJet k univ B}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ _
      (acousticZeroExtendJet (measurableSet_acousticExhaustionInterval n) (u n))) g
      (𝓝 (toWeakSpace ℝ _ x)))
    {i : Fin 4} {α β : AcousticMultiIndex k}
    (h : ∀ n, AcousticSegmentIBP (acousticExhaustionInterval n ×ˢ D) i (u n α) (u n β)) :
    AcousticSegmentIBP ((univ : Set ℝ) ×ˢ D) i (x α) (x β) := by
  intro φ hφ hc hs
  have hφ₂ := hφ.continuous.memLp_of_hasCompactSupport
    (μ := volume.restrict ((univ : Set ℝ) ×ˢ B)) hc (p := 2)
  have hdCont : Continuous (spacetimeBasisPartial i φ) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd₂ := hdCont.memLp_of_hasCompactSupport
    (μ := volume.restrict ((univ : Set ℝ) ×ˢ B))
    (hc.fderiv_apply ℝ (spacetimeBasisDirection i)) (p := 2)
  have hα := tendsto_acoustic_test (tendsto_weakSpace_apply (PiLp.proj (𝕜 := ℝ) 2 _ α) hu) hd₂
  have hβ := tendsto_acoustic_test (tendsto_weakSpace_apply (PiLp.proj (𝕜 := ℝ) 2 _ β) hu) hφ₂
  apply tendsto_nhds_unique (hα.congr' ?_) hβ.neg
  filter_upwards [hg (eventually_subset_acousticExhaustionInterval hc)] with n hn
  have hI := measurableSet_acousticExhaustionInterval n
  change (∫ z, acousticZeroExtendLp hI (u n α) z * spacetimeBasisPartial i φ z
      ∂volume.restrict ((univ : Set ℝ) ×ˢ B)) =
    -∫ z, acousticZeroExtendLp hI (u n β) z * φ z ∂volume.restrict ((univ : Set ℝ) ×ˢ B)
  rw [integral_acousticZeroExtendLp_mul, integral_acousticZeroExtendLp_mul]
  exact h n φ hφ hc fun z hz ↦ ⟨(hn hz).1, (hs hz).2⟩

private theorem acousticSegmentOperator_zeroExtend_ae {k : ℕ} {I : Set ℝ} {B : Set Space}
    (hI : MeasurableSet I)
    (b : AcousticMultiIndex k → Lp ℝ ∞ (volume.restrict ((univ : Set ℝ) ×ˢ B)))
    (u : AcousticSegmentJet k I B)
    (F : Lp ℝ 2 (volume.restrict ((univ : Set ℝ) ×ˢ B)))
    (he : acousticSegmentOperator (fun α ↦ acousticRestrictLp hI (b α)) u =
      acousticRestrictLp hI F) :
    acousticSegmentOperator b (acousticZeroExtendJet hI u) =ᵐ[
      volume.restrict ((univ : Set ℝ) ×ˢ B)] (I ×ˢ (univ : Set Space)).indicator F := by
  have hlocal := acousticSegmentOperator_apply_ae (fun α ↦ acousticRestrictLp hI (b α)) u
  rw [he] at hlocal
  have hsum : ∀ᵐ z ∂volume.restrict (I ×ˢ B),
      (∑ α ∈ Finset.univ.filter (fun α : AcousticMultiIndex k ↦ α.order ≤ 2),
        b α z * u α z) = F z := by
    filter_upwards [hlocal, acousticRestrictLp_coeFn hI F,
      ae_all_iff.mpr (fun α ↦ acousticRestrictLp_coeFn hI (b α))] with z hl hf hb
    rw [hf] at hl
    rw [hl]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [hb α]
  have hsum' := (ae_restrict_iff' (hI.prod MeasurableSet.univ)).mp (show
    ∀ᵐ z ∂(volume.restrict ((univ : Set ℝ) ×ˢ B)).restrict (I ×ˢ (univ : Set Space)),
      (∑ α ∈ Finset.univ.filter (fun α : AcousticMultiIndex k ↦ α.order ≤ 2),
        b α z * u α z) = F z from by
    rw [restrict_acousticMeasure I B hI]
    exact hsum)
  filter_upwards [acousticSegmentOperator_apply_ae b (acousticZeroExtendJet hI u),
    ae_all_iff.mpr (acousticZeroExtendJet_apply_ae hI u), hsum'] with z hop hz hs
  rw [hop]
  by_cases hmem : z ∈ I ×ˢ (univ : Set Space)
  · rw [indicator_of_mem hmem, ← hs hmem]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [hz α, indicator_of_mem hmem]
  · rw [indicator_of_notMem hmem]
    exact Finset.sum_eq_zero fun α _ ↦ by rw [hz α, indicator_of_notMem hmem, mul_zero]

/-- Uniformly bounded exact Dirichlet solutions on the exhaustion intervals
yield a full-time Dirichlet jet for the same coefficients and source.
A compact test of either kind eventually stays away from the time endpoints.
The segment jets can be chosen independently on each interval. -/
theorem exists_acoustic_line_solution_of_segment_solutions
    {k : ℕ} {B : Set Space}
    (b : AcousticMultiIndex k → Lp ℝ ∞ (volume.restrict ((univ : Set ℝ) ×ˢ B)))
    (F : Lp ℝ 2 (volume.restrict ((univ : Set ℝ) ×ˢ B))) {M : ℝ}
    (hseg : ∀ n, ∃ u : AcousticSegmentJet k (acousticExhaustionInterval n) B,
      IsAcousticDirichletJet u ∧
      acousticSegmentOperator
        (fun α ↦ acousticRestrictLp (measurableSet_acousticExhaustionInterval n) (b α)) u =
        acousticRestrictLp (measurableSet_acousticExhaustionInterval n) F ∧ ‖u‖ ≤ M) :
    ∃ x : AcousticSegmentJet k univ B, IsAcousticDirichletJet x ∧
      acousticSegmentOperator b x = F ∧ ‖x‖ ≤ M := by
  choose u hjet he hnorm using hseg
  let U := fun n ↦ acousticZeroExtendJet (measurableSet_acousticExhaustionInterval n) (u n)
  have hU : ∀ᶠ n in atTop, ‖U n‖ ≤ M := Eventually.of_forall fun n ↦
    (norm_acousticZeroExtendJet _ _).le.trans (hnorm n)
  obtain ⟨g, x, hg, hgat, hx, hweak⟩ := exists_weak_limit_of_eventually_norm_le hU
  have : g.NeBot := hg
  refine ⟨x, ⟨?_, ?_⟩, ?_, hx⟩
  · exact fun α β i hi ↦ acousticSegmentIBP_of_exhaustion hgat hweak
      (fun n ↦ (hjet n).1 α β i hi)
  · exact fun β i hi hβ ↦ acousticSegmentIBP_of_exhaustion hgat hweak
      (fun n ↦ (hjet n).2 β i hi hβ)
  · apply Lp.ext
    apply ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp (acousticSegmentOperator b x)).locallyIntegrable one_le_two)
      ((Lp.memLp F).locallyIntegrable one_le_two)
    intro φ hφ hc
    simp only [smul_eq_mul, mul_comm (φ _)]
    have hφ₂ : MemLp φ 2 (volume.restrict ((univ : Set ℝ) ×ˢ B)) :=
      hφ.continuous.memLp_of_hasCompactSupport hc
    have ht := tendsto_acoustic_test (tendsto_weakSpace_apply (acousticSegmentOperator b) hweak) hφ₂
    refine tendsto_nhds_unique (ht.congr' ?_) tendsto_const_nhds
    filter_upwards [hgat (eventually_subset_acousticExhaustionInterval hc)] with n hn
    apply integral_congr_ae
    filter_upwards [acousticSegmentOperator_zeroExtend_ae
      (measurableSet_acousticExhaustionInterval n) b (u n) F (he n)] with z hz
    change acousticSegmentOperator b (U n) z * φ z = F z * φ z
    rw [hz]
    by_cases hmem : z ∈ acousticExhaustionInterval n ×ˢ (univ : Set Space)
    · rw [indicator_of_mem hmem]
    · have hzero : φ z = 0 := notMem_support.mp fun h ↦ hmem (hn (subset_tsupport φ h))
      rw [hzero, mul_zero, mul_zero]

/-- The finite-segment Dirichlet estimates with restricted source jets yield
the full-time equation with the original constant multiplying the global
`H^m` source norm. -/
theorem exists_acoustic_line_solution_of_segment_estimates
    {m : ℕ} {B : Set Space}
    (b : AcousticMultiIndex (m + 1) → Lp ℝ ∞ (volume.restrict ((univ : Set ℝ) ×ˢ B)))
    (F : AcousticSegmentJet m univ B) {C : ℝ} (hC : 0 ≤ C)
    (hseg : ∀ n, ∃ u : AcousticSegmentJet (m + 1) (acousticExhaustionInterval n) B,
      IsAcousticDirichletJet u ∧
      acousticSegmentOperator
        (fun α ↦ acousticRestrictLp (measurableSet_acousticExhaustionInterval n) (b α)) u =
        acousticRestrictJet (measurableSet_acousticExhaustionInterval n) F
          (AcousticMultiIndex.zero m) ∧
      ‖u‖ ≤ C * ‖acousticRestrictJet (measurableSet_acousticExhaustionInterval n) F‖) :
    ∃ x : AcousticSegmentJet (m + 1) univ B, IsAcousticDirichletJet x ∧
      acousticSegmentOperator b x = F (AcousticMultiIndex.zero m) ∧ ‖x‖ ≤ C * ‖F‖ := by
  apply exists_acoustic_line_solution_of_segment_solutions b (F (AcousticMultiIndex.zero m))
  intro n
  obtain ⟨u, hu, he, hn⟩ := hseg n
  exact ⟨u, hu, he, hn.trans (mul_le_mul_of_nonneg_left (norm_acousticRestrictJet_le _ F) hC)⟩

/-- Apply the transverse tube estimates on each exhaustion interval to obtain
a full-time solution with the original directional estimate constant.
The cutoff, tube jet, and residual can vary independently with the interval. -/
theorem exists_acoustic_line_solution_of_tube_estimates
    {ι : Type*} {l : Filter ι} [l.NeBot] {m : ℕ} {B : Set Space}
    {ν : Measure ℝ} [SFinite ν] {χ : ℕ → ι → ℝ → ℝ}
    (hχ : ∀ n j, AEStronglyMeasurable (χ n j) ν)
    (hn : ∀ n j, eLpNorm (χ n j) 2 ν = 1)
    (b : AcousticMultiIndex (m + 1) → Lp ℝ ∞ (volume.restrict ((univ : Set ℝ) ×ˢ B)))
    (F : AcousticSegmentJet m univ B)
    (U : ∀ n, ι → PiLp 2 (fun _ : AcousticMultiIndex (m + 1) ↦
      Lp ℝ 2 ((volume.restrict (acousticExhaustionInterval n ×ˢ B)).prod ν)))
    (R : ∀ n, ι → Lp ℝ 2 (volume.restrict (acousticExhaustionInterval n ×ˢ B)))
    {C : ℝ} (hC : 0 ≤ C) {K : ℕ → ℝ} {modulus : ℕ → ι → ℝ}
    (hInterior : ∀ n, ∀ᶠ j in l, ∀ (α β : AcousticMultiIndex (m + 1)) (i : Fin 4),
      α.IsSuccessor β i → AcousticTubeIBP (χ n j)
        (acousticExhaustionInterval n ×ˢ B) i (U n j α) (U n j β))
    (hLateral : ∀ n, ∀ᶠ j in l, ∀ (β : AcousticMultiIndex (m + 1)) (i : Fin 4), i ≠ 0 →
      (AcousticMultiIndex.zero (m + 1)).IsSuccessor β i →
      AcousticTubeIBP (χ n j) (acousticExhaustionInterval n ×ˢ (univ : Set Space)) i
        (U n j (AcousticMultiIndex.zero (m + 1))) (U n j β))
    (hDirectional : ∀ n, ∀ᶠ j in l,
      ‖U n j‖ ≤ C * ‖acousticRestrictJet (measurableSet_acousticExhaustionInterval n) F‖)
    (hEquation : ∀ n, ∀ᶠ j in l,
      acousticSegmentOperator
        (fun α ↦ acousticRestrictLp (measurableSet_acousticExhaustionInterval n) (b α))
        (WithLp.toLp 2 fun α ↦ transverseAverageLp (hχ n j) (hn n j) (U n j α)) =
        acousticRestrictJet (measurableSet_acousticExhaustionInterval n) F
          (AcousticMultiIndex.zero m) + R n j)
    (hResidual : ∀ n, ∀ᶠ j in l, ‖R n j‖ ≤ modulus n j * K n)
    (hmodulus : ∀ n, Tendsto (modulus n) l (𝓝 0)) :
    ∃ x : AcousticSegmentJet (m + 1) univ B, IsAcousticDirichletJet x ∧
      acousticSegmentOperator b x = F (AcousticMultiIndex.zero m) ∧ ‖x‖ ≤ C * ‖F‖ := by
  apply exists_acoustic_line_solution_of_segment_estimates b F hC
  intro n
  have hI := measurableSet_acousticExhaustionInterval n
  exact exists_acoustic_segment_solution_of_tube_estimates (hχ n) (hn n)
    (fun α ↦ acousticRestrictLp hI (b α)) (acousticRestrictJet hI F) (U n) (R n)
    (hInterior n) (hLateral n) (hDirectional n) (hEquation n) (hResidual n) (hmodulus n)

end NLW
