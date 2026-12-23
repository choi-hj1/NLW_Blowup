module

public import NLW.Acoustic.VanishCloseReadoutApprox
public import NLW.Acoustic.LogFacePrincipalLimit
public import NLW.Acoustic.PlateauActualLogFaceLaws
import Mathlib.Geometry.Manifold.PartitionOfUnity
import all NLW.Scalar.WeylPolynomialTests

/-! # The band signed law from approximate finite-scale balances

(8.14) and (8.34).

The limiting metric and drift are only finitely differentiable, so the readout of the actual ray
field is reached by smooth symbols. This module supplies the symbols, turns the rows of the band
balance into the smallness of the comparison pairings, and concludes the band signed law with the
cutoff applied to the raw slot. This is the unit-multiplier specialization; for the paper scale
`φ(2π a_p · slot)` see `vanishCloseSignedLaw_stripBand_of_approx`.

* `exists_contDiff_norm_sub_le_of_continuousOn`: smooth compactly supported
  approximation of a function continuous on a compact set.
* `GraphJoinPlateauLimitSymbols.exists_smooth_band_readout`: smooth band symbols
  uniformly close to the readout of the actual field at all unit-direction
  comparison points. Only the `C²` symbols are used.
* `GraphJoinFailureSequence.eventually_abs_comparison_le_of_bandActualBalance`:
  the balance rows bound the comparison pairing by any number above the
  approximation error.
* `GraphJoinFailureSequence.vanishCloseSignedLaw_band_of_approx`: the band signed
  law from small finite-scale pairings.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Manifold Matrix Topology NNReal ENNReal

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "BandPoint" => WeylPhaseAmbient × Space × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

section Approximation

/-- A function continuous on a compact set is, on that set, a uniform limit of
smooth compactly supported functions. -/
theorem exists_contDiff_norm_sub_le_of_continuousOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E} (hK : IsCompact K) {G : E → F} (hG : ContinuousOn G K) {η : ℝ} (hη : 0 < η) :
    ∃ G' : E → F, ContDiff ℝ ∞ G' ∧ HasCompactSupport G' ∧ ∀ x ∈ K, ‖G' x - G x‖ ≤ η := by
  classical
  let t (x : E) : Set F := if x ∈ K then ball (G x) η else univ
  have ht (x : E) : Convex ℝ (t x) := by
    by_cases hx : x ∈ K
    · simp only [t, hx, ite_true]
      exact convex_ball _ _
    · simp only [t, hx, ite_false]
      exact convex_univ
  have hloc (x : E) : ∃ c : F, ∀ᶠ y in 𝓝 x, c ∈ t y := by
    by_cases hx : x ∈ K
    · refine ⟨G x, ?_⟩
      have h := (hG x hx).eventually (ball_mem_nhds (G x) hη)
      filter_upwards [eventually_nhdsWithin_iff.mp h] with y hy
      by_cases hyK : y ∈ K
      · simp only [t, hyK, ite_true]
        exact mem_ball_comm.mp (hy hyK)
      · simp only [t, hyK, ite_false, mem_univ]
    · refine ⟨0, ?_⟩
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp only [t, show y ∉ K from hy, ite_false, mem_univ]
  obtain ⟨q, hq⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := (⊤ : ℕ∞))
    𝓘(ℝ, E) ht hloc
  have hqs : ContDiff ℝ ∞ q := q.contMDiff.contDiff
  obtain ⟨q', hq', hqc, hqK, -⟩ := exists_contDiff_eqOn_of_contDiffAt isOpen_univ hK
    (subset_univ K) (fun x _ ↦ hqs.contDiffAt)
  refine ⟨q', hq', hqc, fun x hx ↦ ?_⟩
  have h := hq x
  simp only [t, hx, ite_true, mem_ball, dist_eq_norm] at h
  rw [hqK hx]
  exact h.le

/-- The trace of the current readout matrix against a constant matrix depends
continuously on the two coefficients. -/
theorem continuous_trace_graphJoinCurrentReadoutMatrix_mul (W : Mat₂) :
    Continuous fun p : ℝ × ℝ ↦ Matrix.trace (graphJoinCurrentReadoutMatrix p.1 p.2 * W) := by
  simp only [graphJoinCurrentReadoutMatrix, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  fun_prop

/-- Entrywise closeness of two matrices gives closeness of their traces against
the four polarization matrices, up to a fixed factor. -/
theorem exists_norm_trace_sub_trace_le : ∃ C : ℝ, 0 < C ∧ ∀ (A B : Mat₂) (j : Fin 4) {η : ℝ},
    (∀ i k, ‖A i k - B i k‖ ≤ η) →
      ‖Matrix.trace (A * weylPolarizationMatrix (Pi.single j 1)) -
        Matrix.trace (B * weylPolarizationMatrix (Pi.single j 1))‖ ≤ C * η := by
  let W (j : Fin 4) := weylPolarizationMatrix (Pi.single j (1 : ℝ))
  let N (j : Fin 4) := (‖W j 0 0‖ + ‖W j 1 0‖) + (‖W j 0 1‖ + ‖W j 1 1‖)
  have hN (j : Fin 4) : 0 ≤ N j := by positivity
  refine ⟨1 + ∑ j, N j, add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ ↦ hN j),
    fun A B j η h ↦ ?_⟩
  have hη : 0 ≤ η := (norm_nonneg _).trans (h 0 0)
  have hm (i k l : Fin 2) : ‖(A i k - B i k) * W j k l‖ ≤ η * ‖W j k l‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h i k) (norm_nonneg _)
  have he : Matrix.trace (A * W j) - Matrix.trace (B * W j) =
      ((A 0 0 - B 0 0) * W j 0 0 + (A 0 1 - B 0 1) * W j 1 0) +
        ((A 1 0 - B 1 0) * W j 0 1 + (A 1 1 - B 1 1) * W j 1 1) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hj : N j ≤ ∑ j, N j := Finset.single_le_sum (fun j _ ↦ hN j) (Finset.mem_univ j)
  change ‖Matrix.trace (A * W j) - Matrix.trace (B * W j)‖ ≤ _
  rw [he]
  calc _ ≤ (η * ‖W j 0 0‖ + η * ‖W j 1 0‖) + (η * ‖W j 0 1‖ + η * ‖W j 1 1‖) :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (hm 0 0 0) (hm 0 1 0)))
          ((norm_add_le _ _).trans (add_le_add (hm 1 0 1) (hm 1 1 1))))
    _ = N j * η := by simp only [N]; ring
    _ ≤ (1 + ∑ j, N j) * η := mul_le_mul_of_nonneg_right (by linarith only [hj]) hη

end Approximation

section Readout

variable {R : ℝ}

/-- The readout matrix of a ray test along the actual field of the limiting symbols, (8.14): the
transport at control `0` on the sum of the sign squares and the control increment on their
difference. -/
@[expose] def GraphJoinPlateauLimitSymbols.readout (L : GraphJoinPlateauLimitSymbols R)
    (δ c : ℝ) (f : Ray → ℝ) (r : Ray) : Mat₂ :=
  graphJoinCurrentReadoutMatrix (vanishCloseTransport (L.field δ c) f r 0)
    (vanishCloseTransport (L.field δ c) f r 1 - vanishCloseTransport (L.field δ c) f r 0)

/-- The transport of a smooth test along the actual field is continuous on every
box of unit directions. -/
theorem GraphJoinPlateauLimitSymbols.continuousOn_transport_box
    (L : GraphJoinPlateauLimitSymbols R) (δ c lo hi : ℝ) {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f)
    (w : ℝ) : ContinuousOn (fun x ↦ vanishCloseTransport (L.field δ c) f x w)
      (vanishCloseRayBox R lo hi) := fun x hx ↦ by
  have hA := continuousAt_logFaceRayField_graphJoin L.p₀ L.Ω δ c w L.smooth_metric
    L.smooth_drift (L.metric_pos_box hx)
  exact (((hf.continuous_fderiv (by simp)).continuousAt.clm_apply hA.fst).add
    (hA.snd.mul hf.continuous.continuousAt)).continuousWithinAt

/-- The entries of the readout of the actual field are continuous on every box of
unit directions. -/
theorem GraphJoinPlateauLimitSymbols.continuousOn_readout_box
    (L : GraphJoinPlateauLimitSymbols R) (δ c lo hi : ℝ) {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f)
    (i j : Fin 2) : ContinuousOn (fun x ↦ L.readout δ c f x i j) (vanishCloseRayBox R lo hi) := by
  have h₀ := L.continuousOn_transport_box δ c lo hi hf 0
  have h₁ := L.continuousOn_transport_box δ c lo hi hf 1
  simp only [GraphJoinPlateauLimitSymbols.readout, graphJoinCurrentReadoutMatrix,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((Complex.continuous_ofReal.comp_continuousOn (h₀.div_const 2)).mul
    continuousOn_const).add
      ((Complex.continuous_ofReal.comp_continuousOn (h₁.sub h₀)).mul continuousOn_const)

/-- The polarized readouts of the actual field are measurable for every finite
measure carried by a box of unit directions. -/
theorem GraphJoinPlateauLimitSymbols.aestronglyMeasurable_readout_box
    (L : GraphJoinPlateauLimitSymbols R) (δ c : ℝ) {lo hi : ℝ} {ν : Measure Ray}
    [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ vanishCloseRayBox R lo hi) {f : Ray → ℝ}
    (hf : ContDiff ℝ ∞ f) (W : Mat₂) :
    AEStronglyMeasurable (fun r ↦ Matrix.trace (L.readout δ c f r * W)) ν := by
  have key (s t : Ray → ℝ) (hs : AEStronglyMeasurable s ν) (ht : AEStronglyMeasurable t ν) :
      AEStronglyMeasurable
        (fun r ↦ Matrix.trace (graphJoinCurrentReadoutMatrix (s r) (t r - s r) * W)) ν := by
    let p (r : Ray) : ℝ × ℝ := (s r, t r - s r)
    have hp : AEStronglyMeasurable p ν := hs.prodMk (ht.sub hs)
    have h := (continuous_trace_graphJoinCurrentReadoutMatrix_mul W).comp_aestronglyMeasurable hp
    exact h
  exact key (fun r ↦ vanishCloseTransport (L.field δ c) f r 0)
    (fun r ↦ vanishCloseTransport (L.field δ c) f r 1)
    (L.integrable_transport_box hν hf 0).aestronglyMeasurable
    (L.integrable_transport_box hν hf 1).aestronglyMeasurable

open GraphJoinFailureSequence in
/-- (8.34): for every `η > 0` there is a smooth compactly supported band symbol within `η` of the
readout of the actual field at every unit-direction comparison point. The limiting symbols are only
`C²`. -/
theorem GraphJoinPlateauLimitSymbols.exists_smooth_band_readout {outer : ℝ}
    (L : GraphJoinPlateauLimitSymbols (outer + 1)) (δ c : ℝ)
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} (hBcomp : Continuous Bcomp)
    {c' : ℝ} (hc' : 0 < c') {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) {η : ℝ} (hη : 0 < η) :
    ∃ Q : BandPoint → Mat₂, (∀ i j, ContDiff ℝ ∞ fun y ↦ Q y i j) ∧
      (∀ i j, HasCompactSupport fun y ↦ Q y i j) ∧
      ∀ x : Carrier outer, ‖x.val.2.2.1‖ = 1 → ∀ i j,
        ‖Q (graphJoinBandComparisonPoint Bcomp c' x.val) i j -
          L.readout δ c f (graphJoinRayCoordinates (fun _ ↦ 1) x.val) i j‖ ≤ η := by
  let P := graphJoinBandComparisonPoint Bcomp c'
  let K₀ : Set WeylTestAmbient := {x | x ∈ (Carrier outer) ∧ ‖x.2.2.1‖ = 1}
  have hP : Continuous P := continuous_graphJoinBandComparisonPoint hBcomp hc'
  have hK : IsCompact (P '' K₀) := (isCompact_vanishClose_unitCarrier outer).image hP
  have hd₀ (y : BandPoint) (hy : y ∈ P '' K₀) : y.2.2 ≠ 0 := by
    rintro h
    obtain ⟨x, hx, rfl⟩ := hy
    have hu : x.2.2.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hx.2]; exact one_ne_zero)
    have hb := bandReadoutChart_comparisonPoint Bcomp hc' x
    have h₁ := congrArg (fun r ↦ (logFaceRayToResolved r).2.2.2) hb
    change (logFaceRayToResolved (graphJoinRayCoordinates (fun _ ↦ 1)
      ((P x).1, (P x).2.1, (P x).2.2, ((1 : ℝ), (0 : ℝ))))).2.2.2 = _ at h₁
    rw [logFaceRayToResolved_graphJoinRayCoordinates,
      logFaceRayToResolved_graphJoinRayCoordinates] at h₁
    simp only [h, smul_zero, hx.2, inv_one, one_smul] at h₁
    exact hu h₁.symm
  have hchart : ContinuousOn bandReadoutChart (P '' K₀) := fun y hy ↦ by
    have hi : ContDiffAt ℝ ∞ (fun y : BandPoint ↦
        ((y.1, y.2.1, y.2.2, ((1 : ℝ), (0 : ℝ))) : WeylTestAmbient)) y :=
      (contDiff_fst.prodMk (contDiff_snd.fst.prodMk
        (contDiff_snd.snd.prodMk contDiff_const))).contDiffAt
    exact ((contDiffAt_graphJoinRayCoordinates (κ := fun _ ↦ 1)
      (x := (y.1, y.2.1, y.2.2, ((1 : ℝ), (0 : ℝ)))) contDiffAt_const (hd₀ y hy)).comp y
        hi).continuousAt.continuousWithinAt
  have hmaps : MapsTo bandReadoutChart (P '' K₀) (vanishCloseRayBox (outer + 1) 1 1) := by
    rintro _ ⟨x, hx, rfl⟩
    change bandReadoutChart (graphJoinBandComparisonPoint Bcomp c' x) ∈ _
    rw [bandReadoutChart_comparisonPoint Bcomp hc' x]
    exact graphJoinRayCoordinates_mem_vanishCloseRayBox (x := ⟨x, hx.1⟩) hx.2 ⟨le_rfl, le_rfl⟩
  choose q hq hqc hqK using fun i j ↦ exists_contDiff_norm_sub_le_of_continuousOn hK
    ((L.continuousOn_readout_box δ c 1 1 hf i j).comp hchart hmaps) hη
  refine ⟨fun y ↦ Matrix.of fun i j ↦ q i j y, hq, hqc, fun x hx i j ↦ ?_⟩
  have h := hqK i j (P x.val) ⟨x.val, ⟨x.property, hx⟩, rfl⟩
  rw [Function.comp_apply, show bandReadoutChart (P x.val) =
    graphJoinRayCoordinates (fun _ ↦ 1) x.val from
      bandReadoutChart_comparisonPoint Bcomp hc' x.val] at h
  exact h

end Readout

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)

/-- (8.35) with the errors of (8.34): the balance rows make the comparison pairing `W` at most `η'`
for large `J` and then large `m`, for every `η'` above the approximation error `η`. The error `η`
comes from replacing the finitely regular readout by a smooth symbol and need not tend to zero in
`J` or `m`. No limit of `W` is used. -/
theorem eventually_abs_comparison_le_of_bandActualBalance {n w : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α) {Q : WeylTestAmbient → ℝ}
    {χ : ℕ → ℕ → ℝ → ℝ} {V W rem r ρ τ : ℕ → ℕ → ℝ} {c d e N : ℕ → ℝ} {D η η' : ℝ}
    (hη : η < η')
    (hbal : ∀ J, ∀ᶠ m in atTop,
      V J m + S.bandTransitionRow hn hα J w Q m (χ J m) +
        S.bandTopRow hn hα J w Q m (χ J m) +
        S.bandReplacementRow hn hα J w Q m (χ J m) (V J m) + rem J m = 0)
    (hcmp : ∀ J, ∀ᶠ m in atTop, |V J m - W J m| ≤ η + e J + ρ J m)
    (he : Tendsto e atTop (𝓝 0)) (hρ : ∀ J, Tendsto (ρ J) atTop (𝓝 0))
    (htrans : ∀ J, Tendsto (fun m ↦ S.bandTransitionRow hn hα J w Q m (χ J m)) atTop (𝓝 0))
    (hN : Tendsto N atTop atTop)
    (htop : ∀ J, ∀ᶠ m in atTop, |S.bandTopRow hn hα J w Q m (χ J m)| ≤ D / N m)
    (hc : Tendsto c atTop (𝓝 0)) (hr : ∀ J, Tendsto (r J) atTop (𝓝 0))
    (hprincipal : ∀ J, ∀ᶠ m in atTop,
      |S.bandPhysicalPrincipal hn hα J w Q m (χ J m) - V J m| ≤ c J + r J m)
    (hd : Tendsto d atTop (𝓝 0)) (hτ : ∀ J, Tendsto (τ J) atTop (𝓝 0))
    (hrapid : ∀ J, ∀ᶠ m in atTop, |S.bandRapidRow hn hα J w Q m (χ J m)| ≤ d J + τ J m)
    (hrem : ∀ J, Tendsto (rem J) atTop (𝓝 0)) :
    ∀ᶠ J in atTop, ∀ᶠ m in atTop, |W J m| ≤ η' := by
  have hhalf : 0 < (η' - η) / 2 := by linarith only [hη]
  have hout : Tendsto (fun J ↦ e J + c J + d J) atTop (𝓝 0) := by
    simpa only [add_zero] using (he.add hc).add hd
  filter_upwards [hout.eventually (gt_mem_nhds hhalf)] with J hJ
  have hin : Tendsto (fun m ↦ ρ J m + r J m + τ J m +
      |S.bandTransitionRow hn hα J w Q m (χ J m)| + D / N m + |rem J m|) atTop (𝓝 0) := by
    simpa only [abs_zero, add_zero] using
      ((((hρ J).add (hr J)).add (hτ J)).add (htrans J).abs).add
        (tendsto_const_nhds.div_atTop hN) |>.add (hrem J).abs
  filter_upwards [hin.eventually (gt_mem_nhds hhalf), hbal J, hcmp J, htop J, hprincipal J,
    hrapid J] with m hm hb h₁ h₂ h₃ h₄
  have h₀ : S.bandReplacementRow hn hα J w Q m (χ J m) (V J m) =
      (S.bandPhysicalPrincipal hn hα J w Q m (χ J m) - V J m) +
        S.bandRapidRow hn hα J w Q m (χ J m) := rfl
  rw [h₀] at hb
  have t₁ := abs_le.mp (le_refl |S.bandTransitionRow hn hα J w Q m (χ J m)|)
  have t₂ := abs_le.mp (le_refl |rem J m|)
  rw [abs_le] at h₁ h₂ h₃ h₄ ⊢
  constructor
  · linarith only [hb, h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2, t₁.1, t₁.2, t₂.1, t₂.2,
      hm, hJ]
  · linarith only [hb, h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2, t₁.1, t₁.2, t₂.1, t₂.2,
      hm, hJ]

/-- The polarized readouts of the actual field are measurable for the unweighted
band measures. -/
theorem aestronglyMeasurable_band_readout (L : GraphJoinPlateauLimitSymbols (outer + 1))
    (δ' c' : ℝ) {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 4) :
    AEStronglyMeasurable
      (fun r ↦ Matrix.trace (L.readout δ' c' f r * weylPolarizationMatrix (Pi.single j 1)))
      (Measure.map (fun x : Carrier outer ↦ graphJoinRayCoordinates (fun _ ↦ 1) x.val)
        ((S.μ j).restrict (graphJoinInfiniteFrequencyFace outer))) := by
  have hfin := S.isFiniteMeasure j
  have he : Measurable fun x : Carrier outer ↦ graphJoinRayCoordinates (fun _ ↦ 1) x.val :=
    (measurable_graphJoinRayCoordinates measurable_const).comp measurable_subtypeVal
  have hbox : ∀ᵐ r ∂Measure.map (fun x : Carrier outer ↦ graphJoinRayCoordinates (fun _ ↦ 1) x.val)
      ((S.μ j).restrict (graphJoinInfiniteFrequencyFace outer)),
      r ∈ vanishCloseRayBox (outer + 1) 1 1 :=
    (ae_map_iff he.aemeasurable (isCompact_vanishCloseRayBox _ _ _).isClosed.measurableSet).mpr
      ((ae_restrict_of_ae (S.vanishClose_ae_unit_direction_limit j)).mono fun _ hx ↦
        graphJoinRayCoordinates_mem_vanishCloseRayBox hx ⟨le_rfl, le_rfl⟩)
  have : IsFiniteMeasure (Measure.map
      (fun x : Carrier outer ↦ graphJoinRayCoordinates (fun _ ↦ 1) x.val)
      ((S.μ j).restrict (graphJoinInfiniteFrequencyFace outer))) :=
    Measure.isFiniteMeasure_map _ _
  exact L.aestronglyMeasurable_readout_box δ' c' hbox hf _

/-- (8.34) and (8.14): the band signed law of the actual field, with the band step and with
`graphJoinActualLogBandCutoff` applied to the raw slot. This is the unit-multiplier specialization
only; for the paper scale `φ(2π a_p · slot)` see `vanishCloseSignedLaw_stripBand_of_approx`. For
every ray test and every `η > 0` it suffices to have one smooth compactly supported symbol which is
entrywise within `η` of the readout at the unit-direction comparison points (these exist,
`GraphJoinPlateauLimitSymbols.exists_smooth_band_readout`) and whose finite-scale pairings are at
most `η` for large `J` and then large `m` (the rows give this,
`eventually_abs_comparison_le_of_bandActualBalance`). -/
theorem vanishCloseSignedLaw_band_of_approx (L : GraphJoinPlateauLimitSymbols (outer + 1))
    {δ' c' : ℝ} (hBcomp : ContDiff ℝ ∞ Bcomp) {c : ℝ} (hc : 0 < c) {n w : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) (hw : ∀ J, 0 < w J) (hw₁ : ∀ᶠ J in atTop, w J ≤ 1)
    (happ : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → ∀ η > (0 : ℝ), ∃ Q : BandPoint → Mat₂,
      (∀ i j, ContDiff ℝ ∞ fun y ↦ Q y i j) ∧ (∀ i j, HasCompactSupport fun y ↦ Q y i j) ∧
      (∀ x : Carrier outer, ‖x.val.2.2.1‖ = 1 → ∀ i j,
        ‖Q (graphJoinBandComparisonPoint Bcomp c x.val) i j -
          L.readout δ' c' f (graphJoinRayCoordinates (fun _ ↦ 1) x.val) i j‖ ≤ η) ∧
      ∀ᶠ J in atTop, ∀ᶠ m in atTop, |(S.vanishClosePairing (logBandSmoothCompactMatrix Bcomp
        graphJoinBandStep graphJoinBandTopCutoff c (n J) (w J) Q) m).re| ≤ η) :
    vanishCloseSignedLaw (L.field δ' c')
      (vanishCloseBandMeasure outer (S.μPlus + S.μMinus) graphJoinActualLogBandCutoff)
      (vanishCloseBandMeasure outer S.μPlus graphJoinActualLogBandCutoff)
      (vanishCloseBandMeasure outer S.μMinus graphJoinActualLogBandCutoff) := by
  obtain ⟨hF, hF₀, hFl, hFr, -⟩ := graph_join_band_step_spec
  have hφ := graph_join_log_band_cutoff_spec
  have hφe (t : ℝ) : (graphJoinActualLogBandCutoff t : ℝ) =
      compactifyProfile graphJoinBandTopCutoff 0 t := by
    refine Real.coe_toNNReal _ ?_
    unfold compactifyProfile
    split
    · exact (hφ.2.2.1 _).1
    · exact le_rfl
  intro f hf
  rw [S.vanishCloseBandSignedExpr_eq_readouts L measurable_graphJoinActualLogBandCutoff
    graphJoinActualLogBandCutoff_le_one hf]
  obtain ⟨C, hC, htr⟩ := exists_norm_trace_sub_trace_le
  refine S.vanishClose_band_readout_eq_zero hBcomp hc hF hF₀ hFl hFr hφ.1
    (b := narrowWindowB / 5) (by norm_num [narrowWindowB]) hφ.2.2.2.2.2.1
    measurable_graphJoinActualLogBandCutoff graphJoinActualLogBandCutoff_le_one hφe hn hw hw₁
    (M := L.readout δ' c' f) (fun j ↦ S.aestronglyMeasurable_band_readout L δ' c' hf j)
    fun η hη ↦ ?_
  have hη' : 0 < min η (η / C) := lt_min hη (div_pos hη hC)
  obtain ⟨Q, hQ, hQc, hQL, hQm⟩ := happ f hf _ hη'
  refine ⟨Q, hQ, hQc, fun j x hx ↦ (htr _ _ j (hQL x hx)).trans ?_, ?_⟩
  · calc C * min η (η / C) ≤ C * (η / C) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      _ = η := mul_div_cancel₀ _ hC.ne'
  · exact hQm.mono fun J hJ ↦ hJ.mono fun m hm ↦ hm.trans (min_le_left _ _)

end GraphJoinFailureSequence

end NLW
