module

public import NLW.Angular.LayerActualMotionJets
public import NLW.Acoustic.OuterExpansionPrimitive

import NLW.Angular.LayerRoundCoefficientJets
import all NLW.Angular.OutgoingIncident
import all NLW.Angular.LayerActualMotionJets
import all NLW.Angular.InwardTaper
import NLW.Angular.OutgoingExtension
import NLW.Angular.LabelComposition
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing primitive on the selected packet charts -/

public section

open Set Filter MeasureTheory
open scoped ContDiff Topology Interval BigOperators

namespace NLW

open private extendedVelocity extendedLinear extendedRoot contDiff_extendedVelocity
  contDiff_extendedLinear contDiff_deriv_extendedRoot from NLW.Angular.OutgoingIncident
open private meanOutgoingRoot contDiffAt_meanOutgoingRoot outgoingAngularPhase_eq_meanOutgoingRoot
  layer_actual_outgoing_frequencies_pos from NLW.Angular.LayerActualMotionJets
open private frameChartPlanarNorm_sub_le frameChartPlanarNorm_le_two_mul_norm
  norm_le_frameChartPlanarNorm
  from NLW.Angular.InwardTaper

/-- An outgoing wave vanishes when its translated amplitude vanishes. -/
theorem outgoingIncidentWave_eq_zero_of_translated_amplitude {n t θ : ℝ}
    {k y : ℝ × ℝ} {A : ℝ × ℝ → ℝ}
    (h : A (y - outgoingIncidentTranslation n k t) = 0) :
    outgoingIncidentWave n k A (t, y, θ) = 0 := by
  unfold outgoingIncidentWave outgoingFlow
  change (_ * A (y - outgoingIncidentTranslation n k t)) * _ = 0
  rw [h, mul_zero, zero_mul]

/-- The zero-mean primitive vanishes wherever the translated amplitude vanishes. -/
theorem outgoingIncidentPrimitive_eq_zero_of_translated_amplitude {n t θ : ℝ}
    {k y : ℝ × ℝ} {A : ℝ × ℝ → ℝ}
    (h : A (y - outgoingIncidentTranslation n k t) = 0) :
    outgoingIncidentPrimitive n k A (t, y, θ) = 0 := by
  unfold outgoingIncidentPrimitive anglePrimitive
  simp only [outgoingIncidentWave_eq_zero_of_translated_amplitude h,
    intervalIntegral.integral_zero, zero_div, sub_zero]

variable {N Λ : ℕ} {aStar J D d : ℝ}

/-- The spherical outgoing time primitive with the phase translations of the
outer expansion, evaluated at scaled axial coordinate `x`. -/
@[expose] noncomputable def layerSphericalOutgoingPrimitive
    (P : InwardPacketData N Λ aStar J D d) (ε x : ℝ)
    (v : Space) (θ : ℝ × ℝ) : ℝ :=
  outerExpansionSphereSum P ε
    (fun lam e _ y φ ↦ layerActualOutgoingPrimitive N Λ lam e ((x, y), φ))
    (1 + ε * x, v, θ)

/-- The packet time primitive at the matching section is the incident sine potential. -/
theorem layer_spherical_outgoing_primitive_zero
    (P : InwardPacketData N Λ aStar J D d) (hN : 1 ≤ N) (hΛ : 0 < Λ)
    (ε : ℝ) (v : Space) (θ : ℝ × ℝ) :
    layerSphericalOutgoingPrimitive P ε 0 v θ =
      outerExpansionSphereSum P ε
        (fun lam _ _ y φ ↦ angularPotential N (incidentAmplitude N Λ lam y) φ)
        (1, v, θ) := by
  simp only [layerSphericalOutgoingPrimitive, outerExpansionSphereSum,
    layer_actual_outgoing_primitive_zero hN hΛ]

/-- The translation stays within two planar units on a common outgoing slab.
Below the matching radius this follows from the square-root reach estimate.
On the right it follows by integrating the bounded planar velocity. -/
theorem exists_layer_outgoing_translation_slab {N Λ : ℕ}
    (hN : 1 ≤ N) (hΛ : 0 < Λ) :
    ∃ δ > (0 : ℝ), ∀ i : AngularIndex N, ∀ κ ∈ Icc (-1 : ℝ) (1 + δ),
      frameChartPlanarNorm (outgoingIncidentTranslation
        (angularTemporal N i) (angularWaveVector N Λ i) κ) ≤ 2 := by
  have hsqrt (w : ℝ × ℝ) : frameChartPlanarNorm w = Real.sqrt (planarNormSq w) := by
    rw [show planarNormSq w = frameChartPlanarNorm w ^ 2 from
      (frameChart_pair_norm_sq w).symm, Real.sqrt_sq (norm_nonneg _)]
  let v := fun (i : AngularIndex N) => extendedVelocity (angularTemporal N i)
    (angularWaveVector N Λ i)
  have hv (i) : Continuous (v i) :=
    (contDiff_extendedVelocity
      (layer_actual_outgoing_frequencies_pos hN hΛ i).1.ne' _).continuous
  choose B hB using fun i => isCompact_Icc.exists_bound_of_continuousOn
    ((hv i).continuousOn (s := Icc (1 : ℝ) 2))
  let C : ℝ := 1 + ∑ i, max 0 (B i)
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => le_max_left 0 (B i)))
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  refine ⟨1 / (2 * C), one_div_pos.mpr (by positivity), ?_⟩
  intro i κ hκ
  obtain ⟨hn, hk⟩ := layer_actual_outgoing_frequencies_pos hN hΛ i
  by_cases ht : κ ≤ 1
  · rw [hsqrt]
    exact (sqrt_planarNormSq_outgoingIncidentTranslation_le hn hk ht).trans
      ((Real.sqrt_le_sqrt (by linarith only [hκ.1] : 1 - κ ≤ 2)).trans
        ((Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩))
  · have ht₁ : 1 ≤ κ := le_of_not_ge ht
    have ht₂ : κ ≤ 2 := hκ.2.trans (by
      have := (div_le_iff₀ (show 0 < 2 * C by positivity)).2
        (by linarith only [hC] : 1 ≤ 1 * (2 * C))
      linarith only [this])
    have hvel : ∀ s ∈ uIcc 1 κ, ‖v i s‖ ≤ C := by
      rw [uIcc_of_le ht₁]
      intro s hs
      refine (hB i s ⟨hs.1, hs.2.trans ht₂⟩).trans ?_
      exact (le_max_right 0 _).trans ((Finset.single_le_sum
        (f := fun j => max 0 (B j)) (fun j _ => le_max_left 0 (B j))
          (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))
    refine (frameChartPlanarNorm_le_two_mul_norm _).trans ?_
    change 2 * ‖∫ s in (1 : ℝ)..κ, v i s‖ ≤ 2
    refine (mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs ↦ hvel s (uIoc_subset_uIcc hs))) (by norm_num)).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr ht₁)]
    have h := (le_div_iff₀ (show 0 < 2 * C by positivity)).mp
      (show κ - 1 ≤ 1 / (2 * C) by linarith only [hκ.2])
    linarith only [h]

/-- The chord cutoff is locally one at every transported support point in the
front chart. This applies to the full topological support of the envelope. -/
theorem InwardPacketData.eventually_chordCutoff_eq_one_of_outgoing_support
    (P : InwardPacketData N Λ aStar J D d) (hD : 20 ≤ D)
    (k : Fin P.count) (v : UnitSphere) (w : ℝ × ℝ)
    (hfront : J • (v : Space) ∈ frameChartHemisphere (P.centers k) J)
    (hw : frameChartPlanarNorm w ≤ 2)
    (hs : frameProjection (P.centers k) (J • (v : Space)) - w ∈ tsupport (P.envelope k)) :
    ∀ᶠ z : Space in 𝓝 (v : Space),
      radialCutoff P.taper_pos P.taper_lt (z - (P.centers k : Space)) = 1 := by
  let y := frameProjection (P.centers k) (J • (v : Space))
  have hy : frameChartPlanarNorm y ≤ J :=
    (show frameChartPlanarNorm y < J from frameProjection_mem_disk hfront).le
  have hys : frameChartPlanarNorm (y - w) < 2 * D := P.envelope_disk k hs
  have hsmall : frameChartPlanarNorm y < 2 * D + 2 := by
    linarith only [frameChartPlanarNorm_sub_le y w, hw, hys]
  have hsqrt : Real.sqrt 2 ≤ (10 / 7 : ℝ) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hc := norm_frameChart_sub_center_le (P.centers k) hy
  rw [frameChart_frameProjection hfront, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (zero_le_one.trans P.radius_ge_one)] at hc
  have hphys : J * ‖(v : Space) - (P.centers k : Space)‖ < 3 * D := by
    have hu := mul_le_mul_of_nonneg_right hsqrt (norm_nonneg
      (!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2)))
    change Real.sqrt 2 * frameChartPlanarNorm y ≤
      (10 / 7 : ℝ) * frameChartPlanarNorm y at hu
    linarith only [hc, hu, hsmall, hD]
  have hv : ‖(v : Space) - (P.centers k : Space)‖ < 3 * D / J :=
    (lt_div_iff₀ (zero_lt_one.trans_le P.radius_ge_one)).2 (by simpa only [mul_comm] using hphys)
  have hcont : Continuous (fun z : Space => ‖z - (P.centers k : Space)‖) := by fun_prop
  filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const hv] with z hz
  exact radialCutoff_eq_one P.taper_pos P.taper_lt hz.le

/-- If every translated footpoint of a packet misses its original envelope
support, its contribution to the outgoing primitive vanishes for every phase. -/
theorem layer_actual_outgoing_primitive_eq_zero_off_translated_support
    (lam : ℝ × ℝ → ℝ) (ε x : ℝ) (y θ : ℝ × ℝ)
    (hs : ∀ i : AngularIndex N,
      y - outgoingIncidentTranslation (angularTemporal N i) (angularWaveVector N Λ i)
        (1 + ε * x) ∉ tsupport lam) :
    layerActualOutgoingPrimitive N Λ lam ε ((x, y), θ) = 0 := by
  unfold layerActualOutgoingPrimitive
  apply Finset.sum_eq_zero
  intro i _
  rw [outgoingAngularPrimitive, outgoingIncidentPrimitive_eq_zero_of_translated_amplitude, mul_zero]
  have hzero := image_eq_zero_of_notMem_tsupport (hs i)
  simp only [incidentAmplitude, hzero, mul_zero, zero_div]

namespace InwardSequenceStage

/-- The mixed distance and fast-time slope of the spherical primitive is the
sum of the matching inward charges and their explicit slow trace corrections. -/
theorem History.hasDerivAt_layerSphericalOutgoingPrimitive_distance_time_zero
    {ι : Type*} {a J D d D₁ : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
    {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
    {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
    {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (hNlarge : 56033280 ≤ N) (u : ι) (ha₀ : 0 ≤ a u) (ha : a u < 1)
    (j : ℕ) (hj : j ≤ M) (v : Space) (θ : ℝ × ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    HasDerivAt (fun x ↦ deriv (fun t : ℝ ↦
      layerSphericalOutgoingPrimitive (P u) ε (-x) v (θ + t • angularTime N)) 0)
      (∑ k, radialCutoff (P u).taper_pos (P u).taper_lt (v - ((P u).centers k : Space)) *
        (let y := frameProjection ((P u).centers k) (J u • v)
         let φ := θ + ((Λ : ℝ) / (10 * (N : ℝ)) / ε) • y
         let f := fun b : ℝ × ℝ ↦ fastTrace P (incidentLabels hN hΛ).d (S u j) k 0 (b, y, φ)
         show ℝ from -fderiv ℝ (inwardTraceFast f) (1, 0) (0, 1) -
           ε * qOutSlowTrace N Λ ((P u).envelope k) y φ)) 0 := by
  let y := fun k ↦ frameProjection ((P u).centers k) (J u • v)
  let φ := fun k ↦ θ + ((Λ : ℝ) / (10 * (N : ℝ)) / ε) • y k
  let w := fun k ↦ radialCutoff (P u).taper_pos (P u).taper_lt (v - ((P u).centers k : Space))
  let F := fun k x (t : ℝ) ↦ layerActualOutgoingPrimitive N Λ ((P u).envelope k) ε
    ((-x, y k), φ k + t • angularTime N)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ ↦
    (History.hasDerivAt_layerActualOutgoingPrimitive_distance_time_zero
      P hist hNlarge u ha₀ ha j hj k (y k) (φ k) hε).const_mul (w k))
  refine hs.congr_of_eventuallyEq ?_
  obtain ⟨δ, hδ, hregion⟩ := exists_layer_actual_outgoing_primitive_region
    (N := N) (Λ := Λ) (by omega) (by omega)
  have hc : ContinuousAt (fun x : ℝ ↦ 1 + ε * (-x)) 0 := by fun_prop
  have hinit : (fun x : ℝ ↦ 1 + ε * (-x)) 0 < 1 + δ := by
    simp only [neg_zero, mul_zero, add_zero, lt_add_iff_pos_right, hδ]
  have hnear : ∀ᶠ x : ℝ in 𝓝 0, 1 + ε * (-x) < 1 + δ :=
    hc.eventually (gt_mem_nhds hinit)
  filter_upwards [hnear] with x hx
  have ht (k : Fin (P u).count) : DifferentiableAt ℝ (F k x) 0 :=
    (hasDerivAt_layerActualOutgoingPrimitive_time_of_region (by omega) (by omega)
      ((P u).envelope_smooth k) ε (-x) (y k) (φ k)
      (fun i ↦ hregion _ ((P u).envelope_smooth k) ((P u).envelope_range k) i _ hx _ _)).differentiableAt
  have heq : (fun t : ℝ ↦ layerSphericalOutgoingPrimitive (P u) ε (-x) v
      (θ + t • angularTime N)) = fun t ↦ ∑ k, w k * F k x t := by
    funext t
    simp only [layerSphericalOutgoingPrimitive, outerExpansionSphereSum, w, F, y, φ]
    apply Finset.sum_congr rfl
    intro k _
    rw [add_right_comm θ]
  rw [heq]
  exact (HasDerivAt.fun_sum (u := Finset.univ)
    (fun k _ ↦ (ht k).hasDerivAt.const_mul (w k))).deriv

end InwardSequenceStage

local notation "Lift" => ProfilePoint × (ℝ × ℝ)

/-- The initial-envelope value at the spatial footpoint of an outgoing mode. -/
private noncomputable def outgoingFoot (N Λ : ℕ) (i : AngularIndex N)
    (p : ℝ × Lift) : ℝ × ℝ :=
  p.2.1.2 - outgoingIncidentTranslation (angularTemporal N i) (angularWaveVector N Λ i)
    (1 + p.1 * p.2.1.1)

private theorem contDiff_outgoingFoot (hN : 1 ≤ N) (hΛ : 0 < Λ) (i : AngularIndex N) :
    ContDiff ℝ ∞ (outgoingFoot N Λ i) := by
  unfold outgoingFoot outgoingIncidentTranslation
  exact contDiff_snd.fst.snd.sub ((contDiff_outgoingTranslation
    (contDiff_extendedVelocity (layer_actual_outgoing_frequencies_pos hN hΛ i).1.ne' _)).comp
      (by fun_prop))


/-- Topological support is contained in the union of the transported
envelope supports, including their boundaries. -/
theorem tsupport_layerActualOutgoingPrimitive_subset (hN : 1 ≤ N) (hΛ : 0 < Λ)
    (lam : ℝ × ℝ → ℝ) (ε : ℝ) :
    tsupport (layerActualOutgoingPrimitive N Λ lam ε) ⊆
      ⋃ i : AngularIndex N, {z : Lift |
        z.1.2 - outgoingIncidentTranslation (angularTemporal N i) (angularWaveVector N Λ i)
          (1 + ε * z.1.1) ∈ tsupport lam} := by
  apply closure_minimal
  · intro z hz
    by_contra h
    exact (Function.mem_support.mp hz)
      (layer_actual_outgoing_primitive_eq_zero_off_translated_support lam ε z.1.1 z.1.2 z.2
        (fun i hi ↦ h (mem_iUnion.2 ⟨i, hi⟩)))
  · apply isClosed_iUnion_of_finite
    intro i
    exact (isClosed_tsupport lam).preimage ((contDiff_outgoingFoot hN hΛ i).continuous.comp
      (continuous_const.prodMk continuous_id))

/-- The tapered spherical sum uses the full transported support in each
facing chart. The common slab width works for all selected packets. -/
theorem exists_layer_outgoing_chord_plateau (hN : 1 ≤ N) (hΛ : 0 < Λ) :
    ∃ δ > (0 : ℝ), ∀ {aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d),
      20 ≤ D → ∀ (k : Fin P.count) (v : UnitSphere) (i : AngularIndex N) (κ : ℝ),
        κ ∈ Icc (-1 : ℝ) (1 + δ) →
        J • (v : Space) ∈ frameChartHemisphere (P.centers k) J →
        frameProjection (P.centers k) (J • (v : Space)) -
          outgoingIncidentTranslation (angularTemporal N i) (angularWaveVector N Λ i) κ ∈
            tsupport (P.envelope k) →
        ∀ᶠ z : Space in 𝓝 (v : Space),
          radialCutoff P.taper_pos P.taper_lt (z - (P.centers k : Space)) = 1 := by
  obtain ⟨δ, hδ, hshift⟩ := exists_layer_outgoing_translation_slab hN hΛ
  exact ⟨δ, hδ, fun P hD k v i κ hκ hfront hs ↦
    P.eventually_chordCutoff_eq_one_of_outgoing_support hD k v _ hfront (hshift i κ hκ) hs⟩

private noncomputable def outgoingModeKernel (N Λ : ℕ) (i : AngularIndex N)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  (-2 * outgoingAngularRoot N Λ i p.1 / angularTemporal N i) *
    outgoingAngularPrimitive N Λ Prod.fst i (p.1,
      (p.2.1, 0) + outgoingIncidentTranslation (angularTemporal N i) (angularWaveVector N Λ i) p.1,
      p.2.2)

private theorem outgoingAngularPrimitive_eq_kernel_slice (i : AngularIndex N)
    (lam : ℝ × ℝ → ℝ) (κ : ℝ) (y : ℝ × ℝ) (θ : ℝ) :
    outgoingAngularPrimitive N Λ lam i (κ, y, θ) =
      outgoingAngularPrimitive N Λ Prod.fst i
        (κ, (lam (y - outgoingIncidentTranslation (angularTemporal N i)
          (angularWaveVector N Λ i) κ), 0) + outgoingIncidentTranslation (angularTemporal N i)
            (angularWaveVector N Λ i) κ, θ) := by
  unfold outgoingAngularPrimitive outgoingIncidentPrimitive anglePrimitive
  congr 2 <;> simp only [outgoingIncidentWave, outgoingFlow, incidentAmplitude,
    outgoingIncidentTranslation, add_sub_cancel_right]

private theorem outgoingModeKernel_region (hN : 1 ≤ N) (hΛ : 0 < Λ)
    (i : AngularIndex N) (p : ℝ × ℝ × ℝ)
    (hp : (p.1, (0, 0), p.2.2) ∈ outgoingPrimitiveRegion
        (angularTemporal N i) (angularWaveVector N Λ i)
        (incidentAmplitude N Λ (fun _ ↦ p.2.1))) :
    (p.1, (p.2.1, 0) + outgoingIncidentTranslation (angularTemporal N i)
      (angularWaveVector N Λ i) p.1, p.2.2) ∈
      outgoingPrimitiveRegion (angularTemporal N i) (angularWaveVector N Λ i)
        (incidentAmplitude N Λ Prod.fst) := by
  let n := angularTemporal N i
  let k := angularWaveVector N Λ i
  let U := outgoingIncidentRegion n k (incidentAmplitude N Λ Prod.fst)
  have hU : IsOpen U := isOpen_outgoingIncidentRegion
    (layer_actual_outgoing_frequencies_pos hN hΛ i).1.ne'
    ((contDiff_const.mul contDiff_fst).div_const _)
  have hsub : U ⊆ {q | 0 < outgoingDiscriminant n (planarNormSq k) q.1 ∧
      ∀ z, (q.1, q.2.1, z) ∈ U} := by
    intro q hq
    refine ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hq.1, fun _ ↦ ?_⟩
    exact hq
  apply interior_maximal hsub hU
  have h := (interior_subset hp).2 p.2.2
  refine ⟨h.1, ?_⟩
  change |outgoingIncidentShift n (planarNormSq k) p.1 *
    incidentAmplitude N Λ Prod.fst
      ((p.2.1, 0) + outgoingIncidentTranslation n k p.1 -
        outgoingIncidentTranslation n k p.1)| < 1
  rw [add_sub_cancel_right]
  exact h.2

private theorem contDiffAt_outgoingModeKernel (hN : 1 ≤ N) (hΛ : 0 < Λ)
    (i : AngularIndex N) (p : ℝ × ℝ × ℝ)
    (hp : (p.1, (0, 0), p.2.2) ∈ outgoingPrimitiveRegion
      (angularTemporal N i) (angularWaveVector N Λ i)
      (incidentAmplitude N Λ (fun _ ↦ p.2.1))) :
    ContDiffAt ℝ ∞ (outgoingModeKernel N Λ i) p := by
  obtain ⟨hn, hk⟩ := layer_actual_outgoing_frequencies_pos hN hΛ i
  have hreg := outgoingModeKernel_region hN hΛ i p hp
  have hroot := contDiffAt_outgoing_root (j := ∞) hn.ne' (interior_subset hp).1
  have ht := (contDiff_outgoingTranslation (contDiff_extendedVelocity hn.ne'
    (angularWaveVector N Λ i))).comp (contDiff_fst (E := ℝ) (F := ℝ × ℝ) (n := ∞))
  unfold outgoingModeKernel outgoingAngularPrimitive
  have hmap : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ (q.1,
      (q.2.1, 0) + outgoingIncidentTranslation (angularTemporal N i)
        (angularWaveVector N Λ i) q.1, q.2.2)) p :=
    contDiffAt_fst.prodMk
      (((contDiffAt_snd.fst.prodMk contDiffAt_const).add ht.contDiffAt).prodMk contDiffAt_snd.snd)
  have hA : ContDiff ℝ ∞ (incidentAmplitude N Λ Prod.fst) :=
    (contDiff_const.mul contDiff_fst).div_const _
  have hprim := contDiffAt_outgoingIncidentPrimitive hn hk hA hreg
  have hcomp := hprim.comp p hmap
  have hw : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦
      -2 * outgoingAngularRoot N Λ i q.1 / angularTemporal N i) p :=
    (contDiffAt_const.mul (hroot.comp p contDiffAt_fst)).div_const _
  exact hw.mul hcomp

private theorem periodic_outgoingModeKernel (hN : 1 ≤ N) (hΛ : 0 < Λ)
    (i : AngularIndex N) {κ a : ℝ}
    (hp : (κ, (0, 0), 0) ∈ outgoingPrimitiveRegion (angularTemporal N i)
      (angularWaveVector N Λ i) (incidentAmplitude N Λ (fun _ ↦ a))) :
    Function.Periodic (fun θ ↦ outgoingModeKernel N Λ i (κ, a, θ)) (2 * Real.pi) := by
  have hreg := outgoingModeKernel_region hN hΛ i (κ, a, 0) hp
  have hper := periodic_outgoingIncidentPrimitive (A := incidentAmplitude N Λ Prod.fst)
    (layer_actual_outgoing_frequencies_pos hN hΛ i).1.ne'
    ((contDiff_const.mul contDiff_fst).div_const _) hreg
  intro θ
  simpa only [outgoingModeKernel, outgoingAngularPrimitive] using
    congrArg (fun b : ℝ ↦ (-2 * outgoingAngularRoot N Λ i κ / angularTemporal N i) * b)
      (hper θ)

private theorem exists_comp_jet_majorant
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A B : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j) (hB : ∀ j, 0 ≤ B j) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ (f : F → G) (g : E → F) (x : E),
        ContDiffAt ℝ ∞ f (g x) → ContDiffAt ℝ ∞ g x →
        (∀ j, ‖iteratedFDeriv ℝ j f (g x)‖ ≤ A j) →
        (∀ j, 0 < j → ‖iteratedFDeriv ℝ j g x‖ ≤ B j) →
        ∀ m, ‖iteratedFDeriv ℝ m (f ∘ g) x‖ ≤ C m := by
  let C := fun m ↦ ∑ c : OrderedFinpartition m, A c.length * ∏ j : Fin c.length, B (c.partSize j)
  refine ⟨C, fun m ↦ Finset.sum_nonneg (fun c _ ↦ mul_nonneg (hA _)
    (Finset.prod_nonneg (fun j _ ↦ hB _))), ?_⟩
  intro f g x hf hg hF hG m
  have h := norm_iteratedFDerivWithin_comp_le_sum_orderedFinpartition
    (n := m) ((hf.of_le (by simp)).contDiffWithinAt (s := univ))
    ((hg.of_le (by simp)).contDiffWithinAt (s := univ))
    uniqueDiffOn_univ uniqueDiffOn_univ (mem_univ x) (mapsTo_univ g univ)
  simp only [iteratedFDerivWithin_univ] at h
  exact h.trans (Finset.sum_le_sum fun c _ ↦
    mul_le_mul (hF _) (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
      (fun j _ ↦ hG _ (c.partSize_pos j))) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (hA _))

private theorem exists_compact_jet_majorant
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} (hK : IsCompact K)
    {f : E → F} (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ j x, x ∈ K → ‖iteratedFDeriv ℝ j f x‖ ≤ C j := by
  have hcont (j : ℕ) : ContinuousOn (iteratedFDeriv ℝ j f) K :=
    fun x hx ↦ ((hf x hx).differentiableAt_iteratedFDeriv (by simp)).continuousAt.continuousWithinAt
  choose C hC using fun j ↦ hK.exists_bound_of_continuousOn (hcont j)
  exact ⟨fun j ↦ max 0 (C j), fun _ ↦ le_max_left _ _,
    fun j x hx ↦ (hC j x hx).trans (le_max_right _ _)⟩


/-- A uniform half-Jacobian bound for the angular inversion holds on both
sides of the matching radius. -/
theorem exists_layer_outgoing_uniform_angle_region (hN : 2457600 ≤ N) (hΛ : 0 < Λ) :
    ∃ δ > (0 : ℝ), ∀ (lam : ℝ × ℝ → ℝ), (∀ y, lam y ∈ Icc (0 : ℝ) 1) →
      ∀ (i : AngularIndex N) (κ : ℝ), κ < 1 + δ → ∀ y,
        1 / 2 < outgoingDiscriminant (angularTemporal N i)
          (planarNormSq (angularWaveVector N Λ i)) κ ∧
        |outgoingIncidentShift (angularTemporal N i) (planarNormSq (angularWaveVector N Λ i)) κ *
          incidentAmplitude N Λ lam y| ≤ 1 / 2 := by
  obtain ⟨δ, hδ, hright⟩ := exists_outgoingAngular_right_bounds
    (N := N) (Λ := (Λ : ℝ)) (by omega) (Nat.cast_pos.mpr hΛ)
  refine ⟨δ, hδ, fun lam hlim i κ hκ y ↦ ?_⟩
  have hj (θ : ℝ) : 1 / 2 ≤ 1 - outgoingIncidentShift (angularTemporal N i)
      (planarNormSq (angularWaveVector N Λ i)) κ * incidentAmplitude N Λ lam y * Real.sin θ := by
    by_cases hk : κ ≤ 1
    · exact layer_actual_outgoing_angle_jacobian_ge_half hN hΛ hlim i hk y θ
    · exact (hright lam hlim i κ ⟨(le_of_not_ge hk), hκ.le⟩ y θ).2.1
  have hd : 1 / 2 < outgoingDiscriminant (angularTemporal N i)
      (planarNormSq (angularWaveVector N Λ i)) κ := by
    by_cases hk : κ ≤ 1
    · exact (outgoingAngularWave_backward hN (Nat.cast_pos.mpr hΛ) hlim i hk y 0).1.1
    · exact (hright lam hlim i κ ⟨(le_of_not_ge hk), hκ.le⟩ y 0).1.1
  have hpos := hj (Real.pi / 2)
  have hneg := hj (-(Real.pi / 2))
  rw [Real.sin_pi_div_two, mul_one] at hpos
  rw [Real.sin_neg, Real.sin_pi_div_two, mul_neg, mul_one] at hneg
  exact ⟨hd, abs_le.2 ⟨by linarith only [hneg], by linarith only [hpos]⟩⟩

private theorem constant_amplitude_primitive_region (hN : 1 ≤ N) (hΛ : 0 < Λ)
    (i : AngularIndex N) {κ a θ : ℝ}
    (hd : 1 / 2 < outgoingDiscriminant (angularTemporal N i)
      (planarNormSq (angularWaveVector N Λ i)) κ)
    (hhalf : |outgoingIncidentShift (angularTemporal N i)
      (planarNormSq (angularWaveVector N Λ i)) κ *
      incidentAmplitude N Λ (fun _ ↦ a) 0| ≤ 1 / 2) :
    (κ, (0, 0), θ) ∈ outgoingPrimitiveRegion (angularTemporal N i)
      (angularWaveVector N Λ i) (incidentAmplitude N Λ (fun _ ↦ a)) := by
  let A := incidentAmplitude N Λ (fun _ ↦ a)
  let n := angularTemporal N i
  let k := angularWaveVector N Λ i
  let U := outgoingIncidentRegion n k A
  have hU : IsOpen U := isOpen_outgoingIncidentRegion
    (layer_actual_outgoing_frequencies_pos hN hΛ i).1.ne'
    ((contDiff_const.mul contDiff_const).div_const _)
  have hsub : U ⊆ {q | 0 < outgoingDiscriminant n (planarNormSq k) q.1 ∧
      ∀ z, (q.1, q.2.1, z) ∈ U} :=
    fun _ hq ↦ ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hq.1, fun _ ↦ hq⟩
  apply interior_maximal hsub hU
  refine ⟨hd, ?_⟩
  change |outgoingIncidentShift n (planarNormSq k) κ * A 0| < 1
  exact hhalf.trans_lt (by norm_num)

private noncomputable def outgoingModeJoint (N Λ : ℕ) (i : AngularIndex N)
    (q : (ℝ × Lift) × ℝ) : ℝ :=
  let κ := 1 + q.1.1 * q.1.2.1.1
  outgoingModeKernel N Λ i (κ, q.2, angularPhase (angularLabel N i) (angularOffset N i) q.1.2.2 -
    q.1.2.1.1 * meanOutgoingRoot N Λ i κ)

private noncomputable def outgoingPrimitiveJoint (N Λ : ℕ) (lam : ℝ × ℝ → ℝ)
    (q : ℝ × Lift) : ℝ :=
  ∑ i : AngularIndex N, outgoingModeJoint N Λ i (q, lam (outgoingFoot N Λ i q))

private theorem layerActualOutgoingPrimitive_eq_joint_mode (lam : ℝ × ℝ → ℝ)
    {ε : ℝ} (hε : ε ≠ 0) :
    layerActualOutgoingPrimitive N Λ lam ε = fun z ↦ outgoingPrimitiveJoint N Λ lam (ε, z) := by
  funext z
  unfold layerActualOutgoingPrimitive outgoingPrimitiveJoint
  apply Finset.sum_congr rfl
  intro i _
  unfold outgoingModeJoint outgoingModeKernel outgoingFoot
  rw [outgoingAngularPhase_eq_meanOutgoingRoot N Λ i hε,
    outgoingAngularPrimitive_eq_kernel_slice i lam]

/-- A common bound on each mixed jet on a compact coordinate window. The constants
use the prescribed envelope jet budgets and are uniform over every such envelope.
The compact derivative estimates are for fixed finite-dimensional kernels. -/
theorem exists_layer_actual_outgoing_primitive_uniform_jets
    (hN : 2457600 ≤ N) (hΛ : 0 < Λ) {K : Set Lift} (hK : IsCompact K)
    (B : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j) :
    ∃ η > 0, ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ (lam : ℝ × ℝ → ℝ), ContDiff ℝ ∞ lam →
        (∀ y, lam y ∈ Icc (0 : ℝ) 1) →
        (∀ j y, ‖iteratedFDeriv ℝ j lam y‖ ≤ B j) →
        ∀ ε ∈ Ioc (0 : ℝ) η, ∀ z ∈ K,
          ContDiffAt ℝ ∞ (layerActualOutgoingPrimitive N Λ lam ε) z ∧
          ∀ j, ‖iteratedFDeriv ℝ j (layerActualOutgoingPrimitive N Λ lam ε) z‖ ≤ C j := by
  obtain ⟨δ, hδ, hreg⟩ := exists_layer_outgoing_uniform_angle_region hN hΛ
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (continuous_fst.fst.continuousOn
    (s := K))
  let η := δ / (2 * (1 + max 0 R))
  have hη : 0 < η := by dsimp [η]; positivity
  let K' := Icc 0 η ×ˢ K
  have hK' : IsCompact K' := isCompact_Icc.prod hK
  have hκ (q : ℝ × Lift) (hq : q ∈ K') : 1 + q.1 * q.2.1.1 < 1 + δ := by
    have hr := (le_abs_self q.2.1.1).trans (hR q.2 hq.2)
    have hq₀ : 0 ≤ q.1 := hq.1.1
    have hq₁ : q.1 ≤ η := hq.1.2
    have hden : 0 < 2 * (1 + max 0 R) := by positivity
    have hmul := (le_div_iff₀ hden).mp hq₁
    have hb := mul_le_mul_of_nonneg_left (hr.trans (le_max_right 0 R)) hq₀
    nlinarith only [hmul, hb, hq₀, hδ]
  have hf (i : AngularIndex N) : ∀ q ∈ K' ×ˢ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ (outgoingModeJoint N Λ i) q := by
    intro q hq
    let κ := fun p : (ℝ × Lift) × ℝ ↦ 1 + p.1.1 * p.1.2.1.1
    have hk : ContDiffAt ℝ ∞ κ q := by dsimp [κ]; fun_prop
    have hd (t : ℝ) (ht : t < 1 + δ) :
        0 < outgoingDiscriminant (angularTemporal N i) (planarNormSq (angularWaveVector N Λ i)) t :=
      (by norm_num : (0 : ℝ) < 1 / 2).trans
        (hreg (fun _ ↦ 0) (fun _ ↦ ⟨le_rfl, zero_le_one⟩) i t ht 0).1
    have hmean := (contDiffAt_meanOutgoingRoot i hδ (hκ q.1 hq.1)
      (layer_actual_outgoing_frequencies_pos (by omega) hΛ i).1.ne' hd).comp q hk
    have ha : ContDiffAt ℝ ∞ (fun p : (ℝ × Lift) × ℝ ↦
        angularPhase (angularLabel N i) (angularOffset N i) p.1.2.2) q := by
      unfold angularPhase
      fun_prop
    let Φ := fun p : (ℝ × Lift) × ℝ ↦ (κ p, p.2,
      angularPhase (angularLabel N i) (angularOffset N i) p.1.2.2 -
        p.1.2.1.1 * meanOutgoingRoot N Λ i (κ p))
    have hΦ : ContDiffAt ℝ ∞ Φ q := hk.prodMk (contDiffAt_snd.prodMk
      (ha.sub (contDiffAt_fst.snd.fst.fst.mul hmean)))
    have hregion := hreg (fun _ ↦ q.2) (fun _ ↦ hq.2) i _ (hκ q.1 hq.1) 0
    exact (contDiffAt_outgoingModeKernel (by omega) hΛ i (Φ q)
      (constant_amplitude_primitive_region (by omega) hΛ i hregion.1 hregion.2)).comp q hΦ
  choose A hA hAf using fun i ↦ exists_compact_jet_majorant (hK'.prod isCompact_Icc) (hf i)
  have hfoot (i : AngularIndex N) : ContDiff ℝ ∞ (outgoingFoot N Λ i) :=
    contDiff_outgoingFoot (by omega) hΛ i
  choose T hT hTf using fun i ↦ exists_compact_jet_majorant hK'
    (fun q _ ↦ (hfoot i).contDiffAt (x := q))
  choose U hU hUf using fun i ↦ exists_comp_jet_majorant
    (E := ℝ × Lift) (F := ℝ × ℝ) (G := ℝ) B (T i) hB (hT i)
  obtain ⟨V, hV, hVf⟩ := exists_compact_jet_majorant hK'
    (f := fun q : ℝ × Lift ↦ q) (fun _ _ ↦ contDiffAt_id)
  choose W hW hWf using fun i ↦ exists_comp_jet_majorant
    (E := ℝ × Lift) (F := (ℝ × Lift) × ℝ) (G := ℝ) (A i)
    (fun j ↦ max (V j) (U i j)) (hA i) (fun j ↦ (hV j).trans (le_max_left _ _))
  let X := fun j ↦ ∑ i, W i j
  have hX (j) : 0 ≤ X j := Finset.sum_nonneg fun i _ ↦ hW i j
  obtain ⟨C, hC, hCf⟩ := exists_comp_jet_majorant
    (E := Lift) (F := ℝ × Lift) (G := ℝ) X (fun _ ↦ 1) hX (fun _ ↦ zero_le_one)
  refine ⟨η, hη, C, hC, ?_⟩
  intro lam hlam hrange hjet ε he z hz
  let q : ℝ × Lift := (ε, z)
  have hq : q ∈ K' := ⟨⟨he.1.le, he.2⟩, hz⟩
  have hjoint (i : AngularIndex N) :
      ContDiffAt ℝ ∞ (fun w : ℝ × Lift ↦ outgoingModeJoint N Λ i
        (w, lam (outgoingFoot N Λ i w))) q ∧
      ∀ j, ‖iteratedFDeriv ℝ j (fun w : ℝ × Lift ↦ outgoingModeJoint N Λ i
        (w, lam (outgoingFoot N Λ i w))) q‖ ≤ W i j := by
    let g := fun w : ℝ × Lift ↦ (w, lam (outgoingFoot N Λ i w))
    have hgf : ContDiff ℝ ∞ g := contDiff_id.prodMk (hlam.comp (hfoot i))
    have hmem : g q ∈ K' ×ˢ Icc (0 : ℝ) 1 := ⟨hq, hrange _⟩
    refine ⟨(hf i _ hmem).comp q hgf.contDiffAt, ?_⟩
    apply hWf i _ g q (hf i _ hmem) hgf.contDiffAt (fun j ↦ hAf i j _ hmem)
    intro j _
    change ‖iteratedFDeriv ℝ j (fun w ↦ (id w, (lam ∘ outgoingFoot N Λ i) w)) q‖ ≤ _
    rw [iteratedFDeriv_prodMk contDiffAt_id (hlam.comp (hfoot i)).contDiffAt (by simp),
      ContinuousMultilinearMap.opNorm_prod]
    exact max_le_max (hVf j q hq) (hUf i lam (outgoingFoot N Λ i) q
      hlam.contDiffAt (hfoot i).contDiffAt (fun l ↦ hjet l _) (fun l _ ↦ hTf i l q hq) j)
  have hs : ContDiffAt ℝ ∞ (outgoingPrimitiveJoint N Λ lam) q :=
    ContDiffAt.sum fun i _ ↦ (hjoint i).1
  have hj (j : ℕ) : ‖iteratedFDeriv ℝ j (outgoingPrimitiveJoint N Λ lam) q‖ ≤ X j := by
    unfold outgoingPrimitiveJoint
    rw [iteratedFDeriv_fun_sum_apply (fun i _ ↦ (hjoint i).1.of_le (by simp))]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (hjoint i).2 j)
  let L : Lift →L[ℝ] ℝ × Lift := (0 : Lift →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Lift)
  have hL (z' : Lift) : L z' = (0, z') := rfl
  have hLs : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun z' ↦ by simp [hL]
  have hline : (fun z' : Lift ↦ (ε, z')) = fun z' ↦ L z' + (ε, 0) := by
    funext z'
    simp only [hL, Prod.mk_add_mk, zero_add, add_zero]
  rw [layerActualOutgoingPrimitive_eq_joint_mode lam he.1.ne']
  refine ⟨hs.comp z (by fun_prop), ?_⟩
  apply hCf _ (fun z' : Lift ↦ (ε, z')) z hs (by fun_prop) hj
  intro j hj₀
  rw [hline, iteratedFDeriv_add_const_apply hj₀]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj₀.ne'
  rw [← norm_iteratedFDeriv_fderiv]
  rw [show fderiv ℝ (fun z' ↦ L z') = fun _ ↦ L from funext fun _ ↦ L.fderiv]
  cases j with
  | zero => simpa only [norm_iteratedFDeriv_zero] using hLs
  | succ j => rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]; exact zero_le_one

/-- A single supremum bound works for every selected packet family, every
fast phase, and both sides of the matching radius in the common slab.
It depends only on the fixed angular frequencies and can be chosen before
the additive constant in the moving graph. -/
theorem exists_layer_spherical_outgoing_primitive_bound
    (hN : 2457600 ≤ N) (hΛ : 0 < Λ) :
    ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ {aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d)
        (ε x : ℝ) (v : Space) (θ : ℝ × ℝ), 1 + ε * x ∈ Icc (-1 : ℝ) (1 + δ) →
        |layerSphericalOutgoingPrimitive P ε x v θ| ≤ C := by
  obtain ⟨δ, hδ, hreg⟩ := exists_layer_actual_outgoing_primitive_region hN hΛ
  let K := Icc (-1 : ℝ) (1 + δ / 2) ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hsm (i : AngularIndex N) (q) (hq : q ∈ K) :
      ContDiffAt ℝ ∞ (outgoingModeKernel N Λ i) q :=
    contDiffAt_outgoingModeKernel (by omega) hΛ i q
      (hreg (fun _ ↦ q.2.1) contDiff_const (fun _ ↦ hq.2.1) i _
        (hq.1.2.trans_lt (by linarith only [hδ])) _ _)
  choose C hC using fun i ↦ hK.exists_bound_of_continuousOn
    (fun q hq ↦ (hsm i q hq).continuousAt.continuousWithinAt)
  let B := ∑ i : AngularIndex N, max 0 (C i)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ ↦ le_max_left _ _)
  refine ⟨δ / 2, half_pos hδ, B, hB, ?_⟩
  intro aStar J D d P ε x v θ hx
  let κ := 1 + ε * x
  have hmode (i : AngularIndex N) (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (φ : ℝ) :
      |outgoingModeKernel N Λ i (κ, a, φ)| ≤ max 0 (C i) := by
    have hp : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
    let m := toIcoDiv hp 0 φ
    let ψ := φ - m • (2 * Real.pi)
    have hψ : ψ ∈ Icc (0 : ℝ) (2 * Real.pi) := Ico_subset_Icc_self
      (by simpa only [zero_add] using sub_toIcoDiv_zsmul_mem_Ico hp 0 φ)
    have hperiod := periodic_outgoingModeKernel (by omega) hΛ i
      (hreg (fun _ ↦ a) contDiff_const (fun _ ↦ ha) i κ
        (hx.2.trans_lt (by linarith only [hδ])) 0 0)
    have hshift := hperiod.int_mul m ψ
    have heq : ψ + (m : ℝ) * (2 * Real.pi) = φ := by
      simp only [ψ, zsmul_eq_mul, sub_add_cancel]
    rw [heq] at hshift
    rw [hshift, ← Real.norm_eq_abs]
    exact (hC i (κ, a, ψ) ⟨hx, ha, hψ⟩).trans (le_max_right _ _)
  have hchart (k : Fin P.count) (y φ : ℝ × ℝ) :
      |layerActualOutgoingPrimitive N Λ (P.envelope k) ε ((x, y), φ)| ≤ B := by
    unfold layerActualOutgoingPrimitive
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [outgoingAngularPrimitive_eq_kernel_slice i (P.envelope k)]
    exact hmode i _ (P.envelope_range k _) _
  let w := fun k ↦ radialCutoff P.taper_pos P.taper_lt (v - (P.centers k : Space))
  let F := fun k ↦ layerActualOutgoingPrimitive N Λ (P.envelope k) ε
    ((x, frameProjection (P.centers k) (J • v)),
      θ + ((Λ : ℝ) / (10 * (N : ℝ)) / ε) • frameProjection (P.centers k) (J • v))
  change |∑ k, w k * F k| ≤ B
  by_cases hw : ∃ k, w k ≠ 0
  · obtain ⟨k, hk⟩ := hw
    have hnear (l : Fin P.count) (hl : w l ≠ 0) :
        dist v (P.centers l : Space) < 4 * D / J := by
      rw [dist_eq_norm]
      exact lt_of_not_ge fun h ↦ hl (radialCutoff_eq_zero P.taper_pos P.taper_lt h)
    have hkill (l : Fin P.count) (hlk : l ≠ k) : w l = 0 := by
      by_contra hl
      have hsep := P.geometry.outer_separated hlk
      change 20 * (D / J) ≤ dist (P.centers l : Space) (P.centers k : Space) at hsep
      have htri := dist_triangle (P.centers l : Space) v (P.centers k : Space)
      rw [dist_comm (P.centers l : Space) v] at htri
      have hp : 0 < D / J := by
        have ht := P.taper_pos
        rw [mul_div_assoc] at ht
        linarith only [ht]
      rw [mul_div_assoc] at hnear
      linarith only [hnear l hl, hnear k hk, hsep, htri, hp]
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by rw [hkill l hlk, zero_mul])
      (fun h ↦ (h (Finset.mem_univ k)).elim), abs_mul]
    have hunit := radialCutoff_mem_Icc P.taper_pos P.taper_lt (v - (P.centers k : Space))
    rw [abs_of_nonneg hunit.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hunit.2).trans (hchart k _ _)
  · push Not at hw
    simp only [hw, zero_mul, Finset.sum_const_zero, abs_zero, hB]


private theorem layer_outgoing_primitive_eventuallyEq_add_periods
    (hN : 1 ≤ N) (hΛ : 0 < Λ) {lam : ℝ × ℝ → ℝ} (hlam : ContDiff ℝ ∞ lam)
    {ε δ : ℝ} {p : Lift} (hp : 1 + ε * p.1.1 < 1 + δ)
    (hreg : ∀ i : AngularIndex N, ∀ κ < 1 + δ, ∀ y θ,
      (κ, y, θ) ∈ outgoingPrimitiveRegion (angularTemporal N i)
        (angularWaveVector N Λ i) (incidentAmplitude N Λ lam))
    (m : ℤ × ℤ) :
    (fun z : Lift ↦ layerActualOutgoingPrimitive N Λ lam ε
      (z + (0, ((m.1 : ℝ) * (2 * Real.pi), (m.2 : ℝ) * (2 * Real.pi))))) =ᶠ[𝓝 p]
      layerActualOutgoingPrimitive N Λ lam ε := by
  have hc : ContinuousAt (fun z : Lift ↦ 1 + ε * z.1.1) p := by fun_prop
  filter_upwards [hc.eventually (gt_mem_nhds hp)] with z hz
  unfold layerActualOutgoingPrimitive
  apply Finset.sum_congr rfl
  intro i _
  let κ := 1 + ε * z.1.1
  let φ := outgoingAngularPhase N Λ ε i κ z.2
  let v := angularLabel N i
  have hφ : outgoingAngularPhase N Λ ε i κ
      (z.2 + ((m.1 : ℝ) * (2 * Real.pi), (m.2 : ℝ) * (2 * Real.pi))) =
        φ + ((v.1 * m.1 + v.2 * m.2 : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [φ, v, outgoingAngularPhase, angularPhase, Prod.fst_add, Prod.snd_add,
      Int.cast_add, Int.cast_mul]
    ring
  have hA : ContDiff ℝ ∞ (incidentAmplitude N Λ lam) :=
    (contDiff_const.mul hlam).div_const _
  have hper := periodic_outgoingIncidentPrimitive
    (layer_actual_outgoing_frequencies_pos hN hΛ i).1.ne' hA (hreg i κ hz z.1.2 φ)
  simp only [Prod.fst_add, Prod.snd_add, add_zero]
  change (-2 * outgoingAngularRoot N Λ i κ / angularTemporal N i) *
    outgoingAngularPrimitive N Λ lam i (κ, z.1.2,
      outgoingAngularPhase N Λ ε i κ
        (z.2 + ((m.1 : ℝ) * (2 * Real.pi), (m.2 : ℝ) * (2 * Real.pi)))) = _
  rw [hφ]
  exact congrArg (fun b : ℝ ↦ (-2 * outgoingAngularRoot N Λ i κ / angularTemporal N i) * b)
    (hper.int_mul (v.1 * m.1 + v.2 * m.2) φ)

/-- The same envelope jet budgets control all displacement segments in the
logarithmic slab. The threshold and derivative constants are chosen before
the envelope is selected. -/
theorem exists_layer_actual_outgoing_primitive_uniform_segment_jets
    (hN : 2457600 ≤ N) (hΛ : 0 < Λ) {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    {Y : Set (ℝ × ℝ)} (hY : IsCompact Y)
    (B : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j) :
    ∃ η > 0, ∀ n : ℕ, ∃ C ≥ 0, ∀ (lam : ℝ × ℝ → ℝ), ContDiff ℝ ∞ lam →
      (∀ y, lam y ∈ Icc (0 : ℝ) 1) → (∀ j y, ‖iteratedFDeriv ℝ j lam y‖ ≤ B j) →
      ∀ ε ∈ Ioc (0 : ℝ) η, ∀ p : Lift,
        p.1.1 ∈ Icc (-L * Real.log ε⁻¹) R → p.1.2 ∈ Y →
        ∀ t ∈ Icc (0 : ℝ) 1,
          let z := ((t * (-ε * p.1.1), p.1.2), p.2)
          ContDiffAt ℝ ∞ (layerActualOutgoingPrimitive N Λ lam ε) z ∧
            LayerMovingJetLE n z (layerActualOutgoingPrimitive N Λ lam ε) C := by
  let K := (1 + L + R) * Real.exp 1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let Θ := Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)
  let S := (Icc (-K) K ×ˢ Y) ×ˢ Θ
  have hS : IsCompact S := (isCompact_Icc.prod hY).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨η, hη, C, hC, hbound⟩ :=
    exists_layer_actual_outgoing_primitive_uniform_jets hN hΛ hS B hB
  obtain ⟨δ, hδ, hreg⟩ := exists_layer_actual_outgoing_primitive_region hN hΛ
  let γ := δ / (2 * (1 + K))
  have hγ : 0 < γ := by dsimp [γ]; positivity
  refine ⟨min (min η 1) γ, lt_min (lt_min hη zero_lt_one) hγ, fun n ↦ ?_⟩
  refine ⟨∑ j ∈ Finset.range (n + 1), C j, Finset.sum_nonneg (fun j _ ↦ hC j), ?_⟩
  intro lam hlam hlim hjet ε he p hp hy t hts z
  have he₀ : ε ≤ min η 1 := he.2.trans (min_le_left _ _)
  have he₁ : ε ≤ 1 := he₀.trans (min_le_right _ _)
  have hel : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ he.1).2 he₁)
  have hr : |p.1.1| ≤ L * Real.log ε⁻¹ + R := by
    apply abs_le.mpr
    constructor <;> linarith only [hp.1, hp.2, hR, mul_nonneg hL hel]
  have hp₁ : ε * (1 + |p.1.1|) ≤ K := by
    simpa only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul, K] using
      layerMoving_epsilon_radial_weight_le he.1 he₁ hL hR hr 1
  have hm : |t * (-ε * p.1.1)| ≤ K := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos he.1, abs_of_nonneg hts.1]
    calc
      _ ≤ ε * |p.1.1| := mul_le_of_le_one_left (mul_nonneg he.1.le (abs_nonneg _)) hts.2
      _ ≤ ε * (1 + |p.1.1|) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) he.1.le
      _ ≤ K := hp₁
  have hsmall : 1 + ε * z.1.1 < 1 + δ := by
    have hx := (le_abs_self z.1.1).trans hm
    have heγ : ε ≤ γ := he.2.trans (min_le_right _ _)
    have hh := (le_div_iff₀ (show 0 < 2 * (1 + K) by positivity)).mp heγ
    have hh' := mul_le_mul_of_nonneg_left hx he.1.le
    nlinarith only [hh, hh', hδ, he.1]
  have hπ : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  let m := (toIcoDiv hπ 0 z.2.1, toIcoDiv hπ 0 z.2.2)
  let b : Lift := (0, (((-m.1 : ℤ) : ℝ) * (2 * Real.pi), ((-m.2 : ℤ) : ℝ) * (2 * Real.pi)))
  have hz : z + b ∈ S := by
    have hb : (z + b).1 = z.1 := by simp only [b, Prod.fst_add, add_zero]
    change (z + b).1 ∈ Icc (-K) K ×ˢ Y ∧ (z + b).2 ∈ Θ
    rw [hb]
    refine ⟨⟨abs_le.mp hm, hy⟩, ?_⟩
    exact ⟨Ico_subset_Icc_self (by
      simpa only [b, m, Prod.snd_add, Prod.fst_add, Int.cast_neg, neg_mul, ← sub_eq_add_neg,
        ← zsmul_eq_mul, zero_add] using sub_toIcoDiv_zsmul_mem_Ico hπ 0 z.2.1),
      Ico_subset_Icc_self (by
      simpa only [b, m, Prod.snd_add, Int.cast_neg, neg_mul, ← sub_eq_add_neg,
        ← zsmul_eq_mul, zero_add] using sub_toIcoDiv_zsmul_mem_Ico hπ 0 z.2.2)⟩
  obtain ⟨hsm, hj⟩ := hbound lam hlam hlim hjet ε ⟨he.1, he₀.trans (min_le_left _ _)⟩ (z + b) hz
  have heq := layer_outgoing_primitive_eventuallyEq_add_periods (by omega) hΛ hlam hsmall
    (hreg lam hlam hlim) (-m.1, -m.2)
  have hadd : ContDiffAt ℝ ∞ (fun w : Lift ↦ w + b) z := by fun_prop
  have hs := hsm.comp z hadd
  refine ⟨hs.congr_of_eventuallyEq heq.symm, fun j hjn ↦ ?_⟩
  have heqj := (heq.iteratedFDeriv ℝ j).eq_of_nhds
  rw [iteratedFDeriv_comp_add_right] at heqj
  rw [← heqj]
  exact (hj j).trans (Finset.single_le_sum (f := C) (fun k _ ↦ hC k)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn)))

/-- For packet charts on a sphere of fixed radius, the logarithmic-segment
bounds hold at the translated phases used by the spherical primitive.
The smoothness and jets are in the independent scaled chart variables. -/
theorem exists_inward_packet_outgoing_primitive_segment_jets
    {J L R : ℝ} (hN : 2457600 ≤ N) (hΛ : 0 < Λ) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (B : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j) :
    ∃ η > 0, ∀ n : ℕ, ∃ C ≥ 0,
      ∀ {aStar D d : ℝ} (P : InwardPacketData N Λ aStar J D d),
        (∀ k j y, ‖iteratedFDeriv ℝ j (P.envelope k) y‖ ≤ B j) →
        ∀ ε ∈ Ioc (0 : ℝ) η, ∀ (k : Fin P.count) (v : UnitSphere),
          J • (v : Space) ∈ frameChartHemisphere (P.centers k) J →
          ∀ θ : ℝ × ℝ, ∀ r ∈ Icc (-L * Real.log ε⁻¹) R, ∀ t ∈ Icc (0 : ℝ) 1,
            let y := frameProjection (P.centers k) (J • (v : Space))
            let φ := θ + ((Λ : ℝ) / (10 * (N : ℝ)) / ε) • y
            let z := ((t * (-ε * r), y), φ)
            ContDiffAt ℝ ∞ (layerActualOutgoingPrimitive N Λ (P.envelope k) ε) z ∧
              LayerMovingJetLE n z (layerActualOutgoingPrimitive N Λ (P.envelope k) ε) C := by
  obtain ⟨η, hη, hb⟩ := exists_layer_actual_outgoing_primitive_uniform_segment_jets
    hN hΛ hL hR (isCompact_closedBall (0 : ℝ × ℝ) J) B hB
  refine ⟨η, hη, fun n ↦ ?_⟩
  obtain ⟨C, hC, hc⟩ := hb n
  refine ⟨C, hC, ?_⟩
  intro aStar D d P hjet ε hε k v hf θ r hr t ht y φ z
  have hy : y ∈ Metric.closedBall (0 : ℝ × ℝ) J := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_frameChartPlanarNorm y).trans
      (show frameChartPlanarNorm y < J from frameProjection_mem_disk hf).le
  exact hc (P.envelope k) (P.envelope_smooth k) (P.envelope_range k) (hjet k)
    ε hε ((r, y), φ) hr hy t ht

end NLW
