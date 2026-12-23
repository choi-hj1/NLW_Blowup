module

public import NLW.Acoustic.OuterChartDataScaled
public import NLW.Acoustic.OuterChartDataCompose

import NLW.Angular.OutgoingGraphCoefficients
import NLW.Angular.WithinIntegration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Averages over radial segments and evaluation on the graphs

Section 4.4, before (4.20): the facts used to replace `1 - s` by `B` in a principal oscillatory
profile. An increment along a segment is the increment times the average of the derivative, and such
averages stay in the class of functions with bounded derivatives. The `O(ε)` estimate for the
replacement is not stated in this file.
-/

public section

namespace NLW

open Set Filter MeasureTheory
open scoped BigOperators Topology ContDiff

variable {P : Type*} {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The pairs of a point and an increment along `b` with both ends in `V`. -/
@[expose] def outerChartSegmentDomain (b : E) (V : Set E) : Set (E × ℝ) :=
  {q | q.1 ∈ V ∧ q.1 + q.2 • b ∈ V}

private noncomputable def segmentMap (b : E) (t : ℝ) : E × ℝ →L[ℝ] E :=
  ContinuousLinearMap.fst ℝ E ℝ + t • (ContinuousLinearMap.snd ℝ E ℝ).smulRight b

private theorem segmentMap_apply (b : E) (t : ℝ) (q : E × ℝ) :
    segmentMap b t q = q.1 + (t * q.2) • b := by
  change q.1 + t • q.2 • b = _
  rw [smul_smul]

theorem isOpen_outerChartSegmentDomain (b : E) {V : Set E} (hV : IsOpen V) : IsOpen (outerChartSegmentDomain b V) :=
  (hV.preimage continuous_fst).inter
    (hV.preimage (continuous_fst.add (continuous_snd.smul continuous_const)))

theorem convex_outerChartSegmentDomain (b : E) {V : Set E} (hV : Convex ℝ V) :
    Convex ℝ (outerChartSegmentDomain b V) := by
  have h : outerChartSegmentDomain b V =
      (segmentMap b 0) ⁻¹' V ∩ (segmentMap b 1) ⁻¹' V := by
    ext q
    simp only [outerChartSegmentDomain, mem_ofPred_eq, mem_inter_iff, mem_preimage, segmentMap_apply,
      zero_mul, zero_smul, add_zero, one_mul]
  rw [h]
  exact (hV.is_linear_preimage (segmentMap b 0).toLinearMap.isLinear).inter
    (hV.is_linear_preimage (segmentMap b 1).toLinearMap.isLinear)

private theorem segment_mem {b : E} {V : Set E} (hV : Convex ℝ V) {q : E × ℝ}
    (hq : q ∈ outerChartSegmentDomain b V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : segmentMap b t q ∈ V := by
  have h := hV hq.1 hq.2 (sub_nonneg.mpr ht.2) ht.1 (by ring : (1 - t) + t = 1)
  rw [segmentMap_apply]
  convert h using 1
  rw [smul_add, smul_smul, ← add_assoc, ← add_smul]
  simp

private theorem segmentMap_norm (b : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖segmentMap b t‖ ≤ 1 + ‖b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q ↦ ?_
  rw [segmentMap_apply]
  have ht' : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  have h₁ : ‖(t * q.2) • b‖ ≤ ‖q‖ * ‖b‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg b)
    exact (mul_le_of_le_one_left (abs_nonneg _) ht').trans (norm_snd_le q)
  calc ‖q.1 + (t * q.2) • b‖ ≤ ‖q‖ + ‖q‖ * ‖b‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_fst_le q) h₁)
    _ = (1 + ‖b‖) * ‖q‖ := by ring

private theorem segment_slices {V : P → Set E} {g : P → E → ℝ} (hg : OuterChartJetBounded n V V g)
    (hV : ∀ i, IsOpen (V i)) (hc : ∀ i, Convex ℝ (V i)) (b : E) :
    ∃ C, ∀ m ≤ n, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ outerChartSegmentDomain b (V i),
      ‖iteratedFDeriv ℝ m (fun q ↦ g i (segmentMap b t q)) q‖ ≤ C := by
  have hg' : OuterChartJetBounded n (fun j : P × Icc (0 : ℝ) 1 ↦ V j.1) (fun j ↦ V j.1) fun j ↦ g j.1 :=
    ⟨fun j ↦ hg.1 j.1, hg.2.imp fun _ hC m hm j ↦ hC m hm j.1⟩
  have h₁ : OuterChartJetSlope n (fun j : P × Icc (0 : ℝ) 1 ↦ outerChartSegmentDomain b (V j.1))
      (fun j ↦ outerChartSegmentDomain b (V j.1)) fun j ↦ segmentMap b (j.2 : ℝ) :=
    OuterChartJetSlope.linear (fun j : P × Icc (0 : ℝ) 1 ↦ segmentMap b (j.2 : ℝ))
      fun j ↦ segmentMap_norm b j.2.2
  obtain ⟨C, hC⟩ := (hg'.comp_slope h₁ (fun j ↦ hV j.1) (fun _ ↦ subset_rfl)
    (fun j ↦ isOpen_outerChartSegmentDomain b (hV j.1)) (fun _ ↦ subset_rfl)
    (fun j _ hq ↦ segment_mem (hc j.1) hq j.2.2)
    fun j _ hq ↦ segment_mem (hc j.1) hq j.2.2).2
  exact ⟨C, fun m hm i t ht q hq ↦ hC m hm (i, ⟨t, ht⟩) q hq⟩

private theorem segment_joint {V : Set E} (hc : Convex ℝ V) {g : E → ℝ}
    (hg : ContDiffOn ℝ ∞ g V) (b : E) :
    ContDiffOn ℝ ∞ (fun p : (E × ℝ) × ℝ ↦ g (p.1.1 + (p.2 * p.1.2) • b))
      (outerChartSegmentDomain b V ×ˢ Icc (0 : ℝ) 1) := by
  have hm : ContDiff ℝ ∞ fun p : (E × ℝ) × ℝ ↦ p.1.1 + (p.2 * p.1.2) • b :=
    contDiff_fst.fst.add ((contDiff_snd.mul contDiff_fst.snd).smul contDiff_const)
  refine hg.comp hm.contDiffOn fun p hp ↦ ?_
  have := segment_mem hc hp.1 hp.2
  rwa [segmentMap_apply] at this

/-- Averages over segments stay bounded with all fixed derivatives. -/
theorem OuterChartJetBounded.segment {V : P → Set E} {g : P → E → ℝ} (hg : OuterChartJetBounded n V V g)
    (hV : ∀ i, IsOpen (V i)) (hc : ∀ i, Convex ℝ (V i)) (b : E) :
    OuterChartJetBounded n (fun i ↦ outerChartSegmentDomain b (V i)) (fun i ↦ outerChartSegmentDomain b (V i))
      fun i q ↦ ∫ t in (0 : ℝ)..1, g i (q.1 + (t * q.2) • b) := by
  obtain ⟨C, hC⟩ := segment_slices hg hV hc b
  refine ⟨fun i ↦ contDiffOn_unit_intervalIntegral (convex_outerChartSegmentDomain b (hc i))
    (isOpen_outerChartSegmentDomain b (hV i)).uniqueDiffOn (F := fun (q : E × ℝ) t ↦ g i (q.1 + (t * q.2) • b))
      (segment_joint (hc i) (hg.1 i) b), C, fun m hm i q hq ↦ ?_⟩
  refine norm_iteratedFDeriv_outgoing_segment_average_le (isOpen_outerChartSegmentDomain b (hV i))
    (convex_outerChartSegmentDomain b (hc i)) (segment_joint (hc i) (hg.1 i) b) hq m fun t ht ↦ ?_
  have := hC m hm i t ht q hq
  simpa only [segmentMap_apply] using this

/-- The increment of a smooth function along a segment. -/
theorem outerChart_sub_eq_segment {V : Set E} (hV : IsOpen V) (hc : Convex ℝ V) {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f V) (b : E) {q : E × ℝ} (hq : q ∈ outerChartSegmentDomain b V) :
    f (q.1 + q.2 • b) - f q.1 =
      q.2 * ∫ t in (0 : ℝ)..1, fderiv ℝ f (q.1 + (t * q.2) • b) b := by
  let c : ℝ → E := fun t ↦ q.1 + (t * q.2) • b
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : c t ∈ V := by
    have := segment_mem hc hq ht
    rwa [segmentMap_apply] at this
  have hcd (t : ℝ) : HasDerivAt c (q.2 • b) t := by
    have h := (((hasDerivAt_id t).mul_const q.2).smul_const b).const_add q.1
    rwa [one_mul] at h
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (f ∘ c) (q.2 * fderiv ℝ f (c t) b) t := by
    have h := (((hf.contDiffAt (hV.mem_nhds (hm t ht))).differentiableAt
      (by simp)).hasFDerivAt).comp_hasDerivAt t (hcd t)
    rwa [map_smul, smul_eq_mul] at h
  have hcont : ContinuousOn (fun t ↦ q.2 * fderiv ℝ f (c t) b) (Icc (0 : ℝ) 1) := by
    intro t ht
    have h := ((hf.contDiffAt (hV.mem_nhds (hm t ht))).fderiv_right (m := 0)
      (by simp)).continuousAt
    exact (continuousAt_const.mul ((h.comp (f := c) (hcd t).continuousAt).clm_apply
      continuousAt_const)).continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hd t (by simpa only [uIcc_of_le zero_le_one] using ht))
    (hcont.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_const_mul] at h
  rw [h]
  simp [c]

end NLW
