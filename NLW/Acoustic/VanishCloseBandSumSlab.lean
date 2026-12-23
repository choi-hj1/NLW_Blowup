module

public import NLW.Acoustic.VanishCloseBandSumRates

import all NLW.Acoustic.GraphJoinFailureSequence
import all NLW.Acoustic.GraphJoinSignedComposition
import all NLW.Acoustic.GraphJoinSignedDiagonal
import all NLW.Acoustic.GraphJoinSignedDiagonalBalance
import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.LogFacePlateauRows
import all NLW.Acoustic.VanishCloseTransportBounded
import all NLW.Acoustic.VanishCloseTransportCommutator
import all NLW.Acoustic.VanishCloseBandSumRates
import all NLW.Scalar.HighCrossEvolution
import all NLW.Scalar.PositiveWeakSliceTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pairings with fields which are square integrable on a time slab

Section 8.9, (8.30): the derivative of a pairing is integrated over the time line of the tests. At a
fixed scale the rows of the state are square integrable on time slabs `t < T`; the rapid potential
grows with the time. The tests vanish for large times, so the pairings with the rows are absolutely
convergent and linear in the rows.

* `VanishCloseBandSumSlab`: measurable fields which are square integrable for `t < T`.
* `vanishCloseBandSumPairing_add_left` and the similar rules: linearity.
* `GraphJoinFailureSequence.VanishCloseBandSumCoefficients.slab_rows`: the rows of the state.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ComplexConjugate SchwartzMap Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "νs" => highSignedShiftMeasure
local notation "Slice" => ℝ → Space → Space → ℂ
local notation "Amp" => vanishCloseBandSumAmp
local notation "Pair" => vanishCloseBandSumPairing

/-- Measurable fields which are square integrable on the times `t < T`. -/
@[expose] def VanishCloseBandSumSlab (T : ℝ) (u : FT → ℂ) : Prop :=
  Measurable u ∧ MemLp u 2 (((volume : Measure ℝ).restrict (Iio T)).prod (volume : Measure Space))

namespace VanishCloseBandSumSlab

variable {T : ℝ} {u v : FT → ℂ}

theorem of_memLp (hum : Measurable u) (hu : MemLp u 2 MFT) : VanishCloseBandSumSlab T u :=
  ⟨hum, hu.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)⟩

theorem add (hu : VanishCloseBandSumSlab T u) (hv : VanishCloseBandSumSlab T v) :
    VanishCloseBandSumSlab T (u + v) := ⟨hu.1.add hv.1, hu.2.add hv.2⟩

theorem sub (hu : VanishCloseBandSumSlab T u) (hv : VanishCloseBandSumSlab T v) :
    VanishCloseBandSumSlab T (u - v) := ⟨hu.1.sub hv.1, hu.2.sub hv.2⟩

theorem neg (hu : VanishCloseBandSumSlab T u) : VanishCloseBandSumSlab T (-u) :=
  ⟨hu.1.neg, hu.2.neg⟩

theorem const_smul (hu : VanishCloseBandSumSlab T u) (c : ℂ) : VanishCloseBandSumSlab T (c • u) :=
  ⟨hu.1.const_smul c, hu.2.const_smul c⟩

/-- An amplitude with the growth of the bracket acts from the weighted fields to the fields which
are square integrable on the slab. -/
theorem of_row {q : Slice} (hq : Measurable (fun p : PT ↦ q p.1 p.2.1 p.2.2)) {C : ℝ} (hC : 0 ≤ C)
    (hqC : ∀ t < T, ∀ z ξ, ‖q t z ξ‖ ≤ C * J ξ) (hum : Measurable u)
    (hu : MemLp (fun p : FT ↦ J p.2 • u p) 2 MFT) :
    VanishCloseBandSumSlab T (graphJoinPhysicalApplyRow q u) := by
  refine ⟨measurable_positive_joint_weyl hq hum, ?_⟩
  exact memLp_graph_join_slab_order_one hq hC
    ((ae_restrict_mem measurableSet_Iio).mono fun t ht z ξ ↦ hqC t ht z ξ) hum
    (hu.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))

end VanishCloseBandSumSlab

section Linear

variable {f : PT → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {T : ℝ}
  (hfT : ∀ t ≥ T, ∀ y ξ, f (t, y, ξ) = 0) {u v w : FT → ℂ}

/-- A compact symbol vanishes for large times. -/
theorem exists_vanishCloseBandSum_time (hfc : HasCompactSupport f) :
    ∃ T > (0 : ℝ), ∀ t, T ≤ |t| → ∀ y ξ, f (t, y, ξ) = 0 := by
  obtain ⟨R, hR⟩ := (hfc.image continuous_fst).isBounded.subset_closedBall (0 : ℝ)
  refine ⟨|R| + 1, by positivity, fun t ht y ξ ↦ image_eq_zero_of_notMem_tsupport fun h ↦ ?_⟩
  have h' : t ∈ Metric.closedBall (0 : ℝ) R := hR ⟨(t, y, ξ), h, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h'
  linarith only [h', ht, le_abs_self R]

include hf hfc hfT

/-- The kernel of a pairing on a slab is absolutely integrable. -/
theorem integrable_vanishCloseBandSum_slab (hu : VanishCloseBandSumSlab T u)
    (hv : VanishCloseBandSumSlab T v) :
    Integrable (highPhysicalMidpointKernel id (Amp f) u v) (Measure.prod νs MFT) := by
  obtain ⟨hqm, ⟨C, hC, hqC⟩, -⟩ := transport_compact_amplitude (Complex.ofRealCLM.contDiff.comp hf)
    (hfc.comp_left Complex.ofReal_zero)
  refine integrable_graph_join_midpoint_on_slab (W := fun _ ↦ C) hqm (integrable_const _)
    (fun t z ξ ↦ (hqC t z ξ).trans (mul_le_of_le_one_right hC
      (inv_le_one_of_one_le₀ (one_le_japaneseBracket ξ)))) measurableSet_Iio (fun t ht ↦ ?_)
    hu.1 hv.1 hu.2 hv.2
  have hz : (fun y ξ ↦ (f (t, y, ξ) : ℂ)) = 0 := by
    funext y ξ
    rw [hfT t (not_lt.mp ht) y ξ, Complex.ofReal_zero]
    rfl
  funext z ξ
  change highSignedShiftAmplitude 0 (fun y ξ ↦ (f (t, y, ξ) : ℂ)) z ξ = 0
  rw [hz]
  simp [highSignedShiftAmplitude, signedAtomShiftAmplitude, windowSpatialFourier,
    Real.fourier_eq']

theorem vanishCloseBandSumPairing_add_left (hu : VanishCloseBandSumSlab T u)
    (hv : VanishCloseBandSumSlab T v) (hw : VanishCloseBandSumSlab T w) :
    Pair f (u + v) w = Pair f u w + Pair f v w :=
  graph_join_midpoint_pairing_add_left (integrable_vanishCloseBandSum_slab hf hfc hfT hu hw)
    (integrable_vanishCloseBandSum_slab hf hfc hfT hv hw)

theorem vanishCloseBandSumPairing_add_right (hu : VanishCloseBandSumSlab T u)
    (hv : VanishCloseBandSumSlab T v) (hw : VanishCloseBandSumSlab T w) :
    Pair f u (v + w) = Pair f u v + Pair f u w :=
  graph_join_midpoint_pairing_add_right (integrable_vanishCloseBandSum_slab hf hfc hfT hu hv)
    (integrable_vanishCloseBandSum_slab hf hfc hfT hu hw)

theorem vanishCloseBandSumPairing_conj_slab (hu : VanishCloseBandSumSlab T u)
    (hv : VanishCloseBandSumSlab T v) : conj (Pair f u v) = Pair f v u :=
  integral_high_physical_midpoint_conj_swap high_signed_shift_measure_map_neg
    (fun t z ξ ↦ symbol_hermitian f t z ξ) (integrable_vanishCloseBandSum_slab hf hfc hfT hu hv)
    (integrable_vanishCloseBandSum_slab hf hfc hfT hv hu)

end Linear

theorem vanishCloseBandSumPairing_smul_left (f : PT → ℝ) (c : ℂ) (u v : FT → ℂ) :
    Pair f (c • u) v = c * Pair f u v := graph_join_midpoint_pairing_smul_left _ _ _ _ _

theorem vanishCloseBandSumPairing_smul_right (f : PT → ℝ) (c : ℂ) (u v : FT → ℂ) :
    Pair f u (c • v) = conj c * Pair f u v := by
  unfold vanishCloseBandSumPairing graphJoinMidpointPairing
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [highPhysicalMidpointKernel, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g}

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)

include hS

/-- The generators are jointly measurable. -/
theorem measurable_generators (m : ℕ) :
    (∀ inv, Measurable (fun p : PT ↦ S.bandSumRootAmp m inv p.1 p.2.1 p.2.2)) ∧
      Measurable (fun p : PT ↦ S.bandSumDriftAmp m p.1 p.2.1 p.2.2) ∧
      Measurable (fun p : PT ↦ S.bandSumRapidAmp m p.1 p.2.1 p.2.2) := by
  have hR (inv : Bool) : Measurable (fun p : PT ↦ S.bandSumRootAmp m inv p.1 p.2.1 p.2.2) :=
    measurable_graph_join_metric_signed_amplitude_family
      (fun t i j y ↦ S.metric (S.σ m) i j (t, y))
      (fun i j ↦ (hS.metric_smooth m i j).continuous.measurable) inv
  have hH : Measurable (S.bandScale m) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  refine ⟨hR, ?_, ?_⟩
  · exact measurable_graph_join_common_drift_family
      (fun (_ : ℕ) i p ↦ S.drift (S.σ m) (levelPhysicalCoordinates p) i) (fun _ i ↦
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).continuous.comp
          (hS.drift_smooth m).continuous).measurable) 0
  · have hc : Measurable (fun p : PT ↦
        ((S.rapidPotential (S.σ m) p.1 / (2 * S.bandScale m p.1 ^ 2) : ℝ) : ℂ)) :=
      (((hS.rapid_smooth m).continuous.measurable.div
        ((hH.pow_const 2).const_mul 2)).comp measurable_fst).complex_ofReal
    exact hc.mul (hR true)

/-- At a fixed scale the signed modes have one weight in `L²`. -/
theorem mode_weight (m : ℕ) (plus : Bool) :
    MemLp (fun p : FT ↦ J p.2 • S.bandMode m plus p) 2 MFT := by
  obtain ⟨A, hA, hW⟩ := hS.exists_generator_bounds
  refine memLp_graph_join_physical_mixed_mode_bracket (S.metric (S.σ m)) (S.drift (S.σ m))
    (fun i j ↦ (hS.metric_smooth m i j).continuous.measurable) (hS.drift_smooth m)
    (S.v_isAdjointTest (S.σ m)).1 (S.v_isAdjointTest (S.σ m)).2.1 (S.k (S.σ m)) δ plus hA
    fun t z ξ ↦ ?_
  obtain ⟨W, h, -⟩ := (hW m t).2.1
  have h' := W.norm_le z ξ
  rw [Real.rpow_one] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right h (japaneseBracket_pos ξ).le)

/-- The two components of the state are measurable, bounded in `L²`, and leave every bounded set of
frequencies. -/
theorem state_free (i : Fin 2) : (∀ m, Measurable (S.bandSumState m i)) ∧
    free_of_bounded_frequencies MFT (fun m ↦ S.bandSumState m i) := by
  obtain ⟨hpm, hp⟩ := hS.mode_free true
  obtain ⟨hnm, hn⟩ := hS.mode_free false
  fin_cases i
  · exact ⟨fun m ↦ (hpm m).add (hnm m), free_of_bounded_frequencies_add hp hn⟩
  · refine ⟨fun m ↦ ((hpm m).sub (hnm m)).const_smul _, ?_⟩
    have he : (fun m ↦ S.bandSumState m 1) = fun m ↦
        Complex.I • S.bandMode m true + (-Complex.I) • S.bandMode m false := by
      funext m
      change Complex.I • (S.bandMode m true - S.bandMode m false) = _
      rw [smul_sub, neg_smul, sub_eq_add_neg]
    exact he ▸ free_of_bounded_frequencies_add
      (graph_join_free_of_bounded_frequencies_const_smul hp Complex.I)
      (graph_join_free_of_bounded_frequencies_const_smul hn (-Complex.I))

/-- The rows of the state are square integrable on every time slab `t < T`. -/
theorem slab_rows (m : ℕ) (T : ℝ) :
    (∀ plus, VanishCloseBandSumSlab T
      (graphJoinPhysicalApplyRow (S.bandSumRootAmp m false) (S.bandMode m plus))) ∧
    (∀ plus, VanishCloseBandSumSlab T
      (graphJoinPhysicalApplyRow (S.bandSumDriftAmp m) (S.bandMode m plus))) ∧
    VanishCloseBandSumSlab T
      (graphJoinPhysicalApplyRow (S.bandSumRapidAmp m) (S.bandSumState m 0)) := by
  obtain ⟨C, hC, hG⟩ := hS.exists_slab_growth m T
  obtain ⟨h₁, h₂, h₃⟩ := hS.measurable_generators m
  have hm (plus : Bool) := (hS.mode_free plus).1 m
  refine ⟨fun plus ↦ .of_row (h₁ false) hC (fun t ht z ξ ↦ (hG t ht z ξ).1) (hm plus)
    (hS.mode_weight m plus), fun plus ↦ .of_row h₂ hC (fun t ht z ξ ↦ (hG t ht z ξ).2.1) (hm plus)
    (hS.mode_weight m plus), .of_row h₃ hC (fun t ht z ξ ↦ (hG t ht z ξ).2.2)
      ((hS.state_free 0).1 m) ?_⟩
  refine ((hS.mode_weight m true).add (hS.mode_weight m false)).ae_eq (.of_forall fun p ↦ ?_)
  exact (smul_add _ _ _).symm

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
