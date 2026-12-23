module

public import NLW.Acoustic.VanishCloseTransportCommutator
public import NLW.Acoustic.LogFaceLowFrequency

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.GraphJoinRealizedSigned
import all NLW.Acoustic.GraphJoinSignedDiagonal
import all NLW.Acoustic.GraphJoinSignedExtraction
import all NLW.Acoustic.LogFaceLowFrequency
import all NLW.Acoustic.LogFacePlateauRows
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.AdjointPair
import all NLW.Scalar.HighCrossEvolution
import all NLW.Scalar.PhysicalCarrierClosure
import Mathlib.Tactic.Ring

/-! # The drift row and the root row of the failure sequence

Lemmas 8.9 and 8.10, for the actual tests, metric and drift of `GraphJoinFailureSequence`.

* `GraphJoinFailureSequence.bandMode_free`: both signed modes leave every bounded set of
  frequencies.
* `GraphJoinFailureSequence.tendsto_driftRow`, `GraphJoinFailureSequence.tendsto_rootRow`: the
  two rows of the finite-scale identity equal the pairings with the Hamilton brackets of the
  symbols, up to an error tending to zero.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ComplexConjugate Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "N₂" => scalarL2Norm

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The transport of the test by the actual drift. -/
private def materialTest (m : ℕ) : ScalarCoordinates 3 → ℂ :=
  scalarTransport (fun i w ↦ S.drift (S.σ m) (levelPhysicalCoordinates w) i) (S.v (S.σ m))

private theorem materialTest_eq (m : ℕ) : S.materialTest m =
    scalarTransport ((F (S.h (S.σ m))).B δ 0 1 (S.k (S.σ m)) 0) (S.v (S.σ m)) := by
  unfold materialTest
  congr 1

/-- The high velocity component of the signed modes. -/
private def materialMode (m : ℕ) (p : FT) : ℂ :=
  carrierP (fun r ↦ Real.smoothTransition (r - 1)) (carrierScale (S.k (S.σ m)) δ p.1) p.2 •
    physicalCarrierAngularProfile (S.materialTest m) p

private theorem bandMode_eq_displacement (m : ℕ) (plus : Bool) (p : FT) :
    S.bandMode m plus p =
      (if plus then highSignPlus else highSignMinus) (S.bandDisplacement m p)
        (S.materialMode m p) := by
  cases plus <;>
    simp only [bandMode, bandDisplacement, materialMode, materialTest, Pi.add_apply,
      graphJoinPhysicalMixedMode, ite_true, Bool.false_eq_true, ite_false, highSignPlus,
      highSignMinus, positiveFrequencyState, smul_eq_mul] <;>
    ring

private theorem exists_materialTest_bound (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) {K₀ : ℝ}
    (hF : ∀ h ∈ Ioo (0 : ℝ) h₀, (F h).EnergyBounds δ 0 1 K₀) :
    ∃ C : ℝ, ∀ m, N₂ (S.materialTest m) ≤ C := by
  obtain ⟨M, hM⟩ := S.tendsto_residual.bddAbove_range
  let C := 4 * (1 + (3 : ℝ) * K₀ + c₁ ^ 2 + K₀) + 3 * K₀ ^ 2 * ((3 : ℝ) + 1)
  refine ⟨Real.sqrt (C * (2 + M)), fun m ↦ ?_⟩
  let l := S.σ m
  have hK := (hF _ (S.mem l).1).nonneg
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hR : N₂ ((F (S.h l)).operator δ 0 1 (S.k l) 0 S.cStar (S.v l)) ≤ M := hM ⟨l, rfl⟩
  have hv := S.v_isAdjointTest l
  have he : adjointBracketNorm (S.v l) + N₂ (scalarTimeDeriv (S.v l)) +
      adjointInverseScaleNorm (carrierScale (S.k l) δ) (S.v l) = 1 := (S.mem l).2.2.2
  have hA : 0 ≤ N₂ (scalarTimeDeriv (S.v l)) := scalarL2Norm_nonneg _
  have hB₀ : 0 ≤ adjointBracketNorm (S.v l) := scalarL2Norm_nonneg _
  have hJ₀ : 0 ≤ adjointInverseScaleNorm (carrierScale (S.k l) δ) (S.v l) := scalarL2Norm_nonneg _
  have hB : adjointBracketNorm (S.v l) ≤ 1 := by linarith only [he, hA, hJ₀]
  have hJ : adjointInverseScaleNorm (carrierScale (S.k l) δ) (S.v l) ≤ 1 := by
    linarith only [he, hA, hB₀]
  have hW : N₂ (S.v l) ≤ 1 := (bracket_bounds hv.1 hv.2.1).1.trans hB
  have hM₀ : 0 ≤ M := (scalarL2Norm_nonneg _).trans hR
  have hp := mul_le_mul hR hW (scalarL2Norm_nonneg _) hM₀
  have hb := pow_le_pow_left₀ hB₀ hB 2
  have hj := pow_le_pow_left₀ hJ₀ hJ 2
  have htime := graph_join_large_uniform_time_sq_le (F (S.h l)) hδ (hF _ (S.mem l).1) hc₀
    (S.k l) (S.k_pos l) 0 S.cStar S.cStar_mem (S.v l) hv.1 hv.2.1
  rw [materialTest_eq]
  apply Real.le_sqrt_of_sq_le
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans
    (htime.trans (mul_le_mul_of_nonneg_left (by linarith only [hb, hj, hp]) hC))

private theorem materialMode_free (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) {K₀ : ℝ}
    (hF : ∀ h ∈ Ioo (0 : ℝ) h₀, (F h).EnergyBounds δ 0 1 K₀) :
    (∀ m, Measurable (S.materialMode m)) ∧ free_of_bounded_frequencies MFT S.materialMode := by
  obtain ⟨C, hC⟩ := S.exists_materialTest_bound hδ hc₀ hF
  have hvol : (volume : Measure FT) = MFT := Measure.volume_eq_prod ℝ Space
  have hD (m : ℕ) : IsAdjointTest (graphJoinTestBall outer) (S.materialTest m) := by
    rw [materialTest_eq]
    have ht := isTest_transport ((hF _ (S.mem (S.σ m)).1).smooth_drift _ (S.k_pos (S.σ m)) 0)
      (show IsTest (S.v (S.σ m)) from
        ⟨(S.v_isAdjointTest (S.σ m)).1, (S.v_isAdjointTest (S.σ m)).2.1⟩)
    exact ⟨ht.1, ht.2, fun x hx ↦ (S.v_isAdjointTest (S.σ m)).2.2 x
      (NLW.tsupport_scalarTransport_subset _ _ hx)⟩
  let G (m : ℕ) := physicalCarrierAngularProfile (S.materialTest m)
  let P (m : ℕ) (x : FT) := carrierP (fun r ↦ Real.smoothTransition (r - 1))
    (carrierScale (S.k (S.σ m)) δ x.1) x.2
  have hGm (m : ℕ) : Measurable (G m) :=
    ((measurable_scalarSpatialFourier (hD m).1.continuous).comp
      adjointAngularCoordinates.symm.measurable).const_smul _
  have hHm (m : ℕ) : Measurable (fun t : ℝ ↦ carrierScale (S.k (S.σ m)) δ t) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  have hPm (m : ℕ) : Measurable (P m) :=
    Real.smoothTransition.continuous.measurable.comp ((((hHm m).comp measurable_fst).mul
      ((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp
        measurable_snd)).sub_const 1)
  have hm (m : ℕ) : Measurable (S.materialMode m) := (hPm m).smul (hGm m)
  have hG (m : ℕ) : MemLp (G m) 2 MFT ∧ lpNorm (G m) 2 MFT = N₂ (S.materialTest m) := by
    have he := physicalCarrierAngularProfile_weight (S.materialTest m) (fun _ _ ↦ 1)
    simp only [one_smul, hvol] at he
    exact ⟨he.1.mpr (hvol ▸ memLp_scalarSpatialFourier_test (hD m).1 (hD m).2.1),
      he.2.trans (hvol ▸ carrier_plancherel_lpNorm (hD m).1 (hD m).2.1)⟩
  have hu (m : ℕ) : MemLp (S.materialMode m) 2 MFT ∧
      lpNorm (S.materialMode m) 2 MFT ≤ lpNorm (G m) 2 MFT := by
    simpa only [one_mul] using memLp_and_lpNorm_le_of_bound (hm m).aestronglyMeasurable
      (hG m).1 zero_le_one (fun x ↦ by
        change ‖Real.smoothTransition _ • G m x‖ ≤ 1 * ‖G m x‖
        rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        exact mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (norm_nonneg _))
  refine ⟨hm, fun m ↦ (hu m).1, ⟨C, fun m ↦ (hu m).2.trans ((hG m).2.trans_le (hC m))⟩,
    fun R ↦ ?_⟩
  have hk : Tendsto (fun m ↦ S.k (S.σ m) * R) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_apply] using (S.tendsto_k.comp S.strictMono.tendsto_atTop).mul_const R
  apply tendsto_const_nhds.congr'
  filter_upwards [hk.eventually (gt_mem_nhds (zero_lt_one (α := ℝ)))] with m hsmall
  have hz : {p : FT | J p.2 ≤ R}.indicator (S.materialMode m) = 0 := by
    funext p
    by_cases hp : J p.2 ≤ R
    · rw [indicator_of_mem (show p ∈ {p : FT | J p.2 ≤ R} from hp), Pi.zero_apply]
      by_cases ht : p.1 ≤ 0
      · have h₀ : G m p = 0 := by
          change (Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹)) •
            scalarSpatialFourier (S.materialTest m) (adjointAngularCoordinates.symm p) = 0
          rw [graph_join_signed_fourier_zero (hD m)
            (z := adjointAngularCoordinates.symm p) ht, smul_zero]
        change P m p • G m p = 0
        rw [h₀, smul_zero]
      · have hH := carrierScale_mem_Icc (S.k_pos (S.σ m)).le hδ.le (le_of_not_ge ht)
        have hle : carrierScale (S.k (S.σ m)) δ p.1 * J p.2 - 1 ≤ 0 :=
          sub_nonpos.mpr ((mul_le_mul hH.2 hp (japaneseBracket_pos _).le (S.k_pos _).le).trans
            hsmall.le)
        change Real.smoothTransition _ • G m p = 0
        rw [Real.smoothTransition.zero_of_nonpos hle, zero_smul]
    · rw [indicator_of_notMem (show p ∉ {p : FT | J p.2 ≤ R} from hp), Pi.zero_apply]
  rw [hz, lpNorm_zero]

/-- Lemma 8.8, for the two signs: both signed modes of the failure sequence are measurable, bounded
in `L²`, and leave every bounded set of radian frequencies. -/
theorem bandMode_free (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) {K₀ : ℝ}
    (hF : ∀ h ∈ Ioo (0 : ℝ) h₀, (F h).EnergyBounds δ 0 1 K₀)
    {A : ℝ} (hA : 0 ≤ A) (hb : ∀ m i j, Measurable (S.metric (S.σ m) i j))
    (hbA : ∀ m t z ξ,
      ‖graphJoinMetricSignedAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y)) false z ξ‖ ≤
        A * J ξ) (plus : Bool) :
    (∀ m, Measurable (S.bandMode m plus)) ∧
      free_of_bounded_frequencies MFT (fun m ↦ S.bandMode m plus) := by
  obtain ⟨hX, hXf⟩ := S.bandDisplacement_measurable_and_free_of_bounded_frequencies hA hb hbA
  obtain ⟨hY, hYf⟩ := S.materialMode_free hδ hc₀ hF
  have he : (fun m ↦ S.bandMode m plus) = fun m p ↦
      (if plus then highSignPlus else highSignMinus) (S.bandDisplacement m p)
        (S.materialMode m p) :=
    funext fun m ↦ funext fun p ↦ S.bandMode_eq_displacement m plus p
  refine ⟨fun m ↦ ?_, he ▸ graph_join_diagonal_signs_free_of_bounded_frequencies hXf hYf plus⟩
  rw [congrFun he m]
  cases plus
  · exact ((hX m).add ((hY m).const_smul Complex.I)).const_smul (1 / 2 : ℂ)
  · exact ((hX m).sub ((hY m).const_smul Complex.I)).const_smul (1 / 2 : ℂ)

section Rows

variable {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K)
  (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) {K₀ : ℝ}
  (hF : ∀ h ∈ Ioo (0 : ℝ) h₀, (F h).EnergyBounds δ 0 1 K₀)
  (hb : ∀ m i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
  (hbE : ∀ m i j p, p.2 ∉ K → S.metric (S.σ m) i j p = if i = j then 1 else 0)
  {M κ : ℝ} (hM : 0 < M) (hκ : 0 < κ)
  (hbj : ∀ m t i j r, r ≤ 30 → ∀ y,
    ‖iteratedFDeriv ℝ r (fun x ↦ S.metric (S.σ m) i j (t, x)) y‖ ≤ M)
  (hell : ∀ m p (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
  {f : ℕ → PT → ℝ} (hf : ∀ m, ContDiff ℝ ∞ (f m)) (hfc : ∀ m, HasCompactSupport (f m))
  (hfK : ∀ m t y ξ, y ∉ K → f m (t, y, ξ) = 0) {s C : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1)
  (hC : 0 ≤ C) (hj : ∀ m t r, r ≤ 14 → ∀ y ξ, ‖iteratedFDeriv ℝ r
    (fun x : Space × Space ↦ f m (t, x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ)‖ ≤ C * J ξ ^ s)

include hK hy₀ hδ hc₀ hF hb hbE hM hκ hbj hell

/-- The signed modes leave bounded frequencies under the uniform metric data. -/
theorem bandMode_free_of_metric (plus : Bool) :
    (∀ m, Measurable (S.bandMode m plus)) ∧
      free_of_bounded_frequencies MFT (fun m ↦ S.bandMode m plus) := by
  obtain ⟨D, hD, hW⟩ := exists_graph_join_metric_angular_amplitude_bounds
    (fun (a : ℕ × ℝ) i j x ↦ S.metric (S.σ a.1) i j (a.2, x)) hK hy₀ hM hκ
    (fun a i j ↦ (hb a.1 i j).comp (contDiff_const.prodMk contDiff_id))
    (fun a i j y hy ↦ hbE a.1 i j (a.2, y) hy) (fun a ↦ hbj a.1 a.2)
    (fun a y ξ ↦ hell a.1 (a.2, y) ξ) false
  refine S.bandMode_free hδ hc₀ hF hD (fun m i j ↦ (hb m i j).continuous.measurable)
    (fun m t z ξ ↦ ?_) plus
  obtain ⟨W, h₀, -, -⟩ := hW (m, t)
  have h := W.norm_le z ξ
  rw [h₀] at h
  simpa only [Bool.false_eq_true, ite_false, Real.rpow_one] using h

include hf hfc hfK hs hs₁ hC hj

/-- Lemmas 8.9 and 8.10: the drift row of the failure sequence is the signed pairing with the
bracket of the drift symbol, up to an error tending to zero. The spatial jets of the drift are
uniform, as in `exists_graph_join_realized_common_drift_amplitude_bounds`. -/
theorem tendsto_driftRow
    (hB : ∀ m, ContDiff ℝ ∞ (S.drift (S.σ m))) (hBE : ∀ m p, p.2 ∉ K → S.drift (S.σ m) p = 0)
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hBj : ∀ m i t r, r ≤ 12 → ∀ y : Space,
      ‖iteratedFDeriv ℝ r (fun x : Space ↦ S.drift (S.σ m) (t, x) i) y‖ ≤ M₁) :
    Tendsto (fun m ↦
      graphJoinPhysicalDriftRow (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m)) (S.k (S.σ m)) δ
        (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ (f m (t, y, ξ) : ℂ))) -
      S.bandPair m (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦
        vanishCloseTransportBracket (vanishCloseDriftSymbol (S.drift (S.σ m))) (f m) (t, y, ξ))))
      atTop (𝓝 0) := by
  have h (plus : Bool) := tendsto_drift_commutator hK hy₀ hB hBE hM₁ hBj hf hfc hfK hs hs₁ hC hj
    (S.bandMode_free_of_metric hK hy₀ hδ hc₀ hF hb hbE hM hκ hbj hell plus).1
    (S.bandMode_free_of_metric hK hy₀ hδ hc₀ hF hb hbE hM hκ hbj hell plus).2
  have hlim := (h true).sub (h false)
  rw [sub_zero] at hlim
  refine hlim.congr fun m ↦ ?_
  simp only [graphJoinPhysicalDriftRow, bandPair, graphJoinPhysicalPrincipalRow, bandMode]
  ring

/-- Lemmas 8.9 and 8.10: the root row of the failure sequence is minus the unsigned pairing with the
bracket of the root of the metric, up to an error tending to zero. -/
theorem tendsto_rootRow :
    Tendsto (fun m ↦
      graphJoinPhysicalRootRow (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m)) (S.k (S.σ m)) δ
        (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ (f m (t, y, ξ) : ℂ))) +
      S.bandSumPair m (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦
        vanishCloseTransportBracket (vanishCloseRootSymbol (S.metric (S.σ m))) (f m) (t, y, ξ))))
      atTop (𝓝 0) := by
  have h (plus : Bool) := tendsto_root_commutator hK hy₀ hb hbE hM hκ hbj hell hf hfc hfK hs hs₁ hC hj
    (S.bandMode_free_of_metric hK hy₀ hδ hc₀ hF hb hbE hM hκ hbj hell plus).1
    (S.bandMode_free_of_metric hK hy₀ hδ hc₀ hF hb hbE hM hκ hbj hell plus).2
  have hlim := ((h true).add (h false)).neg
  rw [add_zero, neg_zero] at hlim
  refine hlim.congr fun m ↦ ?_
  simp only [graphJoinPhysicalRootRow, bandSumPair, bandMode]
  ring

end Rows

end GraphJoinFailureSequence

end NLW
