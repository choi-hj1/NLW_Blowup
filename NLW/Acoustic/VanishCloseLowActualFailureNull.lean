module

public import NLW.Acoustic.VanishCloseBasicNullFailure
public import NLW.Acoustic.VanishCloseRowsEvolution

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.GraphJoinRealizedSigned
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.WeylPolynomialTests
import NLW.Acoustic.VanishCloseFixedRowsLinear
import NLW.Acoustic.VanishCloseFixedRowsLowTime
import NLW.Acoustic.VanishCloseLowActualNullSlot
import NLW.Acoustic.VanishCloseLowActualRootLow
import NLW.Acoustic.VanishCloseMeasureTransportCompare
import NLW.Acoustic.VanishCloseSymbolsSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The failure sequence has no mass at small magnitudes

Sections 8.8 and 8.11. In a failure sequence the low norm tends to zero. The displacement `⟨ξ⟩ v̂`
and the metric root of the displacement then lose their mass at small magnitudes.

* `lpNorm_lowActual_bracket_low_le`: the displacement, for one test.
* `GraphJoinFailureSequence.lowActual_slots_eq_zero`: the first diagonal measure of the failure sequence.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- The displacement at frequencies with `H ⟨ξ⟩ < 1 / (4 π)` is bounded by twice the low norm. -/
theorem lpNorm_lowActual_bracket_low_le {δ k outer : ℝ} (hk : 0 < k) {v : CT → ℂ}
    (hv : IsAdjointTest (graphJoinTestBall outer) v) :
    lpNorm ({x : ST | carrierScale k δ x.1 * japaneseBracket x.2 < 1 / (4 * Real.pi)}.indicator
      (rowsBracketField v)) 2 MST ≤ 2 * adjointLowNorm (carrierScale k δ) v := by
  obtain ⟨-, hL, hLn⟩ := memLp_fixedRows_low δ hk hv.1.continuous hv.2.1
  have hπ := Real.pi_pos
  have hS : MeasurableSet {x : ST | carrierScale k δ x.1 * japaneseBracket x.2 < 1 / (4 * Real.pi)} :=
    measurableSet_lt (((scale_continuous k δ).measurable.comp measurable_fst).mul
      (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd)) measurable_const
  rw [← hLn]
  refine (memLp_and_lpNorm_le_of_bound ((field_bracket hv).measurable.indicator hS).aestronglyMeasurable hL
    zero_le_two fun p ↦ ?_).2
  have hH : 0 < carrierScale k δ p.1 := scale_pos hk δ p.1
  by_cases hp : carrierScale k δ p.1 * japaneseBracket p.2 < 1 / (4 * Real.pi)
  · have h₁ : carrierScale k δ p.1 * scalarBracketFrequency p.2 ≤ 2 := by
      have h := mul_le_mul_of_nonneg_left (fixedRows_bracket_le_two_pi p.2) hH.le
      have h' : 2 * Real.pi * (carrierScale k δ p.1 * japaneseBracket p.2) ≤ 1 / 2 := by
        refine (mul_le_mul_of_nonneg_left hp.le (by positivity)).trans_eq ?_
        field_simp
        norm_num
      linarith only [h, h']
    rw [indicator_of_mem (by exact hp), ite_eq_left h₁, rowsBracketField, norm_smul, norm_smul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_of_nonneg (show 0 ≤ scalarBracketFrequency p.2 from Real.sqrt_nonneg _),
      Real.norm_of_nonneg (inv_pos.mpr hH).le, ← div_eq_mul_inv, le_div_iff₀ hH, mul_comm]
    exact h₁
  · rw [indicator_of_notMem (by exact hp), norm_zero]
    positivity

namespace GraphJoinFailureSequence

variable {δ h₀ J κ₀ B₀ c₀ c₁ a outer : ℝ} {ho : 0 < outer} {K : Set Space} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)} {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F g)

/-- The sequences in step 2 of the proof of Theorem 5: the first diagonal measure of a failure
sequence, which comes from the metric root of the displacement, has no mass at small magnitudes. -/
theorem lowActual_slots_eq_zero (hG : BasicNullFamily δ h₀ J κ₀ B₀ K F g) (hδ : 0 < δ) (hc₀ : 0 ≤ c₀)
    (hκ : 0 < κ) (hB : ContDiff ℝ ∞ Bcomp)
    (hEll : ∀ θ ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (θ, y) x))
    {b : ℝ} (hb : b < 1) (hbκ : b / (1 - b) < √(min 1 κ) * (1 / (4 * Real.pi)) / 2) :
    S.μ 0 {x : Carrier outer | x.val.2.2.2.1 < b} = 0 := by
  have hμ₀ := S.isFiniteMeasure 0
  obtain ⟨ε, hε, τ, hτ, hεb, hR⟩ := S.exists_subseq_bracket_lower hδ hc₀ hG.energy
  let ι (n : ℕ) : ℕ := S.σ (τ n)
  have hι : Tendsto ι atTop atTop := S.strictMono.tendsto_atTop.comp hτ
  have hG₁ (n : ℕ) := hG.metric (S.h (ι n)) (S.mem _).1 (S.s (ι n))
  obtain ⟨y₀, hy₀⟩ := hG.exterior
  have hv (n : ℕ) := S.v_isAdjointTest (ι n)
  have hn (n : ℕ) : adjointLargeNorm (carrierScale (S.k (ι n)) δ) (S.v (ι n)) = 1 := (S.mem (ι n)).2.2.2
  have hinv₀ (n : ℕ) : 0 ≤ adjointInverseScaleNorm (carrierScale (S.k (ι n)) δ) (S.v (ι n)) := scalarL2Norm_nonneg _
  have hbr₀ (n : ℕ) : 0 ≤ adjointBracketNorm (S.v (ι n)) := scalarL2Norm_nonneg _
  have hbr (n : ℕ) : adjointBracketNorm (S.v (ι n)) ≤ 1 := by
    have h := hn n
    unfold adjointLargeNorm at h
    linarith only [h, scalarL2Norm_nonneg (scalarTimeDeriv (S.v (ι n))), hinv₀ n]
  have hinv (n : ℕ) : adjointInverseScaleNorm (carrierScale (S.k (ι n)) δ) (S.v (ι n)) ≤ 1 := by
    have h := hn n
    unfold adjointLargeNorm at h
    linarith only [h, scalarL2Norm_nonneg (scalarTimeDeriv (S.v (ι n))), hbr₀ n]
  have hk₀ : Tendsto (fun n ↦ S.k (ι n)) atTop (𝓝 0) := S.tendsto_k.comp hι
  have hphase (n : ℕ) : Measurable (graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (ι n))) := by
    apply Continuous.measurable
    unfold graphJoinLargeRebasedPhase
    fun_prop
  have hN (n : ℕ) : Measurable fun b : ℝ ↦ max 1 (Real.log (1 / carrierScale (S.k (ι n)) δ b)) :=
    measurable_const.max ((measurable_const.div (scale_continuous _ δ).measurable).log)
  obtain ⟨hXm, hXf, -, -⟩ := graph_join_metric_signed_displacement_mass
    (fun n ↦ g (S.h (ι n)) (S.s (ι n))) hG.isCompact hy₀ hG.bound_pos hG.elliptic_pos (fun n ↦ (hG₁ n).1)
    (fun n ↦ (hG₁ n).2.1) (fun n ↦ (hG₁ n).2.2.1) (fun n ↦ (hG₁ n).2.2.2.1) (fun n ↦ (hG₁ n).2.2.2.2.1)
    (fun n ↦ (hG₁ n).2.2.2.2.2) (fun n ↦ F (S.h (ι n))) (δ := δ) (fun n ↦ S.k (ι n)) (fun n ↦ S.k_pos _)
    (fun n ↦ S.v (ι n)) (fun n ↦ (hv n).1) (fun n ↦ (hv n).2.1) hε (fun n ↦ ⟨hεb n, hbr n⟩)
    (S.tendsto_l2.comp hι) (S.tendsto_low.comp hι)
  obtain ⟨C, hC, hCb⟩ := exists_lowActual_root_low_le (fun n ↦ g (S.h (ι n)) (S.s (ι n))) hG.isCompact hy₀
    hG.bound_pos hG.elliptic_pos (fun n ↦ (hG₁ n).1) (fun n ↦ (hG₁ n).2.1) (fun n ↦ (hG₁ n).2.2.1)
    (fun n ↦ (hG₁ n).2.2.2.2.1) (fun n ↦ (hG₁ n).2.2.2.2.2)
  have hlow : Tendsto (fun n ↦ lpNorm ({x : ST | carrierScale (S.k (ι n)) δ x.1 * japaneseBracket x.2 <
      1 / (4 * Real.pi)}.indicator (graphJoinMetricSignedPair (g (S.h (ι n)) (S.s (ι n))) (F (S.h (ι n))) δ
        (S.k (ι n)) (S.v (ι n))).1) 2 MST) atTop (𝓝 0) := by
    have hz := hk₀.mul_const C
    rw [zero_mul] at hz
    refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) hz
    exact (hCb (F (S.h (ι n))) n (S.k_pos _) hδ.le (hv n)).trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hC (hinv n)) (S.k_pos _).le)
  refine lowActual_measure_slots_eq_zero (ho := ho) hκ (by positivity [Real.pi_pos]) hB hEll hphase
    (fun n t ↦ graph_join_large_rebased_phase_mem rate L₁ L₂ _ t) (H := fun n ↦ carrierScale (S.k (ι n)) δ)
    (fun n ↦ (scale_continuous _ δ).measurable) (fun n t ↦ (scale_pos (S.k_pos _) δ t).le) hN
    (fun n t ↦ zero_lt_one.trans_le (le_max_left _ _)) hk₀
    (fun n t ht ↦ (carrierScale_mem_Icc (S.k_pos _).le hδ.le ht.le).2) hXm hXf (fun n x hx ↦ ?_) hlow
    (fun hf ↦ (S.tendsto_pairing_metric hf).comp hτ) hb hbκ
  by_contra ht
  refine hx ?_
  change weylFourierOp (volume + Measure.dirac 0) (graphMetricRootShift (g (S.h (ι n)) (S.s (ι n)) x.1))
    (fun ξ ↦ graphJoinSignedCutoff (carrierScale (S.k (ι n)) δ x.1) ξ • scalarSpatialFourier (S.v (ι n)) (x.1, ξ))
      x.2 = 0
  have hz (ξ : Space) : scalarSpatialFourier (S.v (ι n)) (x.1, ξ) = 0 :=
    graph_join_signed_fourier_zero (hv n) (not_lt.mp ht)
  simp only [hz, smul_zero, weylFourierOp, mul_zero, integral_zero]

end GraphJoinFailureSequence

end NLW
