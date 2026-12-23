module

public import NLW.Acoustic.VanishCloseBasicNullFailure
public import NLW.Acoustic.VanishCloseBasicNullMetricLow
public import NLW.Acoustic.VanishCloseBasicNullRanges
public import NLW.Acoustic.VanishCloseBasicNullSlots

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.GraphJoinRealizedSigned
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.WeylPolynomialTests
import NLW.Acoustic.VanishCloseFixedRowsLinear
import NLW.Acoustic.VanishCloseSymbolsSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Failure sequences at large frequencies

Sections 8.3 and 8.5: if the inverse-scale norm of a failure sequence tends to zero, and so does its
transport at bounded values of `H ⟨ξ⟩`, then both diagonal limit measures are carried by the face `k
= ∞`. Since the total mass is positive, the face has positive mass.

* `GraphJoinFailureSequence.basicNull_slots_eq_zero`: no mass at magnitude slots less than one.
* `GraphJoinFailureSequence.basicNull_face_ne_zero`: the face has positive mass.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Fo" => scalarSpatialFourier
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

namespace GraphJoinFailureSequence

variable {δ h₀ J κ₀ B₀ c₀ c₁ a outer : ℝ} {ho : 0 < outer} {K : Set Space} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)} {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F g)

/-- The transport of a member of the sequence. -/
abbrev basicNullTransport (n : ℕ) : CT → ℂ :=
  scalarTransport ((F (S.h n)).B δ 0 1 (S.k n) 0) (S.v n)

/-- No mass at magnitude slots less than one, for a sequence at large frequencies. -/
theorem basicNull_slots_eq_zero (hG : BasicNullFamily δ h₀ J κ₀ B₀ K F g) (hδ : 0 < δ) (hc₀ : 0 ≤ c₀)
    (hκ : 0 < κ) (hB : ContDiff ℝ ∞ Bcomp)
    (hEll : ∀ θ ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (θ, y) x))
    (hinv : Tendsto (fun n ↦ adjointInverseScaleNorm (carrierScale (S.k n) δ) (S.v n)) atTop (𝓝 0))
    (htr : ∀ c, 0 < c → Tendsto (fun n ↦
      lpNorm ((basicNullLowSet (S.k n) δ c).indicator (Fo (S.basicNullTransport n))) 2 MST) atTop (𝓝 0))
    {b : ℝ} (hb : b < 1) :
    S.μ 0 {x : Carrier outer | x.val.2.2.2.1 < b} = 0 ∧ S.μ 1 {x : Carrier outer | x.val.2.2.2.1 < b} = 0 := by
  have hμ₀ := S.isFiniteMeasure 0
  have hμ₁ := S.isFiniteMeasure 1
  have hπ := Real.two_pi_pos
  obtain ⟨ε, hε, τ, hτ, hεb, hR⟩ := S.exists_subseq_bracket_lower hδ hc₀ hG.energy
  let ι (n : ℕ) : ℕ := S.σ (τ n)
  have hι : Tendsto ι atTop atTop := S.strictMono.tendsto_atTop.comp hτ
  have hG₁ (n : ℕ) := hG.metric (S.h (ι n)) (S.mem _).1 (S.s (ι n))
  obtain ⟨y₀, hy₀⟩ := hG.exterior
  have hv (n : ℕ) := S.v_isAdjointTest (ι n)
  have hbr (n : ℕ) : adjointBracketNorm (S.v (ι n)) ≤ 1 := by
    have hn : adjointLargeNorm (carrierScale (S.k (ι n)) δ) (S.v (ι n)) = 1 := (S.mem (ι n)).2.2.2
    unfold adjointLargeNorm at hn
    linarith only [hn, scalarL2Norm_nonneg (scalarTimeDeriv (S.v (ι n))),
      show 0 ≤ adjointInverseScaleNorm (carrierScale (S.k (ι n)) δ) (S.v (ι n)) from scalarL2Norm_nonneg _]
  have hk₀ : Tendsto (fun n ↦ S.k (ι n)) atTop (𝓝 0) := S.tendsto_k.comp hι
  have hphase (n : ℕ) : Measurable (graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (ι n))) := by
    apply Continuous.measurable
    unfold graphJoinLargeRebasedPhase
    fun_prop
  have hN (n : ℕ) : Measurable fun b : ℝ ↦ max 1 (Real.log (1 / carrierScale (S.k (ι n)) δ b)) :=
    measurable_const.max ((measurable_const.div (scale_continuous _ δ).measurable).log)
  have hlow₁ (c : ℝ) (hc : 0 < c) (n : ℕ) : {x : ST | carrierScale (S.k (ι n)) δ x.1 * japaneseBracket x.2 < c} ⊆
      basicNullLowSet (S.k (ι n)) δ (2 * Real.pi * c) := by
    intro x hx
    have hx' : carrierScale (S.k (ι n)) δ x.1 * japaneseBracket x.2 < c := hx
    have h₁ := mul_le_mul_of_nonneg_left (fixedRows_bracket_le_two_pi x.2) (scale_pos (S.k_pos (ι n)) δ x.1).le
    change carrierScale (S.k (ι n)) δ x.1 * scalarBracketFrequency x.2 ≤ 2 * Real.pi * c
    refine h₁.trans ?_
    have h₂ := mul_le_mul_of_nonneg_left hx'.le hπ.le
    linarith only [h₂]
  constructor
  · obtain ⟨hXm, hXf, -, -⟩ := graph_join_metric_signed_displacement_mass
      (fun n ↦ g (S.h (ι n)) (S.s (ι n))) hG.isCompact hy₀ hG.bound_pos hG.elliptic_pos (fun n ↦ (hG₁ n).1)
      (fun n ↦ (hG₁ n).2.1) (fun n ↦ (hG₁ n).2.2.1) (fun n ↦ (hG₁ n).2.2.2.1) (fun n ↦ (hG₁ n).2.2.2.2.1)
      (fun n ↦ (hG₁ n).2.2.2.2.2) (fun n ↦ F (S.h (ι n))) (δ := δ) (fun n ↦ S.k (ι n)) (fun n ↦ S.k_pos _)
      (fun n ↦ S.v (ι n)) (fun n ↦ (hv n).1) (fun n ↦ (hv n).2.1) hε (fun n ↦ ⟨hεb n, hbr n⟩)
      (S.tendsto_l2.comp hι) (S.tendsto_low.comp hι)
    obtain ⟨C, hC, hCb⟩ := exists_basicNull_metric_low_le (fun n ↦ g (S.h (ι n)) (S.s (ι n))) hG.isCompact hy₀
      hG.bound_pos hG.elliptic_pos (fun n ↦ (hG₁ n).1) (fun n ↦ (hG₁ n).2.1) (fun n ↦ (hG₁ n).2.2.1)
      (fun n ↦ (hG₁ n).2.2.2.2.1) (fun n ↦ (hG₁ n).2.2.2.2.2)
    refine basicNull_measure_slots_eq_zero (ho := ho) hκ hB hEll hphase
      (fun n t ↦ graph_join_large_rebased_phase_mem rate L₁ L₂ _ t) (H := fun n ↦ carrierScale (S.k (ι n)) δ)
      (fun n ↦ (scale_continuous _ δ).measurable) (fun n t ↦ (scale_pos (S.k_pos _) δ t).le) hN
      (fun n t ↦ zero_lt_one.trans_le (le_max_left _ _)) hk₀
      (fun n t ht ↦ (carrierScale_mem_Icc (S.k_pos _).le hδ.le ht.le).2) hXm hXf (fun n x hx ↦ ?_) (fun c hc ↦ ?_)
      (fun hf ↦ (S.tendsto_pairing_metric hf).comp hτ) hb
    · by_contra ht
      refine hx ?_
      change weylFourierOp (volume + Measure.dirac 0) (graphMetricRootShift (g (S.h (ι n)) (S.s (ι n)) x.1))
        (fun ξ ↦ graphJoinSignedCutoff (carrierScale (S.k (ι n)) δ x.1) ξ • Fo (S.v (ι n)) (x.1, ξ)) x.2 = 0
      have hz (ξ : Space) : Fo (S.v (ι n)) (x.1, ξ) = 0 := graph_join_signed_fourier_zero (hv n) (not_lt.mp ht)
      simp only [hz, smul_zero, weylFourierOp, mul_zero, integral_zero]
    · have hz := ((hinv.comp hι).const_mul C).const_mul c
      simp only [mul_zero] at hz
      exact squeeze_zero (fun _ ↦ lpNorm_nonneg)
        (fun n ↦ hCb (F (S.h (ι n))) δ (S.k (ι n)) c n (S.v (ι n)) (S.k_pos _) hc.le (hv n).1 (hv n).2.1) hz
  · obtain ⟨χ₀, hχ₀⟩ := exists_schwartz_eq_one_on_ball ho
    obtain ⟨hm, -, hfree, -⟩ := graph_join_realized_signed_bracket_pair hδ hc₀ (fun n ↦ F (S.h (ι n)))
      (fun n ↦ hG.energy _ (S.mem _).1) S.cStar_mem (fun n ↦ S.k_pos (ι n)) hk₀
      hv (fun n ↦ (S.mem (ι n)).2.2.2) hR (S.tendsto_l2.comp hι) (S.tendsto_low.comp hι) hε hεb χ₀ hχ₀
    have hD (n : ℕ) : IsAdjointTest (graphJoinTestBall outer) (S.basicNullTransport (ι n)) := by
      have h := isTest_transport ((hG.energy _ (S.mem (ι n)).1).smooth_drift (S.k (ι n)) (S.k_pos _) 0)
        (show IsTest (S.v (ι n)) from ⟨(hv n).1, (hv n).2.1⟩)
      exact ⟨h.1, h.2, fun x hx ↦ (hv n).2.2 x (tsupport_scalarTransport_subset _ _ hx)⟩
    refine basicNull_measure_slots_eq_zero (ho := ho) hκ hB hEll hphase
      (fun n t ↦ graph_join_large_rebased_phase_mem rate L₁ L₂ _ t) (H := fun n ↦ carrierScale (S.k (ι n)) δ)
      (fun n ↦ (scale_continuous _ δ).measurable) (fun n t ↦ (scale_pos (S.k_pos _) δ t).le) hN
      (fun n t ↦ zero_lt_one.trans_le (le_max_left _ _)) hk₀
      (fun n t ht ↦ (carrierScale_mem_Icc (S.k_pos _).le hδ.le ht.le).2) (fun n ↦ (hm n).2) hfree
      (fun n x hx ↦ ?_) (fun c hc ↦ ?_) (fun hf ↦ (S.tendsto_pairing_velocity hf).comp hτ) hb
    · by_contra ht
      refine hx ?_
      change graphJoinSignedCutoff (carrierScale (S.k (ι n)) δ x.1) x.2 • Fo (S.basicNullTransport (ι n)) x = 0
      rw [graph_join_signed_fourier_zero (hD n) (not_lt.mp ht), smul_zero]
    · refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) ((htr (2 * Real.pi * c) (by positivity)).comp hι)
      have hFm := (memLp_scalarSpatialFourier_test (hD n).1 (hD n).2.1)
      rw [Measure.volume_eq_prod] at hFm
      have hI := hFm.indicator (measurableSet_basicNullLowSet (S.k (ι n)) δ (2 * Real.pi * c)).nullMeasurableSet
      change _ ≤ lpNorm ((basicNullLowSet (S.k (ι n)) δ (2 * Real.pi * c)).indicator
        (Fo (S.basicNullTransport (ι n)))) 2 MST
      rw [← lpNorm_norm hI.aestronglyMeasurable]
      refine lpNorm_mono_real hI.norm fun x ↦ ?_
      by_cases hx : x ∈ {x : ST | carrierScale (S.k (ι n)) δ x.1 * japaneseBracket x.2 < c}
      · rw [indicator_of_mem hx, indicator_of_mem (hlow₁ c hc n hx)]
        change ‖graphJoinSignedCutoff (carrierScale (S.k (ι n)) δ x.1) x.2 •
          Fo (S.basicNullTransport (ι n)) x‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg (graph_join_signed_cutoff_mem _ _).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (graph_join_signed_cutoff_mem _ _).2
      · rw [indicator_of_notMem hx, norm_zero]
        exact norm_nonneg _

/-- The face `k = ∞` has positive mass, for a sequence at large frequencies. -/
theorem basicNull_face_ne_zero (hG : BasicNullFamily δ h₀ J κ₀ B₀ K F g) (hδ : 0 < δ) (hc₀ : 0 ≤ c₀)
    (hκ : 0 < κ) (hB : ContDiff ℝ ∞ Bcomp)
    (hEll : ∀ θ ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (θ, y) x))
    (hinv : Tendsto (fun n ↦ adjointInverseScaleNorm (carrierScale (S.k n) δ) (S.v n)) atTop (𝓝 0))
    (htr : ∀ c, 0 < c → Tendsto (fun n ↦
      lpNorm ((basicNullLowSet (S.k n) δ c).indicator (Fo (S.basicNullTransport n))) 2 MST) atTop (𝓝 0)) :
    (S.μ 0 + S.μ 1) (graphJoinInfiniteFrequencyFace outer) ≠ 0 := by
  intro hface
  have hμ₀ := S.isFiniteMeasure 0
  have hμ₁ := S.isFiniteMeasure 1
  have hcover : (univ : Set (Carrier outer)) ⊆ graphJoinInfiniteFrequencyFace outer ∪
      ⋃ n : ℕ, {x : Carrier outer | x.val.2.2.2.1 < 1 - 1 / ((n : ℝ) + 1)} := by
    intro x _
    have hx₀ : x.val.2.2.2.1 ∈ Icc (0 : ℝ) 1 := x.property.2.2.2.1
    have hx₁ : x.val.2.2.2.1 ≤ 1 := hx₀.2
    rcases hx₁.eq_or_lt with hx | hx
    · exact Or.inl hx
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      exact Or.inr (mem_iUnion.mpr ⟨n, by
        change x.val.2.2.2.1 < 1 - 1 / ((n : ℝ) + 1)
        linarith only [hn]⟩)
  have hslots (n : ℕ) := S.basicNull_slots_eq_zero hG hδ hc₀ hκ hB hEll hinv htr
    (show 1 - 1 / ((n : ℝ) + 1) < 1 from sub_lt_self 1 (by positivity))
  have huniv : (S.μ 0 + S.μ 1) univ = 0 := by
    refine measure_mono_null hcover (measure_union_null hface (measure_iUnion_null fun n ↦ ?_))
    rw [add_apply, (hslots n).1, (hslots n).2, add_zero]
  have hE : (S.μ 0).real univ + (S.μ 1).real univ = S.E := by
    have h := S.trace_eq
    simpa [Matrix.trace, weylMatrixMeasure, weylPolarizationMatrix, Fin.sum_univ_two] using h
  rw [add_apply, add_eq_zero] at huniv
  rw [measureReal_def, measureReal_def, huniv.1, huniv.2, ENNReal.toReal_zero, add_zero] at hE
  exact S.E_pos.ne hE

end GraphJoinFailureSequence

end NLW
