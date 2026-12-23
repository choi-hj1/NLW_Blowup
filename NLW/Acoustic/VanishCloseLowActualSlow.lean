module

public import NLW.Acoustic.VanishCloseLowActualExtraction
public import NLW.Acoustic.VanishCloseLowActualPositionLimit

import NLW.Acoustic.VanishCloseLowActualBasic
import NLW.Acoustic.VanishCloseLowActualFiniteTest
import NLW.Acoustic.VanishCloseLowActualLocalizePosition
import NLW.Acoustic.VanishCloseLowActualTransform
import NLW.Acoustic.VanishCloseLowLimitFace
import NLW.Acoustic.VanishCloseLowPreMetricFast
import NLW.Acoustic.VanishCloseLowActualFree
import Mathlib.Tactic.Linarith

/-! # The slow limits of the position component of the actual members

Step 2 of the proof of Lemma 8.11. The position components of the actual members have slow limits
along a subsequence, and on the tests of the low window these limits are determined by the limit of
the fields `⟨ξ⟩ ŵ` of the basic extraction.

* `VanishCloseLowActualMembers.position_facts`: the position components of the members.
* `VanishCloseLowActualMembers.exists_slow_limit`: the slow limits along a subsequence.
* `VanishCloseLowActualMembers.integral_slow_limit`: their identification on the low window.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Ray" => (Fin 11 → ℝ)
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)
local notation "Le" => VanishCloseLowActualLe
local notation "𝓟" => physicalCarrierAngularProfile

variable {Ro : ℝ} {L : GraphJoinPlateauLimitSymbols Ro} {outer r : ℝ} {K : Set Space} {y₀ : Space}
  {κ D δ c C₁ : ℝ} {p : ℕ} {P : ℝ → ℝ} {phase : ℕ → ℝ → WeylPhaseAmbient}
  {A A' : ℕ → ℝ → Space → Mat} {b b' : ℕ → ℝ → Space → Space} {h : ℕ → ℝ} {Θ : ℕ → ℝ → ℝ}
  {θ : ℕ → ℝ → Circle} {B : ℕ → Fin 3 → CT → ℝ} {G : ℕ → Fin 3 → Fin 3 → CT → ℝ} {W : ℕ → CT → ℝ}
  {w : ℕ → CT → ℂ}

/-- The comparison metric of the position component: the euclidean metric. -/
private abbrev flat : Metric₃ := fun _ ↦ ContinuousLinearMap.id ℝ Space

private theorem flat_elliptic (p : WeylPhaseAmbient) (_ : p ∈ weylPhaseTorus) (y v : Space) :
    (1 : ℝ) * ‖v‖ ^ 2 ≤ ⟪v, flat (p, y) v⟫_ℝ := by
  change 1 * ‖v‖ ^ 2 ≤ ⟪v, v⟫_ℝ
  rw [real_inner_self_eq_norm_sq, one_mul]

namespace VanishCloseLowActualMembers

/-- The position components of the members are measurable, vanish at negative times, are bounded in
`L²` and leave every bounded set of frequencies. -/
theorem position_facts (hK : IsCompact K) (hy₀ : y₀ ∉ K) (hκ : 0 < κ)
    (M : VanishCloseLowActualMembers L outer r K y₀ κ D δ c C₁ p P phase A A' b b' h Θ θ B G W w) :
    let X := fun k ↦ vanishCloseLowTwoPi (vanishCloseLowActualPosition y₀ (A k) (w k))
    (∀ k, Measurable (X k)) ∧ (∀ k t, t < 0 → ∀ ξ, X k (t, ξ) = 0) ∧
      free_of_bounded_frequencies MFT X := by
  have Q := M.displacements
  obtain ⟨C, -, hX⟩ := exists_lowActual_position_bounds (D := D) hK hy₀ hκ
  have hXb (k : ℕ) := hX (Q.geometry k).metric (Q.geometry k).elliptic (Q.smooth k) (Q.compact k)
    ((vanishCloseLowActualLe_bracket (Q.smooth k) (Q.compact k)).mono (Q.bracket_le k))
      (physicalCarrierAngularProfile_le (Q.smooth k).continuous (Q.compact k))
  refine ⟨fun k ↦ measurable_vanishCloseLowTwoPi (hXb k).1.measurable, fun k t ht ξ ↦ ?_,
    free_of_bounded_frequencies_vanishCloseLowTwoPi
      (free_of_vanishCloseLowActualLe (fun k ↦ (hXb k).2.1) (fun k ↦ (hXb k).2.2)
        (by simpa only [mul_zero] using Q.tendsto_displacement.const_mul C))⟩
  have h₀ : vanishCloseLowActualPosition y₀ (A k) (w k) (t, adjointAngularFrequency ξ) = 0 :=
    vanishCloseLowActualSymbolOp_eq_zero _ (fun ξ ↦ physicalCarrierAngularProfile_eq_zero
      (fun y ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ lt_asymm ht (Q.start k _ hm)) ξ) _
  exact (congrArg (_ • ·) h₀).trans (smul_zero _)

/-- Along a subsequence the slow pairings of the position components in the euclidean metric converge
to a finite measure. -/
theorem exists_slow_limit (hO : 0 < outer) (hK : IsCompact K) (hy₀ : y₀ ∉ K) (hκ : 0 < κ)
    (hδ : 0 ≤ δ)
    (M : VanishCloseLowActualMembers L outer r K y₀ κ D δ c C₁ p P phase A A' b b' h Θ θ B G W w) :
    ∃ (σ : ℕ → ℕ) (position : Measure (Carrier outer)), StrictMono σ ∧ IsFiniteMeasure position ∧
      ∀ q : WeylTestAmbient → ℝ, ContDiff ℝ ∞ q → Tendsto (vanishCloseLowSlowPairing hO
        (fun _ ↦ ContinuousLinearMap.id ℝ Space) (fun k ↦ phase (σ k))
          (fun k ↦ carrierScale (h (σ k)) δ) (fun k ↦ vanishCloseLowTwoPi
            (vanishCloseLowActualPosition y₀ (A (σ k)) (w (σ k)))) q) atTop
              (𝓝 (∫ x : Carrier outer, q x ∂position)) := by
  have Q := M.displacements
  obtain ⟨hXm, hX₀, hXf⟩ := M.position_facts hK hy₀ hκ
  have hθm (k : ℕ) : Measurable (θ k) := by
    have h₁ : Continuous (θ k) := Topology.IsInducing.subtypeVal.continuous_iff.mpr
      (M.scales.angle_smooth k).continuous
    exact h₁.measurable
  have hloc := tendsto_lowActual_cut_position hO hK hy₀ hκ (fun k ↦ (Q.geometry k).metric)
    (fun k ↦ (Q.geometry k).elliptic) Q.smooth Q.compact
    (fun k ↦ (vanishCloseLowActualLe_bracket (Q.smooth k) (Q.compact k)).mono (Q.bracket_le k))
    (fun k ↦ physicalCarrierAngularProfile_le (Q.smooth k).continuous (Q.compact k))
    Q.tendsto_displacement M.support
  obtain ⟨μ, F, -⟩ := exists_vanishCloseGapFastExtraction_of_forward (ho := hO) one_pos
    (contDiff_const (c := ContinuousLinearMap.id ℝ Space)) flat_elliptic
    (fun k ↦ (M.scales.phase_smooth k).continuous.measurable) M.scales.phase_mem Q.scale_pos
    Q.tendsto_scale hδ hθm hXm hXm hX₀ hX₀ hXf hXf fun k hk ↦ ⟨hloc k hk, hloc k hk⟩
  have hfin := F.isFiniteMeasure 0
  refine ⟨F.τ, μ 0, F.strictMono, ?_, fun q hq ↦ ?_⟩
  · rw [← F.map_snd 0]
    exact Measure.isFiniteMeasure_map _ _
  have hqc : Continuous fun x : Carrier outer ↦ q x := hq.continuous.comp continuous_subtypeVal
  rw [← F.map_snd 0, integral_map measurable_snd.aemeasurable hqc.aestronglyMeasurable]
  exact F.tendsto_pairing 0 (fun x ↦ q x.2) (hq.continuous.comp continuous_snd) (fun _ ↦ hq)
    fun k _ ↦ (hq.continuous_iteratedFDeriv (by simp)).comp continuous_snd

/-- Step 2 of the proof of Lemma 8.11. Let the slow pairings of the fields `⟨ξ⟩ ŵ` in the frozen
metric converge to `μ`. Then the slow limits of the position components, transported to the frozen
metric, are `⟨d, B d⟩ μ` on the tests of the low window. -/
theorem integral_slow_limit {κ' : ℝ} (hO : 0 < outer) (hK : IsCompact K) (hy₀ : y₀ ∉ K)
    (hKo : closedBall (0 : Space) (outer + 1) ⊆ K) (hκ : 0 < κ) (hδ : 0 ≤ δ) (hκ' : κ ≤ κ')
    (M : VanishCloseLowActualMembers L outer r K y₀ κ D δ c C₁ p P phase A A' b b' h Θ θ B G W w)
    (hEll : ∀ θ ∈ torusPhaseSet, ∀ y v, κ' * ‖v‖ ^ 2 ≤ ⟪v, L.b (0, (θ, y)) v⟫_ℝ)
    {μ : Measure (Carrier outer)} [IsFiniteMeasure μ]
    (hμ : ∀ g : WeylTestAmbient → ℝ, ContDiff ℝ ∞ g → Tendsto (vanishCloseLowSlowPairing hO
      (vanishCloseLowFrozenMetric L) phase (fun k ↦ carrierScale (h k) δ)
        (fun k ↦ rowsBracketField (w k)) g) atTop (𝓝 (∫ x : Carrier outer, g x ∂μ)))
    {position : Measure (Carrier outer)} [IsFiniteMeasure position]
    (hpos : ∀ q : WeylTestAmbient → ℝ, ContDiff ℝ ∞ q → Tendsto (vanishCloseLowSlowPairing hO
      (fun _ ↦ ContinuousLinearMap.id ℝ Space) phase (fun k ↦ carrierScale (h k) δ)
        (fun k ↦ vanishCloseLowTwoPi (vanishCloseLowActualPosition y₀ (A k) (w k))) q) atTop
          (𝓝 (∫ x : Carrier outer, q x ∂position)))
    {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) :
    ∫ x, f x ∂vanishCloseFiniteMeasure outer (position.map (lowPreCarrierMap
      (vanishCloseLowFrozenMetric L) fun _ ↦ ContinuousLinearMap.id ℝ Space)) (fun _ ↦ 1) =
        ∫ x : Carrier outer, vanishCloseLowTest f x * ⟪x.val.2.2.1,
          vanishCloseLowFrozenMetric L (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ ∂μ := by
  have Q := M.displacements
  obtain ⟨hXm, hX₀, hXf⟩ := M.position_facts hK hy₀ hκ
  have hB₈ : ContDiff ℝ 8 (vanishCloseLowFrozenMetric L) :=
    contDiff_vanishCloseLowFrozenMetric M.symbolic.smooth
  have hflat : ContDiff ℝ ∞ flat := contDiff_const
  have hell := vanishCloseLowFrozenMetric_elliptic hEll
  have hell₁ (q : WeylPhaseAmbient) (hq : q ∈ weylPhaseTorus) (y v : Space) :
      κ * ‖v‖ ^ 2 ≤ ⟪v, vanishCloseLowFrozenMetric L (q, y) v⟫_ℝ :=
    (mul_le_mul_of_nonneg_right hκ' (sq_nonneg _)).trans (hell q hq y v)
  have hphm (k : ℕ) := (M.scales.phase_smooth k).continuous.measurable
  have hHm (k : ℕ) := (M.scales.scale_smooth k).continuous.measurable
  obtain ⟨hdir, hface⟩ := ae_unit_direction_and_faces_of_forward (ho := hO) Q.scale_pos
    Q.tendsto_scale hδ hX₀ hpos
  have hT : Measurable (lowPreCarrierMap (outer := outer) (vanishCloseLowFrozenMetric L) flat) :=
    measurable_lowPreCarrierMap hB₈.continuous hflat.continuous
  have hdir₁ : ∀ᵐ x ∂position.map (lowPreCarrierMap (vanishCloseLowFrozenMetric L) flat),
      ‖x.val.2.2.1‖ = 1 := by
    refine (ae_map_iff hT.aemeasurable (measurableSet_eq_fun ?_ measurable_const)).2 hdir
    exact (continuous_snd.snd.fst.comp continuous_subtypeVal).norm.measurable
  have hface₁ : ∀ᵐ x ∂position.map (lowPreCarrierMap (vanishCloseLowFrozenMetric L) flat),
      x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1 := by
    refine (ae_map_iff hT.aemeasurable ?_).2 (hface.mono fun x hx ↦ lowPreCarrierMap_faces _ _ hx)
    exact (measurableSet_eq_fun (continuous_snd.snd.snd.snd.comp continuous_subtypeVal).measurable
      measurable_const).union (measurableSet_eq_fun
        (continuous_snd.snd.snd.fst.comp continuous_subtypeVal).measurable measurable_const)
  rw [integral_vanishCloseFiniteMeasure_test hdir₁ hface₁ hf.continuous hfs]
  refine tendsto_nhds_unique (tendsto_vanishCloseLowPre_slow_change_metric (ho := hO) hdir
    (hκ.trans_le hκ') one_pos hB₈ (fun q y hy ↦ M.symbolic.exterior _ _ _ hy) hell hflat flat_elliptic hphm M.scales.phase_mem
    hHm (fun k t ↦ (M.scales.scale_pos k t).le) hXm hXf hpos (contDiff_vanishCloseLowTest hf)) ?_
  exact tendsto_lowActual_position_pairing hO hK hy₀ hKo hκ (fun k ↦ (Q.geometry k).metric)
    (fun k ↦ (Q.geometry k).elliptic) (vanishCloseLowActualMetric_of_symbolic M.symbolic Q.geometry) hκ
    (hB₈.of_le (by norm_num)) hell₁ M.scales.phase_mem hphm
    M.scales.scale_pos hHm Q.smooth Q.compact Q.start
    (fun k ↦ (vanishCloseLowActualLe_bracket (Q.smooth k) (Q.compact k)).mono (Q.bracket_le k))
    (fun k ↦ physicalCarrierAngularProfile_le (Q.smooth k).continuous (Q.compact k))
    Q.tendsto_displacement hμ hf hfc hfs

end VanishCloseLowActualMembers

end NLW
