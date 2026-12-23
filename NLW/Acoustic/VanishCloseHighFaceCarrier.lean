module

public import NLW.Acoustic.VanishCloseHighFaceMeasure
public import NLW.Acoustic.VanishCloseSymbolsLocal
import all NLW.Scalar.WeylPolynomialTests

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The face `k = ∞` of the carrier in the relative frequency of the paper

Proposition 8.6 on the face `k = ∞`, with (8.33) and (8.14).

The letter `l` stands for the relative frequency `k̂ = a_p k / |log h|` of the paper, where `a_p` is
the half-width of the strip of Theorem 4. The logarithmic slot of the carrier is the
compactification of `k / (2 π |log h|)`. So `l = τ r / (1 - r)` with `τ = 2 π a_p`, for the slot
`r`. The constant `τ` depends on the exponent, and `a_p` is small for large `p`. The numerical
thresholds `l₀ = 10⁻⁷` of the band cutoff and `10` of the separate copies are thresholds for `l`,
not for the slot.

* `vanishCloseStripCutoff τ`: the cutoff `χ₀(l)` of (8.33), as a function of the slot.
* `vanishCloseHighPoint τ`, `vanishCloseHighMeasure τ`: the states with compact magnitude
  `l / (1 + l)`, and the image of a carrier measure on the face `k = ∞`.
* `VanishCloseInfiniteFaceLaws`: the identities of the paper on the face `k = ∞`.
* `vanishCloseHigh_domination_rescaled`: domination of a current passes to weighted images.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology NNReal ENNReal

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "RayR" => ResolvedRayPhase Space
local notation "Rad" => highCompactRadius (E := Space)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

section Slot

/-- The cutoff `χ₀(l)` of (8.33) with `l = τ r / (1 - r)`: it is one for `l ≤ 10⁻⁷` and zero for `l
≥ 2 · 10⁻⁷`. -/
@[expose] def vanishCloseStripCutoff (τ t : ℝ) : ℝ≥0 :=
  Real.toNNReal (compactifyProfile (fun l ↦ graphJoinBandTopCutoff (τ * l)) 0 t)

theorem coe_vanishCloseStripCutoff (τ t : ℝ) : (vanishCloseStripCutoff τ t : ℝ) =
    compactifyProfile (fun l ↦ graphJoinBandTopCutoff (τ * l)) 0 t := by
  refine Real.coe_toNNReal _ ?_
  unfold compactifyProfile
  split
  · exact (graph_join_log_band_cutoff_spec.2.2.1 _).1
  · exact le_rfl

theorem measurable_vanishCloseStripCutoff (τ : ℝ) : Measurable (vanishCloseStripCutoff τ) := by
  refine Measurable.real_toNNReal ?_
  unfold compactifyProfile
  exact (graph_join_log_band_cutoff_spec.1.continuous.measurable.comp
    (measurable_const.mul (measurable_id.div (measurable_const.sub measurable_id)))).ite
    (measurableSet_lt measurable_id measurable_const) measurable_const

theorem vanishCloseStripCutoff_le_one (τ t : ℝ) : vanishCloseStripCutoff τ t ≤ 1 := by
  apply NNReal.coe_le_coe.mp
  rw [coe_vanishCloseStripCutoff, NNReal.coe_one]
  unfold compactifyProfile
  split
  · exact (graph_join_log_band_cutoff_spec.2.2.1 _).2
  · exact zero_le_one

/-- For `τ = 1` this is the cutoff in the slot itself. -/
theorem vanishCloseStripCutoff_one : vanishCloseStripCutoff 1 = graphJoinActualLogBandCutoff := by
  funext t
  simp only [vanishCloseStripCutoff, graphJoinActualLogBandCutoff, one_mul]

theorem vanishCloseStripCutoff_eq_one {τ t : ℝ} (ht : t < 1) (hl : τ * (t / (1 - t)) ≤ 1 / 10 ^ 7) :
    vanishCloseStripCutoff τ t = 1 := by
  apply NNReal.coe_injective
  rw [coe_vanishCloseStripCutoff, compactifyProfile, ite_eq_left ht, NNReal.coe_one]
  exact graph_join_log_band_cutoff_spec.2.2.2.2.1 _
    (hl.trans (by norm_num [narrowWindowB]))

theorem vanishCloseHigh_scale_mem {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Icc (0 : ℝ) 1) :
    compactScaleMul t τ ∈ Icc (0 : ℝ) 1 := by
  have hd := compactScaleMul_pos_denominator ht hτ
  exact ⟨div_nonneg (mul_nonneg ht.1 hτ.le) hd.le, (div_le_one hd).2 (by linarith only [ht.2])⟩

/-- The compact magnitude `l / (1 + l)` is positive only at a positive slot. -/
theorem vanishCloseHigh_pos_of_scale_pos {τ t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : 0 < compactScaleMul t τ) : 0 < t := by
  refine lt_of_le_of_ne ht.1 fun h₀ ↦ ?_
  rw [← h₀, compactScaleMul, zero_mul, zero_div] at h
  exact h.false

/-- Below the slot value `1`, a compact magnitude below `l₀ / (1 + l₀)` means `l ≤ l₀`. -/
theorem vanishCloseHigh_le_of_scale_lt {τ t l₀ : ℝ} (hτ : 0 < τ) (hl₀ : 0 < l₀)
    (ht : t ∈ Icc (0 : ℝ) 1) (h : compactScaleMul t τ < l₀ / (1 + l₀)) :
    t < 1 ∧ τ * (t / (1 - t)) ≤ l₀ := by
  have hd := compactScaleMul_pos_denominator ht hτ
  have h₁ : (0 : ℝ) < 1 + l₀ := add_pos one_pos hl₀
  rw [compactScaleMul, div_lt_div_iff₀ hd h₁] at h
  have h₂ : t * τ < l₀ * (1 - t) := by linarith only [h]
  have h₃ : 0 < 1 - t :=
    pos_of_mul_pos_right ((mul_nonneg ht.1 hτ.le).trans_lt h₂) hl₀.le
  refine ⟨sub_pos.mp h₃, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ h₃, mul_comm τ t]
  exact h₂.le

end Slot

section Point

/-- The state of a carrier point: phase, position, compact magnitude `l / (1 + l)` for
`l = τ r / (1 - r)`, and direction. -/
@[expose] def vanishCloseHighPoint (τ : ℝ) (w : WeylTestAmbient) : RayR :=
  (graphJoinChartPhase w.1, w.2.1, compactScaleMul w.2.2.2.2 τ, w.2.2.1)

theorem vanishCloseHighPoint_radius (τ : ℝ) (w : WeylTestAmbient) :
    Rad (vanishCloseHighPoint τ w) = compactScaleMul w.2.2.2.2 τ := rfl

theorem measurable_vanishCloseHighPoint (τ : ℝ) : Measurable (vanishCloseHighPoint τ) := by
  have hp : Measurable fun w : WeylTestAmbient ↦ graphJoinChartPhase w.1 :=
    (graphJoinChartPhaseCLM.continuous.comp continuous_fst).measurable
  have hr : Measurable fun w : WeylTestAmbient ↦ w.2.2.2.2 :=
    continuous_snd.snd.snd.snd.measurable
  have hs : Measurable fun w : WeylTestAmbient ↦ compactScaleMul w.2.2.2.2 τ :=
    (hr.mul_const τ).div ((measurable_const.sub hr).add (hr.mul_const τ))
  exact hp.prodMk (continuous_snd.fst.measurable.prodMk
    (hs.prodMk continuous_snd.snd.fst.measurable))

variable {outer : ℝ}

/-- The image of a carrier measure on the face `k = ∞` in the states with magnitude `l`. -/
@[expose] def vanishCloseHighMeasure (outer τ : ℝ) (μ : Measure (Carrier outer)) : Measure RayR :=
  (μ.restrict (graphJoinInfiniteFrequencyFace outer)).map fun x ↦ vanishCloseHighPoint τ x.val

theorem measurable_vanishCloseHighPoint_carrier (τ : ℝ) :
    Measurable fun x : Carrier outer ↦ vanishCloseHighPoint τ x.val :=
  (measurable_vanishCloseHighPoint τ).comp measurable_subtypeVal

theorem vanishCloseHighMeasure_apply {τ : ℝ} (μ : Measure (Carrier outer)) {A : Set RayR}
    (hA : MeasurableSet A) : vanishCloseHighMeasure outer τ μ A =
      μ ((fun x : Carrier outer ↦ vanishCloseHighPoint τ x.val) ⁻¹' A ∩
        graphJoinInfiniteFrequencyFace outer) := by
  have h := measurable_vanishCloseHighPoint_carrier (outer := outer) τ
  rw [vanishCloseHighMeasure, Measure.map_apply h hA, Measure.restrict_apply (h hA)]

theorem vanishCloseHighMeasure_real {τ : ℝ} (μ : Measure (Carrier outer)) {A : Set RayR}
    (hA : MeasurableSet A) : (vanishCloseHighMeasure outer τ μ).real A =
      μ.real ((fun x : Carrier outer ↦ vanishCloseHighPoint τ x.val) ⁻¹' A ∩
        graphJoinInfiniteFrequencyFace outer) := by
  rw [measureReal_def, measureReal_def, vanishCloseHighMeasure_apply μ hA]

theorem isFiniteMeasure_vanishCloseHighMeasure (τ : ℝ) (μ : Measure (Carrier outer))
    [IsFiniteMeasure μ] : IsFiniteMeasure (vanishCloseHighMeasure outer τ μ) :=
  Measure.isFiniteMeasure_map _ _

theorem carrier_slot_mem (x : Carrier outer) : x.val.2.2.2.2 ∈ Icc (0 : ℝ) 1 := by
  have h : x.val ∈ weylPhaseTorus ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
    (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := x.property
  exact h.2.2.2.2

/-- Points over the ball of the tests with unit direction have states of the high region. -/
theorem vanishCloseHighPoint_mem {τ r₀ : ℝ} (hτ : 0 < τ) {x : Carrier outer}
    (hu : ‖x.val.2.2.1‖ = 1) (hy : ‖x.val.2.1‖ ≤ outer)
    (hr : r₀ ≤ compactScaleMul x.val.2.2.2.2 τ) :
    vanishCloseHighPoint τ x.val ∈ vanishCloseHighStates outer r₀ :=
  ⟨vanishClose_chartPhase_mem x, mem_closedBall_zero_iff.mpr hy,
    ⟨hr, (vanishCloseHigh_scale_mem hτ (carrier_slot_mem x)).2⟩, mem_sphere_zero_iff_norm.mpr hu⟩

/-- Proposition 8.6: the identities for the position measure `μ` and the two parts of the current
`ν` (`μ_𝖩` in the paper) on the face `k = ∞`. The magnitude is that of the limiting metric.
-/
structure VanishCloseInfiniteFaceLaws (L : GraphJoinPlateauLimitSymbols (outer + 1)) (δ c : ℝ)
    (position : Measure (Carrier outer)) (current : Bool → Measure (Carrier outer)) where
  /-- The factor `2 π a_p` between the slot of the carrier and the magnitude `l`. -/
  strip : ℝ
  strip_pos : 0 < strip
  /-- (8.14): the identity for the image at unit magnitude of the measures weighted by `χ₀(l)`. -/
  band_law : vanishCloseSignedLaw (L.field δ c)
    (vanishCloseBandMeasure outer position (vanishCloseStripCutoff strip))
    (vanishCloseBandMeasure outer (current true) (vanishCloseStripCutoff strip))
    (vanishCloseBandMeasure outer (current false) (vanishCloseStripCutoff strip))
  /-- `|ν| ≤ μ` on `k = ∞`, `l > 0`, from the vanishing of the cross measure. -/
  high_domination : ∀ A, MeasurableSet A →
    A ⊆ graphJoinInfiniteFrequencyFace outer ∩ {x | 0 < x.val.2.2.2.2} →
      |(current true).real A - (current false).real A| ≤ position.real A
  /-- `μ = μ₊ + μ₋` on `k = ∞`, `l > 10`, including `l = ∞`. -/
  high_split : ∀ A, MeasurableSet A → A ⊆ graphJoinInfiniteFrequencyFace outer ∩
    {x | (10 : ℝ) / 11 < compactScaleMul x.val.2.2.2.2 strip} →
      position A = current true A + current false A
  /-- (8.13) on the face `k = ∞`, for tests supported in `l > 0`. -/
  high_law : vanishCloseHighLaw L δ c (vanishCloseHighMeasure outer strip position)
    (vanishCloseHighMeasure outer strip (current true))
    (vanishCloseHighMeasure outer strip (current false))
  /-- The identity of `μ₊` for `l > 10`. -/
  high_law_plus : vanishCloseHighSeparateLaw L δ c 1
    (vanishCloseHighMeasure outer strip (current true))
  /-- The identity of `μ₋` for `l > 10`. -/
  high_law_minus : vanishCloseHighSeparateLaw L δ c (-1)
    (vanishCloseHighMeasure outer strip (current false))

end Point

section Domination

variable {X : Type*} [MeasurableSpace X]

private theorem rescaled_le {μ a b : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure a]
    [IsFiniteMeasure b] {C : ℝ≥0} {s : Set X} (hs : MeasurableSet s)
    (h : ∀ A, MeasurableSet A → A ⊆ s → a.real A ≤ b.real A + C * μ.real A) {g : X → Ray}
    (hg : Measurable g) {φ : X → ℝ≥0} (hφ : ∀ x, φ x ≤ 1) {B : Set Ray} (hB : MeasurableSet B) :
    (logFaceRescaledMeasure a s g φ).real B ≤
      (logFaceRescaledMeasure b s g φ).real B + C * (logFaceRescaledMeasure μ s g φ).real B := by
  have := isFiniteMeasure_logFaceRescaledMeasure (μ := a) s g hφ
  have := isFiniteMeasure_logFaceRescaledMeasure (μ := b) s g hφ
  have := isFiniteMeasure_logFaceRescaledMeasure (μ := μ) s g hφ
  have h₁ : a.restrict s ≤ b.restrict s + C • μ.restrict s := by
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    refine (ENNReal.toReal_le_toReal (measure_ne_top _ A) (measure_ne_top _ A)).mp ?_
    change (a.restrict s).real A ≤ (b.restrict s + C • μ.restrict s).real A
    rw [measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_restrict_apply hA,
      measureReal_restrict_apply hA, measureReal_restrict_apply hA]
    exact h _ (hA.inter hs) inter_subset_right
  have h₂ (ν : Measure X) : logFaceRescaledMeasure ν s g φ B =
      ∫⁻ x in g ⁻¹' B, (φ x : ℝ≥0∞) ∂ν.restrict s := by
    rw [logFaceRescaledMeasure, Measure.map_apply hg hB, withDensity_apply _ (hg hB)]
  have h₃ : logFaceRescaledMeasure a s g φ B ≤
      logFaceRescaledMeasure b s g φ B + C * logFaceRescaledMeasure μ s g φ B := by
    rw [h₂, h₂, h₂]
    refine (lintegral_mono' (Measure.restrict_mono le_rfl h₁) le_rfl).trans_eq ?_
    rw [Measure.restrict_add, Measure.restrict_smul, lintegral_add_measure,
      lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  have h₄ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ B,
    ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ B)⟩) h₃
  rwa [ENNReal.toReal_add (measure_ne_top _ B)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ B)), ENNReal.toReal_mul] at h₄

/-- If a current is at most `C` times a measure on the subsets of `s`, the same bound holds for the
images of the measures on `s` with a common weight at most one. -/
theorem vanishCloseHigh_domination_rescaled {μ a b : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure a] [IsFiniteMeasure b] {C : ℝ} (hC : 0 ≤ C) {s : Set X}
    (hs : MeasurableSet s)
    (h : ∀ A, MeasurableSet A → A ⊆ s → |a.real A - b.real A| ≤ C * μ.real A) {g : X → Ray}
    (hg : Measurable g) {φ : X → ℝ≥0} (hφ : ∀ x, φ x ≤ 1) {B : Set Ray} (hB : MeasurableSet B) :
    |(logFaceRescaledMeasure a s g φ).real B - (logFaceRescaledMeasure b s g φ).real B| ≤
      C * (logFaceRescaledMeasure μ s g φ).real B := by
  have h₁ := rescaled_le (μ := μ) (a := a) (b := b) (C := ⟨C, hC⟩) hs (fun A hA hAs ↦ by
    have := (abs_le.mp (h A hA hAs)).2
    change _ ≤ _ + C * _
    linarith only [this]) hg hφ hB
  have h₂ := rescaled_le (μ := μ) (a := b) (b := a) (C := ⟨C, hC⟩) hs (fun A hA hAs ↦ by
    have := (abs_le.mp (h A hA hAs)).1
    change _ ≤ _ + C * _
    linarith only [this]) hg hφ hB
  change _ ≤ _ + C * _ at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

end Domination

end NLW
