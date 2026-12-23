module

public import NLW.Acoustic.VanishCloseMeasureTransportFields
public import NLW.Acoustic.VanishCloseMeasureTransportSmoothing
public import NLW.Acoustic.VanishCloseSymbolsCompare

import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The limits of the pairings of the displacement and the velocity

Lemma 8.10 and (8.13). The pairings of `U = H⁻¹ ŵ` and `Y = (D w)^` with the operator of a test
converge to integrals over the finite face of the carrier. A point of the face gives a phase, a
position and a scaled covector `ζ`, and `2 π |ζ| U` is the first field of the extraction.

* `measureTransportPoint`: the point `((0, θ, ζ), y)` of a point of the carrier.
* `VanishCloseMeasureTransportLimits`: the limits of the pairings.
* `abs_faceIntegral_sub_le`: integrals over the finite face of close symbols.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "PS" => ℝ × WeylPhaseAmbient × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

variable {outer : ℝ}

/-- The scaled covector `ζ` of a point of the carrier with magnitude `k = ⟨B ζ, ζ⟩ ^ (1 / 2)`. -/
@[expose] def measureTransportCovector (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
    (x : WeylTestAmbient) : Space :=
  (graphJoinCompactMagnitude x / √(vanishCloseQuad (B (x.1, x.2.1)) x.2.2.1)) • x.2.2.1

/-- The scale zero, the phase, the scaled covector and the position of a point of the carrier. -/
@[expose] def measureTransportPoint (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
    (x : WeylTestAmbient) : PS × Space :=
  ((0, x.1, measureTransportCovector B x), x.2.1)

/-- The region of tests: covectors longer than `β`, at positions where the cutoff of the extraction is not
zero. -/
@[expose] def measureTransportRegion (ho : 0 < outer) (β : ℝ) : Set (PS × Space) :=
  {x | β < ‖x.1.2.2‖ ∧ graphSourceCutoff ho (lt_add_one outer) x.2 ≠ 0}

theorem isOpen_measureTransportRegion (ho : 0 < outer) (β : ℝ) :
    IsOpen (measureTransportRegion ho β) :=
  (isOpen_lt continuous_const continuous_fst.snd.snd.norm).inter
    (isOpen_ne_fun ((graph_source_cutoff_spec ho (lt_add_one outer)).1.continuous.comp continuous_snd)
      continuous_const)

/-- A symbol with the factor `(2 π |ζ|) ^ (-k)` at a point of the carrier. -/
@[expose] def measureTransportDensity (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (k : ℕ)
    (F : PS × Space → ℝ) (x : WeylTestAmbient) : ℝ :=
  F (measureTransportPoint B x) / (2 * Real.pi * ‖measureTransportCovector B x‖) ^ k

/-- The integral over the finite face of a symbol with the factor `(2 π |ζ|) ^ (-k)`. -/
@[expose] def measureTransportIntegral (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (k : ℕ)
    (F : PS × Space → ℝ) (ν : Measure (Carrier outer)) : ℝ :=
  ∫ x in graphJoinFiniteLogFace outer, measureTransportDensity B k F x.val ∂ν

/-- Lemma 8.10: the pairings of the displacement with itself and with the velocity converge to the
integrals over the finite face, for every test in the region. The first measure is the one of the
first field `2 π |ζ| U`, and the current is the difference of the other two. -/
structure VanishCloseMeasureTransportLimits (ho : 0 < outer)
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (β : ℝ) (H : ℕ → ℝ → ℝ)
    (θ : ℕ → ℝ → WeylPhaseAmbient) (U Y : ℕ → ST → ℂ) (ν₀ νP νM : Measure (Carrier outer)) : Prop where
  integrable : ∀ {F : PS × Space → ℝ}, AssembleTest F → tsupport F ⊆ measureTransportRegion ho β →
    ∀ᶠ n in atTop,
      Integrable (fun t ↦ (∫ x, assembleOp F (H n t) (θ n t) (fun ξ ↦ U n (t, ξ)) x *
        conj (Y n (t, x))).im) ∧
      Integrable fun t ↦ (∫ x, assembleOp F (H n t) (θ n t) (fun ξ ↦ U n (t, ξ)) x *
        conj (U n (t, x))).re
  position : ∀ {F : PS × Space → ℝ}, AssembleTest F → tsupport F ⊆ measureTransportRegion ho β →
    Tendsto (fun n ↦ ∫ t, (∫ x, assembleOp F (H n t) (θ n t) (fun ξ ↦ U n (t, ξ)) x *
      conj (U n (t, x))).re) atTop (𝓝 (measureTransportIntegral B 2 F ν₀))
  current : ∀ {F : PS × Space → ℝ}, AssembleTest F → tsupport F ⊆ measureTransportRegion ho β →
    Tendsto (fun n ↦ ∫ t, (∫ x, assembleOp F (H n t) (θ n t) (fun ξ ↦ U n (t, ξ)) x *
      conj (Y n (t, x))).im) atTop
        (𝓝 (-(measureTransportIntegral B 1 F νP - measureTransportIntegral B 1 F νM)))

section Face

variable {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} (hB : Continuous B)

include hB

theorem measurable_measureTransportCovector :
    Measurable (measureTransportCovector B) := by
  have hd : Continuous fun x : WeylTestAmbient ↦ x.2.2.1 := continuous_snd.snd.fst
  have hq : Continuous fun x : WeylTestAmbient ↦ vanishCloseQuad (B (x.1, x.2.1)) x.2.2.1 :=
    (((hB.comp (continuous_fst.prodMk continuous_snd.fst)).clm_apply hd).inner hd).add
      (continuous_const.sub (hd.norm.pow 2))
  exact (measurable_graphJoinCompactMagnitude.div hq.sqrt.measurable).smul hd.measurable

theorem measurable_measureTransportPoint : Measurable (measureTransportPoint B) :=
  (measurable_const.prodMk (measurable_fst.prodMk (measurable_measureTransportCovector hB))).prodMk
    (measurable_fst.comp measurable_snd)

omit hB in
/-- A value which vanishes at small covectors, divided by the factor. -/
private theorem abs_div_factor_le {β : ℝ} (hβ : 0 < β) (k : ℕ) {a c z : ℝ} (ha : |a| ≤ c)
    (hz : z ≤ β → a = 0) : |a / (2 * Real.pi * z) ^ k| ≤ c / (2 * Real.pi * β) ^ k := by
  have hπβ : 0 < 2 * Real.pi * β := mul_pos Real.two_pi_pos hβ
  have hc : 0 ≤ c := (abs_nonneg a).trans ha
  rcases le_or_gt z β with hle | hlt
  · rw [hz hle, zero_div, abs_zero]
    positivity
  · have hz₀ : 0 < z := hβ.trans hlt
    rw [abs_div, abs_of_pos (by positivity : 0 < (2 * Real.pi * z) ^ k)]
    exact div_le_div₀ hc ha (by positivity) (pow_le_pow_left₀ hπβ.le
      (mul_le_mul_of_nonneg_left hlt.le Real.two_pi_pos.le) k)

/-- Bounded continuous symbols which vanish at small covectors are integrable over the finite face. -/
theorem integrable_measureTransport_face {β : ℝ} (hβ : 0 < β) (k : ℕ) {ν : Measure (Carrier outer)}
    [IsFiniteMeasure ν] {F : PS × Space → ℝ} (hF : Continuous F) (h₀ : ∀ x, ‖x.1.2.2‖ ≤ β → F x = 0) {M : ℝ}
    (hM : ∀ x, |F x| ≤ M) : Integrable (fun x : Carrier outer ↦ measureTransportDensity B k F x.val)
      (ν.restrict (graphJoinFiniteLogFace outer)) := by
  have hm : Measurable (measureTransportDensity B k F) :=
    (hF.measurable.comp (measurable_measureTransportPoint hB)).div
      ((measurable_const.mul (measurable_measureTransportCovector hB).norm).pow_const k)
  exact Integrable.of_bound (hm.comp measurable_subtypeVal).aestronglyMeasurable
    (M / (2 * Real.pi * β) ^ k) (.of_forall fun x ↦ abs_div_factor_le hβ k (hM _) fun hle ↦
      h₀ (measureTransportPoint B x.val) hle)

/-- Integrals over the finite face of close symbols, which are bounded and vanish at small covectors, are
close. -/
theorem abs_faceIntegral_sub_le {β : ℝ} (hβ : 0 < β) (k : ℕ) {ν : Measure (Carrier outer)}
    [IsFiniteMeasure ν] {F F' : PS × Space → ℝ} (hF : Continuous F) (hF' : Continuous F')
    (h₀ : ∀ x, ‖x.1.2.2‖ ≤ β → F x = 0) (h₀' : ∀ x, ‖x.1.2.2‖ ≤ β → F' x = 0) {M : ℝ}
    (hM : ∀ x, |F x| ≤ M) (hM' : ∀ x, |F' x| ≤ M) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x : Carrier outer, |F (measureTransportPoint B x.val) - F' (measureTransportPoint B x.val)| ≤ ε) :
    |measureTransportIntegral B k F ν - measureTransportIntegral B k F' ν| ≤
      ε / (2 * Real.pi * β) ^ k * ν.real univ := by
  have hπβ : 0 < 2 * Real.pi * β := mul_pos Real.two_pi_pos hβ
  have i₁ := integrable_measureTransport_face hB hβ k (ν := ν) hF h₀ hM
  have i₂ := integrable_measureTransport_face hB hβ k (ν := ν) hF' h₀' hM'
  have hb (x : Carrier outer) : ‖measureTransportDensity B k F x.val -
      measureTransportDensity B k F' x.val‖ ≤ ε / (2 * Real.pi * β) ^ k := by
    unfold measureTransportDensity
    rw [← sub_div]
    refine abs_div_factor_le hβ k (h x) fun hle ↦ ?_
    rw [h₀ (measureTransportPoint B x.val) hle, h₀' (measureTransportPoint B x.val) hle, sub_zero]
  unfold measureTransportIntegral
  rw [← integral_sub i₁ i₂]
  refine (norm_integral_le_of_norm_le_const (.of_forall hb)).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [measureReal_restrict_apply_univ]
  exact measureReal_mono (subset_univ _)

end Face

end NLW
