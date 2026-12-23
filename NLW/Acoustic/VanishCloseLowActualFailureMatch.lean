module

public import NLW.Acoustic.VanishCloseLowActualFaceDetermine
public import NLW.Acoustic.VanishCloseLowActualWeighted

import all NLW.Acoustic.VanishCloseGapExtractionFace
import all NLW.Acoustic.VanishCloseLowActualDifference
import NLW.Acoustic.VanishCloseMeasureTransportFace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The measures of the metric root from the measures of the displacement

Section 8.11 and Section 8.8, Lemma 8.11. The measures of the failure sequence are normalized by the
metric root, and the measures of the low system by the displacement. If the two families have the
same weighted integrals for tests on phase space above a small bound of the covectors, then the
position measures agree on the finite face, and the current is the combination of the polarizations
of the displacement and the velocity.

* `exists_lowActual_slot_bounds`: the constants which compare the slot of the magnitude and the covector.
* `integral_lowActual_position_eq`: the position measures.
* `integral_lowActual_current_eq`: the currents.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace NLW

local notation "PS" => ℝ × WeylPhaseAmbient × Space
local notation "Ray" => (Fin 11 → ℝ)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

variable {outer : ℝ} (L : GraphJoinPlateauLimitSymbols (outer + 1))
  {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}

/-- For every level `0 < s < 1` and `b > 0` there is a bound `β > 0` such that a point of the finite face with a unit direction, for
which the slot is at least `s` or the magnitude in the limiting metric is above `b`, has a covector longer
than `β`. -/
theorem exists_lowActual_slot_bounds (hκ : 0 < κ) (hB : Continuous B)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x)) {s b : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hb : 0 < b) : ∃ β : ℝ, 0 < β ∧ ∀ x : Carrier outer, ‖x.val.2.2.1‖ = 1 → x ∈ graphJoinFiniteLogFace outer →
      (s ≤ x.val.2.2.2.1 ∨ b < vanishCloseFrozenMagnitude L B x.val) → β < ‖measureTransportCovector B x.val‖ := by
  have hA : Continuous fun x : Carrier outer ↦ vanishCloseQuad (B (x.val.1, x.val.2.1)) x.val.2.2.1 :=
    continuous_vanishCloseGap_quad (hB.comp ((continuous_fst.comp continuous_subtypeVal).prodMk
      (continuous_snd.fst.comp continuous_subtypeVal)))
  obtain ⟨M₁, hM₁⟩ := isCompact_univ.exists_bound_of_continuousOn hA.sqrt.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_vanishCloseGapMetricRatio L).continuousOn
  let M := 1 + |M₁| + |M₂|
  have hM : 0 < M := by positivity
  have hq : 0 < s / (1 - s) := div_pos hs (sub_pos.mpr hs₁)
  refine ⟨min (s / (1 - s)) b / (2 * M), by positivity, fun x hx hxf h ↦ ?_⟩
  have hN : 0 ≤ ‖measureTransportCovector B x.val‖ := norm_nonneg _
  have hmin : 0 < min (s / (1 - s)) b := lt_min hq hb
  have hhalf : min (s / (1 - s)) b / (2 * M) < min (s / (1 - s)) b / M :=
    div_lt_div_of_pos_left hmin hM (by linarith only [hM])
  refine hhalf.trans_le ((div_le_iff₀ hM).mpr ?_)
  rcases h with h | h
  · have hu : x.val.2.2.2.1 < 1 := hxf.2
    have hquad : 0 < vanishCloseQuad (B (x.val.1, x.val.2.1)) x.val.2.2.1 := by
      have hmem : x.val.1 ∈ weylPhaseTorus := (vanishCloseGap_carrier_mem x).1
      have h₁ := hell x.val.1 hmem x.val.2.1 x.val.2.2.1
      rw [hx, one_pow, mul_one, real_inner_comm] at h₁
      rw [vanishCloseQuad_of_unit _ hx]
      exact hκ.trans_le h₁
    have h₁ : s / (1 - s) ≤ graphJoinCompactMagnitude x.val :=
      div_le_div₀ (hs.le.trans h) h (sub_pos.mpr hu) (sub_le_sub_left h 1)
    have hr := Real.sqrt_pos.mpr hquad
    have h₂ : ‖measureTransportCovector B x.val‖ =
        graphJoinCompactMagnitude x.val / √(vanishCloseQuad (B (x.val.1, x.val.2.1)) x.val.2.2.1) := by
      rw [measureTransportCovector, norm_smul, hx, mul_one,
        Real.norm_of_nonneg (div_nonneg (hq.le.trans h₁) hr.le)]
    have h₃ : √(vanishCloseQuad (B (x.val.1, x.val.2.1)) x.val.2.2.1) ≤ M := by
      have h₄ := (le_abs_self _).trans (hM₁ x (mem_univ x))
      linarith only [h₄, le_abs_self M₁, abs_nonneg M₂]
    calc
      _ ≤ graphJoinCompactMagnitude x.val := (min_le_left _ _).trans h₁
      _ = ‖measureTransportCovector B x.val‖ * √(vanishCloseQuad (B (x.val.1, x.val.2.1)) x.val.2.2.1) := by
        rw [h₂, div_mul_cancel₀ _ hr.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left h₃ hN
  · rw [(measureTransportCovector_eq (L := L) hκ hell x hx hxf).2.2.2] at h
    have h₃ : vanishCloseGapMetricRatio L x ≤ M := by
      have h₄ := (le_abs_self _).trans (hM₂ x (mem_univ x))
      linarith only [h₄, le_abs_self M₂, abs_nonneg M₁]
    exact (min_le_right _ _).trans (h.le.trans (mul_le_mul_of_nonneg_left h₃ hN))

/-- Two reciprocal densities cancel. -/
private theorem weighted_cancel (μ : Measure (Carrier outer)) (f k : C(Carrier outer, ℝ))
    (hf : ∀ x, 0 ≤ f x) (h : ∀ x, f x * k x = 1) :
    assembleFaceWeighted (assembleFaceWeighted μ f) k = μ := by
  unfold assembleFaceWeighted
  have hm (f : C(Carrier outer, ℝ)) : Measurable fun x ↦ ENNReal.ofReal (f x) :=
    ENNReal.measurable_ofReal.comp f.continuous.measurable
  rw [← withDensity_mul μ (hm f) (hm k)]
  have e : ((fun x ↦ ENNReal.ofReal (f x)) * fun x ↦ ENNReal.ofReal (k x)) = 1 := by
    funext x
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hf x), h x, ENNReal.ofReal_one, Pi.one_apply]
  rw [e, withDensity_one]

variable (ho : 0 < outer) (hκ : 0 < κ) (hB : Continuous B)
  (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x)) {β : ℝ} (hβ : 0 ≤ β)
  (w : ℕ → C(Carrier outer, ℝ)) (hw : ∀ m x, w m x = (vanishCloseGapMetricRatio L x)⁻¹ ^ m)

include ho hκ hB hell hβ hw

/-- Lemma 8.11: the position measure `μ` of the metric root and the position measure `μ'` of the
displacement, in the normalization of the metric root, have the same integrals on the finite face.
It is assumed that `μ'` and `ρ⁻² μ`, with `ρ` the metric ratio, agree on the tests above `β`, and
that neither measure has mass at slots below `s`. -/
theorem integral_lowActual_position_eq {s : ℝ} (hsβ : ∀ x : Carrier outer, ‖x.val.2.2.1‖ = 1 →
      x ∈ graphJoinFiniteLogFace outer → s ≤ x.val.2.2.2.1 → β < ‖measureTransportCovector B x.val‖)
    {μ μ' : Measure (Carrier outer)} [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    (hμ : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1 ∧ ‖x.val.2.1‖ ≤ outer)
    (hμ' : ∀ᵐ x ∂μ', ‖x.val.2.2.1‖ = 1 ∧ ‖x.val.2.1‖ ≤ outer)
    (hs : μ {x | x.val.2.2.2.1 < s} = 0) (hs' : μ' {x | x.val.2.2.2.1 < s} = 0)
    (h : ∀ F : PS × Space → ℝ, AssembleTest F → tsupport F ⊆ measureTransportRegion ho β →
      measureTransportIntegral B 0 F μ' = measureTransportIntegral B 0 F (assembleFaceWeighted μ (w 2)))
    {f : Ray → ℝ} (hf : Measurable f) :
    ∫ y, f y ∂vanishCloseFiniteMeasure outer (μ.map (vanishCloseRescale L B)) (fun _ ↦ 1) =
      ∫ y, f y ∂vanishCloseFiniteMeasure outer ((assembleFacePosition L μ').map (vanishCloseRescale L B))
        (fun _ ↦ 1) := by
  have hρ (x : Carrier outer) : 0 < vanishCloseGapMetricRatio L x := vanishCloseGapMetricRatio_pos L x
  let ρ₂ : C(Carrier outer, ℝ) :=
    ⟨fun x ↦ vanishCloseGapMetricRatio L x ^ 2, (continuous_vanishCloseGapMetricRatio L).pow 2⟩
  have e₀ : assembleFaceWeighted (assembleFaceWeighted μ (w 2)) ρ₂ = μ :=
    weighted_cancel μ (w 2) ρ₂ (fun x ↦ hw 2 x ▸ pow_nonneg (inv_pos.mpr (hρ x)).le 2) fun x ↦ by
      change w 2 x * vanishCloseGapMetricRatio L x ^ 2 = 1
      rw [hw, ← mul_pow, inv_mul_cancel₀ (hρ x).ne', one_pow]
  have hac := (assembleFaceWeighted_ac μ (w 2)).ae_le
  have hslot {ν : Measure (Carrier outer)} (hν : ν {x | x.val.2.2.2.1 < s} = 0) :
      ∀ᵐ x ∂ν, s ≤ x.val.2.2.2.1 := by
    rw [ae_iff]
    simpa only [not_le] using hν
  have hν : ∀ i : Bool, ∀ᵐ x ∂(if i then μ' else assembleFaceWeighted μ (w 2)),
      (‖x.val.2.2.1‖ = 1 ∧ ‖x.val.2.1‖ ≤ outer) ∧ s ≤ x.val.2.2.2.1 := by
    rintro (_ | _)
    · exact (hμ.and (hslot hs)).filter_mono hac
    · exact hμ'.and (hslot hs')
  have key := integral_lowActual_rescale_eq L ho hκ hB hell hβ
    (ν := fun i ↦ if i then μ' else assembleFaceWeighted μ (w 2)) (by
      rintro (_ | _)
      · exact isFiniteMeasure_assembleFaceWeighted μ (w 2)
      · assumption) (fun i ↦ (hν i).mono fun x hx ↦ hx.1) h ρ₂ 2 (fun x ↦ rfl) hf
    fun i ↦ (hν i).mono fun x hx hxf _ ↦ hsβ x hx.1.1 hxf hx.2
  refine Eq.trans ?_ key.symm
  exact congrArg (fun ν : Measure (Carrier outer) ↦
    ∫ y, f y ∂vanishCloseFiniteMeasure outer (ν.map (vanishCloseRescale L B)) (fun _ ↦ 1)) e₀.symm

/-- Section 8.8, Lemma 8.11. The current of the pair `p`, `m` of the metric root on the window `b <
k / (2 π) < k_- / (2 π)`, in terms of the polarizations `μ'` of the displacement and the velocity.
The hypothesis is that `ρ⁻¹ p + (μ' 0 + μ' 1) / 2` and `ρ⁻¹ m + μ' 3 / 2` agree on the tests above
`β`. -/
theorem integral_lowActual_current_eq (hL₀ : L.p₀ = 0) (hL : ContDiff ℝ 8 L.b) {b : ℝ}
    (hbβ : ∀ x : Carrier outer, ‖x.val.2.2.1‖ = 1 → x ∈ graphJoinFiniteLogFace outer →
      b < vanishCloseFrozenMagnitude L B x.val → β < ‖measureTransportCovector B x.val‖)
    {p m : Measure (Carrier outer)} [IsFiniteMeasure p] [IsFiniteMeasure m] {μ' : Fin 4 → Measure (Carrier outer)}
    (hμ' : ∀ j, IsFiniteMeasure (μ' j))
    (hp : ∀ᵐ x ∂p, (‖x.val.2.2.1‖ = 1 ∧ ‖x.val.2.1‖ ≤ outer) ∧ (x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1))
    (hm : ∀ᵐ x ∂m, (‖x.val.2.2.1‖ = 1 ∧ ‖x.val.2.1‖ ≤ outer) ∧ (x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1))
    (hj : ∀ j, ∀ᵐ x ∂μ' j, (‖x.val.2.2.1‖ = 1 ∧ ‖x.val.2.1‖ ≤ outer) ∧
      (x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1))
    (h : ∀ F : PS × Space → ℝ, AssembleTest F → tsupport F ⊆ measureTransportRegion ho β →
      measureTransportIntegral B 0 F (assembleFaceWeighted p (w 1) + (1 / 2 : ℝ≥0) • (μ' 0 + μ' 1)) =
        measureTransportIntegral B 0 F (assembleFaceWeighted m (w 1) + (1 / 2 : ℝ≥0) • μ' 3))
    {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfs : tsupport f ⊆ {x | b < x 10 ∧ 2 * Real.pi * x 10 < classTwoThreshold}) :
    let I := fun j ↦ ∫ x : Carrier outer, vanishCloseLowTest f x * √⟪x.val.2.2.1,
      vanishCloseLowFrozenMetric L (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ ∂(μ' j).map (vanishCloseRescale L B)
    (∫ x, f x ∂vanishCloseFiniteMeasure outer (p.map (vanishCloseRescale L B)) fun _ ↦ 1) -
      ∫ x, f x ∂vanishCloseFiniteMeasure outer (m.map (vanishCloseRescale L B)) (fun _ ↦ 1) =
      (I 3 - I 0 - I 1) / 2 := by
  intro I
  let P (x : Carrier outer) : Prop := (‖x.val.2.2.1‖ = 1 ∧ ‖x.val.2.1‖ ≤ outer) ∧
    (x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)
  let R := vanishCloseRescale L B
  have hR : Measurable R := measurable_vanishCloseRescale L hB
  have hρ (x : Carrier outer) : 0 < vanishCloseGapMetricRatio L x := vanishCloseGapMetricRatio_pos L x
  let ρ : C(Carrier outer, ℝ) := ⟨vanishCloseGapMetricRatio L, continuous_vanishCloseGapMetricRatio L⟩
  let g : (Carrier outer) → ℝ := fun x ↦ vanishCloseLowTest f x * √⟪x.val.2.2.1,
    vanishCloseLowFrozenMetric L (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ
  have hg : Continuous g := continuous_weight L hL hf
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  let Γ : (Carrier outer) → ℝ := fun x ↦ g (R x)
  have hΓ (ν : Measure (Carrier outer)) [IsFiniteMeasure ν] : Integrable Γ ν :=
    .of_bound (hg.measurable.comp hR).aestronglyMeasurable C (.of_forall fun x ↦ hC _ (mem_univ _))
  have hΦ (ν : Measure (Carrier outer)) : ∫ x, g x ∂ν.map R = ∫ x, Γ x ∂ν :=
    integral_map hR.aemeasurable hg.aestronglyMeasurable
  have hread {ν : Measure (Carrier outer)} [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, P x) :
      ∫ x, f x ∂vanishCloseFiniteMeasure outer ((assembleFaceWeighted ν ρ).map R) (fun _ ↦ 1) = ∫ x, Γ x ∂ν :=
    (integral_lowActual_assembleCurrent L hB (hν.mono fun x hx ↦ hx.1.1) hL₀ (hν.mono fun x hx ↦ hx.2)
      hf.continuous fun x hx ↦ (hfs hx).2).trans (hΦ ν)
  have hcancel (ν : Measure (Carrier outer)) : assembleFaceWeighted (assembleFaceWeighted ν (w 1)) ρ = ν :=
    weighted_cancel ν (w 1) ρ (fun x ↦ hw 1 x ▸ pow_nonneg (inv_pos.mpr (hρ x)).le 1) fun x ↦ by
      change w 1 x * vanishCloseGapMetricRatio L x = 1
      rw [hw, pow_one, inv_mul_cancel₀ (hρ x).ne']
  -- the two sums of measures
  let p' := assembleFaceWeighted p (w 1)
  let m' := assembleFaceWeighted m (w 1)
  have hp' : ∀ᵐ x ∂p', P x := hp.filter_mono (assembleFaceWeighted_ac p (w 1)).ae_le
  have hm' : ∀ᵐ x ∂m', P x := hm.filter_mono (assembleFaceWeighted_ac m (w 1)).ae_le
  have : IsFiniteMeasure p' := isFiniteMeasure_assembleFaceWeighted p (w 1)
  have : IsFiniteMeasure m' := isFiniteMeasure_assembleFaceWeighted m (w 1)
  have h₀ := hμ' 0
  have h₁ := hμ' 1
  have h₃ := hμ' 3
  let ν (i : Bool) : Measure (Carrier outer) :=
    if i then p' + (1 / 2 : ℝ≥0) • (μ' 0 + μ' 1) else m' + (1 / 2 : ℝ≥0) • μ' 3
  have hνf (i : Bool) : IsFiniteMeasure (ν i) := by
    cases i
    · exact inferInstanceAs (IsFiniteMeasure (m' + (1 / 2 : ℝ≥0) • μ' 3))
    · exact inferInstanceAs (IsFiniteMeasure (p' + (1 / 2 : ℝ≥0) • (μ' 0 + μ' 1)))
  have hνP (i : Bool) : ∀ᵐ x ∂ν i, P x := by
    cases i
    · exact ae_add_measure_iff.mpr ⟨hm', Measure.ae_smul_measure (hj 3) _⟩
    · exact ae_add_measure_iff.mpr ⟨hp', Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨hj 0, hj 1⟩) _⟩
  have key := integral_lowActual_rescale_eq L ho hκ hB hell hβ hνf (fun i ↦ (hνP i).mono fun x hx ↦ hx.1) h ρ 1
    (fun x ↦ (pow_one _).symm) hf.continuous.measurable fun i ↦ (hνP i).mono fun x hx hxf hfx ↦
      hbβ x hx.1.1 hxf (hfs (subset_tsupport f hfx)).1
  have key' : ∫ x, Γ x ∂ν true = ∫ x, Γ x ∂ν false := ((hread (hνP true)).symm.trans key).trans (hread (hνP false))
  have hhalf (ν : Measure (Carrier outer)) : ∫ x, Γ x ∂((1 / 2 : ℝ≥0) • ν) = 1 / 2 * ∫ x, Γ x ∂ν := by
    rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
    norm_num
  change ∫ x, Γ x ∂(p' + (1 / 2 : ℝ≥0) • (μ' 0 + μ' 1)) = ∫ x, Γ x ∂(m' + (1 / 2 : ℝ≥0) • μ' 3) at key'
  rw [integral_add_measure (hΓ p') (hΓ _), integral_add_measure (hΓ m') (hΓ _), hhalf, hhalf,
    integral_add_measure (hΓ (μ' 0)) (hΓ (μ' 1))] at key'
  have hP : ∫ x, f x ∂vanishCloseFiniteMeasure outer (p.map R) (fun _ ↦ 1) = ∫ x, Γ x ∂p' := by
    rw [← hread hp', hcancel]
  have hM : ∫ x, f x ∂vanishCloseFiniteMeasure outer (m.map R) (fun _ ↦ 1) = ∫ x, Γ x ∂m' := by
    rw [← hread hm', hcancel]
  refine (congrArg₂ (· - ·) hP hM).trans ?_
  have hI (j : Fin 4) : I j = ∫ x, Γ x ∂μ' j := hΦ (μ' j)
  rw [hI, hI, hI]
  linarith only [key']

end NLW
