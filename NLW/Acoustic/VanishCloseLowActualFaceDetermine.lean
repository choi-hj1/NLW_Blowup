module

public import NLW.Acoustic.VanishCloseAssembleFaceBasic
public import NLW.Acoustic.VanishCloseMeasureTransportLimits

import NLW.Acoustic.VanishCloseLowActualDetermine
import NLW.Acoustic.VanishCloseMeasureTransportFace
import NLW.Acoustic.VanishCloseMeasureTransportLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The rescaled finite face and the tests on phase space

Section 8.11 and Lemma 8.10. Two finite measures on the carrier, carried by unit directions and by
the ball of the sources, which have the same integrals for all smooth tests on phase space above a
lower bound of the covectors, have the same integrals with a weight `ρ ^ m` on the finite face in
the coordinates of the limiting metric, for functions which vanish below this lower bound.

* `integral_lowActual_rescale_eq`: the statement.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace NNReal Topology

namespace NLW

local notation "PS" => ℝ × WeylPhaseAmbient × Space
local notation "Ray" => (Fin 11 → ℝ)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

variable {outer : ℝ} (L : GraphJoinPlateauLimitSymbols (outer + 1))
  {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}

/-- The magnitude ratio to a power times a function of the ray coordinates, as a function on phase space. -/
private def faceLift (m : ℕ) (f : Ray → ℝ) (z : PS × Space) : ℝ :=
  (L.k (measureTransportChart z) / ‖z.1.2.2‖) ^ m * f (measureTransportRay L.k (measureTransportChart z))

private theorem measurable_faceLift (m : ℕ) {f : Ray → ℝ} (hf : Measurable f) : Measurable (faceLift L m f) := by
  have hc : Measurable fun z : PS × Space ↦ measureTransportChart z := measureTransportChart.continuous.measurable
  have hk : Measurable fun z : PS × Space ↦ L.k (measureTransportChart z) :=
    (continuous_magnitude L).measurable.comp hc
  have hn : Measurable fun z : PS × Space ↦ ‖z.1.2.2‖ := continuous_fst.snd.snd.norm.measurable
  have hz : Measurable fun z : PS × Space ↦ (measureTransportChart z).2.2 := hc.snd.snd
  have hr : Measurable fun z : PS × Space ↦ measureTransportRay L.k (measureTransportChart z) :=
    logFaceResolvedToRay.continuous.measurable.comp
      (hc.fst.prodMk (hc.snd.fst.prodMk (hk.prodMk (hz.norm.inv.smul hz))))
  exact ((hk.div hn).pow_const m).mul (hf.comp hr)

/-- The lift at a point of the finite face with a unit direction and a nonzero covector. -/
private theorem faceLift_point (hκ : 0 < κ)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x)) (m : ℕ) (f : Ray → ℝ)
    (x : Carrier outer) (hx : ‖x.val.2.2.1‖ = 1) (hxf : x ∈ graphJoinFiniteLogFace outer)
    (h₀ : 0 < ‖measureTransportCovector B x.val‖) : faceLift L m f (measureTransportPoint B x.val) =
      vanishCloseGapMetricRatio L x ^ m * f (graphJoinRayCoordinates (vanishCloseFrozenMagnitude L B) x.val) := by
  obtain ⟨hz, hΦ, hkz, hslot⟩ := measureTransportCovector_eq (L := L) hκ hell x hx hxf
  let r₀ := graphJoinRayCoordinates (vanishCloseFrozenMagnitude L B) x.val
  have hslot' : r₀ 10 = ‖measureTransportCovector B x.val‖ * vanishCloseGapMetricRatio L x := hslot
  have hray : measureTransportRay L.k (measureTransportChart (measureTransportPoint B x.val)) = r₀ := by
    have h : r₀ = logFaceResolvedToRay (logFaceRayToResolved r₀) :=
      (logFaceResolvedToRay_rayToResolved r₀).symm
    rw [h, logFaceRayToResolved_graphJoinRayCoordinates, hx, inv_one, one_smul, hslot, ← hkz]
    unfold measureTransportRay
    have hd : ‖(measureTransportChart (measureTransportPoint B x.val)).2.2‖⁻¹ •
        (measureTransportChart (measureTransportPoint B x.val)).2.2 = x.val.2.2.1 := by
      change ‖measureTransportCovector B x.val‖⁻¹ • measureTransportCovector B x.val = _
      nth_rw 2 [hz]
      rw [smul_smul, inv_mul_cancel₀ h₀.ne', one_smul]
    rw [hd]
    rfl
  unfold faceLift
  rw [hray, hkz]
  change (_ / ‖measureTransportCovector B x.val‖) ^ m * _ = _
  rw [mul_div_cancel_left₀ _ h₀.ne']

/-- Section 8.11 and Lemma 8.10. If two finite measures, carried by unit directions and by the
closed ball of the sources, have the same integrals for all tests on phase space which are supported
above `β`, then they have the same integrals with the weight `ρ ^ m` on the rescaled finite face,
for all measurable functions of the ray coordinates which vanish almost everywhere below `β`. -/
theorem integral_lowActual_rescale_eq (ho : 0 < outer) (hκ : 0 < κ) (hB : Continuous B)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x)) {β : ℝ} (hβ : 0 ≤ β)
    {ν : Bool → Measure (Carrier outer)} (hfin : ∀ i, IsFiniteMeasure (ν i))
    (hν : ∀ i, ∀ᵐ x ∂ν i, ‖x.val.2.2.1‖ = 1 ∧ ‖x.val.2.1‖ ≤ outer)
    (h : ∀ F : PS × Space → ℝ, AssembleTest F → tsupport F ⊆ measureTransportRegion ho β →
      measureTransportIntegral B 0 F (ν true) = measureTransportIntegral B 0 F (ν false))
    (w : C(Carrier outer, ℝ)) (m : ℕ) (hw : ∀ x, w x = vanishCloseGapMetricRatio L x ^ m) {f : Ray → ℝ}
    (hf : Measurable f) (hfβ : ∀ i, ∀ᵐ x ∂ν i, x ∈ graphJoinFiniteLogFace outer →
      f (graphJoinRayCoordinates (vanishCloseFrozenMagnitude L B) x.val) ≠ 0 →
        β < ‖measureTransportCovector B x.val‖) :
    ∫ y, f y ∂vanishCloseFiniteMeasure outer ((assembleFaceWeighted (ν true) w).map (vanishCloseRescale L B))
        (fun _ ↦ 1) =
      ∫ y, f y ∂vanishCloseFiniteMeasure outer ((assembleFaceWeighted (ν false) w).map (vanishCloseRescale L B))
        (fun _ ↦ 1) := by
  let O := measureTransportRegion ho β
  have hO : IsOpen O := isOpen_measureTransportRegion ho β
  let P (x : Carrier outer) : PS × Space := measureTransportPoint B x.val
  have hP : Measurable P := (measurable_measureTransportPoint hB).comp measurable_subtypeVal
  let M (i : Bool) : Measure (PS × Space) := ((ν i).restrict (graphJoinFiniteLogFace outer)).map P
  have hMf (i : Bool) : IsFiniteMeasure (M i) := by
    have := hfin i
    exact Measure.isFiniteMeasure_map _ _
  have hG := measurable_faceLift L m hf
  -- the integrals over the rescaled finite face
  have key (i : Bool) : ∫ y, f y ∂vanishCloseFiniteMeasure outer
      ((assembleFaceWeighted (ν i) w).map (vanishCloseRescale L B)) (fun _ ↦ 1) =
        ∫ z in O, faceLift L m f z ∂M i := by
    rw [integral_vanishCloseFiniteMeasure_rescale L hB (ν i) w
      (fun x ↦ (hw x).symm ▸ pow_nonneg (vanishCloseGapMetricRatio_pos L x).le m) hf.aestronglyMeasurable,
      ← integral_indicator hO.measurableSet, integral_map hP.aemeasurable
        (hG.indicator hO.measurableSet).aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_graphJoinFiniteLogFace, ae_restrict_of_ae (hν i),
      ae_restrict_of_ae (hfβ i)] with x hxf hx hxβ
    have hχ : graphSourceCutoff ho (lt_add_one outer) x.val.2.1 ≠ 0 := by
      rw [(graph_source_cutoff_spec ho (lt_add_one outer)).2.2.2.2 _ (mem_closedBall_zero_iff.mpr hx.2)]
      exact one_ne_zero
    rw [hw]
    by_cases hxO : β < ‖measureTransportCovector B x.val‖
    · have hmem : P x ∈ O := ⟨hxO, hχ⟩
      rw [indicator_of_mem hmem]
      exact (faceLift_point L hκ hell m f x hx.1 hxf (hβ.trans_lt hxO)).symm
    · have hmem : P x ∉ O := fun h ↦ hxO h.1
      rw [indicator_of_notMem hmem, not_not.mp fun h ↦ hxO (hxβ hxf h), mul_zero]
  -- the two measures coincide on the region
  have hM : (M true).restrict O = (M false).restrict O := by
    refine measure_restrict_eq_of_lowActual_tests hO fun F hF hFc hFs ↦ ?_
    have hFt : AssembleTest F := ⟨⟨hF, hFc⟩, fun x hx h ↦ by
      have h₁ : β < ‖x.1.2.2‖ := (hFs hx).1
      rw [h, norm_zero] at h₁
      exact h₁.not_ge hβ⟩
    have hi (i : Bool) : ∫ z, F z ∂M i = measureTransportIntegral B 0 F (ν i) := by
      rw [integral_map hP.aemeasurable hF.continuous.measurable.aestronglyMeasurable]
      unfold measureTransportIntegral measureTransportDensity
      simp only [pow_zero, div_one]
      rfl
    rw [hi, hi]
    exact h F hFt hFs
  rw [key, key, hM]

end NLW
