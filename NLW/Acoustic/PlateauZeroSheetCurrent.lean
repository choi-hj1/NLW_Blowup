module

public import NLW.Acoustic.PlateauPhysicalZeroSheets
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic.Ring

/-! # Localized currents on the plateau zero sheets

The direction is kept at zero magnitude, as in step 1 of the proof of Proposition 8.1. On the
two-face support of the actual sign measures, a cutoff in the finite-scale coordinate isolates the
zero sheets. Its derivative along the compact carrier field vanishes everywhere.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Ray" => ResolvedRayPhase Space
local notation "Carrier" r => weylPolynomialTestSet (r + 1) (closedBall (0 : Space) 1)

/-- The finite-scale cutoff vanishes at the infinite-frequency face for
every cutoff index. -/
@[expose] def plateauZeroSheetScaleCutoff (J : ℕ) (x : WeylTestAmbient) : ℝ :=
  (1 - x.2.2.2.1) ^ (J + 1)

theorem contDiff_plateauZeroSheetScaleCutoff (J : ℕ) :
    ContDiff ℝ ∞ (plateauZeroSheetScaleCutoff J) :=
  (contDiff_const.sub contDiff_snd.snd.snd.fst).pow (J + 1)

section Generator

variable {P : Type*}
  {b : P × (TorusPhase × Space) → Space →L[ℝ] Space}
  {B : P × (TorusPhase × Space) → Space}

/-- The finite-scale cutoff contributes zero derivative along the carrier
field at every point. -/
theorem fderiv_plateauZeroSheetScaleCutoff_carrierTransport
    (z : P) (Ω : ℝ × ℝ) (δ v : ℝ) (J : ℕ) (x : WeylTestAmbient) :
    fderiv ℝ (plateauZeroSheetScaleCutoff J) x
      (graphJoinCarrierTransport b B z Ω δ x v) = 0 := by
  let L : WeylTestAmbient →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ Space (ℝ × ℝ)).comp
        ((ContinuousLinearMap.snd ℝ Space (Space × (ℝ × ℝ))).comp
          (ContinuousLinearMap.snd ℝ WeylPhaseAmbient (Space × Space × (ℝ × ℝ)))))
  let A : ℝ → ℝ := fun u ↦ (1 - u) ^ (J + 1)
  have hA : ContDiff ℝ ∞ A := (contDiff_const.sub contDiff_id).pow (J + 1)
  have hW : L (graphJoinCarrierTransport b B z Ω δ x v) = 0 :=
    graphJoinCarrierTransport_scale_eq_zero (b := b) (B := B) z Ω δ x v
  change fderiv ℝ (A ∘ L) x (graphJoinCarrierTransport b B z Ω δ x v) = 0
  rw [fderiv_comp x ((hA.differentiable (by simp)) (L x)) L.differentiableAt,
    ContinuousLinearMap.fderiv]
  change fderiv ℝ A (L x) (L (graphJoinCarrierTransport b B z Ω δ x v)) = 0
  rw [hW, map_zero]

/-- Section 8.8, Lemma 8.11. Localizing the chart test multiplies its full compact generator by the
cutoff. -/
theorem graphJoin_zeroSheetScaleCutoff_generator
    (z : P) (Ω : ℝ × ℝ) (δ c v : ℝ) (J : ℕ) (x : WeylTestAmbient)
    {f : Ray → ℝ} (hf : DifferentiableAt ℝ f (graphJoinCarrierChart x)) :
    let k := graphJoinLimitMagnitude b z
    let m := graphJoinLimitMomentum B z
    let q := graphJoinCarrierChart x
    let a := (2 * c + resolvedRayError k m Ω q) * v
    let Q := plateauZeroSheetScaleCutoff J * graphJoinLogChartProbe f
    fderiv ℝ Q x (graphJoinCarrierTransport b B z Ω δ x v) + a * Q x =
      plateauZeroSheetScaleCutoff J x *
        (fderiv ℝ f q (highCompactRayVelocity k m Ω δ q v) + a * f q) := by
  intro k m q a Q
  have hQ : DifferentiableAt ℝ (graphJoinLogChartProbe f) x := by
    rw [graphJoinLogChartProbe_eq_comp]
    exact hf.comp x graphJoinCarrierChart.differentiableAt
  change fderiv ℝ (plateauZeroSheetScaleCutoff J * graphJoinLogChartProbe f) x
      (graphJoinCarrierTransport b B z Ω δ x v) + a * Q x = _
  rw [fderiv_mul ((contDiff_plateauZeroSheetScaleCutoff J).differentiable (by simp) x) hQ]
  change plateauZeroSheetScaleCutoff J x *
        fderiv ℝ (graphJoinLogChartProbe f) x (graphJoinCarrierTransport b B z Ω δ x v) +
      f q * fderiv ℝ (plateauZeroSheetScaleCutoff J) x
        (graphJoinCarrierTransport b B z Ω δ x v) +
      a * (plateauZeroSheetScaleCutoff J x * f q) = _
  rw [fderiv_plateauZeroSheetScaleCutoff_carrierTransport z Ω δ v J x,
    fderiv_graphJoinLogChartProbe_carrierTransport z Ω δ v hf]
  ring

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- Section 8.8, Lemma 8.11. The localized compact generator converges in integral to the resolved
generator on each actual signed zero sheet. The other face contributes zero for every index. -/
theorem tendsto_zeroMagnitudeSheet_localized_generator
    (z : P) (Ω : ℝ × ℝ) (w : ℝ) (s : Bool)
    {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) :
    let K := graphJoinZeroMagnitudeStates outer
    let k := graphJoinLimitMagnitude b z
    let m := graphJoinLimitMomentum B z
    let v := if s then w else -w
    let G := fun q : Ray ↦ fderiv ℝ f q (resolvedRayVelocity k m Ω δ q v) +
      ((2 * S.cStar + resolvedRayError k m Ω q) * v) * f q
    let μ := if s then S.μPlus else S.μMinus
    ContinuousOn G K →
    Tendsto (fun J ↦ ∫ x : ↥(Carrier outer),
      let Q := plateauZeroSheetScaleCutoff J * graphJoinLogChartProbe f
      let r := graphJoinCarrierChart x.val
      fderiv ℝ Q x.val (graphJoinCarrierTransport b B z Ω δ x.val v) +
        ((2 * S.cStar + resolvedRayError k m Ω r) * v) * Q x.val ∂μ)
      atTop (𝓝 (∫ q, G q ∂S.zeroMagnitudeSheetMeasure s)) := by
  classical
  intro K k m v G μ hG
  let instPlateauZeroSheetCurrentFinite : IsFiniteMeasure μ := by
    cases s
    · exact S.isFiniteMeasure_minus
    · exact S.isFiniteMeasure_plus
  let e := fun x : ↥(Carrier outer) ↦ graphJoinCarrierChart x.val
  have he : Measurable e :=
    graphJoinCarrierChart.continuous.measurable.comp measurable_subtypeVal
  have hface : ∀ᵐ x ∂μ, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1 := by
    obtain ⟨hP, hM⟩ := ae_add_measure_iff.mp S.ae_faces_sign
    cases s
    · exact hM
    · exact hP
  have hdir : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1 := by
    obtain ⟨hP, hM⟩ := ae_add_measure_iff.mp S.ae_unit_direction_sign
    cases s
    · exact hM
    · exact hP
  let G₀ : C(K, ℝ) := ⟨fun r ↦ G r, hG.domRestrict⟩
  obtain ⟨H, hH⟩ := ContinuousMap.exists_restrict_eq
    (isCompact_graphJoinZeroMagnitudeStates outer).isClosed G₀
  have hHG (r : Ray) (hr : r ∈ K) : H r = G r :=
    congrArg (fun U : C(K, ℝ) ↦ U ⟨r, hr⟩) hH
  have hstate (x : ↥(Carrier outer)) (hl : x.val.2.2.2.2 = 0)
      (hd : ‖x.val.2.2.1‖ = 1) : e x ∈ K := by
    change graphJoinCarrierChart x.val ∈ graphJoinZeroMagnitudeStates outer
    rw [graphJoinCarrierChart_apply]
    exact ⟨graph_join_carrier_chart_phase_mem x, x.property.2.1,
      mem_singleton_iff.mpr hl, mem_sphere_zero_iff_norm.mpr hd⟩
  have hcompact : IsCompact (Carrier outer) :=
    isCompact_weylPolynomialTestSet (outer + 1) (isCompact_closedBall (0 : Space) 1)
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn
    (H.continuous.comp graphJoinCarrierChart.continuous).continuousOn
  let U (J : ℕ) (x : ↥(Carrier outer)) := plateauZeroSheetScaleCutoff J x.val * H (e x)
  have hbox (x : ↥(Carrier outer)) :
      0 ≤ 1 - x.val.2.2.2.1 ∧ 1 - x.val.2.2.2.1 ≤ 1 :=
    ⟨sub_nonneg.mpr x.property.2.2.2.1.2, sub_le_self _ x.property.2.2.2.1.1⟩
  have hlim : Tendsto (fun J ↦ ∫ x, U J x ∂μ) atTop
      (𝓝 (∫ x, (graphJoinZeroMagnitudeFace outer).indicator (fun y ↦ H (e y)) x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    · intro J
      have hcut : Measurable
          (fun x : ↥(Carrier outer) ↦ plateauZeroSheetScaleCutoff J x.val) :=
        (contDiff_plateauZeroSheetScaleCutoff J).continuous.measurable.comp measurable_subtypeVal
      exact (hcut.mul (H.continuous.measurable.comp he)).aestronglyMeasurable
    · exact integrable_const M
    · intro J
      apply Eventually.of_forall
      intro x
      change ‖(1 - x.val.2.2.2.1) ^ (J + 1) * H (e x)‖ ≤ M
      rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (hbox x).1 _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (hbox x).1 (hbox x).2)).trans
        (hM x.val x.property)
    · filter_upwards [hface] with x hx
      by_cases hz : x ∈ graphJoinZeroMagnitudeFace outer
      · rw [indicator_of_mem hz]
        simpa only [U, plateauZeroSheetScaleCutoff, hz.2, sub_zero, one_pow, one_mul] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ H (e x)) atTop (𝓝 (H (e x))))
      · have hu : 0 < x.val.2.2.2.1 := by
          apply lt_of_le_of_ne x.property.2.2.2.1.1
          intro h
          rcases hx with hl | h₁
          · exact hz ⟨hl, h.symm⟩
          · exact zero_ne_one (h.trans h₁)
        have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (hbox x).1
          (sub_lt_self 1 hu)).comp (tendsto_add_atTop_nat 1)
        rw [indicator_of_notMem hz]
        simpa only [U, plateauZeroSheetScaleCutoff, Function.comp_apply, zero_mul] using
          hp.mul (tendsto_const_nhds :
            Tendsto (fun _ : ℕ ↦ H (e x)) atTop (𝓝 (H (e x))))
  have htarget :
      (∫ x, (graphJoinZeroMagnitudeFace outer).indicator (fun y ↦ H (e y)) x ∂μ) =
        ∫ q, G q ∂S.zeroMagnitudeSheetMeasure s := by
    rw [integral_indicator (measurableSet_graphJoinZeroMagnitudeFace outer)]
    calc
      _ = ∫ q, H q ∂S.zeroMagnitudeSheetMeasure s :=
        (integral_map he.aemeasurable H.continuous.aestronglyMeasurable).symm
      _ = _ := integral_congr_ae
        ((S.ae_mem_zeroMagnitudeSheetMeasure s).mono fun q hq ↦ hHG q hq)
  rw [htarget] at hlim
  apply hlim.congr
  intro J
  apply integral_congr_ae
  filter_upwards [hface, hdir] with x hx hd
  let Q := plateauZeroSheetScaleCutoff J * graphJoinLogChartProbe f
  change U J x =
    fderiv ℝ Q x.val (graphJoinCarrierTransport b B z Ω δ x.val v) +
      ((2 * S.cStar + resolvedRayError k m Ω (e x)) * v) * Q x.val
  have hgen := graphJoin_zeroSheetScaleCutoff_generator (b := b) (B := B)
    z Ω δ S.cStar v J x.val ((hf.differentiable (by simp)) (e x))
  rw [hgen]
  rcases hx with hl | hu
  · have hr : (e x).2.2.1 = 0 := by
      change (graphJoinCarrierChart x.val).2.2.1 = 0
      rw [graphJoinCarrierChart_apply]
      exact hl
    change U J x = plateauZeroSheetScaleCutoff J x.val *
      (fderiv ℝ f (e x) (highCompactRayVelocity k m Ω δ (e x) v) +
        ((2 * S.cStar + resolvedRayError k m Ω (e x)) * v) * f (e x))
    rw [high_compact_rayVelocity_eq_resolved_at_zero k m Ω δ v hr]
    exact congrArg (fun t : ℝ ↦ plateauZeroSheetScaleCutoff J x.val * t)
      (hHG (e x) (hstate x hl hd))
  · have hcut : plateauZeroSheetScaleCutoff J x.val = 0 := by
      rw [plateauZeroSheetScaleCutoff, hu, sub_self, zero_pow (Nat.succ_ne_zero J)]
    simp only [U, hcut, zero_mul]

end GraphJoinFailureSequence

end Generator

/-- Section 7.5, pointwise Cartesian velocity cone at a fixed state. A bound on the normalized
inverse metric and a bound on the drift give the Cartesian velocity cone for every control of
modulus at most `C`. -/
theorem zeroMagnitude_spatial_velocity_cone_of_metric_drift
    {b : TorusPhase × Space → Space →L[ℝ] Space} {B : TorusPhase × Space → Space}
    {q : Ray} (Ω : ℝ × ℝ) (δ : ℝ) {C v₀ v : ℝ}
    (hb : DifferentiableAt ℝ b (q.1, q.2.1))
    (hB : DifferentiableAt ℝ B (q.1, q.2.1))
    (hsym : ∀ u t, ⟪b (q.1, q.2.1) u, t⟫_ℝ = ⟪u, b (q.1, q.2.1) t⟫_ℝ)
    (hpos : 0 < ⟪b (q.1, q.2.1) q.2.2.2, q.2.2.2⟫_ℝ)
    (hmetric : ‖(graphHamiltonianK b (resolvedRayUnit q))⁻¹ •
      b (q.1, q.2.1) q.2.2.2 - v₀ • q.2.2.2‖ ≤ v₀ / 8)
    (hdrift : C * ‖B (q.1, q.2.1)‖ ≤ v₀ / 8) (hv : |v| ≤ C) :
    ‖(resolvedRayVelocity (graphHamiltonianK b) (graphHamiltonianM B) Ω δ q v).2.1 -
      v₀ • q.2.2.2‖ ≤ (1 / 4 : ℝ) * v₀ := by
  rw [resolved_rayVelocity_apply, resolved_raySplit_apply, torusRayVelocity_apply]
  change ‖torusRayFiberGrad (graphHamiltonianK b) (resolvedRayUnit q) -
    v • torusRayFiberGrad (graphHamiltonianM B) (resolvedRayUnit q) -
    v₀ • q.2.2.2‖ ≤ _
  rw [torus_ray_fiberGrad_graph_hamiltonianK (q := resolvedRayUnit q) hb hsym hpos,
    torus_ray_fiberGrad_graph_hamiltonianM (q := resolvedRayUnit q) hB, sub_right_comm]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ v₀ / 8 + v₀ / 8 :=
      add_le_add hmetric ((mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans hdrift)
    _ = (1 / 4 : ℝ) * v₀ := by ring

end NLW
