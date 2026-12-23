module

public import NLW.Acoustic.GraphJoinScaleRowLimitsFurtherNext
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Radial localization and frozen null arcs on the plateau face

The localization for step 3 of the proof of Proposition 8.1 (Section 8.10) uses here an open lower
edge in the compact magnitude coordinate. Smooth cutoffs give the ordered pairing limits for smooth
ambient symbols. A gap in the support gives vanishing cutoff flux. For the frozen graph, the
positive covector lifts lie in a common domain for the signed null-arc comparison.
-/

public section

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ContDiff Topology InnerProductSpace

namespace NLW

local notation "Carrier" r => weylPolynomialTestSet (r + 1) (closedBall (0 : Space) 1)
local notation "Ray" => TorusRayPhase Space

/-- Smooth exhaustion of the open radial range above `a`. -/
@[expose] def plateauRadianCutoff (a : ℝ) (j : ℕ) (r : ℝ) : ℝ :=
  Real.smoothTransition ((j : ℝ) * (r - a))

theorem contDiff_plateauRadianCutoff {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {ρ : V → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (a : ℝ) (j : ℕ) :
    ContDiff ℝ ∞ (fun x ↦ plateauRadianCutoff a j (ρ x)) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (hρ.sub contDiff_const))

private theorem tendsto_integral_plateauRadianCutoff
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {ρ Q : X → ℝ}
    (hρ : Measurable ρ) (hQ : Integrable Q μ) (a : ℝ) :
    Tendsto (fun j ↦ ∫ x, plateauRadianCutoff a j (ρ x) * Q x ∂μ) atTop
      (𝓝 (∫ x in {x | a < ρ x}, Q x ∂μ)) := by
  rw [← integral_indicator (measurableSet_lt measurable_const hρ)]
  apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖Q x‖)
  · intro j
    exact (Real.smoothTransition.continuous.measurable.comp
      (measurable_const.mul (hρ.sub measurable_const))).aestronglyMeasurable.mul
        hQ.aestronglyMeasurable
  · exact hQ.norm
  · intro j
    exact .of_forall fun x ↦ by
      rw [plateauRadianCutoff, norm_mul,
        Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  · exact .of_forall fun x ↦ by
      by_cases hx : a < ρ x
      · rw [indicator_of_mem (show x ∈ {x | a < ρ x} from hx)]
        obtain ⟨N, hN⟩ := exists_nat_ge (1 / (ρ x - a))
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop N] with j hj
        change Q x = Real.smoothTransition ((j : ℝ) * (ρ x - a)) * Q x
        rw [Real.smoothTransition.one_of_one_le
          ((div_le_iff₀ (sub_pos.mpr hx)).mp (hN.trans (Nat.cast_le.mpr hj))), one_mul]
      · rw [indicator_of_notMem (show x ∉ {x | a < ρ x} from hx)]
        apply tendsto_const_nhds.congr'
        refine Eventually.of_forall fun j ↦ ?_
        change (0 : ℝ) = Real.smoothTransition ((j : ℝ) * (ρ x - a)) * Q x
        rw [Real.smoothTransition.zero_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr
            (le_of_not_gt hx))), zero_mul]

/-- Section 8.10: the derivative of the smooth exhaustion pairs to zero once its transition lies
inside a common support gap. -/
theorem eventually_integral_plateauRadianCutoff_flux_eq_zero
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    {μ : Measure V} {ρ f : V → ℝ} {v : V → V} {a g : ℝ}
    (hρ : Continuous ρ) (hg : 0 < g)
    (hgap : ∀ᵐ x ∂μ, ρ x < a ∨ a + g < ρ x) :
    ∀ᶠ j : ℕ in atTop,
      (∫ x, f x * fderiv ℝ (fun y ↦ plateauRadianCutoff a j (ρ y)) x (v x) ∂μ) = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / g)
  filter_upwards [eventually_ge_atTop N] with j hj
  have hwidth : 1 ≤ (j : ℝ) * g := (div_le_iff₀ hg).mp (hN.trans (Nat.cast_le.mpr hj))
  calc
    _ = ∫ _ : V, (0 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hgap] with x hx
      have hd : fderiv ℝ (fun y ↦ plateauRadianCutoff a j (ρ y)) x = 0 := by
        rcases hx with hlo | hhi
        · have he : (fun y ↦ plateauRadianCutoff a j (ρ y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
            filter_upwards [(isOpen_lt hρ continuous_const).mem_nhds hlo] with y hy
            exact Real.smoothTransition.zero_of_nonpos
              (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hy.le))
          exact he.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
        · have he : (fun y ↦ plateauRadianCutoff a j (ρ y)) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
            filter_upwards [(isOpen_lt continuous_const hρ).mem_nhds hhi] with y hy
            have hgy : g ≤ ρ y - a := le_sub_iff_add_le.mpr (by
              simpa only [add_comm] using hy.le)
            exact Real.smoothTransition.one_of_one_le
              (hwidth.trans (mul_le_mul_of_nonneg_left hgy (Nat.cast_nonneg _)))
          exact he.fderiv_eq.trans (fderiv_const_apply (1 : ℝ))
      simp [hd]
    _ = 0 := integral_zero _ _

/-- Section 8.10: localize smooth signed radian symbols at the open lower edge. For each cutoff the
inner limit is the given signed pairing readback. The outer limit follows from domination by the
uncut symbols on the carrier. -/
theorem plateauRadian_signed_pairing_limits
    {outer : ℝ} {p m : Measure (Carrier outer)}
    {Bc : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ϱ : Space → ℝ}
    {phase : ℕ → ℝ → WeylPhaseAmbient} {H N : ℕ → ℝ → ℝ}
    {zP zM : ℕ → ℝ × Space → ℂ} {QP QM : WeylTestAmbient → ℝ}
    (hQP : ContDiff ℝ ∞ QP) (hQM : ContDiff ℝ ∞ QM)
    (hIP : Integrable (fun x : Carrier outer ↦ QP x) p)
    (hIM : Integrable (fun x : Carrier outer ↦ QM x) m)
    (hpairP : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ graphJoinEvaluatedRadianPairing Bc χ ϱ q
        (phase n) (H n) (N n) (zP n)) atTop (𝓝 (∫ x : Carrier outer, q x ∂p)))
    (hpairM : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ graphJoinEvaluatedRadianPairing Bc χ ϱ q
        (phase n) (H n) (N n) (zM n)) atTop (𝓝 (∫ x : Carrier outer, q x ∂m)))
    (a : ℝ) :
    let rad := fun x : WeylTestAmbient ↦ x.2.2.2.2
    let D : Set (Carrier outer) := {x | a < rad x}
    let qP := fun j x ↦ plateauRadianCutoff a j (rad x) * QP x
    let qM := fun j x ↦ plateauRadianCutoff a j (rad x) * QM x
    let L := fun j ↦ (∫ x : Carrier outer, qP j x ∂p) + (∫ x : Carrier outer, qM j x ∂m)
    (∀ j, Tendsto (fun n ↦
      graphJoinEvaluatedRadianPairing Bc χ ϱ (qP j) (phase n) (H n) (N n) (zP n) +
      graphJoinEvaluatedRadianPairing Bc χ ϱ (qM j) (phase n) (H n) (N n) (zM n))
      atTop (𝓝 (L j))) ∧
    Tendsto L atTop (𝓝 ((∫ x in D, QP x ∂p) + (∫ x in D, QM x ∂m))) := by
  intro rad D qP qM L
  have hr : ContDiff ℝ ∞ rad := contDiff_snd.snd.snd.snd
  refine ⟨fun j ↦ ?_, ?_⟩
  · have hcut := contDiff_plateauRadianCutoff hr a j
    exact (hpairP (hcut.mul hQP)).add (hpairM (hcut.mul hQM))
  · have hm : Measurable (fun x : Carrier outer ↦ rad x) :=
      hr.continuous.measurable.comp measurable_subtypeVal
    exact (tendsto_integral_plateauRadianCutoff hm hIP a).add
      (tendsto_integral_plateauRadianCutoff hm hIM a)

/-- Section 8.10: the frozen base determines the metric and drift used by the plateau tube. The ray
domain contains the restored covectors at every positive magnitude and supports uniform signed
physical null arcs. -/
theorem plateauRadian_frozen_null_arcs
    {F : ℝ × (TorusPhase × Space) → ℝ} {α L K ε δ R η outer a : ℝ}
    {Ω₀ Ω : ℝ × ℝ} {H d Gb : ℝ → ℝ} {gb : Space → ℝ}
    {P U : (ℝ × ℝ) × ℝ × Space → ℝ} {χ : Space → ℝ}
    (hF : ContDiff ℝ ((2 : ℕ∞ω) + 1) F)
    (hF₀ : ContDiff ℝ ∞ (fun w : TorusPhase × Space ↦ F (0, w)))
    (hχ : ContDiff ℝ ∞ χ) (hη : 0 < η) (hR : outer + 1 < R)
    (hχone : ∀ x ∈ ball (0 : Space) R, χ x = 1) :
    let base := graphTrialFrozenBase α L K ε Ω₀ H d Gb gb P U
    let slice := fun θ ↦ graphTrialBallSlowSlice (ε⁻¹ • Ω₀) θ base
    let b := fun z : ℝ × (TorusPhase × Space) ↦
      graphHighJetMetric (η ^ 2) χ (graphHighPhaseJet F δ Ω z) z.2.2
    let B := fun z : ℝ × (TorusPhase × Space) ↦
      graphHighJetDrift (η ^ 2) χ (graphHighPhaseJet F δ Ω z) z.2.2
    let S : Set Ray := {q | q.1 ∈ torusPhaseSet ∧ q.2.1 ∈ ball (0 : Space) R ∧ q.2.2 ≠ 0}
    let K₀ : Set (ResolvedRayPhase Space) := torusPhaseSet ×ˢ
      (closedBall (0 : Space) (outer + 1) ×ˢ (Icc a 1 ×ˢ sphere (0 : Space) 1))
    (∀ p ∈ torusPhaseSet, ∃ θ, ∀ z : ℝ × Space,
      F (0, graphSignedTorusOrbit Ω p z.1, z.2) = slice θ z) →
    (∀ θ x, x ∈ ball (0 : Space) R →
      (let g := gradient (fun y ↦ base (θ, y)) x
       ‖g‖ + η ≤ 1 - ⟪g, x⟫_ℝ) ∧ 1 / 2 ≤ phaseGraphSlope 1 (slice θ) (0, x)) →
    (∀ q ∈ K₀, 0 < ⟪b (0, q.1, q.2.1) q.2.2.2, q.2.2.2⟫_ℝ) →
    (∀ q ∈ K₀, ∀ l > 0, resolvedRayBlowDown
      (highRayWithMagnitude (graphJoinLimitMagnitude b 0) q l) ∈ S) ∧
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
      ∀ (y : ℝ → Ray) (s t σ : ℝ), s ≠ t →
        (σ = 1 ∨ σ = -1) → MapsTo y (uIcc s t) S →
        AbsolutelyContinuousOnInterval y s t →
        (∀ᵐ u ∂volume.restrict (uIcc s t),
          HasDerivAt y (torusRayVelocity (graphJoinLimitMagnitude b 0)
            (graphJoinLimitMomentum B 0) Ω δ (y u) σ) u) →
        Nonempty (HighPhysicalNullArc (fun u ↦ graphJoinLimitMagnitude b 0 (y u))
          s t σ δ c₀ C₀) := by
  intro base slice b B S K₀ hLift hgeom hpos
  refine ⟨?_, ?_⟩
  · intro q hq l hl
    have hnorm : ‖q.2.2.2‖ = 1 := mem_sphere_zero_iff_norm.mp hq.2.2.2
    have hdir : q.2.2.2 ≠ 0 := by
      intro he
      rw [he, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hk : 0 < graphJoinLimitMagnitude b 0 (resolvedRayUnit q) :=
      Real.sqrt_pos.2 (hpos q hq)
    change q.1 ∈ torusPhaseSet ∧ q.2.1 ∈ ball (0 : Space) R ∧
      (l / graphJoinLimitMagnitude b 0 (resolvedRayUnit q)) • q.2.2.2 ≠ 0
    exact ⟨hq.1, mem_ball.mpr ((mem_closedBall.mp hq.2.1).trans_lt hR),
      smul_ne_zero (div_pos hl hk).ne' hdir⟩
  · exact graphTrialFrozenBase_high_signed_null_arc
      (α := α) (L := L) (K := K) (ε := ε) (Ω₀ := Ω₀) (Ω := Ω)
      (δ := δ) (H := H) (d := d) (Gb := Gb) (gb := gb) (P := P) (U := U)
      (S := S) hF hF₀ hχ hη hχone (fun _ hz ↦ hz) hLift hgeom

end NLW
