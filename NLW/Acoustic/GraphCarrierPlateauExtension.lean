module

public import NLW.Acoustic.GraphCarrierPairingAssembly
public import NLW.Acoustic.GraphJoinUniformEndpoint
import all NLW.Scalar.LevelPhysicalTests
import all NLW.Acoustic.GraphCarrierPairingAssembly

/-! # Spatial plateaus for the realized level adjoint

The endpoint support radius and the kernel radius are not coefficient cutoff
radii. Keeping them fixed, we transfer the carrier pairing to the physical
level operator with an enlarged coefficient plateau.

As in `GraphJoinSuppliedEndpoint`, the endpoint tests before kernel application have
the radius `Rcoeff = r - (r - 1) / 8`, and the kernel radius is `rKernel = (r - 1) / 160`.
The `outer` test radius is the coercivity radius `1 + 9 * (r - 1) / 10`.
The radius arguments of `B`, `d`, and `W` and of the matching metric bound are
`1 + 15 * (r - 1) / 16` instead of `Rcoeff`. The same `d` occurs in the basic
inequality and in the kernels and the metric of the gap hypotheses.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace

namespace NLW

noncomputable section

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "E₀" => WithLp 2 ST
local notation "chart" => graphTrialProductChart.symm
local notation "cart" => (graphTrialProductChart ∘ (@WithLp.ofLp 2 ST))
local notation "liftST" => (ContinuousLinearEquiv.symm (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space))

/-- On the late tail, an extended scalar coefficient agrees with the graph exactly
where the bump is one or where the graph already has the exterior value. -/
theorem graphCoefficientTimeExtend_adjointExtend_eq_iff {t₀ η s r c : ℝ}
    (hη : 0 < η) (hs : 0 < s) (hsr : s < r) (f : ST → ℝ) {z : ST}
    (hz : t₀ + 2 * η ≤ z.1) :
    graphCoefficientTimeExtend t₀ η (graphAdjointExtend t₀ (graphSourceCutoff hs hsr) c f) z = f z ↔
      graphSourceCutoff hs hsr z.2 = 1 ∨ f z = c := by
  have ht : t₀ < z.1 := by linarith only [hη, hz]
  rw [graph_coefficient_time_extend_eq hη _ hz]
  simp only [graphAdjointExtend, graphSourceExtend, ite_eq_left ht]
  have he : (graphSourceCutoff hs hsr z.2 - 1) * (f z - c) =
      (c + graphSourceCutoff hs hsr z.2 * (f z - c)) - f z := by ring
  rw [← sub_eq_zero (a := c + _), ← he, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The extensions with the plateau radius `Rcoeff` have no guaranteed coefficient agreement in the
annulus: there, equality holds exactly for entries already equal to the exterior
values. The rapid oscillator is unchanged, so only its slow remainder is tested. -/
theorem RegularGraphTrial.join_old_coefficients_eq_iff {h δ t₀ : ℝ}
    (graph : RegularGraphTrial h δ t₀) (p : ℕ) {η : ℝ} (hη : 0 < η)
    {z : ST} (hz : t₀ + 2 * η ≤ z.1) :
    let hs := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
    let hsr := graph.joinCoefficientRadius_lt
    let H := sourceScheduleScale h δ
    let P₀ := fun a ↦ graph.P (1 / (δ * H a))
    (∀ i, graphGlobalDrift t₀ η hs hsr graph.ψ z i = graphTrialDrift graph.ψ i z ↔
      graphSourceCutoff hs hsr z.2 = 1 ∨ graphTrialDrift graph.ψ i z = 0) ∧
    (∀ i j, graphGlobalMatrix t₀ η hs hsr graph.ψ i j z = graphTrialSpatialMatrix graph.ψ i j z ↔
      graphSourceCutoff hs hsr z.2 = 1 ∨
        graphTrialSpatialMatrix graph.ψ i j z = (if i = j then 1 else 0)) ∧
    (graphGlobalPotential t₀ η hs hsr p graph.ψ graph.V H P₀ z =
      graphTrialPotential p graph.ψ graph.V H P₀ z ↔
      graphSourceCutoff hs hsr z.2 = 1 ∨ graphTrialPotential p graph.ψ graph.V H P₀ z = 0) := by
  intro hs hsr H P₀
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, ?_⟩
  · rw [graph_global_drift_apply]
    exact graphCoefficientTimeExtend_adjointExtend_eq_iff hη hs hsr _ hz
  · exact graphCoefficientTimeExtend_adjointExtend_eq_iff hη hs hsr _ hz
  · exact graphCoefficientTimeExtend_adjointExtend_eq_iff hη hs hsr _ hz

private theorem carrier_chart_eq : chart = levelPhysicalCoordinates := by
  unfold graphTrialProductChart levelPhysicalCoordinates
  rfl

/-- Passing to Cartesian complex-valued tests preserves smoothness and compact
support, with support contained in the chart preimage of the original domain. -/
theorem levelCoordinateTest_regular_of_compactTest {U : Set ST} (v : weightedLevelCompactTests U) :
    ContDiff ℝ ∞ (levelCoordinateTest v) ∧ HasCompactSupport (levelCoordinateTest v) ∧
      tsupport (levelCoordinateTest v) ⊆ chart ⁻¹' U := by
  refine ⟨Complex.ofRealCLM.contDiff.comp (v.property.1.comp levelPhysicalCoordinates.contDiff), ?_, ?_⟩
  · apply (v.property.2.1.image levelPhysicalCoordinates.symm.continuous).of_isClosed_subset
      (isClosed_tsupport _)
    intro x hx
    exact ⟨levelPhysicalCoordinates x, levelCoordinateTest_tsupport_subset_preimage _ hx,
      levelPhysicalCoordinates.symm_apply_apply x⟩
  · rw [carrier_chart_eq]
    exact (levelCoordinateTest_tsupport_subset_preimage _).trans (preimage_mono v.property.2.2)

private theorem coordinate_physical_operator {u : ST → ℝ} (hu : ContDiff ℝ ∞ u)
    {B : Fin 3 → ST → ℝ} {d : Fin 3 → Fin 3 → ST → ℝ} (V : ST → ℝ)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hd : ∀ i j, ContDiff ℝ ∞ (d i j)) (c : ℝ) :
    scalarShiftedOperator (fun i ↦ B i ∘ levelPhysicalCoordinates)
      (fun i j ↦ d i j ∘ levelPhysicalCoordinates) (V ∘ levelPhysicalCoordinates) c
      (levelCoordinateTest u) = levelCoordinateTest (physicalLevelOperator B d V c u) := by
  have hw (v : ST → ℝ) : physicalLevelWeightedTest (fun _ ↦ 0) v = v := by
    funext z
    simp only [physicalLevelWeightedTest, neg_zero, Real.exp_zero, one_mul]
  simpa only [hw, deriv_const, add_zero, scalarTimeShiftedOperator_const] using
    (scalarTimeShiftedOperator_weightedLevelCoordinateTest (V := V)
      hB hd (contDiff_const (c := (0 : ℝ))) hu c)

/-- (6.17) does not change the adjoint on the tests: on covered tests the endpoint level operator is
exactly the Cartesian carrier adjoint. The plateau radius `q` is independent of the spatial radii
used to localize the test. -/
theorem RegularGraphTrial.level_operator_eq_carrier_on_plateau {h δ t₀ : ℝ}
    (graph : RegularGraphTrial h δ t₀) (p : ℕ) {η a s q : ℝ} (hη : 0 < η)
    (ha : t₀ + 2 * η ≤ a) (hδ : δ ≠ 0) (hs : 0 < s) (hsq : s ≤ q)
    (hq : 0 < q) (hqr : q < graph.r) (c : ℝ)
    (v : weightedLevelCompactTests (Ioi a ×ˢ ball (0 : Space) s)) :
    let H := sourceScheduleScale h δ
    let P₀ := fun a ↦ graph.P (1 / (δ * H a))
    let B := fun i z ↦ graphGlobalDrift t₀ η hq hqr graph.ψ z i
    let d := graphGlobalMatrix t₀ η hq hqr graph.ψ
    let W := graphGlobalPotential t₀ η hq hqr p graph.ψ graph.V H P₀
    let V := graphJoinPhysicalPotential h δ W (fun θ ↦ (p : ℝ) * graph.P θ ^ (p - 1))
    graphBasicPhysicalOperator t₀ hs (hsq.trans_lt hqr) p graph.ψ graph.V (acousticScale h δ)
      (graph.P ∘ acousticFastPhase h δ) c (levelCoordinateTest v) =
      levelCoordinateTest (physicalLevelOperator B d V c v) := by
  intro H P₀ B d W V
  let Ω := Ioi a ×ˢ ball (0 : Space) s
  have ht : t₀ ≤ a := by linarith only [hη, ha]
  have hv := (levelCoordinateTest_regular_of_compactTest v).2.2
  have hΩ : Ω ⊆ Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) q :=
    prod_mono (Ioi_subset_Ioi ha) (ball_subset_ball hsq)
  have he := carrier_chart_eq
  have hθ : graph.P ∘ acousticFastPhase h δ = P₀ := by
    funext a
    simp only [P₀, H, Function.comp_apply, acousticFastPhase, ite_eq_right hδ, sourceScheduleScale,
      neg_mul, Real.exp_neg, ← div_eq_mul_inv]
    rw [← mul_div_assoc, one_div_div]
  have hscale : acousticScale h δ = H := rfl
  rw [hθ, hscale, graphBasicPhysicalOperator_eq_graphTrialComplexAdjoint _ _ _ _ _ _ _ _
    (hv.trans (preimage_mono (prod_mono_left (Ioi_subset_Ioi ht))))]
  obtain ⟨hB, hd, hW⟩ :=
    graph_global_coefficients_eqOn_inner (t₀ := t₀) hη hq hqr p graph.ψ graph.V H P₀
  obtain ⟨hBs, hds⟩ := contDiff_graph_global_metric hη hq hqr graph.phase_smooth
    (fun _ hz ↦ graph.slope_pos hz) (fun z hz ↦
      (pow_pos graph.gap_pos 2).trans_le
        (sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap z hz)))
  have hBc (i : Fin 3) : ContDiff ℝ ∞ (B i) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp hBs
  rw [← coordinate_physical_operator v.property.1 V hBc hds c]
  have hpot (z : ST) (hz : z ∈ Ω) : V z = graphTrialOscillatorPotential p H P₀ z +
      graphTrialPotential p graph.ψ graph.V H P₀ z := by
    rw [show V z = (H z.1)⁻¹ ^ 2 * ((p : ℝ) * P₀ z.1 ^ (p - 1)) + W z from rfl,
      show W z = graphTrialPotential p graph.ψ graph.V H P₀ z from hW (hΩ hz),
      graphTrialOscillatorPotential, div_eq_mul_inv, inv_pow,
      mul_comm ((H z.1 ^ 2)⁻¹)]
  rw [← he]
  have hi := (scalar_adjoint_images_eq_of_eqOn_tsupport
    (U := chart ⁻¹' Ω)
    (B := fun i ↦ B i ∘ chart) (B' := fun i ↦ graphTrialDrift graph.ψ i ∘ chart)
    (b := fun i j ↦ d i j ∘ chart) (b' := fun i j ↦ graphTrialSpatialMatrix graph.ψ i j ∘ chart)
    (V := V ∘ chart) (V' := fun x ↦ graphTrialOscillatorPotential p H P₀ (chart x) +
      graphTrialPotential p graph.ψ graph.V H P₀ (chart x))
    ((isOpen_Ioi.prod isOpen_ball).preimage graphTrialProductChart.symm.continuous) hv c
    (fun i _ hx ↦ hB i (hΩ hx)) (fun i j _ hx ↦ hd i j (hΩ hx))
    (fun _ hx ↦ hpot _ hx)).2
  rw [hi]
  have hu : (levelCoordinateTest v ∘ graphTrialProductChart) ∘ chart = levelCoordinateTest v := by
    funext x
    exact congrArg (levelCoordinateTest v) (graphTrialProductChart.apply_symm_apply x)
  funext x
  simp only [graphTrialComplexAdjoint, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply, hu]

/-- Section 9.2: the domains of the tests, for a fixed endpoint ball and a fixed kernel radius. For
`enlarged = false` the tests are supported in the open ball of radius `Rcoeff`, where the cutoff is
one; for `enlarged = true` all tests on the closed kernel enlargement of this ball are covered.
-/
theorem RegularGraphTrial.join_level_test_domains {h δ t₀ : ℝ}
    (graph : RegularGraphTrial h δ t₀) (enlarged : Bool) (a : ℝ) :
    let s := if enlarged then graph.joinCoercivityRadius else graph.joinCoefficientRadius
    let q := if enlarged then graph.joinAgreementRadius else graph.joinCoefficientRadius
    let U := Ioi a ×ˢ (if enlarged then
      closedBall (0 : Space) (graph.joinCoefficientRadius + graph.joinGeometry.r)
      else ball (0 : Space) graph.joinCoefficientRadius)
    0 < s ∧ s ≤ q ∧ q < graph.r ∧ U ⊆ Ioi a ×ˢ ball (0 : Space) s := by
  have hpos := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
  have hg := graph.join_enlarged_radii
  have hs := (hpos.trans_le (le_add_of_nonneg_right graph.joinGeometry.r_pos.le)).trans hg.1
  cases enlarged
  · exact ⟨hpos, le_rfl, graph.joinCoefficientRadius_lt, Subset.rfl⟩
  · exact ⟨hs, hg.2.1.le, hg.2.2, prod_mono_right (closedBall_subset_ball hg.1)⟩

/-- The physical level operator with the enlarged extension is the carrier
adjoint on every test of the original kernel-enlarged endpoint. -/
theorem RegularGraphTrial.join_enlarged_level_operator_eq_carrier {h δ t₀ : ℝ}
    (graph : RegularGraphTrial h δ t₀) (p : ℕ) {η a : ℝ} (hη : 0 < η)
    (ha : t₀ + 2 * η ≤ a) (hδ : δ ≠ 0) (c : ℝ)
    (v : weightedLevelCompactTests (Ioi a ×ˢ closedBall (0 : Space)
      (graph.joinCoefficientRadius + graph.joinGeometry.r))) :
    let hrad := (graph.join_level_test_domains true a).1
    let hrad' := graph.join_enlarged_radii.2.1.trans graph.join_enlarged_radii.2.2
    graphBasicPhysicalOperator t₀ hrad hrad' p graph.ψ graph.V (acousticScale h δ)
      (graph.P ∘ acousticFastPhase h δ) c (levelCoordinateTest v) =
    levelCoordinateTest (physicalLevelOperator (fun i z ↦ graph.joinEnlargedDrift η z i)
      (graph.joinEnlargedMatrix η) (graph.joinEnlargedPotential p η) c v) := by
  intro hrad hrad'
  have hs := (levelCoordinateTest_regular_of_compactTest v).2.2
  rw [graph.join_enlarged_carrier_adjoint_eq p hη ha hδ c hs, carrier_chart_eq]
  exact coordinate_physical_operator v.property.1 _
    (fun i ↦ (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp
      (graph.join_enlarged_metric_smooth hη).1) (graph.join_enlarged_metric_smooth hη).2 c

section Realized

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space

/-- Section 9.2: the metric bounds used to schedule the gap intervals are available for the new
extension, uniformly over the realized trial scales. -/
theorem exists_graph_join_realized_enlarged_metric_bounds
    {p : ℕ} (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    {base : Slow → ℝ} {L₁ L₂ δ a₀ r R ε w M₀ t₀ h₀ b μ η : ℝ}
    {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hη : 0 < η) (hr : 1 < r) (hw : 0 < w) (hε : 0 < ε)
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M₀ P g corr wave
      t₀ h₀ b μ) :
    let L := graphTrialBallGraphChart eG
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((z.1 • rate, acousticScale h δ z.1), z)
    let q := 1 + 15 * (r - 1) / 16
    let hq : 0 < q := by dsimp only [q]; linarith only [hr]
    let hqr : q < r := by dsimp only [q]; linarith only [hr]
    let d := fun h ↦ graphGlobalMatrix t₀ η hq hqr (ψ h)
    ∃ c Mmetric, 0 < c ∧ 1 ≤ Mmetric ∧ 1 ≤ Mmetric * Real.sqrt c ∧
      ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ (z : ST) (ξ : Space),
        c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, d h i j z * ξ i * ξ j ∧
        ∑ i, ∑ j, d h i j z * ξ i * ξ j ≤ Mmetric ^ 2 * ‖ξ‖ ^ 2 := by
  intro L Bext Fext ψ q hq hqr d
  rcases hData with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, hG103, hG103bd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrealize⟩
  obtain ⟨c, _, Mmetric, _, hc, hMmetric, hcM, _, _, hmetric⟩ :=
    exists_graph_join_uniform_ramp_constants rate L hη hq hqr (half_pos hw) (half_pos hε)
      (graphTrialDensityRate p δ) (fun h hh ↦ (hrealize h hh).2.1) hG103 hG103bd (fun h hh ↦ by
        obtain ⟨_, _, graph, hrad, hgap, hmin, _, _, _, _, hψ, _⟩ := hrealize h hh
        exact ⟨graph, hrad, hmin.ge, hgap.ge, hψ⟩)
  exact ⟨c, Mmetric, hc, hMmetric, hcM, fun h hh z ξ ↦
    ⟨(hmetric h hh).1 z ξ, (hmetric h hh).2.1 z ξ⟩⟩

/-- Lemma 8.3 and Section 9.2: for the realized trial, the compact-source carrier pairing holds on
all level endpoint tests when the coefficient plateau alone is enlarged (`enlarged = true`). For
`false` it holds on the original open plateau with the original coefficients. No normalization or
restriction on the test beyond its specified support is needed. The localized Fourier–Sobolev solve
remains an input. -/
theorem exists_graph_join_realized_level_plateau_pairing_of_sobolev_solution
    {p : ℕ} (hp : 1 < p) (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    {base : Slow → ℝ} {L₁ L₂ δ a₀ r R ε w M₀ t₀ h₀ b μ D : ℝ}
    {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hδ : 0 < δ) (hr : 1 < r) (hrR : r ≤ R) (hε : 0 < ε) (hw : 0 < w) (hD : 0 ≤ D)
    (hbase : ∀ (η : Angles) (z : ST), z ∈ Ioi a₀ ×ˢ ball (0 : Space) r →
      (let u := gradient (fun y ↦ base (η, y)) z.2
       ‖u‖ + ε ≤ 1 - inner ℝ u z.2) ∧
      w ≤ phaseGraphSlope 1 (fun q : ST ↦ base (η + (q.1 - z.1) • rate, q.2)) z ∧
      phaseGraphSlope 1 (fun q : ST ↦ base (η + (q.1 - z.1) • rate, q.2)) z ≤ M₀)
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M₀ P g corr wave
      t₀ h₀ b μ) :
    ∃ cap > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) cap,
      ∃ graph : RegularGraphTrial h δ t₀, graph.r = r ∧ graph.P = P ∧
        graph.ψ = (fun z : ST ↦ graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
          (trialBallCoefficientExtension eG 2060 R base)
          (fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i))
          ((z.1 • rate, acousticScale h δ z.1), z)) ∧
        graph.V = graphTrialSmoothedProfile (graphTrialBallWaveChart eW) (P ∘ graphTrialBallFastAngle eW)
          (fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)) ∘
            graphTrialClock rate h δ ∧
      ∀ (enlarged : Bool) {η a : ℝ}, 0 < η → t₀ + 2 * η ≤ a →
        let q := if enlarged then graph.joinAgreementRadius else graph.joinCoefficientRadius
        let U := Ioi a ×ˢ (if enlarged then
          closedBall (0 : Space) (graph.joinCoefficientRadius + graph.joinGeometry.r)
          else ball (0 : Space) graph.joinCoefficientRadius)
        let hq : 0 < q := (graph.join_level_test_domains enlarged a).1.trans_le
          (graph.join_level_test_domains enlarged a).2.1
        let hqr : q < graph.r := (graph.join_level_test_domains enlarged a).2.2.1
        let B := fun i z ↦ graphGlobalDrift t₀ η hq hqr graph.ψ z i
        let d := graphGlobalMatrix t₀ η hq hqr graph.ψ
        let W := graphGlobalPotential t₀ η hq hqr p graph.ψ graph.V (sourceScheduleScale h δ)
          (fun a ↦ P (1 / (δ * sourceScheduleScale h δ a)))
        let V := graphJoinPhysicalPotential h δ W (fun θ ↦ (p : ℝ) * P θ ^ (p - 1))
        ∀ (v : weightedLevelCompactTests U) (F : SchwartzMap E₀ ℂ),
          HasCompactSupport (F : E₀ → ℂ) →
        ∀ (u : Lp ℂ 2 (volume : Measure E₀)) (hu : MemLp (carrierWeightedFourier 41 u) 2 volume),
          ‖hu.toLp _‖ ≤ D * ‖carrierSchwartzWeightedFourier F‖ →
          let f := levelCoordinateTest v
          let K := tsupport f
          let hvc := (levelCoordinateTest_regular_of_compactTest v).2.1
          ∃ hB : ContinuousOn (graphCarrierWeightedFrozenJet p δ graph.ψ ∘ (@WithLp.ofLp 2 ST))
            (cart ⁻¹' K),
          let hF : MemLp ((cart ⁻¹' K).indicator ((fun x : CT ↦ F (liftST (chart x))) ∘ cart)) 2 volume :=
            memLp_graph_carrier_localized_source F hvc
          (∑ j : Fin 3, carrierLocalizedApply volume (isCompact_carrier_fourier_support hvc)
              (continuousOn_graphCarrierShiftedJetCoefficient p δ (δ + 100 * δ) graph.ψ hB j)
              (carrierSobolevJet (show j.val ≤ 41 from (Nat.le_of_lt_succ j.isLt).trans (by decide))
                u hu)) = hF.toLp _ →
          ‖∫ x : E₀, inner ℂ (f (cart x)) (g (acousticFastPhase h δ (WithLp.ofLp x).1) • F x)‖ ≤
            C * (scalarL2Norm (levelCoordinateTest (physicalLevelOperator B d V
              (graphTrialDensityRate p δ + 100 * δ) v)) + h * adjointBracketNorm f) *
                ‖carrierSchwartzWeightedFourier F‖ := by
  obtain ⟨cap, hcap, M, hM, C, hC, hlift⟩ := exists_graph_join_realized_carrier_source_lift
    (γ := 100 * δ) hp rate eG eW hδ.le (zero_lt_one.trans hr) hrR hε hw hbase hData
  let k := graphCarrierPhysicalJetConstant
  have hk := graphCarrierPhysicalJetConstant_nonneg
  let J := max M C
  have hJ : 0 ≤ J := hM.trans (le_max_left ..)
  have ht₀ : 0 ≤ t₀ := by
    rcases hData with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, ht₀, _⟩
    exact ht₀
  refine ⟨cap, hcap, k * D * J, mul_nonneg (mul_nonneg hk hD) hJ, ?_⟩
  intro h hh
  obtain ⟨graph, hgr, hgp, hψ, hV, _, hpair⟩ := hlift h hh
  refine ⟨graph, hgr, hgp, hψ, hV, ?_⟩
  intro enlarged η a hη ha q U hq hqr B d W V v F hFc u hu huD f K hvc
  let s := if enlarged then graph.joinCoercivityRadius else graph.joinCoefficientRadius
  obtain ⟨hs, hsq, _, hU⟩ := graph.join_level_test_domains enlarged a
  have hsr : s < graph.r := hsq.trans_lt hqr
  let v' : weightedLevelCompactTests (Ioi a ×ˢ ball (0 : Space) s) :=
    ⟨v, v.property.1, v.property.2.1, v.property.2.2.trans hU⟩
  have hv : ContDiff ℝ ∞ f := (levelCoordinateTest_regular_of_compactTest v).1
  have hK : K ⊆ chart ⁻¹' (Ioi a ×ˢ ball (0 : Space) s) :=
    (levelCoordinateTest_regular_of_compactTest v').2.2
  have ht : t₀ ≤ a := by linarith only [hη, ha]
  have hKt : K ⊆ chart ⁻¹' (Ioi t₀ ×ˢ ball (0 : Space) s) :=
    hK.trans (preimage_mono (prod_mono_left (Ioi_subset_Ioi ht)))
  let Ω := Ioi t₀ ×ˢ ball (0 : Space) graph.r
  have hΩ : IsOpen Ω := isOpen_Ioi.prod isOpen_ball
  have hloc : ∀ x ∈ cart ⁻¹' K, WithLp.ofLp x ∈ Ω := fun x hx ↦ by
    simpa only [Ω, Set.mem_preimage, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using
      (prod_mono_right (ball_subset_ball hsr.le) (hKt hx))
  have hB : ContinuousOn (graphCarrierWeightedFrozenJet p δ graph.ψ ∘ (@WithLp.ofLp 2 ST))
      (cart ⁻¹' K) := by
    intro x hx
    have hz := hloc x hx
    have hw' := graph.slope_pos hz
    have hm := (pow_pos graph.gap_pos 2).trans_le (sq_le_physicalGraphRadicand_of_timelike_gap
      graph.gap_pos.le (graph.spacelike_gap _ hz))
    have hreg := graph.phase_smooth.contDiffAt (hΩ.mem_nhds hz)
    exact ((continuousAt_graphCarrierWeightedFrozenJet p δ hreg hw' hm
      (trialAcousticMassSq_zero_degree_ne_zero δ (hreg.differentiableAt (by simp)) hw' hm)).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).continuous.continuousAt).continuousWithinAt
  refine ⟨hB, ?_⟩
  intro hF hEq
  have hsr' : s < r := hsr.trans_le hgr.le
  have hE := hpair hs hsr' hv hvc hKt
    (fun x hx ↦ ht₀.trans (hKt hx).1.le) F hFc u hu huD hB hEq
  have hop := graph.level_operator_eq_carrier_on_plateau p hη ha hδ.ne' hs hsq hq hqr
    (graphTrialDensityRate p δ + 100 * δ) v'
  rw [hgp] at hop
  let A := levelCoordinateTest (physicalLevelOperator B d V (graphTrialDensityRate p δ + 100 * δ) v)
  have hop' : graphBasicPhysicalOperator t₀ hs hsr' p graph.ψ graph.V
      (acousticScale h δ) (P ∘ acousticFastPhase h δ) (graphTrialDensityRate p δ + 100 * δ) f = A := by
    have he : graphBasicPhysicalOperator t₀ hs hsr' = graphBasicPhysicalOperator t₀ hs hsr := by
      subst r
      rfl
    rw [he]
    exact hop
  rw [hop'] at hE
  refine hE.trans ?_
  have hv₂ := norm_le_graph_carrier_bracket hv hvc
  calc
    _ ≤ k * (D * ‖carrierSchwartzWeightedFourier F‖) *
        (J * scalarL2Norm A + J * (h * adjointBracketNorm f)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hk (mul_nonneg hD (norm_nonneg _)))
      refine add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) (scalarL2Norm_nonneg _)) ?_
      have hv₀ : 0 ≤ adjointBracketNorm f := (scalarL2Norm_nonneg _).trans hv₂
      calc
        C * h * scalarL2Norm f ≤ C * h * adjointBracketNorm f :=
          mul_le_mul_of_nonneg_left hv₂ (mul_nonneg hC hh.1.le)
        _ = C * (h * adjointBracketNorm f) := mul_assoc ..
        _ ≤ J * (h * adjointBracketNorm f) :=
          mul_le_mul_of_nonneg_right (le_max_right ..) (mul_nonneg hh.1.le hv₀)
    _ = _ := by change _ = k * D * J * (scalarL2Norm A + h * adjointBracketNorm f) * _; ring

end Realized

end

end NLW
