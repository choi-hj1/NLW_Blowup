module

public import NLW.Acoustic.GraphCarrierSourceLift
public import NLW.Acoustic.TimeLineTransference
public import NLW.Acoustic.ShiftedCartesianAssembly
public import NLW.Analysis.ReflectionExtension
import all NLW.Scalar.AdjointCoercivity
import all NLW.Acoustic.InteriorCartesianLinearization

/-! # Compact-source pairing for the graph carrier

The time-line inverse is formulated in weak Sobolev jets on the open cylinder.
The forward-lift estimate uses Fourier Sobolev jets in the ambient space.
The coefficient plateau is a separate restriction on the adjoint tests.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace NLW

noncomputable section

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "E₀" => WithLp 2 ST
local notation "chart" => graphTrialProductChart.symm
local notation "cart" => (graphTrialProductChart ∘ (@WithLp.ofLp 2 ST))
local notation "liftST" => (ContinuousLinearEquiv.symm (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space))

/-- Theorem 3(ii), at order 40. The reference profile is evaluated in actual time and may depend on
`δ`. The interior IBP identities impose no boundary condition at the outer edge of the phase ball.
-/
def GraphCarrierTimeLineRightInverse (α R : ℝ) (profile : ℝ → ST → ℝ) : Prop :=
  let B := Metric.ball (0 : Space) R
  let Ω := (univ : Set ℝ) ×ˢ B
  ∃ δmax > (0 : ℝ), ∃ γmax > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ),
    ∀ δ ∈ Icc 0 δmax, ∀ γ : ℝ, |γ| ≤ γmax → ∀ ψ : ST → ℝ,
      ContDiffOn ℝ (48 : ℕ) ψ Ω →
      (∀ j ≤ (48 : ℕ), ∀ z ∈ Ω, ‖iteratedFDerivWithin ℝ j (ψ - profile δ) Ω z‖ ≤ ε) →
      ∀ F : AcousticSegmentJet 40 univ B,
        (∀ (a b : AcousticMultiIndex 40) (i : Fin 4), a.IsSuccessor b i →
          AcousticSegmentIBP Ω i (F a) (F b)) →
        ∃ φ : AcousticSegmentJet 41 univ B,
          (∀ (a b : AcousticMultiIndex 41) (i : Fin 4), a.IsSuccessor b i →
            AcousticSegmentIBP Ω i (φ a) (φ b)) ∧
          (∀ᵐ z ∂volume.restrict Ω,
            ∑ q, graphTrialTimeLineCoefficient α δ γ ψ q z *
              φ (acousticTubeJetMultiIndex (k := 41) (by decide) q) z =
              F (AcousticMultiIndex.zero 40) z) ∧
          ‖φ‖ ≤ C * ‖F‖

/-- At the shift in step 2 of the proof of Lemma 8.3, the inverse of Theorem 3(ii) must cover the
*total* shift `101 δ`, not just `100 δ`. -/
theorem exists_graph_carrier_timeLine_shift_cap {δmax γmax : ℝ}
    (hδmax : 0 < δmax) (hγmax : 0 < γmax) :
    ∃ d > (0 : ℝ), ∀ δ ∈ Icc 0 d, δ ∈ Icc 0 δmax ∧ |δ + 100 * δ| ≤ γmax := by
  refine ⟨min δmax (γmax / 101), lt_min hδmax (div_pos hγmax (by norm_num)), ?_⟩
  intro δ hδ
  refine ⟨⟨hδ.1, hδ.2.trans (min_le_left ..)⟩, ?_⟩
  rw [abs_of_nonneg (add_nonneg hδ.1 (mul_nonneg (by norm_num) hδ.1))]
  have h := (le_div_iff₀ (show (0 : ℝ) < 101 by norm_num)).mp
    (hδ.2.trans (min_le_right ..))
  linarith only [h]

/-- Lemma B.3: on smooth closed-ball data the reflection extension keeps its quantitative ambient
jet bound and preserves the shifted equation on the open ball. This statement does not assert weak
Sobolev extension. -/
theorem exists_ball_reflection_preserving_graph_carrier_equation
    {R : ℝ} (hR : 0 < R) (α δ γ : ℝ) (ψ : ST → ℝ) :
    ∃ C : ℝ≥0, ∀ f : ST → ℝ, ContDiffOn ℝ (41 : ℕ) f (trialBallDomain ℝ R) →
      let F := trialBallReflection 41 R (reflectionCollarWidth 41 R) f
      ContDiff ℝ (41 : ℕ) F ∧
      EqOn (graphTrialShiftedPhaseLinearization α δ γ ψ F)
        (graphTrialShiftedPhaseLinearization α δ γ ψ f) (univ ×ˢ Metric.ball (0 : Space) R) ∧
      ∀ j ≤ 41, eLpNorm (iteratedFDeriv ℝ j F) 2 volume ≤ (C : ℝ≥0∞) *
        ∑ l : Fin 42, eLpNorm (iteratedFDerivWithin ℝ l.val f (trialBallDomain ℝ R)) 2
          (volume.restrict (trialBallDomain ℝ R)) := by
  obtain ⟨C, hC⟩ := trialBallReflection_l2 41 hR
  refine ⟨C, fun f hf ↦ ?_⟩
  obtain ⟨hreg, heq, _, hnorm⟩ := hC f hf
  refine ⟨hreg, ?_, hnorm⟩
  intro z hz
  apply graphTrialShiftedPhaseLinearization_congr_of_eventuallyEq
  filter_upwards [(isOpen_univ.prod Metric.isOpen_ball).mem_nhds hz] with x hx
  exact heq ⟨mem_univ _, Metric.ball_subset_closedBall hx.2⟩

private theorem norm_le_graph_carrier_bracket {w : CT → ℂ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    scalarL2Norm w ≤ adjointBracketNorm w := by
  have he := (scalarBracketFrequency_plancherel hw hc).2
  change adjointBracketNorm w ^ 2 = _ at he
  apply (sq_le_sq₀ (scalarL2Norm_nonneg _) (show 0 ≤ adjointBracketNorm w from
    scalarL2Norm_nonneg _)).mp
  rw [he]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

section Realized

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space

/-- Lemma 8.3: on a coefficient plateau, the realized lift turns one localized Fourier-Sobolev
solution into the normalized pairing bound. The constants and the scale cap are independent of the
test, source, and observation set. This step does not construct the Sobolev solution. -/
theorem exists_graph_join_realized_plateau_pairing_of_sobolev_solution
    {p : ℕ} (hp : 1 < p) (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    {base : Slow → ℝ} {L₁ L₂ δ a₀ r R ε w M₀ t₀ h₀ b μ γ D : ℝ}
    {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hδ : 0 ≤ δ) (hr : 0 < r) (hrR : r ≤ R) (hε : 0 < ε) (hw : 0 < w) (hD : 0 ≤ D)
    (hbase : ∀ (η : Angles) (z : ST), z ∈ Ioi a₀ ×ˢ Metric.ball (0 : Space) r →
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
      ∀ {r₁ : ℝ} (hr₁ : 0 < r₁) (hr₁r : r₁ < r) {v : CT → ℂ},
        ContDiff ℝ ∞ v → ∀ (hvc : HasCompactSupport v),
        tsupport v ⊆ chart ⁻¹' (Ioi t₀ ×ˢ Metric.ball (0 : Space) r₁) →
        adjointBracketNorm v = 1 →
        ∀ (F : SchwartzMap E₀ ℂ), HasCompactSupport (F : E₀ → ℂ) →
        ∀ (u : Lp ℂ 2 (volume : Measure E₀)) (hu : MemLp (carrierWeightedFourier 41 u) 2 volume),
          ‖hu.toLp _‖ ≤ D * ‖carrierSchwartzWeightedFourier F‖ →
          let K := tsupport v
          let A := graphBasicPhysicalOperator t₀ hr₁ hr₁r p graph.ψ graph.V (acousticScale h δ)
            (P ∘ acousticFastPhase h δ) (graphTrialDensityRate p δ + γ) v
          ∃ hB : ContinuousOn (graphCarrierWeightedFrozenJet p δ graph.ψ ∘ (@WithLp.ofLp 2 ST))
            (cart ⁻¹' K),
          let hF : MemLp ((cart ⁻¹' K).indicator ((fun x : CT ↦ F (liftST (chart x))) ∘ cart)) 2 volume :=
            memLp_graph_carrier_localized_source F hvc
          (∑ j : Fin 3, carrierLocalizedApply volume (isCompact_carrier_fourier_support hvc)
              (continuousOn_graphCarrierShiftedJetCoefficient p δ (δ + γ) graph.ψ hB j)
              (carrierSobolevJet (show j.val ≤ 41 from (Nat.le_of_lt_succ j.isLt).trans (by decide))
                u hu)) = hF.toLp _ →
          ‖∫ x : E₀, inner ℂ (v (cart x)) (g (acousticFastPhase h δ (WithLp.ofLp x).1) • F x)‖ ≤
            C * (scalarL2Norm A + h) * ‖carrierSchwartzWeightedFourier F‖ := by
  obtain ⟨cap, hcap, M, hM, C, hC, hlift⟩ :=
    exists_graph_join_realized_carrier_source_lift (γ := γ) hp rate eG eW hδ hr hrR hε hw hbase hData
  let k := graphCarrierPhysicalJetConstant
  have hk : 0 ≤ k := graphCarrierPhysicalJetConstant_nonneg
  let A₀ := max M C
  have hA₀ : 0 ≤ A₀ := hM.trans (le_max_left ..)
  have ht₀ : 0 ≤ t₀ := by
    rcases hData with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, ht₀, _⟩
    exact ht₀
  refine ⟨cap, hcap, k * D * A₀, mul_nonneg (mul_nonneg hk hD) hA₀, ?_⟩
  intro h hh
  obtain ⟨graph, hgr, hgp, hψ, hV, _, hpair⟩ := hlift h hh
  refine ⟨graph, hgr, hgp, hψ, hV, ?_⟩
  intro r₁ hr₁ hr₁r v hv hvc hK hb F hFc u hu huD K A
  let Ω := Ioi t₀ ×ˢ Metric.ball (0 : Space) graph.r
  have hΩ : IsOpen Ω := isOpen_Ioi.prod Metric.isOpen_ball
  have hloc : ∀ x ∈ cart ⁻¹' K, WithLp.ofLp x ∈ Ω := fun x hx ↦ by
    simpa only [Ω, hgr, Set.mem_preimage, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using
      (prod_mono_right (Metric.ball_subset_ball hr₁r.le) (hK hx))
  have hB : ContinuousOn (graphCarrierWeightedFrozenJet p δ graph.ψ ∘ (@WithLp.ofLp 2 ST))
      (cart ⁻¹' K) := by
    intro x hx
    have hz := hloc x hx
    have hs := graph.slope_pos hz
    have hm := (pow_pos graph.gap_pos 2).trans_le (sq_le_physicalGraphRadicand_of_timelike_gap
      graph.gap_pos.le (graph.spacelike_gap _ hz))
    have hreg := graph.phase_smooth.contDiffAt (hΩ.mem_nhds hz)
    exact ((continuousAt_graphCarrierWeightedFrozenJet p δ hreg hs hm
      (trialAcousticMassSq_zero_degree_ne_zero δ (hreg.differentiableAt (by simp)) hs hm)).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).continuous.continuousAt).continuousWithinAt
  refine ⟨hB, ?_⟩
  intro hF hEq
  have hv₁ : scalarL2Norm v ≤ 1 := (norm_le_graph_carrier_bracket hv hvc).trans_eq hb
  have hE := hpair hr₁ hr₁r hv hvc hK (fun x hx ↦ ht₀.trans (hK hx).1.le) F hFc u hu huD hB hEq
  refine hE.trans ?_
  calc
    _ ≤ k * (D * ‖carrierSchwartzWeightedFourier F‖) * (A₀ * scalarL2Norm A + A₀ * h) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hk (mul_nonneg hD (norm_nonneg _)))
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) (scalarL2Norm_nonneg _))
        ((mul_le_mul_of_nonneg_left hv₁ (mul_nonneg hC hh.1.le)).trans
          (by rw [mul_one]; exact mul_le_mul_of_nonneg_right (le_max_right ..) hh.1.le))
    _ = _ := by ring

end Realized

/-- The normalization in the proof of Theorem 5: imposing bracket normalization on the level
endpoint's tests does not eliminate the transition annulus. -/
theorem exists_normalized_realized_level_test_outside_carrier_plateau
    {r a t₀ : ℝ} (hr : 1 < r) :
    let r₀ := r - (r - 1) / 8
    let ρ := r₀ + (r - 1) / 160
    ∃ u : weightedLevelCompactTests (Ioi a ×ˢ Metric.closedBall (0 : Space) ρ),
      adjointBracketNorm (levelCoordinateTest u) = 1 ∧
      ¬ tsupport (levelCoordinateTest u) ⊆ chart ⁻¹' (Ioi t₀ ×ˢ Metric.ball (0 : Space) r₀) := by
  intro r₀ ρ
  obtain ⟨v, hv⟩ := exists_realized_level_test_outside_carrier_plateau (a := a) (t₀ := t₀) hr
  let w := levelCoordinateTest v
  have hw : ContDiff ℝ ∞ w := Complex.ofRealCLM.contDiff.comp
    (v.property.1.comp levelPhysicalCoordinates.contDiff)
  have hc : HasCompactSupport w := by
    apply (v.property.2.1.image levelPhysicalCoordinates.symm.continuous).of_isClosed_subset
      (isClosed_tsupport w)
    intro x hx
    exact ⟨levelPhysicalCoordinates x, levelCoordinateTest_tsupport_subset_preimage v hx,
      levelPhysicalCoordinates.symm_apply_apply x⟩
  have hne : w ≠ 0 := by
    intro he
    apply hv
    change tsupport w ⊆ _
    simp [he]
  have hn : 0 < scalarL2Norm w := by
    rw [scalarL2Norm_eq_lpNorm hw.continuous.aestronglyMeasurable]
    apply lt_of_le_of_ne lpNorm_nonneg
    intro hz
    have hae := (lpNorm_eq_zero (hw.continuous.memLp_of_hasCompactSupport hc) two_ne_zero).mp hz.symm
    exact hne (Measure.eq_of_ae_eq hae hw.continuous continuous_const)
  have hb := hn.trans_le (norm_le_graph_carrier_bracket hw hc)
  let t := (adjointBracketNorm w)⁻¹
  have ht : 0 < t := inv_pos.mpr hb
  have he : levelCoordinateTest (↑(t • v) : ST → ℝ) = t • w := by
    funext x
    simp only [Submodule.coe_smul, w, levelCoordinateTest, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.real_smul]
  refine ⟨t • v, ?_, ?_⟩
  · change adjointBracketNorm (levelCoordinateTest (↑(t • v) : ST → ℝ)) = 1
    rw [he, bracket_smul, abs_of_pos ht]
    exact inv_mul_cancel₀ hb.ne'
  · rw [he]
    have hs : Function.support (t • w) = Function.support w := by
      ext x
      simp [Function.mem_support, Pi.smul_apply, ht.ne']
    change ¬ closure (Function.support (t • w)) ⊆ _
    rw [hs]
    exact hv

end

end NLW
