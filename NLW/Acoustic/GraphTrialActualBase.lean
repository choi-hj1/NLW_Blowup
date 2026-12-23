module

public import NLW.Acoustic.GraphTrialFrozenBase

/-! # The actual frozen base for the punctured graph endpoint

The frozen torus base `graphTrialFrozenBase` built from the seed charts supplies
some of the base inputs (not the order `trialWaveBallOrder 2 + 3` regularity or
positive periods, and the seed equation is assumed in chart form) of `exists_forward_blowup_of_periodic_graph_base_punctured`:
ambient regularity, double periodicity, the geometric margins and positive
slope on the full-cone ball of radius `fullConeSimilarityRadius α L > 1`, and
the acoustic identity on the punctured ball, on every centered orbit.

The hypotheses are statements about the nonlinear seed itself: the
interior chirped fixed-point jets, the continued regular null equation, the
interior and outer phase budgets, and chart regularity.
-/

public section

open Filter Function Metric Set
open scoped ContDiff RealInnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

/-- One centered orbit of the frozen torus base: at time zero the slice has the
timelike margin and slope at least `1 / 2` on the full-cone ball, and solves the
frozen acoustic equation away from the center. -/
theorem graphTrialFrozenBase_slice_endpoint
    {α L K ε δ a₀ B c m M A : ℝ} {Ω : Angles} (θ : Angles) {H d Gb : ℝ → ℝ}
    {gb : Space → ℝ} {P F : Angles × ℝ × Space → ℝ}
    (ha₀ : a₀ < 0)
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hK : 0 < K)
    (hscale : α * L * K ≤ 1 / 2)
    (hε : 0 < ε) (hB : 0 ≤ B) (hc : 0 < c)
    (hsmall : ε * B ≤ c / 3) (hbudget : α * ε * B ≤ 1)
    (hm : 0 < m) (houterSmall : α * (K * M ^ 2 + 4 * A ^ 2) ≤ m) (hM : 0 ≤ M)
    (hGb : ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (ang : Space)) = radialXi α L κ + α * Gb κ)
    (hreg : ContDiff ℝ 2 (graphTrialFrozenBase α L K ε Ω H d Gb gb P F))
    (hinterior : ∀ t > a₀, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L K →
      let corr := seedBallCorrection α L ε Ω (fun a ↦ a • (ε⁻¹ • Ω) + θ) H d F
      let x := similarityToHyperboloid y
      DifferentiableAt ℝ gb x ∧ DifferentiableAt ℝ corr (t, x) ∧
      c * α ≤ 1 - ‖hyperboloidDualVector x (gradient gb x)‖ ^ 2 ∧
      ‖hyperboloidDualVector x (gradient (fun u ↦ corr (t, u)) x)‖ ≤ B ∧
      |fderiv ℝ corr (t, x) (1, 0)| ≤ B)
    (houter : ∀ t > a₀, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
      let G := seedOuterGraph K ε Ω (fun a ↦ a • (ε⁻¹ • Ω) + θ) H d Gb
        (fun q : ℝ × ℝ × Space ↦ P (q.1 • (ε⁻¹ • Ω) + θ, q.2)) F
      DifferentiableAt ℝ G (t, κ, (ang : Space)) ∧
      m ≤ phaseGraphRadial G (t, κ, (ang : Space)) ∧
      phaseGraphRadial G (t, κ, (ang : Space)) ≤ M ∧
      ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G t κ ang‖ ≤ A ∧
      α * |fderiv ℝ G (t, κ, (ang : Space)) (1, 0, 0)| ≤ 1 / 2)
    (hfix : ∀ y : Space, y ≠ 0 → ‖y‖ ≤ interiorSimilarityRadius α L K →
      let corr := seedBallCorrection α L ε Ω (fun a ↦ a • (ε⁻¹ • Ω) + θ) H d F
      let V := acousticInteriorPolarProfile α L (seedBallGraph α ε gb corr)
      let κ := (nullPlaneCoords (α * L) 1 ‖y‖).2
      let ang := sphereNormalize y
      let t := α * ε / 2
      ContDiffAt ℝ 2 V (0, κ, (ang : Space)) ∧
      ∃ (e : OrthonormalBasis (Fin 3) ℝ Space) (σ C : ℝ)
        (p v : SeedFirstJet 3) (J U : SeedHessianJet 3) (w₀ W₀ : ℝ),
        let j := scaledAcousticGraphJet (nullSphereRadius (α * L)) V 0 κ ang e
        e 0 = (ang : Space) ∧
        σ ^ 2 = κ * ScaledAcousticJet.angularCoeff α L κ ∧
        C = 1 + 2 * α * L * κ / ScaledAcousticJet.chartDenom α L κ ∧
        acousticOverlapBallFirst α κ σ j = seedJetSegment p v t 1 ∧
        acousticOverlapBallSecond α κ σ C j = J + t • U ∧
        w₀ ≤ seedSlope p ∧ W₀ ≤ seedSpacelike p ∧ 0 < w₀ ∧ 0 < W₀ ∧
        |v.1| ≤ B ∧ (∑ i, v.2 i ^ 2) ≤ B ^ 2 ∧
        |t| * B ≤ w₀ / 2 ∧ 2 * (|t| * B) + (|t| * B) ^ 2 ≤ W₀ / 2 ∧
        seedTrialOperator α t p v v J U +
          seedChirpCoefficient (interiorSeedChirp α) t δ 1 p v v =
            -acousticInteriorResidual α δ p J / t)
    (hcontinued : ∀ κ ∈ Ioo (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
      let G := seedOuterGraph K ε Ω (fun a ↦ a • (ε⁻¹ • Ω) + θ) H d Gb
        (fun q : ℝ × ℝ × Space ↦ P (q.1 • (ε⁻¹ • Ω) + θ, q.2)) F
      ContDiffAt ℝ 2 G (0, κ, (ang : Space)) ∧
      scaledAcousticGraphRhs α L δ G 0 κ ang = 0) :
    let base := graphTrialFrozenBase α L K ε Ω H d Gb gb P F
    let baseAt := graphTrialBallSlowSlice (ε⁻¹ • Ω) θ base
    let R := fullConeSimilarityRadius α L
    let η := min (c * α / 8) (m / (L * (1 + R) ^ 2 * (2 * (1 + M / L))))
    1 < R ∧ 0 < η ∧ ∀ y ∈ ball (0 : Space) R,
      ((let u := gradient (fun x ↦ base (θ, x)) y
        ‖u‖ + η ≤ 1 - ⟪u, y⟫) ∧ 1 / 2 ≤ phaseGraphSlope 1 baseAt (0, y)) ∧
      (y ≠ 0 → graphTrialAcoustic α δ (fun q : Point ↦ baseAt q.1) ((0, y), 0) = 0) := by
  intro base baseAt R η
  obtain ⟨hR, hη, hmargin⟩ := seed_similarity_graph_full_cone_margin Ω
    (fun a ↦ a • (ε⁻¹ • Ω) + θ) H d Gb gb
    (fun q : ℝ × ℝ × Space ↦ P (q.1 • (ε⁻¹ • Ω) + θ, q.2)) F
    hα hL hαL hK hscale hε.le hB hc hsmall hbudget hm houterSmall hM hGb hinterior houter
  have hs : ContDiff ℝ 2 baseAt := graphTrialFrozenBase_slice_contDiff θ hreg
  have hclosed := seed_similarity_graph_frozen_closedBall (δ := δ) (a := 0) Ω θ H d Gb gb P F
    ha₀ hα hL hαL hK hscale hε hB hc hsmall hbudget hm houterSmall hM hGb hinterior houter
    (fun _ _ ↦ hs.contDiffAt) hfix hcontinued
  have hfun : (fun x ↦ baseAt (0, x)) = fun x ↦ base (θ, x) := by
    funext x
    simp only [baseAt, graphTrialBallSlowSlice, zero_smul, zero_add]
  refine ⟨hR, hη, fun y hy ↦ ⟨?_, fun _ ↦ (hclosed y (ball_subset_closedBall hy)).2.2⟩⟩
  obtain ⟨hgap, hslope, _⟩ := hmargin (0, y) ⟨ha₀, hy⟩
  refine ⟨?_, hslope⟩
  rw [← hfun]
  exact hgap

/-- **Endpoint base from the seed charts** (Theorem 2, Sections 6.1 to 6.4). The frozen torus base
built from the seed charts is a doubly periodic function of class `n ≥ 2` which on every centered
orbit has the strict timelike margin and slope at least `1 / 2` on the ball of radius
`fullConeSimilarityRadius α L > 1` and solves the frozen phase equation on the punctured ball. These
are the geometric base inputs of `exists_forward_blowup_of_periodic_graph_base_punctured` with `α =
2 / (p - 1)`, `rate = ε⁻¹ • Ω`, `R = fullConeSimilarityRadius α L` and any `r ∈ (1, R)`; the
downstream theorem additionally needs regularity of order `trialWaveBallOrder 2 + 3` and positive
periods, which are not supplied here. The seed equation is assumed in chart form (`hfix`,
`hcontinued`) and only transported. The hypotheses are the seed statements: periodicity of the chart
inputs, chart regularity, the interior and outer budgets, the interior chirped fixed-point jets and
the continued null equation, on every orbit. -/
theorem graphTrialFrozenBase_endpoint_inputs {n : ℕ∞ω} (hn : 2 ≤ n)
    {α L K ε δ a₀ B c m M A L₁ L₂ : ℝ} {Ω : Angles} {H d Gb : ℝ → ℝ}
    {gb : Space → ℝ} {P F : Angles × ℝ × Space → ℝ}
    (ha₀ : a₀ < 0)
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hK : 0 < K)
    (hscale : α * L * K ≤ 1 / 2)
    (hε : 0 < ε) (hB : 0 ≤ B) (hc : 0 < c)
    (hsmall : ε * B ≤ c / 3) (hbudget : α * ε * B ≤ 1)
    (hm : 0 < m) (houterSmall : α * (K * M ^ 2 + 4 * A ^ 2) ≤ m) (hM : 0 ≤ M)
    (hGb : ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (ang : Space)) = radialXi α L κ + α * Gb κ)
    (hP₁ : Periodic P ((L₁, 0), 0)) (hP₂ : Periodic P ((0, L₂), 0))
    (hF₁ : Periodic F ((L₁, 0), 0)) (hF₂ : Periodic F ((0, L₂), 0))
    (hu : ∀ z : Slow, ‖z.2‖ ≤ interiorSimilarityRadius α L K →
      ContDiffAt ℝ n (fun z : Slow ↦ interiorSimilarityGraph
        (seedBallGraph α ε gb (seedBallCorrection α L ε Ω (fun _ ↦ z.1) H d F)) (0, z.2)) z)
    (hv : ∀ z : Slow, interiorSimilarityRadius α L K < ‖z.2‖ →
      ContDiffAt ℝ n (fun z : Slow ↦ outerSimilarityGraph α L
        (seedOuterGraph K ε Ω (fun _ ↦ z.1) H d Gb (fun q ↦ P (z.1, q.2)) F) (0, z.2)) z)
    (hinterior : ∀ θ : Angles, ∀ t > a₀, ∀ y : Space,
      ‖y‖ ≤ interiorSimilarityRadius α L K →
      let corr := seedBallCorrection α L ε Ω (fun a ↦ a • (ε⁻¹ • Ω) + θ) H d F
      let x := similarityToHyperboloid y
      DifferentiableAt ℝ gb x ∧ DifferentiableAt ℝ corr (t, x) ∧
      c * α ≤ 1 - ‖hyperboloidDualVector x (gradient gb x)‖ ^ 2 ∧
      ‖hyperboloidDualVector x (gradient (fun u ↦ corr (t, u)) x)‖ ≤ B ∧
      |fderiv ℝ corr (t, x) (1, 0)| ≤ B)
    (houter : ∀ θ : Angles, ∀ t > a₀, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
      let G := seedOuterGraph K ε Ω (fun a ↦ a • (ε⁻¹ • Ω) + θ) H d Gb
        (fun q : ℝ × ℝ × Space ↦ P (q.1 • (ε⁻¹ • Ω) + θ, q.2)) F
      DifferentiableAt ℝ G (t, κ, (ang : Space)) ∧
      m ≤ phaseGraphRadial G (t, κ, (ang : Space)) ∧
      phaseGraphRadial G (t, κ, (ang : Space)) ≤ M ∧
      ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G t κ ang‖ ≤ A ∧
      α * |fderiv ℝ G (t, κ, (ang : Space)) (1, 0, 0)| ≤ 1 / 2)
    (hfix : ∀ θ : Angles, ∀ y : Space, y ≠ 0 → ‖y‖ ≤ interiorSimilarityRadius α L K →
      let corr := seedBallCorrection α L ε Ω (fun a ↦ a • (ε⁻¹ • Ω) + θ) H d F
      let V := acousticInteriorPolarProfile α L (seedBallGraph α ε gb corr)
      let κ := (nullPlaneCoords (α * L) 1 ‖y‖).2
      let ang := sphereNormalize y
      let t := α * ε / 2
      ContDiffAt ℝ 2 V (0, κ, (ang : Space)) ∧
      ∃ (e : OrthonormalBasis (Fin 3) ℝ Space) (σ C : ℝ)
        (p v : SeedFirstJet 3) (J U : SeedHessianJet 3) (w₀ W₀ : ℝ),
        let j := scaledAcousticGraphJet (nullSphereRadius (α * L)) V 0 κ ang e
        e 0 = (ang : Space) ∧
        σ ^ 2 = κ * ScaledAcousticJet.angularCoeff α L κ ∧
        C = 1 + 2 * α * L * κ / ScaledAcousticJet.chartDenom α L κ ∧
        acousticOverlapBallFirst α κ σ j = seedJetSegment p v t 1 ∧
        acousticOverlapBallSecond α κ σ C j = J + t • U ∧
        w₀ ≤ seedSlope p ∧ W₀ ≤ seedSpacelike p ∧ 0 < w₀ ∧ 0 < W₀ ∧
        |v.1| ≤ B ∧ (∑ i, v.2 i ^ 2) ≤ B ^ 2 ∧
        |t| * B ≤ w₀ / 2 ∧ 2 * (|t| * B) + (|t| * B) ^ 2 ≤ W₀ / 2 ∧
        seedTrialOperator α t p v v J U +
          seedChirpCoefficient (interiorSeedChirp α) t δ 1 p v v =
            -acousticInteriorResidual α δ p J / t)
    (hcontinued : ∀ θ : Angles, ∀ κ ∈ Ioo (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
      let G := seedOuterGraph K ε Ω (fun a ↦ a • (ε⁻¹ • Ω) + θ) H d Gb
        (fun q : ℝ × ℝ × Space ↦ P (q.1 • (ε⁻¹ • Ω) + θ, q.2)) F
      ContDiffAt ℝ 2 G (0, κ, (ang : Space)) ∧
      scaledAcousticGraphRhs α L δ G 0 κ ang = 0) :
    let base := graphTrialFrozenBase α L K ε Ω H d Gb gb P F
    let baseAt := fun θ ↦ graphTrialBallSlowSlice (ε⁻¹ • Ω) θ base
    let R := fullConeSimilarityRadius α L
    ∃ η > 0, 1 < R ∧ ContDiff ℝ n base ∧
      (∀ θ ∈ ({(L₁, 0), (0, L₂)} : Set Angles), Periodic base (θ, 0)) ∧
      (∀ θ y, y ∈ ball (0 : Space) R →
        (let u := gradient (fun x ↦ base (θ, x)) y
         ‖u‖ + η ≤ 1 - ⟪u, y⟫) ∧ 1 / 2 ≤ phaseGraphSlope 1 (baseAt θ) (0, y)) ∧
      (∀ θ y, y ∈ ball (0 : Space) R → y ≠ 0 →
        graphTrialAcoustic α δ (fun q : Point ↦ baseAt θ q.1) ((0, y), 0) = 0) := by
  intro base baseAt R
  have hb : ContDiff ℝ n base :=
    graphTrialFrozenBase_contDiff hα hL hK hscale Ω H d Gb gb P F hGb hu hv
  have h₂ : ContDiff ℝ 2 base := hb.of_le hn
  have hsl (θ : Angles) := graphTrialFrozenBase_slice_endpoint (δ := δ) θ ha₀ hα hL hαL hK
    hscale hε hB hc hsmall hbudget hm houterSmall hM hGb h₂ (hinterior θ) (houter θ)
    (hfix θ) (hcontinued θ)
  obtain ⟨hR, hη, _⟩ := hsl 0
  refine ⟨_, hη, hR, hb, ?_, fun θ y hy ↦ ((hsl θ).2.2 y hy).1,
    fun θ y hy ↦ ((hsl θ).2.2 y hy).2⟩
  rintro θ (rfl | rfl)
  · exact graphTrialFrozenBase_periodic α L K ε Ω _ H d Gb gb hP₁ hF₁
  · exact graphTrialFrozenBase_periodic α L K ε Ω _ H d Gb gb hP₂ hF₂

end NLW
