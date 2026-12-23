module

public import NLW.Acoustic.GraphTrialActualBase

/-! # Time-zero seed inputs for the actual frozen base

The ball correction and the outer seed graph on a centered orbit
`a ↦ a • (ε⁻¹ • Ω) + θ` depend on the time only through the slow angle.
Translating the time by `t` is therefore the same as moving to the orbit
through `t • (ε⁻¹ • Ω) + θ`. Consequently the interior and outer phase budgets
for all times on all orbits follow from the budgets at time zero on all
orbits.

This yields `graphTrialFrozenBase_endpoint_inputs_of_timeZero`, the endpoint
base theorem `graphTrialFrozenBase_endpoint_inputs` in which the interior and
outer budgets are only required at time zero.
-/

public section

open Filter Function Metric Set
open scoped ContDiff RealInnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

/-- Orbit shift of the ball correction: a time translation by `t` is a change
of orbit to `t • (ε⁻¹ • Ω) + θ`. -/
theorem seedBallCorrection_orbit_shift (α L ε : ℝ) (Ω θ : Angles) (H d : ℝ → ℝ)
    (F : Angles × ℝ × Space → ℝ) (t : ℝ) :
    seedBallCorrection α L ε Ω (fun a ↦ a • (ε⁻¹ • Ω) + (t • (ε⁻¹ • Ω) + θ)) H d F =
      fun z ↦ seedBallCorrection α L ε Ω (fun a ↦ a • (ε⁻¹ • Ω) + θ) H d F (z + (t, 0)) := by
  funext z
  simp only [seedBallCorrection, Prod.fst_add, Prod.snd_add, add_zero, add_smul, add_assoc]

/-- Orbit shift of the outer seed graph: a time translation by `t` is a change
of orbit to `t • (ε⁻¹ • Ω) + θ`. -/
theorem seedOuterGraph_orbit_shift (K ε : ℝ) (Ω θ : Angles) (H d Gb : ℝ → ℝ)
    (P F : Angles × ℝ × Space → ℝ) (t : ℝ) :
    seedOuterGraph K ε Ω (fun a ↦ a • (ε⁻¹ • Ω) + (t • (ε⁻¹ • Ω) + θ)) H d Gb
        (fun q : ℝ × ℝ × Space ↦ P (q.1 • (ε⁻¹ • Ω) + (t • (ε⁻¹ • Ω) + θ), q.2)) F =
      fun q ↦ seedOuterGraph K ε Ω (fun a ↦ a • (ε⁻¹ • Ω) + θ) H d Gb
        (fun q : ℝ × ℝ × Space ↦ P (q.1 • (ε⁻¹ • Ω) + θ, q.2)) F (q + (t, 0)) := by
  funext q
  simp only [seedOuterGraph, Prod.fst_add, Prod.snd_add, add_zero, add_smul, add_assoc]

/-- The interior budget at every time on every orbit follows from the budget
at time zero on every orbit. -/
theorem seed_interior_budget_of_timeZero
    {α L K ε B c : ℝ} {Ω : Angles} {H d : ℝ → ℝ} {gb : Space → ℝ}
    {F : Angles × ℝ × Space → ℝ}
    (h0 : ∀ θ : Angles, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L K →
      let corr := seedBallCorrection α L ε Ω (fun a ↦ a • (ε⁻¹ • Ω) + θ) H d F
      let x := similarityToHyperboloid y
      DifferentiableAt ℝ gb x ∧ DifferentiableAt ℝ corr (0, x) ∧
      c * α ≤ 1 - ‖hyperboloidDualVector x (gradient gb x)‖ ^ 2 ∧
      ‖hyperboloidDualVector x (gradient (fun u ↦ corr (0, u)) x)‖ ≤ B ∧
      |fderiv ℝ corr (0, x) (1, 0)| ≤ B) :
    ∀ θ : Angles, ∀ t : ℝ, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L K →
      let corr := seedBallCorrection α L ε Ω (fun a ↦ a • (ε⁻¹ • Ω) + θ) H d F
      let x := similarityToHyperboloid y
      DifferentiableAt ℝ gb x ∧ DifferentiableAt ℝ corr (t, x) ∧
      c * α ≤ 1 - ‖hyperboloidDualVector x (gradient gb x)‖ ^ 2 ∧
      ‖hyperboloidDualVector x (gradient (fun u ↦ corr (t, u)) x)‖ ≤ B ∧
      |fderiv ℝ corr (t, x) (1, 0)| ≤ B := by
  intro θ t y hy
  have h := h0 (t • (ε⁻¹ • Ω) + θ) y hy
  dsimp only at h ⊢
  rw [seedBallCorrection_orbit_shift] at h
  simp only [differentiableAt_comp_add_right, fderiv_comp_add_right, Prod.mk_add_mk,
    zero_add, add_zero] at h
  exact h

/-- The outer budget at every time on every orbit follows from the budget at
time zero on every orbit. -/
theorem seed_outer_budget_of_timeZero
    {α L K ε m M A : ℝ} {Ω : Angles} {H d Gb : ℝ → ℝ}
    {P F : Angles × ℝ × Space → ℝ}
    (h0 : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
      let G := seedOuterGraph K ε Ω (fun a ↦ a • (ε⁻¹ • Ω) + θ) H d Gb
        (fun q : ℝ × ℝ × Space ↦ P (q.1 • (ε⁻¹ • Ω) + θ, q.2)) F
      DifferentiableAt ℝ G (0, κ, (ang : Space)) ∧
      m ≤ phaseGraphRadial G (0, κ, (ang : Space)) ∧
      phaseGraphRadial G (0, κ, (ang : Space)) ≤ M ∧
      ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G 0 κ ang‖ ≤ A ∧
      α * |fderiv ℝ G (0, κ, (ang : Space)) (1, 0, 0)| ≤ 1 / 2) :
    ∀ θ : Angles, ∀ t : ℝ, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
      let G := seedOuterGraph K ε Ω (fun a ↦ a • (ε⁻¹ • Ω) + θ) H d Gb
        (fun q : ℝ × ℝ × Space ↦ P (q.1 • (ε⁻¹ • Ω) + θ, q.2)) F
      DifferentiableAt ℝ G (t, κ, (ang : Space)) ∧
      m ≤ phaseGraphRadial G (t, κ, (ang : Space)) ∧
      phaseGraphRadial G (t, κ, (ang : Space)) ≤ M ∧
      ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G t κ ang‖ ≤ A ∧
      α * |fderiv ℝ G (t, κ, (ang : Space)) (1, 0, 0)| ≤ 1 / 2 := by
  intro θ t κ hκ ang
  have h := h0 (t • (ε⁻¹ • Ω) + θ) κ hκ ang
  dsimp only at h ⊢
  rw [seedOuterGraph_orbit_shift] at h
  simp only [phaseGraphRadial, phaseGraphAngularGradient, differentiableAt_comp_add_right,
    fderiv_comp_add_right, Prod.mk_add_mk, zero_add, add_zero] at h ⊢
  exact h

/-- **Endpoint base from the seed charts, time-zero budgets** (Theorem 2, Sections 6.1 to 6.4). This
is `graphTrialFrozenBase_endpoint_inputs` with the interior and outer phase budgets required only at
time zero on every orbit: by the orbit shift (`seedBallCorrection_orbit_shift`,
`seedOuterGraph_orbit_shift`) a later time on one orbit is time zero on another. -/
theorem graphTrialFrozenBase_endpoint_inputs_of_timeZero {n : ℕ∞ω} (hn : 2 ≤ n)
    {α L K ε δ B c m M A L₁ L₂ : ℝ} {Ω : Angles} {H d Gb : ℝ → ℝ}
    {gb : Space → ℝ} {P F : Angles × ℝ × Space → ℝ}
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
    (hinterior : ∀ θ : Angles, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L K →
      let corr := seedBallCorrection α L ε Ω (fun a ↦ a • (ε⁻¹ • Ω) + θ) H d F
      let x := similarityToHyperboloid y
      DifferentiableAt ℝ gb x ∧ DifferentiableAt ℝ corr (0, x) ∧
      c * α ≤ 1 - ‖hyperboloidDualVector x (gradient gb x)‖ ^ 2 ∧
      ‖hyperboloidDualVector x (gradient (fun u ↦ corr (0, u)) x)‖ ≤ B ∧
      |fderiv ℝ corr (0, x) (1, 0)| ≤ B)
    (houter : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
      let G := seedOuterGraph K ε Ω (fun a ↦ a • (ε⁻¹ • Ω) + θ) H d Gb
        (fun q : ℝ × ℝ × Space ↦ P (q.1 • (ε⁻¹ • Ω) + θ, q.2)) F
      DifferentiableAt ℝ G (0, κ, (ang : Space)) ∧
      m ≤ phaseGraphRadial G (0, κ, (ang : Space)) ∧
      phaseGraphRadial G (0, κ, (ang : Space)) ≤ M ∧
      ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G 0 κ ang‖ ≤ A ∧
      α * |fderiv ℝ G (0, κ, (ang : Space)) (1, 0, 0)| ≤ 1 / 2)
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
        graphTrialAcoustic α δ (fun q : Point ↦ baseAt θ q.1) ((0, y), 0) = 0) :=
  graphTrialFrozenBase_endpoint_inputs (a₀ := -1) hn (by norm_num) hα hL hαL hK hscale hε hB
    hc hsmall hbudget hm houterSmall hM hGb hP₁ hP₂ hF₁ hF₂ hu hv
    (fun θ t _ y hy ↦ seed_interior_budget_of_timeZero hinterior θ t y hy)
    (fun θ t _ ↦ seed_outer_budget_of_timeZero houter θ t) hfix hcontinued

end NLW
