module

public import NLW.Acoustic.GraphTrialBaseInputs
public import NLW.Acoustic.GraphTrialOuterSections
public import NLW.Acoustic.GraphTrialSeedOperator

/-! # Seed fields for the glued base: fixed point, continuation and overlap

Proposition 6.1 and Corollary 6.4. This module discharges the fields of `GluedSeedCorrectionData`
(`GraphTrialBaseInputs`) for concrete seed fields:

* the ball field `fb` is the periodic torus lift `graphTrialSeedLift ball` of a
  Cartesian ball representative; its periods are free
  (`graphTrialSeedLift_periodic`);
* the outer profile `Gc` is the lift of the continued profile; the continuation
  theorem `seed_outer_continued_of_patch_evolutions` is restated for a general
  profile (`seed_outer_continued_of_patch_evolutions_profile`);
* the overlap field `F` is the polar representative `graphTrialSeedPolar`; the
  gluing of `fb` is then an identity (`graphTrialSeedPolar_glue`), and the outer
  overlap follows from equality of the two readouts on the overlap;
* the first-derivative budget of the correction follows on the fixed-point ball
  from a Sobolev embedding bound (`seedBall_correction_budget_of_sobolev`);
* the interior residual at a fixed point of
  `exists_seedJoined_fixedPoint_of_frozen_inverse` follows from a pointwise
  realization of the joined operator (`exists_seedBall_readout_of_frozen_inverse`).
-/

public section

open Function Metric Set MeasureTheory
open scoped ContDiff

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Torus[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂)
local notation "Slow" => Angles × Space
local notation "X" => OuterTorus × UnitSphere
local notation "PhysPt" => AcousticPhysicalSectionPoint
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space

/-- **The phase across the light cone** (Section 6.3), restated for a general continued profile `U`:
the orbit of `U` itself solves the scaled phase equation on the open outer interval. -/
theorem seed_outer_continued_of_patch_evolutions_profile
    {ι : Type*} (mode : FiniteGraphNormalization) {α L K ε δ J μ r a b : ℝ} {Ω : Angles}
    {U : Cover → ℝ}
    (hε : ε ≠ 0) (hJ : J ≠ 0) (hμ : 0 < μ)
    (hU : ∀ (θ : Angles) (κ : ℝ), κ ∈ Ioo (-(1 / 4 : ℝ)) K → ∀ y : UnitSphere,
      ContDiffAt ℝ 2 U (θ, κ, (y : Space)))
    (height profile potential velocity : PhysPt → ℝ)
    (hh : ContDiff ℝ ∞ height) (hhp : AcousticPhysicalPeriodic height)
    (hp : ContDiff ℝ ∞ potential)
    (hnz : ∀ x : PhysPt, fderiv ℝ height x (1, (0, 0), 0) ≠ 0)
    (ha : ∀ (θ : Angles) (y : UnitSphere), K ≤ height (a, θ, y))
    (hb : ∀ (θ : Angles) (y : UnitSphere), height (b, θ, y) ≤ -(1 / 4 : ℝ))
    (hab : a < b) {k : ℕ} (hk : 2 ≤ k)
    (A : ι → FiniteAcousticPatchEvolution mode hε α L δ 0 J Ω a k)
    (D : ι → Set UnitSphere) (hD : ∀ i, IsOpen (D i))
    (hcover : ∀ y, ∃ i, y ∈ D i) (hstop : ∀ i, b ≤ (A i).stop)
    (hmass : ∀ i, μ ≤ (A i).margin)
    (pole : ι → UnitSphere) (hcap : ∀ i (y : UnitSphere), y ∈ D i →
      (y : Space) ∈ acousticSphericalCap (pole i) r)
    (hB : ∀ i, ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), y ∈ D i →
      (A i).background t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticCapBackground (pole i) y (acousticPhysicalTensorBackground mode ε J Ω height profile
          (t, θ, y)))
    (hinit : ∀ i (θ : Angles) (y : UnitSphere), y ∈ D i →
      (A i).initial (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, y))
    (hoverlap : ∀ i j, ∀ t ∈ Icc a b, ∀ x : X, x.2 ∈ D i → x.2 ∈ D j →
      (A i).words [] t x = (A j).words [] t x)
    (hjets : ∀ i, ∀ t ∈ Ioo a b, ∀ (θ : Angles) (y : UnitSphere) (hy : y ∈ D i),
      let κ := height (t, θ, y)
      κ ∈ Ioo (-(1 / 4 : ℝ)) K →
      let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
      let p : FiniteAcousticPoint := ((A i).background t x, (A i).words [] t x)
      let W := finiteAcousticClockDirections Ω (fun j => (A i).words [j] t x)
      let j := scaledAcousticGraphJet (nullSphereRadius (α * L))
        (fun q : Chart ↦ U (q.1 • (ε⁻¹ • Ω) + θ, q.2)) 0 κ y
          (acousticCapBasis (pole i) y (hcap i y hy))
      finiteAcousticPointJet mode ε 0 p = acousticOuterFirst j ∧
        seedOuterPhysicalSecondJet mode ε p ((A i).velocity t x) W = acousticOuterSecond j) :
    ∀ θ : Angles, ∀ κ ∈ Ioo (-(1 / 4 : ℝ)) K, ∀ y : UnitSphere,
      let G := fun q : Chart ↦ U (q.1 • (ε⁻¹ • Ω) + θ, q.2)
      ContDiffAt ℝ 2 G (0, κ, (y : Space)) ∧ scaledAcousticGraphRhs α L δ G 0 κ y = 0 := by
  intro θ κ hκ y
  have key := seed_outer_continued_of_patch_evolutions (H := fun _ ↦ 0) (d := fun _ ↦ 1)
    (Gb := fun _ ↦ 0) (F := U) mode hε hJ hμ (fun _ ↦ one_ne_zero) hU height profile
    potential velocity hh hhp hp hnz ha hb hab hk A D hD hcover hstop hmass pole hcap hB hinit
    hoverlap hjets θ κ hκ y
  have hQ : seedOuterGraph K ε Ω (fun s ↦ s • (ε⁻¹ • Ω) + θ) (fun _ ↦ 0) (fun _ ↦ 1)
      (fun _ ↦ 0) (fun q ↦ U (q.1 • (ε⁻¹ • Ω) + θ, q.2))
      (seedOuterLift K ε Ω (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) U U) =
      fun q ↦ U (q.1 • (ε⁻¹ • Ω) + θ, q.2) :=
    seedOuterGraph_seedOuterLift hε K Ω _ _ _ _ U U (fun _ ↦ one_ne_zero)
  dsimp only at key ⊢
  rw [hQ] at key
  exact key

/-- **The exact phase inside the cone** (Section 6.1, (5.2)): with the polar representative spliced
at `k`, the ball field reads the conjugated outer field at every radial coordinate `κ ≥ k`; this is
the gluing field of `GluedSeedCorrectionData`. -/
theorem graphTrialSeedPolar_glue {L₁ L₂ α L k ε : ℝ} (Ω : Angles) (H d : ℝ → ℝ)
    (ball : Torus[L₁,L₂] × Space → ℝ) (shell : Torus[L₁,L₂] × ℝ × Space → ℝ)
    (hd : ∀ κ, d κ ≠ 0) (θ : Angles) {κ : ℝ} (hκ : k ≤ κ) (y : Space) :
    graphTrialSeedLift ball (θ, Real.sinh (radialXi α L κ) • y) =
      (d κ)⁻¹ * graphTrialSeedLift (graphTrialSeedPolar α L k ε Ω H d ball shell)
        (θ + (H κ / ε) • Ω, κ, y) := by
  simp only [graphTrialSeedLift, graphTrialSeedPolar, ite_eq_left hκ, Prod.fst_add, Prod.snd_add,
    AddCircle.coe_add, add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ (hd κ), one_mul]

section FixedPoint

variable {S I T Lo G Q : Type*} [Fintype S] {Xs E : S → Type*} [∀ j, MeasurableSpace (Xs j)]
  [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
  {μ : (j : S) → Measure (Xs j)} {ν : I → (j : S) → Measure (Xs j)}
  [NormedAddCommGroup Lo] [NormedSpace ℝ Lo]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Q] [NormedSpace ℝ Q]

local notation "Slots" => SeedJoinedSlots E μ

/-- **The exact phase inside the cone** (Proposition 6.1, the bounds in the proof): on the trial
ball of radius `r`, a Sobolev bound `C * ‖u‖` for the first derivatives of the readout gives the
correction budget `B` once `C * r ≤ B`. -/
theorem seedBall_correction_budget_of_sobolev (forget : Slots →L[ℝ] Lo)
    (dirichlet : Submodule ℝ Lo) (tests : T → Slots →L[ℝ] ℝ)
    (weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j))
    (ref : I) (href : ∀ j (v : Lp (E j) 2 (μ j)), ‖weight ref j v‖ = ‖v‖) (r : ℝ)
    {L₁ L₂ : ℝ} (read : Slots → Torus[L₁,L₂] × Space → ℝ)
    {α L K ε B C : ℝ} {Ω : Angles} (hC : 0 ≤ C) (hCB : C * r ≤ B)
    (hsob : ∀ u : Slots, ∀ θ : Angles, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L K →
      let corr := fun z : ℝ × Space ↦ graphTrialSeedLift (read u) (z.1 • (ε⁻¹ • Ω) + θ, z.2)
      let x := similarityToHyperboloid y
      ‖hyperboloidDualVector x (gradient (fun w ↦ corr (0, w)) x)‖ ≤ C * ‖u‖ ∧
      |fderiv ℝ corr (0, x) (1, 0)| ≤ C * ‖u‖) :
    ∀ u ∈ seedJoinedTrialBall forget dirichlet tests weight r,
      ∀ θ : Angles, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L K →
      let corr := fun z : ℝ × Space ↦ graphTrialSeedLift (read u) (z.1 • (ε⁻¹ • Ω) + θ, z.2)
      let x := similarityToHyperboloid y
      ‖hyperboloidDualVector x (gradient (fun w ↦ corr (0, w)) x)‖ ≤ B ∧
      |fderiv ℝ corr (0, x) (1, 0)| ≤ B := by
  intro u hu θ y hy
  have hur : ‖u‖ ≤ r :=
    (norm_le_seedJoinedCenterNorm_of_ref weight ref href u).trans (hu.2.2 ref)
  have hb : C * ‖u‖ ≤ B := (mul_le_mul_of_nonneg_left hur hC).trans hCB
  have h := hsob u θ y hy
  dsimp only at h ⊢
  exact ⟨h.1.trans hb, h.2.trans hb⟩

/-- **The exact phase inside the cone** (Proposition 6.1): the fixed point of
`exists_seedJoined_fixedPoint_of_frozen_inverse`, read as the Cartesian ball field
`graphTrialSeedLift (read u)`, satisfies the interior residual field and the correction budget of
`GluedSeedCorrectionData`. Assumed: the pointwise realization `hreal` of the joined operator
equation and the Sobolev bound `hsob` for the readout. -/
theorem exists_seedBall_readout_of_frozen_inverse [∀ j, CompleteSpace (E j)]
    [CompleteSpace Lo] [CompleteSpace Q]
    (forget : Slots →L[ℝ] Lo) (dirichlet : Submodule ℝ Lo)
    (hclosed : IsClosed (dirichlet : Set Lo)) (tests : T → Slots →L[ℝ] ℝ)
    (weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j))
    (ref : I) (href : ∀ j (v : Lp (E j) 2 (μ j)), ‖weight ref j v‖ = ‖v‖)
    (r : ℝ) (hr : 0 < r)
    (N : Lo → ℝ) (M : ℝ) (hN : ∀ z, ‖z‖ ≤ N z) (hM : ∀ z, N z ≤ M * ‖z‖)
    (j : G →L[ℝ] Q) (A : Slots →ₗ[ℝ] Q) (Dc Cc : Slots → Slots →L[ℝ] Q)
    (Gi : Q →L[ℝ] Slots) (g s : G)
    {δmax g₀ low₀ KD KC : ℝ} (hδmax : 0 < δmax) (hg₀ : 0 ≤ g₀) (hlow₀ : 0 ≤ low₀)
    (hKD : 0 ≤ KD) (hKC : 0 ≤ KC)
    (hsource : g₀ * (2 * ‖j‖) * ‖g‖ ≤ r / 2) (hbase : 2 * low₀ * (KD * r) ≤ 1 / 4)
    (hAG : ∀ y, A (Gi y) = y)
    (hGdir : ∀ y, forget (Gi y) ∈ dirichlet) (hGtest : ∀ y t, tests t (Gi y) = 0)
    (hGhigh : ∀ i y, seedJoinedCenterNorm weight i (Gi y) ≤ g₀ * ‖y‖)
    (hsmall : ∀ δ, |δ| ≤ δmax → ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight r,
      ‖(Dc v + δ • Cc v).comp Gi‖ ≤ 1 / 2)
    (hA : ∀ u, N (forget u) ≤ low₀ * ‖A u‖)
    (hP : ∀ δ, |δ| ≤ δmax → ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight r, ∀ u,
      low₀ * ‖(Dc v + δ • Cc v) u‖ ≤ N (forget u) / 2)
    (hDlip : ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight r,
      ∀ w ∈ seedJoinedTrialBall forget dirichlet tests weight r, ∀ u,
        ‖(Dc w - Dc v) u‖ ≤ KD * N (forget (v - w)) * ‖u‖)
    (hClip : ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight r,
      ∀ w ∈ seedJoinedTrialBall forget dirichlet tests weight r, ∀ u,
        ‖(Cc w - Cc v) u‖ ≤ KC * N (forget (v - w)) * ‖u‖)
    (hker : ∀ u, forget u = 0 → (∀ t, tests t u = 0) → u = 0)
    {L₁ L₂ : ℝ} (read : Slots → Torus[L₁,L₂] × Space → ℝ) (gb : Space → ℝ)
    {α L K ε B C : ℝ} {Ω : Angles} (hC : 0 ≤ C) (hCB : C * r ≤ B)
    (hsob : ∀ u : Slots, ∀ θ : Angles, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L K →
      let corr := fun z : ℝ × Space ↦ graphTrialSeedLift (read u) (z.1 • (ε⁻¹ • Ω) + θ, z.2)
      let x := similarityToHyperboloid y
      ‖hyperboloidDualVector x (gradient (fun w ↦ corr (0, w)) x)‖ ≤ C * ‖u‖ ∧
      |fderiv ℝ corr (0, x) (1, 0)| ≤ C * ‖u‖)
    (hreal : ∀ δ : ℝ, ∀ u ∈ seedJoinedTrialBall forget dirichlet tests weight r,
      (A + (Dc u : Slots →ₗ[ℝ] Q) + δ • (Cc u : Slots →ₗ[ℝ] Q)) u = j (g + δ • s) →
      ∀ θ : Angles, ∀ y : Space, y ≠ 0 → ‖y‖ ≤ interiorSimilarityRadius α L K →
      ∃ b : OrthonormalBasis (Fin 3) ℝ Space,
        let corr := fun z : ℝ × Space ↦ graphTrialSeedLift (read u) (z.1 • (ε⁻¹ • Ω) + θ, z.2)
        let x := similarityToHyperboloid y
        let gg := seedBallGraph α ε gb corr
        acousticInteriorResidual α δ (acousticInteriorCartesianFirst b gg (0, x))
          (acousticInteriorCartesianSecond b gg (0, x)) = 0) :
    ∃ δstar > 0, ∀ δ, |δ| ≤ δstar →
      ∃ u ∈ seedJoinedTrialBall forget dirichlet tests weight r,
        (∀ θ : Angles, ∀ y : Space, y ≠ 0 → ‖y‖ ≤ interiorSimilarityRadius α L K →
          ∃ b : OrthonormalBasis (Fin 3) ℝ Space,
            let corr := fun z : ℝ × Space ↦
              graphTrialSeedLift (read u) (z.1 • (ε⁻¹ • Ω) + θ, z.2)
            let x := similarityToHyperboloid y
            let gg := seedBallGraph α ε gb corr
            acousticInteriorResidual α δ (acousticInteriorCartesianFirst b gg (0, x))
              (acousticInteriorCartesianSecond b gg (0, x)) = 0) ∧
        (∀ θ : Angles, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L K →
          let corr := fun z : ℝ × Space ↦
            graphTrialSeedLift (read u) (z.1 • (ε⁻¹ • Ω) + θ, z.2)
          let x := similarityToHyperboloid y
          ‖hyperboloidDualVector x (gradient (fun w ↦ corr (0, w)) x)‖ ≤ B ∧
          |fderiv ℝ corr (0, x) (1, 0)| ≤ B) := by
  obtain ⟨δstar, hδs, hfp⟩ := exists_seedJoined_fixedPoint_of_frozen_inverse forget dirichlet
    hclosed tests weight ref href r hr N M hN hM j A Dc Cc Gi g s hδmax hg₀ hlow₀ hKD hKC
    hsource hbase hAG hGdir hGtest hGhigh hsmall hA hP hDlip hClip hker
  refine ⟨δstar, hδs, fun δ hδ ↦ ?_⟩
  obtain ⟨u, hu, -, heq⟩ := hfp δ hδ
  exact ⟨u, hu, hreal δ u hu heq,
    seedBall_correction_budget_of_sobolev forget dirichlet tests weight ref href r read hC hCB
      hsob u hu⟩

end FixedPoint

/-- The continued-profile regularity order is finite. -/
private theorem gluedSeedOrder_le_infty_seedGluing :
    ((trialWaveBallOrder 2 + 3 : ℕ) : ℕ∞ω) ≤ ∞ := by
  simp

/-- Assembly of `GluedSeedCorrectionData` for `fb = graphTrialSeedLift ball`, `Gc =
graphTrialSeedLift Uo` and the polar overlap field, given the continuation field for `Gc` (Section
6.1). -/
theorem gluedSeedCorrectionData_of_seedBall
    {α L K ε δ B m M A L₁ L₂ k : ℝ} {Ω : Angles} {H d Gb : ℝ → ℝ} {gb : Space → ℝ}
    {ball : Torus[L₁,L₂] × Space → ℝ} {shell : Torus[L₁,L₂] × ℝ × Space → ℝ}
    {Uo : Torus[L₁,L₂] × ℝ × Space → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2)
    (hε : ε ≠ 0) (hδ : 0 < δ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hd : ∀ κ, d κ ≠ 0) (hk : k ≤ K / 2)
    (hball_reg : ∀ z : Slow, ‖z.2‖ ≤ interiorSimilarityRadius α L K →
      ContDiffAt ℝ ((trialWaveBallOrder 2 + 3 : ℕ) : ℕ∞ω) (graphTrialSeedLift ball)
        (z.1, similarityToHyperboloid z.2))
    (hbudget : ∀ θ : Angles, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L K →
      let corr := fun z : ℝ × Space ↦ graphTrialSeedLift ball (z.1 • (ε⁻¹ • Ω) + θ, z.2)
      let x := similarityToHyperboloid y
      ‖hyperboloidDualVector x (gradient (fun u ↦ corr (0, u)) x)‖ ≤ B ∧
      |fderiv ℝ corr (0, x) (1, 0)| ≤ B)
    (hres : ∀ θ : Angles, ∀ y : Space, y ≠ 0 → ‖y‖ ≤ interiorSimilarityRadius α L K →
      ∃ b : OrthonormalBasis (Fin 3) ℝ Space,
        let corr := fun z : ℝ × Space ↦ graphTrialSeedLift ball (z.1 • (ε⁻¹ • Ω) + θ, z.2)
        let x := similarityToHyperboloid y
        let g := seedBallGraph α ε gb corr
        acousticInteriorResidual α δ (acousticInteriorCartesianFirst b g (0, x))
          (acousticInteriorCartesianSecond b g (0, x)) = 0)
    (hUreg : ∀ q : Cover, q.2.2 ≠ 0 →
      ContDiffAt ℝ ((trialWaveBallOrder 2 + 3 : ℕ) : ℕ∞ω) (graphTrialSeedLift Uo) q)
    (hUover : ∀ θ : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
      graphTrialSeedLift Uo (θ, κ, (ang : Space)) =
        Gb κ + (ε / 2) * graphTrialSeedLift ball (θ, Real.sinh (radialXi α L κ) • (ang : Space)))
    (hUbudget : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
      let G := fun q : ℝ × ℝ × Space ↦ graphTrialSeedLift Uo (q.1 • (ε⁻¹ • Ω) + θ, q.2)
      DifferentiableAt ℝ G (0, κ, (ang : Space)) ∧
      m ≤ phaseGraphRadial G (0, κ, (ang : Space)) ∧
      phaseGraphRadial G (0, κ, (ang : Space)) ≤ M ∧
      ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G 0 κ ang‖ ≤ A ∧
      α * |fderiv ℝ G (0, κ, (ang : Space)) (1, 0, 0)| ≤ 1 / 2)
    (hcont : ∀ θ : Angles, ∀ κ ∈ Ioo (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
      let G := fun q : ℝ × ℝ × Space ↦ graphTrialSeedLift Uo (q.1 • (ε⁻¹ • Ω) + θ, q.2)
      ContDiffAt ℝ 2 G (0, κ, (ang : Space)) ∧
      scaledAcousticGraphRhs α L δ G 0 κ ang = 0) :
    GluedSeedCorrectionData α L K ε δ B m M A L₁ L₂ Ω H d Gb gb (graphTrialSeedLift ball)
      (graphTrialSeedLift Uo) (graphTrialSeedLift (graphTrialSeedPolar α L k ε Ω H d ball shell)) := by
  have hglue (θ : Angles) (κ : ℝ) (hκ : κ ∈ Ioo (K / 2) (2 * K)) (y : Space) :=
    graphTrialSeedPolar_glue (α := α) (L := L) (ε := ε) Ω H d ball shell hd θ
      (hk.trans hκ.1.le) y
  have hreg : ∀ z : Slow, interiorSimilarityRadius α L K < ‖z.2‖ →
      ContDiffAt ℝ ((trialWaveBallOrder 2 + 3 : ℕ) : ℕ∞ω) (fun z : Slow ↦
        outerSimilarityGraph α L
          (fun q : ℝ × ℝ × Space ↦ graphTrialSeedLift Uo (z.1, q.2)) (0, z.2)) z := by
    intro z hz
    have h := seed_outer_chart_regular (P := graphTrialSeedLift Uo) (U := graphTrialSeedLift Uo)
      (H := fun _ ↦ 0) (d := fun _ ↦ 1) (Gb := fun _ ↦ 0) (Ω := Ω)
      gluedSeedOrder_le_infty_seedGluing (mul_pos hα hL) hK hscale hε (fun _ ↦ one_ne_zero)
      hUreg z hz
    have he : (fun z : Slow ↦ outerSimilarityGraph α L
        (seedOuterGraph K ε Ω (fun _ ↦ z.1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
          (fun q ↦ graphTrialSeedLift Uo (z.1, q.2))
          (seedOuterLift K ε Ω (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (graphTrialSeedLift Uo)
            (graphTrialSeedLift Uo))) (0, z.2)) =
        fun z : Slow ↦ outerSimilarityGraph α L
          (fun q : ℝ × ℝ × Space ↦ graphTrialSeedLift Uo (z.1, q.2)) (0, z.2) :=
      funext fun z ↦ congrArg (fun G ↦ outerSimilarityGraph α L G (0, z.2))
        (seedOuterGraph_seedOuterLift hε K Ω (fun _ ↦ z.1) _ _ _ _ _ (fun _ ↦ one_ne_zero))
    rw [he] at h
    exact h
  refine ⟨hδ, hL₁, hL₂, fun θ κ hκ ang ↦ hglue θ κ hκ ang, ?_,
    (graphTrialSeedLift_periodic ball).1, (graphTrialSeedLift_periodic ball).2,
    (graphTrialSeedLift_periodic Uo).1, (graphTrialSeedLift_periodic Uo).2,
    hball_reg, hreg, hbudget, hres, hUbudget, hcont⟩
  intro θ κ ang hκ
  rw [hUover θ κ hκ ang, hglue θ κ hκ ang, mul_assoc]

/-- **Seed fields of group (A)** (Proposition 6.1 and Corollary 6.4). The Cartesian ball
representative `ball` (e.g. the readout of the fixed point of
`exists_seedBall_readout_of_frozen_inverse`), the continued outer profile `Uo` produced by full-slab
patch evolutions, and the polar overlap field give `GluedSeedCorrectionData`, provided the outer
profile agrees with the ball readout on the overlap `K / 2 < κ < 2 K`. -/
theorem gluedSeedCorrectionData_of_patch_evolutions
    {ι : Type*} (mode : FiniteGraphNormalization)
    {α L K ε δ B m M Am L₁ L₂ k J μ r a b : ℝ} {Ω : Angles} {H d Gb : ℝ → ℝ}
    {gb : Space → ℝ}
    {ball : Torus[L₁,L₂] × Space → ℝ} {shell : Torus[L₁,L₂] × ℝ × Space → ℝ}
    {Uo : Torus[L₁,L₂] × ℝ × Space → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2)
    (hε : ε ≠ 0) (hδ : 0 < δ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hd : ∀ κ, d κ ≠ 0) (hk : k ≤ K / 2)
    (hball_reg : ∀ z : Slow, ‖z.2‖ ≤ interiorSimilarityRadius α L K →
      ContDiffAt ℝ ((trialWaveBallOrder 2 + 3 : ℕ) : ℕ∞ω) (graphTrialSeedLift ball)
        (z.1, similarityToHyperboloid z.2))
    (hbudget : ∀ θ : Angles, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L K →
      let corr := fun z : ℝ × Space ↦ graphTrialSeedLift ball (z.1 • (ε⁻¹ • Ω) + θ, z.2)
      let x := similarityToHyperboloid y
      ‖hyperboloidDualVector x (gradient (fun u ↦ corr (0, u)) x)‖ ≤ B ∧
      |fderiv ℝ corr (0, x) (1, 0)| ≤ B)
    (hres : ∀ θ : Angles, ∀ y : Space, y ≠ 0 → ‖y‖ ≤ interiorSimilarityRadius α L K →
      ∃ b : OrthonormalBasis (Fin 3) ℝ Space,
        let corr := fun z : ℝ × Space ↦ graphTrialSeedLift ball (z.1 • (ε⁻¹ • Ω) + θ, z.2)
        let x := similarityToHyperboloid y
        let g := seedBallGraph α ε gb corr
        acousticInteriorResidual α δ (acousticInteriorCartesianFirst b g (0, x))
          (acousticInteriorCartesianSecond b g (0, x)) = 0)
    (hUreg : ∀ q : Cover, q.2.2 ≠ 0 →
      ContDiffAt ℝ ((trialWaveBallOrder 2 + 3 : ℕ) : ℕ∞ω) (graphTrialSeedLift Uo) q)
    (hUover : ∀ θ : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
      graphTrialSeedLift Uo (θ, κ, (ang : Space)) =
        Gb κ + (ε / 2) * graphTrialSeedLift ball (θ, Real.sinh (radialXi α L κ) • (ang : Space)))
    (hUbudget : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
      let G := fun q : ℝ × ℝ × Space ↦ graphTrialSeedLift Uo (q.1 • (ε⁻¹ • Ω) + θ, q.2)
      DifferentiableAt ℝ G (0, κ, (ang : Space)) ∧
      m ≤ phaseGraphRadial G (0, κ, (ang : Space)) ∧
      phaseGraphRadial G (0, κ, (ang : Space)) ≤ M ∧
      ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G 0 κ ang‖ ≤ Am ∧
      α * |fderiv ℝ G (0, κ, (ang : Space)) (1, 0, 0)| ≤ 1 / 2)
    (hJ : J ≠ 0) (hμ : 0 < μ)
    (height profile potential velocity : PhysPt → ℝ)
    (hh : ContDiff ℝ ∞ height) (hhp : AcousticPhysicalPeriodic height)
    (hp : ContDiff ℝ ∞ potential)
    (hnz : ∀ x : PhysPt, fderiv ℝ height x (1, (0, 0), 0) ≠ 0)
    (ha : ∀ (θ : Angles) (y : UnitSphere), K ≤ height (a, θ, y))
    (hb : ∀ (θ : Angles) (y : UnitSphere), height (b, θ, y) ≤ -(1 / 4 : ℝ))
    (hab : a < b) {kw : ℕ} (hkw : 2 ≤ kw)
    (Ev : ι → FiniteAcousticPatchEvolution mode hε α L δ 0 J Ω a kw)
    (D : ι → Set UnitSphere) (hD : ∀ i, IsOpen (D i))
    (hcover : ∀ y, ∃ i, y ∈ D i) (hstop : ∀ i, b ≤ (Ev i).stop)
    (hmass : ∀ i, μ ≤ (Ev i).margin)
    (pole : ι → UnitSphere) (hcap : ∀ i (y : UnitSphere), y ∈ D i →
      (y : Space) ∈ acousticSphericalCap (pole i) r)
    (hB : ∀ i, ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), y ∈ D i →
      (Ev i).background t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticCapBackground (pole i) y (acousticPhysicalTensorBackground mode ε J Ω height profile
          (t, θ, y)))
    (hinit : ∀ i (θ : Angles) (y : UnitSphere), y ∈ D i →
      (Ev i).initial (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, y))
    (hoverlap : ∀ i j, ∀ t ∈ Icc a b, ∀ x : X, x.2 ∈ D i → x.2 ∈ D j →
      (Ev i).words [] t x = (Ev j).words [] t x)
    (hjets : ∀ i, ∀ t ∈ Ioo a b, ∀ (θ : Angles) (y : UnitSphere) (hy : y ∈ D i),
      let κ := height (t, θ, y)
      κ ∈ Ioo (-(1 / 4 : ℝ)) K →
      let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
      let p : FiniteAcousticPoint := ((Ev i).background t x, (Ev i).words [] t x)
      let W := finiteAcousticClockDirections Ω (fun j => (Ev i).words [j] t x)
      let j := scaledAcousticGraphJet (nullSphereRadius (α * L))
        (fun q : Chart ↦ graphTrialSeedLift Uo (q.1 • (ε⁻¹ • Ω) + θ, q.2)) 0 κ y
          (acousticCapBasis (pole i) y (hcap i y hy))
      finiteAcousticPointJet mode ε 0 p = acousticOuterFirst j ∧
        seedOuterPhysicalSecondJet mode ε p ((Ev i).velocity t x) W = acousticOuterSecond j) :
    GluedSeedCorrectionData α L K ε δ B m M Am L₁ L₂ Ω H d Gb gb (graphTrialSeedLift ball)
      (graphTrialSeedLift Uo) (graphTrialSeedLift (graphTrialSeedPolar α L k ε Ω H d ball shell)) := by
  have hU : ∀ (θ : Angles) (κ : ℝ), κ ∈ Ioo (-(1 / 4 : ℝ)) K → ∀ y : UnitSphere,
      ContDiffAt ℝ 2 (graphTrialSeedLift Uo) (θ, κ, (y : Space)) := fun θ κ _ y ↦
    (hUreg (θ, κ, (y : Space)) (norm_ne_zero_iff.mp
      ((mem_sphere_zero_iff_norm.mp y.property).trans_ne one_ne_zero))).of_le
      two_le_gluedSeedOrder
  exact gluedSeedCorrectionData_of_seedBall (shell := shell) hα hL hK hscale hε hδ hL₁ hL₂ hd hk
    hball_reg hbudget hres hUreg hUover hUbudget
    (seed_outer_continued_of_patch_evolutions_profile mode hε hJ hμ hU height profile potential
      velocity hh hhp hp hnz ha hb hab hkw Ev D hD hcover hstop hmass pole hcap hB hinit hoverlap
      hjets)

end NLW
