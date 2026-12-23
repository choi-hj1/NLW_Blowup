module

public import NLW.Acoustic.BaseFamilySeedCoreFamily
public import NLW.Acoustic.TiltedTimeRadii
import all NLW.Acoustic.BaseFamilySeedCoreFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The damping family of the seed from continued profiles

Proposition 6.1 and Corollary 6.4. The damping family of the seed uses the outer solution only
through its profiles: they are regular, they are the glued seeds above some height, they satisfy the
exact equation up to the light cone and the pointwise budgets there, and they converge as the
damping tends to zero. The structure `OuterDampingContinuation` records these properties. It also
contains the tilted time function of the undamped profile.

The results summarized here hold under the hypotheses of
`SeedDampingFamily.exists_of_continuation`.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Torus[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂)

/-- Section 4.1, (4.8) and (4.9): a tilted time function for the profile `G` with a positive lower
bound of the time coefficient, whose graphs begin in the region `κ > low₀` of the interior phase. -/
@[expose] def OuterDampingTiltedData (ε α L low₀ : ℝ) (Ω : Angles) (G : Cover → ℝ) : Prop :=
  ∃ (J s₁ s₂ μ : ℝ) (height : Phys → ℝ), nullSphereRadius (α * L) = ε * J ∧ s₁ < s₂ ∧
    s₂ < 3 / 2 ∧ 0 < μ ∧ (∀ (θ : Angles) (y : UnitSphere), low₀ < height (s₂, θ, (y : Space))) ∧
    SeedTiltedTime ε α L J s₁ μ Ω height G

/-- Corollary 6.4: the continued profiles of the base family for `0 ≤ δ ≤ cap`. For `low < κ < 2K`
the profile is the prescribed interior seed `base`. For `-1/4 < κ < K` it solves the scaled equation
at the damping `δ`. The budgets are those of the glued seed, and the outer graphs converge in `C⁴⁸`
on the cylinder of radius `r`. -/
structure OuterDampingContinuation (α L K ε cap low low₀ c₀ C₀ A L₁ L₂ r : ℝ) (Ω : Angles)
    (base : ℝ → Cover → ℝ) where
  profile : ℝ → Torus[L₁,L₂] × ℝ × Space → ℝ
  profile_regular : ∀ δ ∈ Icc 0 cap, ∀ q : Cover, q.2.2 ≠ 0 →
    ContDiffAt ℝ ((trialWaveBallOrder 2 + 3 : ℕ) : ℕ∞ω) (graphTrialSeedLift (profile δ)) q
  profile_interior : ∀ δ ∈ Icc 0 cap, ∀ θ : Angles, ∀ κ ∈ Ioo low (2 * K), ∀ y : UnitSphere,
    graphTrialSeedLift (profile δ) =ᶠ[𝓝 (θ, κ, (y : Space))] base δ
  continued : ∀ δ ∈ Icc 0 cap, ∀ θ : Angles, ∀ κ ∈ Ioo (-(1 / 4 : ℝ)) K, ∀ y : UnitSphere,
    let G := fun q : Chart ↦ graphTrialSeedLift (profile δ) (q.1 • (ε⁻¹ • Ω) + θ, q.2)
    ContDiffAt ℝ 2 G (0, κ, (y : Space)) ∧ scaledAcousticGraphRhs α L δ G 0 κ y = 0
  budget : ∀ δ ∈ Ioc 0 cap, ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ y : UnitSphere,
    let G := fun q : Chart ↦ graphTrialSeedLift (profile δ) (q.1 • (ε⁻¹ • Ω) + θ, q.2)
    DifferentiableAt ℝ G (0, κ, (y : Space)) ∧
    c₀ / max 1 κ ≤ phaseGraphRadial G (0, κ, (y : Space)) ∧
    phaseGraphRadial G (0, κ, (y : Space)) ≤ C₀ / max 1 κ ∧
    ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G 0 κ y‖ ≤ A ∧
    α * |fderiv ℝ G (0, κ, (y : Space)) (1, 0, 0)| ≤ 1 / 2
  outer_continuous : ∀ τ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∀ j ≤ (48 : ℕ),
    ∀ z : ST, interiorSimilarityRadius α L K < ‖z.2‖ → ‖z.2‖ < r →
      ‖iteratedFDeriv ℝ j (fun w : ST ↦
        baseFamilyOuterTrace α L ε Ω (graphTrialSeedLift (profile δ)) w -
          baseFamilyOuterTrace α L ε Ω (graphTrialSeedLift (profile 0)) w) z‖ ≤ τ
  tilted : OuterDampingTiltedData ε α L low₀ Ω (graphTrialSeedLift (profile 0))

/-- Proposition 6.1 and Corollary 6.4: a Lipschitz family of physical corrections which satisfy the
first derivative budget and the exact equation on the ball `κ ≥ K`, together with the continued
profiles of the glued seeds, gives a `SeedDampingFamily`. Its ball fields are the corrections and
its outer profiles are the continued profiles. -/
theorem SeedDampingFamily.exists_of_continuation {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {α L K ε B c₀ C₀ A L₁ L₂ r low low₀ C Λ cap cap' : ℝ} {Ω : Angles} {g H d : ℝ → ℝ}
    {P : Cover → ℝ} (read : W →ₗ[ℝ] (Torus[L₁,L₂] × Space → ℝ)) (u : ℝ → W)
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hK : 0 < K) (hcut : α * L * K ≤ 1 / 2)
    (hε : 0 < ε) (hB : 0 ≤ B) (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hr : 1 < r) (hlow' : low < K / 2)
    (hge : Function.Even g) (hd : ∀ κ ∈ Ioo low (2 * K), d κ ≠ 0)
    (hC : 0 ≤ C)
    (hreg : ∀ w, ContDiff ℝ (trialWaveBallOrder 2 + 3 : ℕ) (graphTrialSeedLift (read w)))
    (hbound : ∀ w, ∀ i ≤ trialWaveBallOrder 2 + 3, ∀ z,
      ‖iteratedFDeriv ℝ i (graphTrialSeedLift (read w)) z‖ ≤ C * ‖w‖)
    (hΛ : 0 ≤ Λ) (hdiff : ∀ δ ∈ Icc 0 cap, ‖u δ - u 0‖ ≤ Λ * δ)
    (hfirst : ∀ δ ∈ Icc 0 cap, ∀ θ : Angles, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L K →
      let corr := fun q : ST ↦ graphTrialSeedLift (read (u δ)) (q.1 • (ε⁻¹ • Ω) + θ, q.2)
      let x := similarityToHyperboloid y
      ‖hyperboloidDualVector x (gradient (fun w ↦ corr (0, w)) x)‖ ≤ B ∧
        |fderiv ℝ corr (0, x) (1, 0)| ≤ B)
    (hball : ∀ δ ∈ Icc 0 cap, ∀ θ : Angles, ∀ y : Space, y ≠ 0 →
      ‖y‖ ≤ interiorSimilarityRadius α L K → ∃ b : OrthonormalBasis (Fin 3) ℝ Space,
        let corr := fun q : ST ↦ graphTrialSeedLift (read (u δ)) (q.1 • (ε⁻¹ • Ω) + θ, q.2)
        let x := similarityToHyperboloid y
        let graph := seedBallGraph α ε (hyperboloidReferenceHeight g) corr
        acousticInteriorResidual α δ (acousticInteriorCartesianFirst b graph (0, x))
          (acousticInteriorCartesianSecond b graph (0, x)) = 0)
    (hcap' : 0 < cap') (hle : cap' ≤ cap)
    (o : OuterDampingContinuation α L K ε cap' low low₀ c₀ C₀ A L₁ L₂ r Ω
      (fun δ ↦ seedShellProfile K ε Ω H d (seedRadialPotential α L g) P
        (seedInteriorField α L K ε Ω H d read (seedInputsShell α L ε Ω H d read) (u δ)))) :
    ∃ F : ℝ → Cover → ℝ, SeedDampingFamily α L K ε cap' B c₀ C₀ A L₁ L₂ r Ω g (fun _ ↦ H)
      (fun _ ↦ d) (fun δ ↦ graphTrialSeedLift (read (u δ)))
        (fun δ ↦ graphTrialSeedLift (o.profile δ)) F := by
  have h51 : 51 ≤ trialWaveBallOrder 2 + 3 := by unfold trialWaveBallOrder; omega
  have hs51 (w : W) : ContDiff ℝ (51 : ℕ) (graphTrialSeedLift (read w)) :=
    (hreg w).of_le (by exact_mod_cast h51)
  have hs2 (w : W) : ContDiff ℝ 2 (graphTrialSeedLift (read w)) :=
    (hs51 w).of_le (by exact_mod_cast (by omega : 2 ≤ 51))
  have hpK : 0 < α * L * K := by positivity
  have hsub {δ : ℝ} (hδ : δ ∈ Icc 0 cap') : δ ∈ Icc 0 cap := ⟨hδ.1, hδ.2.trans hle⟩
  let shell := seedInputsShell α L ε Ω H d read
  let fb (δ : ℝ) := graphTrialSeedLift (read (u δ))
  let Gc (δ : ℝ) := graphTrialSeedLift (o.profile δ)
  let F (δ : ℝ) := seedInteriorField α L K ε Ω H d read shell (u δ)
  have h0 : (0 : ℝ) ∈ Icc 0 cap' := ⟨le_rfl, hcap'.le⟩
  have hread (w : W) (θ : Angles) {κ : ℝ} (hκ : κ ∈ Ioo low (2 * K)) (y : Space) :
      (d κ)⁻¹ * seedInteriorField α L K ε Ω H d read shell w (θ + (H κ / ε) • Ω, κ, y) =
        graphTrialSeedLift (read w) (θ, Real.sinh (radialXi α L κ) • y) :=
    seedInteriorField_seedInputsShell α L K ε Ω H d read w θ (hd κ hκ) y
  have hglue (δ : ℝ) (θ : Angles) (κ : ℝ) (hκ : κ ∈ Ioo (K / 2) (2 * K)) (y : Space) :
      fb δ (θ, Real.sinh (radialXi α L κ) • y) =
        (d κ)⁻¹ * F δ (θ + (H κ / ε) • Ω, κ, y) :=
    (hread (u δ) θ ⟨hlow'.trans hκ.1, hκ.2⟩ y).symm
  have hoverlap (δ : ℝ) (hδ : δ ∈ Icc 0 cap') (θ : Angles) (κ : ℝ)
      (hκ : κ ∈ Ioo (K / 2) (2 * K)) (y : UnitSphere) :
      Gc δ (θ, κ, (y : Space)) = seedRadialPotential α L g κ +
        (ε / 2) * (d κ)⁻¹ * F δ (θ + (H κ / ε) • Ω, κ, (y : Space)) :=
    (o.profile_interior δ hδ θ κ ⟨hlow'.trans hκ.1, hκ.2⟩ y).eq_of_nhds.trans
      (seedShellProfile_of_half_le hK Ω H d _ P _ hκ.1.le y)
  obtain ⟨charts⟩ := nonempty_seedAssemblyBallCharts_of_iteratedFDeriv_bound (ε := ε) Ω
    (univ : Set W) read hpK (by linarith only [hcut]) hC hs51
    (fun w i hi z ↦ hbound w i (hi.trans h51) z)
  obtain ⟨M, hM, hderiv⟩ := charts.exists_deriv_bound
  have hregular (δ : ℝ) (hδ : δ ∈ Icc 0 cap') :=
    seedCore_outerGraph_regular hα hL hK hcut hε.ne' Ω (by simp) (o.profile_regular δ hδ)
  refine ⟨F, ?_⟩
  refine
    { alpha_pos := hα
      scale_pos := hL
      alpha_mul_scale_lt_one := hαL
      cut_pos := hK
      scale_cut := hcut
      eps_pos := hε
      bound_nonneg := hB
      outer_lower_pos := hc₀
      outer_upper_nonneg := hC₀
      one_lt_radius := hr
      cap_pos := hcap'
      correction := ?_
      zero_overlap := ?_
      zero_ball_regular := fun z _ ↦ (hreg (u 0)).contDiffAt.of_le
        (by exact_mod_cast le_trialWaveBallOrder_two_add_three)
      outer_zero_regular := fun z hz ↦ (hregular 0 h0 z hz).of_le
        (by exact_mod_cast le_trialWaveBallOrder_two_add_three)
      ball_lipschitz := ?_
      outer_continuous := o.outer_continuous }
  · intro δ hδ
    have hδ' : δ ∈ Icc 0 cap' := ⟨hδ.1.le, hδ.2⟩
    exact
      { delta_pos := hδ.1
        period₁_pos := hL₁
        period₂_pos := hL₂
        glue := fun θ κ hκ y ↦ hglue δ θ κ hκ y
        outer_overlap := fun θ κ y hκ ↦ hoverlap δ hδ' θ κ hκ y
        fb_periodic₁ := (graphTrialSeedLift_periodic (read (u δ))).1
        fb_periodic₂ := (graphTrialSeedLift_periodic (read (u δ))).2
        Gc_periodic₁ := (graphTrialSeedLift_periodic (o.profile δ)).1
        Gc_periodic₂ := (graphTrialSeedLift_periodic (o.profile δ)).2
        fb_regular := fun z _ ↦ (hreg (u δ)).contDiffAt
        outer_regular := hregular δ hδ'
        correction_budget := hfirst δ (hsub hδ')
        cartesian_residual := hball δ (hsub hδ')
        outer_budget := o.budget δ hδ
        outer_continued := fun θ κ hκ y ↦ o.continued δ hδ' θ κ hκ y }
  · intro θ κ hκ y
    rw [seedRadialPotential_match hα hge κ y]
    change radialXi α L κ + α * seedRadialPotential α L g κ +
      α * ε / 2 * fb 0 (θ, Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc 0 (θ, κ, (y : Space))
    rw [hoverlap 0 h0 θ κ hκ y, hglue 0 θ κ hκ (y : Space)]
    ring
  · refine ⟨M * Λ, mul_nonneg hM hΛ, ?_⟩
    intro δ hδ j hj z hz
    have hδ' : δ ∈ Icc 0 cap' := ⟨hδ.1.le, hδ.2⟩
    have he : (fun w : ST ↦ fb δ (w.1 • (ε⁻¹ • Ω), similarityToHyperboloid w.2) -
        fb 0 (w.1 • (ε⁻¹ • Ω), similarityToHyperboloid w.2)) =
        seedAssemblyBallTrace ε Ω read (u δ - u 0) := by
      funext w
      simp only [seedAssemblyBallTrace, fb, graphTrialSeedLift, map_sub, Pi.sub_apply]
    rw [he]
    exact (hderiv _ (mem_univ _) j hj z hz).trans
      (by simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left (hdiff δ (hsub hδ')) hM)


end NLW
