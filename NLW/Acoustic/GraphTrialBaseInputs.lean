module

public import NLW.Acoustic.ConditionalFiniteTimeBlowup
public import NLW.Acoustic.GraphTrialGluedBase
public import NLW.Acoustic.GraphTrialSeedBackground
public import NLW.Acoustic.GraphTrialSeedFixedPoint
import NLW.Radial.JetBox

/-! # Base inputs (A) from the glued seed

The glued frozen base `graphTrialGluedBase` of Section 6.1 is packaged as the group (A) predicate
`GraphJoinBaseInputs` of `ConditionalFiniteTimeBlowup`.

* `GluedSeedData` collects all facts on the seed `(gb, fb, Gc)` used by
  `graphTrialGluedBase_endpoint_inputs_of_timeZero`, together with the positive
  periods, `0 < δ` and regularity of order `trialWaveBallOrder 2 + 3`.
* `GluedSeedData.graphJoinBaseInputs` gives `GraphJoinBaseInputs` on every ball of
  radius `r ∈ (1, fullConeSimilarityRadius α L]`.
* `graphTrialSeed_hfix_of_cartesian_residual_field` restates the fixed-point
  readout of `GraphTrialSeedFixedPoint` for the Cartesian ball field `fb`.
* `GluedSeedCorrectionData` keeps only the facts on the correction `(fb, Gc)`;
  the radial background of `GraphTrialSeedBackground` supplies the rest
  (`gluedSeedData_of_correction`).

The lower radial budget `m` of `GluedSeedCorrectionData` is a parameter at fixed `K`. The
slope of the background at the seam is of size `1/K`, so in a statement for `K → ∞` the
number `m` cannot be fixed before `K`; it is at most of size `1/K` too.
`GraphTrialScaledInputs` states the budgets in this form.
-/

public section

open Filter Function Metric Set
open scoped ContDiff RealInnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

/-- The regularity order `trialWaveBallOrder 2 + 3` of group (A) is at least `2`. -/
theorem two_le_gluedSeedOrder :
    (2 : ℕ∞ω) ≤ ((trialWaveBallOrder 2 + 3 : ℕ) : ℕ∞ω) := by
  exact_mod_cast (show 2 ≤ trialWaveBallOrder 2 + 3 by omega)

/-- All facts on the glued seed `(gb, fb, Gc)` used for the group (A) inputs (Proposition 6.1 and
Corollary 6.4, with budgets for the correction and for the first derivatives). -/
structure GluedSeedData (α L K ε δ B c m M A L₁ L₂ : ℝ) (Ω : Angles) (H d Gb : ℝ → ℝ)
    (gb : Space → ℝ) (fb : Slow → ℝ) (Gc F : Angles × ℝ × Space → ℝ) : Prop where
  /-- The exponent parameter `α = 2 / (p - 1)` is positive (Section 2.1). -/
  alpha_pos : 0 < α
  /-- The scale `L` is positive (Section 2.1). -/
  scale_pos : 0 < L
  /-- The cone radius stays below one (Section 2.1). -/
  alpha_mul_scale_lt_one : α * L < 1
  /-- The gluing null coordinate `K` (`κ₊` in (2.5)) is positive. -/
  cut_pos : 0 < K
  /-- The gluing radius lies in the interior (Section 5.1). -/
  scale_cut : α * L * K ≤ 1 / 2
  /-- The wavelength `ε` is positive (Section 2.1). -/
  eps_pos : 0 < ε
  /-- The rate `δ` is positive (Section 2.1). -/
  delta_pos : 0 < δ
  /-- The first angular period is positive (Theorem 2). -/
  period₁_pos : 0 < L₁
  /-- The second angular period is positive (Theorem 2). -/
  period₂_pos : 0 < L₂
  /-- The correction bound is nonnegative (Lemma 6.2). -/
  bound_nonneg : 0 ≤ B
  /-- The background spacelike gap constant is positive (Lemma 3.3). -/
  gap_pos : 0 < c
  /-- Numerical reserve: the correction is small against the gap (Lemma 6.2). -/
  small : ε * B ≤ c / 3
  /-- Numerical reserve for the interior budget (Lemma 6.2). -/
  budget : α * ε * B ≤ 1
  /-- The outer radial lower bound is positive (Theorem 2). -/
  outer_lower_pos : 0 < m
  /-- Numerical reserve for the outer budget (Theorem 2). -/
  outer_small : α * (K * M ^ 2 + 4 * A ^ 2) ≤ m
  /-- The outer radial upper bound is nonnegative (Theorem 2). -/
  outer_upper_nonneg : 0 ≤ M
  /-- The ball background matches the outer radial potential on the overlap (Section 3.1). -/
  background_overlap : ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
    gb (Real.sinh (radialXi α L κ) • (ang : Space)) = radialXi α L κ + α * Gb κ
  /-- The ball field is the conjugated outer field on the overlap, as in (5.2). -/
  glue : ∀ θ : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
    fb (θ, Real.sinh (radialXi α L κ) • (ang : Space)) =
      (d κ)⁻¹ * F (θ + (H κ / ε) • Ω, κ, (ang : Space))
  /-- The outer profile is the background plus the conjugated outer field on the overlap (Section
  6.1). -/
  outer_overlap : ∀ θ : Angles, ∀ κ : ℝ, ∀ ang : UnitSphere, κ ∈ Ioo (K / 2) (2 * K) →
    Gc (θ, κ, (ang : Space)) =
      Gb κ + (ε / 2) * (d κ)⁻¹ * F (θ + (H κ / ε) • Ω, κ, (ang : Space))
  /-- `fb` has the first angular period (Section 6.1). -/
  fb_periodic₁ : Periodic fb ((L₁, 0), 0)
  /-- `fb` has the second angular period (Section 6.1). -/
  fb_periodic₂ : Periodic fb ((0, L₂), 0)
  /-- `Gc` has the first angular period (Section 6.1). -/
  Gc_periodic₁ : Periodic Gc ((L₁, 0), 0)
  /-- `Gc` has the second angular period (Section 6.1). -/
  Gc_periodic₂ : Periodic Gc ((0, L₂), 0)
  /-- Regularity of the ball graph of order `trialWaveBallOrder 2 + 3` (Proposition 6.1). -/
  ball_regular : ∀ z : Slow, ‖z.2‖ ≤ interiorSimilarityRadius α L K →
    ContDiffAt ℝ ((trialWaveBallOrder 2 + 3 : ℕ) : ℕ∞ω) (fun z : Slow ↦ interiorSimilarityGraph
      (seedBallGraph α ε gb (fun w : ℝ × Space ↦ fb (z.1, w.2))) (0, z.2)) z
  /-- Regularity of the outer graph of order `trialWaveBallOrder 2 + 3` (Corollary 6.4). -/
  outer_regular : ∀ z : Slow, interiorSimilarityRadius α L K < ‖z.2‖ →
    ContDiffAt ℝ ((trialWaveBallOrder 2 + 3 : ℕ) : ℕ∞ω) (fun z : Slow ↦ outerSimilarityGraph α L
      (fun q : ℝ × ℝ × Space ↦ Gc (z.1, q.2)) (0, z.2)) z
  /-- The time-zero interior budget on every orbit (Proposition 6.1). -/
  interior_budget : ∀ θ : Angles, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L K →
    let corr := fun z : ℝ × Space ↦ fb (z.1 • (ε⁻¹ • Ω) + θ, z.2)
    let x := similarityToHyperboloid y
    DifferentiableAt ℝ gb x ∧ DifferentiableAt ℝ corr (0, x) ∧
    c * α ≤ 1 - ‖hyperboloidDualVector x (gradient gb x)‖ ^ 2 ∧
    ‖hyperboloidDualVector x (gradient (fun u ↦ corr (0, u)) x)‖ ≤ B ∧
    |fderiv ℝ corr (0, x) (1, 0)| ≤ B
  /-- The time-zero outer budget on every orbit (Theorem 2). -/
  outer_budget : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
    let G := fun q : ℝ × ℝ × Space ↦ Gc (q.1 • (ε⁻¹ • Ω) + θ, q.2)
    DifferentiableAt ℝ G (0, κ, (ang : Space)) ∧
    m ≤ phaseGraphRadial G (0, κ, (ang : Space)) ∧
    phaseGraphRadial G (0, κ, (ang : Space)) ≤ M ∧
    ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G 0 κ ang‖ ≤ A ∧
    α * |fderiv ℝ G (0, κ, (ang : Space)) (1, 0, 0)| ≤ 1 / 2
  /-- The polar readout of the interior fixed point (Proposition 6.1). -/
  interior_fixedPoint : ∀ θ : Angles, ∀ y : Space, y ≠ 0 →
    ‖y‖ ≤ interiorSimilarityRadius α L K →
    let corr := fun z : ℝ × Space ↦ fb (z.1 • (ε⁻¹ • Ω) + θ, z.2)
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
          -acousticInteriorResidual α δ p J / t
  /-- The continued outer phase solves the scaled phase equation (Corollary 6.4). -/
  outer_continued : ∀ θ : Angles, ∀ κ ∈ Ioo (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
    let G := fun q : ℝ × ℝ × Space ↦ Gc (q.1 • (ε⁻¹ • Ω) + θ, q.2)
    ContDiffAt ℝ 2 G (0, κ, (ang : Space)) ∧
    scaledAcousticGraphRhs α L δ G 0 κ ang = 0

/-- **Group (A) from the glued seed** (Proposition 6.1 and Corollary 6.4). With `α = 2 / (p - 1)`,
the glued base satisfies `GraphJoinBaseInputs` with rate `ε⁻¹ • Ω` on every ball of radius `r ∈ (1,
fullConeSimilarityRadius α L]`, for some positive margin `η`. -/
theorem GluedSeedData.graphJoinBaseInputs {p : ℕ} {L K ε δ B c m M A L₁ L₂ : ℝ}
    {Ω : Angles} {H d Gb : ℝ → ℝ} {gb : Space → ℝ} {fb : Slow → ℝ}
    {Gc F : Angles × ℝ × Space → ℝ}
    (h : GluedSeedData (2 / ((p : ℝ) - 1)) L K ε δ B c m M A L₁ L₂ Ω H d Gb gb fb Gc F)
    {r : ℝ} (hr : 1 < r) (hrR : r ≤ fullConeSimilarityRadius (2 / ((p : ℝ) - 1)) L) :
    ∃ η, GraphJoinBaseInputs p (ε⁻¹ • Ω) L₁ L₂ δ r η
      (graphTrialGluedBase (2 / ((p : ℝ) - 1)) L K ε gb fb Gc) := by
  obtain ⟨η, hη, -, hb, hper, hmarg, heq⟩ :=
    graphTrialGluedBase_endpoint_inputs_of_timeZero (δ := δ) (L₁ := L₁) (L₂ := L₂)
      two_le_gluedSeedOrder h.alpha_pos h.scale_pos h.alpha_mul_scale_lt_one h.cut_pos
      h.scale_cut h.eps_pos h.bound_nonneg h.gap_pos h.small h.budget h.outer_lower_pos
      h.outer_small h.outer_upper_nonneg h.background_overlap h.glue h.outer_overlap
      h.fb_periodic₁ h.fb_periodic₂ h.Gc_periodic₁ h.Gc_periodic₂ h.ball_regular
      h.outer_regular h.interior_budget h.outer_budget h.interior_fixedPoint h.outer_continued
  have hsub (y : Space) (hy : y ∈ ball (0 : Space) r) :
      y ∈ ball (0 : Space) (fullConeSimilarityRadius (2 / ((p : ℝ) - 1)) L) :=
    ball_subset_ball hrR hy
  exact ⟨η, h.period₁_pos, h.period₂_pos, h.delta_pos, hr, hη, hb, hper,
    fun θ y hy ↦ hmarg θ y (hsub y hy), fun θ y hy hy₀ ↦ heq θ y (hsub y hy) hy₀⟩

/-- The full-cone radius of the glued seed exceeds one, and group (A) holds on the
full ball of that radius. -/
theorem GluedSeedData.graphJoinBaseInputs_fullCone {p : ℕ} {L K ε δ B c m M A L₁ L₂ : ℝ}
    {Ω : Angles} {H d Gb : ℝ → ℝ} {gb : Space → ℝ} {fb : Slow → ℝ}
    {Gc F : Angles × ℝ × Space → ℝ}
    (h : GluedSeedData (2 / ((p : ℝ) - 1)) L K ε δ B c m M A L₁ L₂ Ω H d Gb gb fb Gc F) :
    ∃ η, GraphJoinBaseInputs p (ε⁻¹ • Ω) L₁ L₂ δ
      (fullConeSimilarityRadius (2 / ((p : ℝ) - 1)) L) η
      (graphTrialGluedBase (2 / ((p : ℝ) - 1)) L K ε gb fb Gc) := by
  obtain ⟨-, -, hR, -⟩ :=
    graphTrialGluedBase_endpoint_inputs_of_timeZero (δ := δ) (L₁ := L₁) (L₂ := L₂)
      two_le_gluedSeedOrder h.alpha_pos h.scale_pos h.alpha_mul_scale_lt_one h.cut_pos
      h.scale_cut h.eps_pos h.bound_nonneg h.gap_pos h.small h.budget h.outer_lower_pos
      h.outer_small h.outer_upper_nonneg h.background_overlap h.glue h.outer_overlap
      h.fb_periodic₁ h.fb_periodic₂ h.Gc_periodic₁ h.Gc_periodic₂ h.ball_regular
      h.outer_regular h.interior_budget h.outer_budget h.interior_fixedPoint h.outer_continued
  exact h.graphJoinBaseInputs hR le_rfl

private theorem sinh_seedHyperboloidRadius_eq_norm (x : Space) :
    Real.sinh (seedHyperboloidRadius x) = ‖x‖ := by
  rw [seedHyperboloidRadius, ← Real.arsinh, Real.sinh_arsinh]

/-- Any Cartesian ball field read along an orbit is a `seedBallCorrection`, with
zero shift, unit amplitude and the outer field obtained by the polar readback. -/
theorem seedBallCorrection_cartesian_eq {α L ε : ℝ} (hα : 0 < α) (hL : 0 < L)
    (Ω r θ : Angles) (fb : Slow → ℝ) :
    seedBallCorrection α L ε Ω (fun a ↦ a • r + θ) (fun _ ↦ 0) (fun _ ↦ 1)
        (fun q : Angles × ℝ × Space ↦ fb (q.1, Real.sinh (radialXi α L q.2.1) • q.2.2)) =
      fun z : ℝ × Space ↦ fb (z.1 • r + θ, z.2) := by
  funext z
  have hx : ‖z.2‖ • (sphereNormalize z.2 : Space) = z.2 := by
    by_cases hz : z.2 = 0
    · simp only [hz, norm_zero, zero_smul]
    · rw [coe_sphereNormalize_of_ne_zero hz, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
  simp only [seedBallCorrection, acousticOuterFieldToBall, radialXi_radialKappa hα hL,
    sinh_seedHyperboloidRadius_eq_norm, hx, zero_div, zero_smul, add_zero, inv_one, one_mul]

/-- **The equation of the seed inside the cone** (Proposition 6.1), restating
`graphTrialSeed_hfix_of_cartesian_residual` for the Cartesian ball field `fb`: the uncut Cartesian
residual of the seed gives the polar fixed-point readout `GluedSeedData.interior_fixedPoint` at one
point. -/
theorem graphTrialSeed_hfix_of_cartesian_residual_field
    {α L K ε δ B c : ℝ} {Ω θ : Angles} {gb : Space → ℝ} {fb : Slow → ℝ} {y : Space}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hαL : α * L < 1)
    (hε : 0 < ε) (hB : 0 ≤ B) (hc : 0 < c)
    (hsmall : ε * B ≤ c / 3) (hbudget : α * ε * B ≤ 1)
    (hy : y ≠ 0) (hyK : ‖y‖ ≤ interiorSimilarityRadius α L K)
    (b : OrthonormalBasis (Fin 3) ℝ Space) :
    let corr := fun z : ℝ × Space ↦ fb (z.1 • (ε⁻¹ • Ω) + θ, z.2)
    let x := similarityToHyperboloid y
    let g := seedBallGraph α ε gb corr
    ContDiffAt ℝ 2 gb x → ContDiffAt ℝ 2 corr (0, x) →
    c * α ≤ 1 - ‖hyperboloidDualVector x (gradient gb x)‖ ^ 2 →
    ‖hyperboloidDualVector x (gradient (fun w ↦ corr (0, w)) x)‖ ≤ B →
    |fderiv ℝ corr (0, x) (1, 0)| ≤ B →
    acousticInteriorResidual α δ (acousticInteriorCartesianFirst b g (0, x))
        (acousticInteriorCartesianSecond b g (0, x)) = 0 →
    let V := acousticInteriorPolarProfile α L g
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
            -acousticInteriorResidual α δ p J / t := by
  have key := graphTrialSeed_hfix_of_cartesian_residual (θ := θ) (Ω := Ω) (δ := δ) (gb := gb)
    (H := fun _ ↦ 0) (d := fun _ ↦ 1)
    (F := fun q : Angles × ℝ × Space ↦ fb (q.1, Real.sinh (radialXi α L q.2.1) • q.2.2))
    hα hL hK hαL hε hB hc hsmall hbudget hy hyK b
  rw [seedBallCorrection_cartesian_eq hα hL] at key
  exact key

/-- The facts on the correction `(fb, Gc)` alone; the radial background (`GraphTrialSeedBackground`)
supplies all remaining fields of `GluedSeedData` (Section 6.1). -/
structure GluedSeedCorrectionData (α L K ε δ B m M A L₁ L₂ : ℝ) (Ω : Angles)
    (H d Gb : ℝ → ℝ) (gb : Space → ℝ) (fb : Slow → ℝ) (Gc F : Angles × ℝ × Space → ℝ) :
    Prop where
  /-- The rate `δ` is positive (Section 2.1). -/
  delta_pos : 0 < δ
  /-- The first angular period is positive (Theorem 2). -/
  period₁_pos : 0 < L₁
  /-- The second angular period is positive (Theorem 2). -/
  period₂_pos : 0 < L₂
  /-- The ball field is the conjugated outer field on the overlap, as in (5.2). -/
  glue : ∀ θ : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
    fb (θ, Real.sinh (radialXi α L κ) • (ang : Space)) =
      (d κ)⁻¹ * F (θ + (H κ / ε) • Ω, κ, (ang : Space))
  /-- The outer profile is the background plus the conjugated outer field on the overlap (Section
  6.1). -/
  outer_overlap : ∀ θ : Angles, ∀ κ : ℝ, ∀ ang : UnitSphere, κ ∈ Ioo (K / 2) (2 * K) →
    Gc (θ, κ, (ang : Space)) =
      Gb κ + (ε / 2) * (d κ)⁻¹ * F (θ + (H κ / ε) • Ω, κ, (ang : Space))
  /-- `fb` has the first angular period (Section 6.1). -/
  fb_periodic₁ : Periodic fb ((L₁, 0), 0)
  /-- `fb` has the second angular period (Section 6.1). -/
  fb_periodic₂ : Periodic fb ((0, L₂), 0)
  /-- `Gc` has the first angular period (Section 6.1). -/
  Gc_periodic₁ : Periodic Gc ((L₁, 0), 0)
  /-- `Gc` has the second angular period (Section 6.1). -/
  Gc_periodic₂ : Periodic Gc ((0, L₂), 0)
  /-- Cartesian regularity of `fb` of order `trialWaveBallOrder 2 + 3` at the hyperboloid points of
  the inner ball (Proposition 6.1). -/
  fb_regular : ∀ z : Slow, ‖z.2‖ ≤ interiorSimilarityRadius α L K →
    ContDiffAt ℝ ((trialWaveBallOrder 2 + 3 : ℕ) : ℕ∞ω) fb (z.1, similarityToHyperboloid z.2)
  /-- Regularity of the outer graph of order `trialWaveBallOrder 2 + 3` (Corollary 6.4). -/
  outer_regular : ∀ z : Slow, interiorSimilarityRadius α L K < ‖z.2‖ →
    ContDiffAt ℝ ((trialWaveBallOrder 2 + 3 : ℕ) : ℕ∞ω) (fun z : Slow ↦ outerSimilarityGraph α L
      (fun q : ℝ × ℝ × Space ↦ Gc (z.1, q.2)) (0, z.2)) z
  /-- The first-derivative smallness of the correction on every orbit (Proposition 6.1). -/
  correction_budget : ∀ θ : Angles, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L K →
    let corr := fun z : ℝ × Space ↦ fb (z.1 • (ε⁻¹ • Ω) + θ, z.2)
    let x := similarityToHyperboloid y
    ‖hyperboloidDualVector x (gradient (fun u ↦ corr (0, u)) x)‖ ≤ B ∧
    |fderiv ℝ corr (0, x) (1, 0)| ≤ B
  /-- The seed solves the uncut interior phase equation in Cartesian jets at every punctured inner
  point (Proposition 6.1, the fixed point). -/
  cartesian_residual : ∀ θ : Angles, ∀ y : Space, y ≠ 0 →
    ‖y‖ ≤ interiorSimilarityRadius α L K →
    ∃ b : OrthonormalBasis (Fin 3) ℝ Space,
      let corr := fun z : ℝ × Space ↦ fb (z.1 • (ε⁻¹ • Ω) + θ, z.2)
      let x := similarityToHyperboloid y
      let g := seedBallGraph α ε gb corr
      acousticInteriorResidual α δ (acousticInteriorCartesianFirst b g (0, x))
        (acousticInteriorCartesianSecond b g (0, x)) = 0
  /-- The time-zero outer budget on every orbit (Theorem 2). -/
  outer_budget : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
    let G := fun q : ℝ × ℝ × Space ↦ Gc (q.1 • (ε⁻¹ • Ω) + θ, q.2)
    DifferentiableAt ℝ G (0, κ, (ang : Space)) ∧
    m ≤ phaseGraphRadial G (0, κ, (ang : Space)) ∧
    phaseGraphRadial G (0, κ, (ang : Space)) ≤ M ∧
    ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G 0 κ ang‖ ≤ A ∧
    α * |fderiv ℝ G (0, κ, (ang : Space)) (1, 0, 0)| ≤ 1 / 2
  /-- The continued outer phase solves the scaled phase equation (Corollary 6.4). -/
  outer_continued : ∀ θ : Angles, ∀ κ ∈ Ioo (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
    let G := fun q : ℝ × ℝ × Space ↦ Gc (q.1 • (ε⁻¹ • Ω) + θ, q.2)
    ContDiffAt ℝ 2 G (0, κ, (ang : Space)) ∧
    scaledAcousticGraphRhs α L δ G 0 κ ang = 0

private theorem gluedSeed_corr_contDiffAt {n : ℕ∞ω} {fb : Slow → ℝ} {r θ : Angles}
    {x : Space} (h : ContDiffAt ℝ n fb (θ, x)) :
    ContDiffAt ℝ n (fun z : ℝ × Space ↦ fb (z.1 • r + θ, z.2)) (0, x) := by
  have hφ : ContDiffAt ℝ n (fun z : ℝ × Space ↦ (z.1 • r + θ, z.2)) (0, x) :=
    ((contDiffAt_fst.smul contDiffAt_const).add contDiffAt_const).prodMk contDiffAt_snd
  have h' : ContDiffAt ℝ n fb ((fun z : ℝ × Space ↦ (z.1 • r + θ, z.2)) (0, x)) := by
    simpa only [zero_smul, zero_add] using h
  exact h'.comp (0, x) hφ

/-- The radial background `gb = hyperboloidReferenceHeight g` with gap constant `c = 1` and the
numerical reserves turn the correction data into `GluedSeedData` (Section 6.1). -/
theorem gluedSeedData_of_correction {α L K ε δ B m M A L₁ L₂ : ℝ} {Ω : Angles}
    {H d Gb g : ℝ → ℝ} {fb : Slow → ℝ} {Gc F : Angles × ℝ × Space → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2)
    (hε : 0 < ε) (hB : 0 ≤ B) (hsmall : ε * B ≤ 1 / 3) (hbudget : α * ε * B ≤ 1)
    (hm : 0 < m) (houter : α * (K * M ^ 2 + 4 * A ^ 2) ≤ m) (hM : 0 ≤ M)
    (hg : ContDiff ℝ ∞ g) (he : Function.Even g)
    (hGb : ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
      hyperboloidReferenceHeight g (Real.sinh (radialXi α L κ) • (ang : Space)) =
        radialXi α L κ + α * Gb κ)
    (hgap : ∀ y : Space, let x := similarityToHyperboloid y
      DifferentiableAt ℝ (hyperboloidReferenceHeight g) x ∧
        1 * α ≤ 1 - ‖hyperboloidDualVector x (gradient (hyperboloidReferenceHeight g) x)‖ ^ 2)
    (h : GluedSeedCorrectionData α L K ε δ B m M A L₁ L₂ Ω H d Gb
      (hyperboloidReferenceHeight g) fb Gc F) :
    GluedSeedData α L K ε δ B 1 m M A L₁ L₂ Ω H d Gb (hyperboloidReferenceHeight g) fb Gc F := by
  have hgb2 : ContDiff ℝ 2 (hyperboloidReferenceHeight g) :=
    (contDiff_hyperboloidReferenceHeight hg he).of_le (by simp)
  have hcorr (θ : Angles) (y : Space) (hy : ‖y‖ ≤ interiorSimilarityRadius α L K) :
      ContDiffAt ℝ 2 (fun z : ℝ × Space ↦ fb (z.1 • (ε⁻¹ • Ω) + θ, z.2))
        (0, similarityToHyperboloid y) :=
    (gluedSeed_corr_contDiffAt (h.fb_regular (θ, y) hy)).of_le two_le_gluedSeedOrder
  refine ⟨hα, hL, hαL, hK, hscale, hε, h.delta_pos, h.period₁_pos, h.period₂_pos, hB,
    one_pos, hsmall, hbudget, hm, houter, hM, hGb, h.glue, h.outer_overlap, h.fb_periodic₁,
    h.fb_periodic₂, h.Gc_periodic₁, h.Gc_periodic₂, ?_, h.outer_regular, ?_, h.outer_budget,
    ?_, h.outer_continued⟩
  · intro z hz
    exact seed_interior_chart_regular_of_radial_background (by simp) hα hL hK hg he hz
      (h.fb_regular z hz)
  · intro θ y hy
    exact ⟨(hgap y).1, (hcorr θ y hy).differentiableAt (by simp), (hgap y).2,
      (h.correction_budget θ y hy).1, (h.correction_budget θ y hy).2⟩
  · intro θ y hy₀ hy
    obtain ⟨b, hres⟩ := h.cartesian_residual θ y hy₀ hy
    exact graphTrialSeed_hfix_of_cartesian_residual_field hα hL hK hαL hε hB one_pos
      hsmall hbudget hy₀ hy b hgb2.contDiffAt (hcorr θ y hy) (hgap y).2
      (h.correction_budget θ y hy).1 (h.correction_budget θ y hy).2 hres

end NLW
