module

public import NLW.Acoustic.GraphTrialBaseInputs
import NLW.Radial.CutScale
import NLW.Radial.HyperboloidReference
import NLW.Radial.Principal
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Base inputs (A) with scaled outer radial budgets

In `GraphTrialBaseInputs` the radial coefficient `R` of the outer profile is bounded below by one
number `m` for all `-1/4 ≤ κ ≤ K`. The radial background has `G_b' ≤ 257 / K` near the seam, so for
`K = radialCut ε → ∞` this number cannot be fixed before `ε`. Following Theorem 2, (2.8), where the
radial coefficient has size `1 / κ` up to `κ = K`, the budgets here are `c₀ / max 1 κ ≤ R ≤ C₀ / max
1 κ` on `-1/4 ≤ κ ≤ K`.

**Order of quantifiers.** The structure `GluedSeedScaledCorrectionData` is stated at fixed
parameters. The averaged frozen equation forces `δ = O(α ε B)`. So a statement for all small
`ε` first fixes the constants `B, c₀, C₀, A`, then takes `ε` small, with `K = radialCut ε`, and
last the frequency increment `δ`, small in terms of `ε` and `B`. A number `δ > 0` cannot be
fixed before `ε → 0`. `eventually_graphJoinBaseInputs_of_orderedScaledCorrection` in
`GraphTrialOrderedInputs` has this order.

* `GluedSeedScaledCorrectionData` is `GluedSeedCorrectionData` with the scaled
  outer budget.
* `GluedSeedScaledCorrectionData.toGluedSeedCorrectionData` shows that the
  scaled budget implies the one of `GluedSeedCorrectionData` with `m = c₀ / max 1 K`,
  `M = C₀`.
* `gluedGraph_full_cone_margin_of_scaled_budget`: the cone margin argument of
  `gluedGraph_full_cone_margin` still gives a positive margin and slope bounds.
* `seedRadialPotential_background_outer_budget`: satisfiability test, the
  unperturbed stationary background meets the scaled budget with `c₀ = 1`,
  `C₀ = 257`, `A = 0` at every `κ ∈ [1, K]` where the principal estimate holds.
-/

public section

open Filter Function Metric Set
open scoped ContDiff RealInnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

/-- The scaled lower budget dominates the seam value `c / max 1 K`. -/
theorem div_max_one_le_div_max_one {c κ K : ℝ} (hc : 0 ≤ c) (hκ : κ ≤ K) :
    c / max 1 K ≤ c / max 1 κ :=
  div_le_div_of_nonneg_left hc (one_pos.trans_le (le_max_left _ _)) (max_le_max le_rfl hκ)

/-- The scaled upper budget is at most its order-one value. -/
theorem div_max_one_le {C κ : ℝ} (hC : 0 ≤ C) : C / max 1 κ ≤ C :=
  div_le_self hC (le_max_left _ _)

/-- The correction data of `GluedSeedCorrectionData`, with the outer radial budget scaled as `c₀ /
max 1 κ ≤ R ≤ C₀ / max 1 κ` (Proposition 6.1 and Corollary 6.4; for the outer budget see Theorem 2).
-/
structure GluedSeedScaledCorrectionData (α L K ε δ B c₀ C₀ A L₁ L₂ : ℝ) (Ω : Angles)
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
  /-- Cartesian regularity of `fb` (Proposition 6.1). -/
  fb_regular : ∀ z : Slow, ‖z.2‖ ≤ interiorSimilarityRadius α L K →
    ContDiffAt ℝ ((trialWaveBallOrder 2 + 3 : ℕ) : ℕ∞ω) fb (z.1, similarityToHyperboloid z.2)
  /-- Regularity of the outer graph (Corollary 6.4). -/
  outer_regular : ∀ z : Slow, interiorSimilarityRadius α L K < ‖z.2‖ →
    ContDiffAt ℝ ((trialWaveBallOrder 2 + 3 : ℕ) : ℕ∞ω) (fun z : Slow ↦ outerSimilarityGraph α L
      (fun q : ℝ × ℝ × Space ↦ Gc (z.1, q.2)) (0, z.2)) z
  /-- The first-derivative smallness of the correction (Proposition 6.1). -/
  correction_budget : ∀ θ : Angles, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L K →
    let corr := fun z : ℝ × Space ↦ fb (z.1 • (ε⁻¹ • Ω) + θ, z.2)
    let x := similarityToHyperboloid y
    ‖hyperboloidDualVector x (gradient (fun u ↦ corr (0, u)) x)‖ ≤ B ∧
    |fderiv ℝ corr (0, x) (1, 0)| ≤ B
  /-- The uncut interior phase equation in Cartesian jets (Proposition 6.1). -/
  cartesian_residual : ∀ θ : Angles, ∀ y : Space, y ≠ 0 →
    ‖y‖ ≤ interiorSimilarityRadius α L K →
    ∃ b : OrthonormalBasis (Fin 3) ℝ Space,
      let corr := fun z : ℝ × Space ↦ fb (z.1 • (ε⁻¹ • Ω) + θ, z.2)
      let x := similarityToHyperboloid y
      let g := seedBallGraph α ε gb corr
      acousticInteriorResidual α δ (acousticInteriorCartesianFirst b g (0, x))
        (acousticInteriorCartesianSecond b g (0, x)) = 0
  /-- The scaled time-zero outer budget: radial coefficient of size `1 / κ` for `1 ≤ κ ≤ K` and of
  order one below (Theorem 2). -/
  outer_budget : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
    let G := fun q : ℝ × ℝ × Space ↦ Gc (q.1 • (ε⁻¹ • Ω) + θ, q.2)
    DifferentiableAt ℝ G (0, κ, (ang : Space)) ∧
    c₀ / max 1 κ ≤ phaseGraphRadial G (0, κ, (ang : Space)) ∧
    phaseGraphRadial G (0, κ, (ang : Space)) ≤ C₀ / max 1 κ ∧
    ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G 0 κ ang‖ ≤ A ∧
    α * |fderiv ℝ G (0, κ, (ang : Space)) (1, 0, 0)| ≤ 1 / 2
  /-- The continued outer phase solves the scaled phase equation (Corollary 6.4). -/
  outer_continued : ∀ θ : Angles, ∀ κ ∈ Ioo (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
    let G := fun q : ℝ × ℝ × Space ↦ Gc (q.1 • (ε⁻¹ • Ω) + θ, q.2)
    ContDiffAt ℝ 2 G (0, κ, (ang : Space)) ∧
    scaledAcousticGraphRhs α L δ G 0 κ ang = 0

/-- The scaled outer budget is the unscaled budget of `GluedSeedCorrectionData`
with the `K`-dependent lower bound `m = c₀ / max 1 K` and `M = C₀`. -/
theorem GluedSeedScaledCorrectionData.toGluedSeedCorrectionData
    {α L K ε δ B c₀ C₀ A L₁ L₂ : ℝ} {Ω : Angles} {H d Gb : ℝ → ℝ} {gb : Space → ℝ}
    {fb : Slow → ℝ} {Gc F : Angles × ℝ × Space → ℝ} (hc₀ : 0 ≤ c₀) (hC₀ : 0 ≤ C₀)
    (h : GluedSeedScaledCorrectionData α L K ε δ B c₀ C₀ A L₁ L₂ Ω H d Gb gb fb Gc F) :
    GluedSeedCorrectionData α L K ε δ B (c₀ / max 1 K) C₀ A L₁ L₂ Ω H d Gb gb fb Gc F where
  delta_pos := h.delta_pos
  period₁_pos := h.period₁_pos
  period₂_pos := h.period₂_pos
  glue := h.glue
  outer_overlap := h.outer_overlap
  fb_periodic₁ := h.fb_periodic₁
  fb_periodic₂ := h.fb_periodic₂
  Gc_periodic₁ := h.Gc_periodic₁
  Gc_periodic₂ := h.Gc_periodic₂
  fb_regular := h.fb_regular
  outer_regular := h.outer_regular
  correction_budget := h.correction_budget
  cartesian_residual := h.cartesian_residual
  outer_budget θ κ hκ ang := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h.outer_budget θ κ hκ ang
    exact ⟨h₁, (div_max_one_le_div_max_one hc₀ hκ.2).trans h₂,
      h₃.trans (div_max_one_le hC₀), h₄, h₅⟩
  outer_continued := h.outer_continued

/-- **Cone margin with scaled budgets** (Theorem 2). The argument of `gluedGraph_full_cone_margin`
applies to the scaled outer budget; the margin is positive and the slope lies in `[1/2, 3/2]` on the
whole full-cone cylinder. -/
theorem gluedGraph_full_cone_margin_of_scaled_budget {a₀ α L K ε B c c₀ C₀ A : ℝ}
    {gb : Space → ℝ} {f : ℝ × Space → ℝ} {G : ℝ × ℝ × Space → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hK : 0 < K)
    (hscale : α * L * K ≤ 1 / 2)
    (hε : 0 ≤ ε) (hB : 0 ≤ B) (hc : 0 < c)
    (hsmall : ε * B ≤ c / 3) (hbudget : α * ε * B ≤ 1)
    (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀)
    (houterSmall : α * (K * C₀ ^ 2 + 4 * A ^ 2) ≤ c₀ / max 1 K)
    (hmatch : ∀ z : ℝ × Space, (nullPlaneCoords (α * L) 1 ‖z.2‖).2 ∈ Ioo (K / 2) (2 * K) →
      interiorSimilarityGraph (seedBallGraph α ε gb f) z = outerSimilarityGraph α L G z)
    (hinterior : ∀ a > a₀, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L K →
      let x := similarityToHyperboloid y
      DifferentiableAt ℝ gb x ∧ DifferentiableAt ℝ f (a, x) ∧
      c * α ≤ 1 - ‖hyperboloidDualVector x (gradient gb x)‖ ^ 2 ∧
      ‖hyperboloidDualVector x (gradient (fun u => f (a, u)) x)‖ ≤ B ∧
      |fderiv ℝ f (a, x) (1, 0)| ≤ B)
    (houter : ∀ a > a₀, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
      DifferentiableAt ℝ G (a, κ, (ang : Space)) ∧
      c₀ / max 1 κ ≤ phaseGraphRadial G (a, κ, (ang : Space)) ∧
      phaseGraphRadial G (a, κ, (ang : Space)) ≤ C₀ / max 1 κ ∧
      ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G a κ ang‖ ≤ A ∧
      α * |fderiv ℝ G (a, κ, (ang : Space)) (1, 0, 0)| ≤ 1 / 2) :
    let ψ := seedSimilarityGraph α L K (seedBallGraph α ε gb f) G
    let R := fullConeSimilarityRadius α L
    let η := min (c * α / 8)
      ((c₀ / max 1 K) / (L * (1 + R) ^ 2 * (2 * (1 + C₀ / L))))
    1 < R ∧ 0 < η ∧ ∀ z ∈ Ioi a₀ ×ˢ Metric.ball (0 : Space) R,
      (let p := gradient (fun u => ψ (z.1, u)) z.2
       ‖p‖ + η ≤ 1 - ⟪p, z.2⟫) ∧
      1 / 2 ≤ phaseGraphSlope 1 ψ z ∧ phaseGraphSlope 1 ψ z ≤ 3 / 2 := by
  have hm : 0 < c₀ / max 1 K := div_pos hc₀ (one_pos.trans_le (le_max_left _ _))
  refine gluedGraph_full_cone_margin hα hL hαL hK hscale hε hB hc hsmall hbudget hm
    houterSmall hC₀ hmatch hinterior ?_
  intro a ha κ hκ ang
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := houter a ha κ hκ ang
  exact ⟨h₁, (div_max_one_le_div_max_one hc₀.le hκ.2).trans h₂,
    h₃.trans (div_max_one_le hC₀), h₄, h₅⟩

/-- **Satisfiability test** (Section 3.2). The unperturbed stationary background `G = G_b(κ)` meets
the scaled outer budget with `c₀ = 1`, `C₀ = 257`, `A = 0` at every `κ ≥ 1` where the principal
radial estimate `1 < κ R ≤ 257` holds. -/
theorem seedRadialPotential_background_outer_budget {α L κ a : ℝ} {g v : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hκ : 1 ≤ κ) (hg : ContDiff ℝ ∞ g) (hgv : deriv g = v)
    (hlo : 1 < κ * radialRatio α L v (radialXi α L κ))
    (hhi : κ * radialRatio α L v (radialXi α L κ) ≤ 257) (ang : UnitSphere) :
    let G := fun q : ℝ × ℝ × Space ↦ seedRadialPotential α L g q.2.1
    DifferentiableAt ℝ G (a, κ, (ang : Space)) ∧
    1 / max 1 κ ≤ phaseGraphRadial G (a, κ, (ang : Space)) ∧
    phaseGraphRadial G (a, κ, (ang : Space)) ≤ 257 / max 1 κ ∧
    ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G a κ ang‖ ≤ 0 ∧
    α * |fderiv ℝ G (a, κ, (ang : Space)) (1, 0, 0)| ≤ 1 / 2 := by
  intro G
  have hκ0 : 0 < κ := one_pos.trans_le hκ
  have hg' := (hg.differentiable (by simp) (radialXi α L κ)).hasDerivAt
  rw [hgv] at hg'
  have hd := hasDerivAt_seedRadialPotential hα hL hκ0 hg'
  let r := radialRatio α L v (radialXi α L κ)
  let p : ℝ × ℝ × Space := (a, κ, (ang : Space))
  have hproj : HasFDerivAt (fun q : ℝ × ℝ × Space ↦ q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ Space).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))) p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  have hG : HasFDerivAt G ((r / 2) • ((ContinuousLinearMap.fst ℝ ℝ Space).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space)))) p :=
    hd.comp_hasFDerivAt p hproj
  have hκd : fderiv ℝ G p (0, 1, 0) = r / 2 := by
    rw [hG.fderiv]
    simp
  have htd : fderiv ℝ G p (1, 0, 0) = 0 := by
    rw [hG.fderiv]
    simp
  have hrad : phaseGraphRadial G p = r := by
    rw [phaseGraphRadial, hκd]
    ring
  have h0 : gradient (fun y : Space ↦ G (a, κ, y)) (ang : Space) = 0 := by
    show gradient (fun _ : Space ↦ seedRadialPotential α L g κ) (ang : Space) = 0
    simp [gradient]
  have hang : phaseGraphAngularGradient (nullSphereRadius (α * L)) G a κ ang = 0 := by
    simp only [phaseGraphAngularGradient, sphericalGradientAtRadius, sphericalGradientAt, h0,
      inner_zero_right, zero_smul, sub_zero, smul_zero]
  have hmax : max 1 κ = κ := max_eq_right hκ
  refine ⟨hG.differentiableAt, ?_, ?_, ?_, ?_⟩
  · change 1 / max 1 κ ≤ phaseGraphRadial G p
    rw [hrad, hmax, div_le_iff₀ hκ0]
    change 1 < κ * r at hlo
    linarith only [hlo]
  · change phaseGraphRadial G p ≤ 257 / max 1 κ
    rw [hrad, hmax, le_div_iff₀ hκ0]
    change κ * r ≤ 257 at hhi
    linarith only [hhi]
  · rw [hang, norm_zero]
  · change α * |fderiv ℝ G p (1, 0, 0)| ≤ 1 / 2
    rw [htd, abs_zero, mul_zero]
    norm_num

end NLW
