module

public import NLW.Acoustic.GraphTrialScaledInputs
public import NLW.Acoustic.VanishCloseSlopeCharts
public import NLW.Radial.CutScale
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The seed in the form of the interior existence proposition

Proposition 6.1 gives the phase inside the surface `ŝ = ŝ₁ + 1/4`, with an error `O(α ε^K)` in `g`
in the hyperbolic metric for `κ ≥ κ₊` and `O(ε^K)` in `G` for `κ ≤ κ₊`, through a prescribed order.
The data here are different: they are for continued damped jet data (`δ > 0`, continuation to `κ =
-1 / 4`). The continuation is in Corollary 6.4, and Proposition 6.1 alone does not provide it. The
statements below are conditional conversions of such data. The slopes along the paths of Section 7
use two derivatives of this error, whereas `GluedSeedScaledCorrectionData` records only first-order
budgets.

* `GluedSeedJetData`: continued damped seed data with all jets of order at most `J` of the ball
  correction `fb` and of `Gc - Ga` at most `σ`; here `Ga` is the approximate outer profile, with the
  first-order bounds of Theorem 2.
* `GluedSeedJetData.toGluedSeedScaledCorrectionData`: it implies the scaled
  correction data, with explicit budgets.
* `GluedSeedJetData.abs_slow_deriv_le`: `|∂ₐG| ≤ A₁ + σ ‖ε⁻¹Ω‖`.
* `eventually_gluedSeedScaledCorrectionData_of_jetData`: the implication with
  `σ = ε ^ a`, `a ≥ 2`, for all small `ε` after the numerical and angular
  constants.
-/

public section

open Filter Function Metric Set
open scoped ContDiff RealInnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

/-- Continued damped jet data for the glued seed, with jet bounds of the form in Proposition 6.1.
The structure requires `δ > 0` and continuation to `κ = -1 / 4`, so it is not the conclusion of
Proposition 6.1. The correction in the ball is `(α ε / 2) fb`, so the bound `σ` on the jets of `fb`
is the bound `α ε σ / 2` on those of `g - g_b`. -/
structure GluedSeedJetData (J : ℕ) (α L K ε δ σ c₁ C₁ A A₁ L₁ L₂ : ℝ) (Ω : Angles)
    (H d Gb : ℝ → ℝ) (gb : Space → ℝ) (fb : Slow → ℝ) (Gc F Ga : Angles × ℝ × Space → ℝ) :
    Prop where
  /-- The frequency increment is positive (Section 2.1). -/
  delta_pos : 0 < δ
  /-- The first angular period is positive. -/
  period₁_pos : 0 < L₁
  /-- The second angular period is positive. -/
  period₂_pos : 0 < L₂
  /-- The ball field is the conjugated outer field on the overlap. -/
  glue : ∀ θ : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
    fb (θ, Real.sinh (radialXi α L κ) • (ang : Space)) =
      (d κ)⁻¹ * F (θ + (H κ / ε) • Ω, κ, (ang : Space))
  /-- The outer profile is the background plus the conjugated outer field on the overlap. -/
  outer_overlap : ∀ θ : Angles, ∀ κ : ℝ, ∀ ang : UnitSphere, κ ∈ Ioo (K / 2) (2 * K) →
    Gc (θ, κ, (ang : Space)) =
      Gb κ + (ε / 2) * (d κ)⁻¹ * F (θ + (H κ / ε) • Ω, κ, (ang : Space))
  /-- `fb` has the first angular period. -/
  fb_periodic₁ : Periodic fb ((L₁, 0), 0)
  /-- `fb` has the second angular period. -/
  fb_periodic₂ : Periodic fb ((0, L₂), 0)
  /-- `Gc` has the first angular period. -/
  Gc_periodic₁ : Periodic Gc ((L₁, 0), 0)
  /-- `Gc` has the second angular period. -/
  Gc_periodic₂ : Periodic Gc ((0, L₂), 0)
  /-- Cartesian regularity of `fb` (Proposition 6.1). -/
  fb_regular : ∀ z : Slow, ‖z.2‖ ≤ interiorSimilarityRadius α L K →
    ContDiffAt ℝ ((trialWaveBallOrder 2 + 3 : ℕ) : ℕ∞ω) fb (z.1, similarityToHyperboloid z.2)
  /-- Regularity of the outer graph (Corollary 6.4). -/
  outer_regular : ∀ z : Slow, interiorSimilarityRadius α L K < ‖z.2‖ →
    ContDiffAt ℝ ((trialWaveBallOrder 2 + 3 : ℕ) : ℕ∞ω) (fun z : Slow ↦ outerSimilarityGraph α L
      (fun q : ℝ × ℝ × Space ↦ Gc (z.1, q.2)) (0, z.2)) z
  /-- The uncut interior acoustic equation (3.2) in Cartesian jets. -/
  cartesian_residual : ∀ θ : Angles, ∀ y : Space, y ≠ 0 →
    ‖y‖ ≤ interiorSimilarityRadius α L K →
    ∃ b : OrthonormalBasis (Fin 3) ℝ Space,
      let corr := fun z : ℝ × Space ↦ fb (z.1 • (ε⁻¹ • Ω) + θ, z.2)
      let x := similarityToHyperboloid y
      let g := seedBallGraph α ε gb corr
      acousticInteriorResidual α δ (acousticInteriorCartesianFirst b g (0, x))
        (acousticInteriorCartesianSecond b g (0, x)) = 0
  /-- The continued outer phase solves the scaled acoustic equation. -/
  outer_continued : ∀ θ : Angles, ∀ κ ∈ Ioo (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
    let G := fun q : ℝ × ℝ × Space ↦ Gc (q.1 • (ε⁻¹ • Ω) + θ, q.2)
    ContDiffAt ℝ 2 G (0, κ, (ang : Space)) ∧
    scaledAcousticGraphRhs α L δ G 0 κ ang = 0
  /-- The jets of the ball correction in regular hyperbolic charts (Proposition 6.1). -/
  ball_jets : ∀ j ≤ J, ∀ θ : Angles, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L K →
    ‖iteratedFDeriv ℝ j (seedBallChart fb θ (similarityToHyperboloid y)) 0‖ ≤ σ
  /-- Regularity of the outer profile on the closed outer interval. -/
  outer_profile_regular : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
    ContDiffAt ℝ (max J 1 : ℕ) Gc (θ, κ, (ang : Space))
  /-- Regularity of the approximate outer profile. -/
  approx_regular : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
    ContDiffAt ℝ (max J 1 : ℕ) Ga (θ, κ, (ang : Space))
  /-- The jets of the outer error in `κ` and the round metric of `S_J` (Proposition 6.1). -/
  outer_jets : ∀ j ≤ J, ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
    ‖iteratedFDeriv ℝ j
      (seedOuterChart (nullSphereRadius (α * L)) (fun q ↦ Gc q - Ga q) θ κ ang) 0‖ ≤ σ
  /-- The first-order bounds of (2.7), (2.8) and (2.9) for the approximate outer profile. -/
  approx_budget : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
    let G := fun q : ℝ × ℝ × Space ↦ Ga (q.1 • (ε⁻¹ • Ω) + θ, q.2)
    c₁ / max 1 κ ≤ phaseGraphRadial G (0, κ, (ang : Space)) ∧
    phaseGraphRadial G (0, κ, (ang : Space)) ≤ C₁ / max 1 κ ∧
    ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G 0 κ ang‖ ≤ A ∧
    |fderiv ℝ G (0, κ, (ang : Space)) (1, 0, 0)| ≤ A₁

/-- The first jet of a function at the origin is bounded by the second listed jet. -/
private theorem norm_fderiv_le_of_iterated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {J : ℕ} {σ : ℝ} (hJ : 1 ≤ J)
    (h : ∀ j ≤ J, ‖iteratedFDeriv ℝ j f 0‖ ≤ σ) : ‖fderiv ℝ f 0‖ ≤ σ := by
  rw [← norm_iteratedFDeriv_one]
  exact h 1 hJ

section

variable {J : ℕ} {α L K ε δ σ c₁ C₁ A A₁ L₁ L₂ : ℝ} {Ω : Angles} {H d Gb : ℝ → ℝ}
  {gb : Space → ℝ} {fb : Slow → ℝ} {Gc F Ga : Angles × ℝ × Space → ℝ}

/-- First-order comparison of the outer profile with its approximation, on an
orbit of the time angles: radial coefficient, angular gradient and slow derivative. -/
theorem GluedSeedJetData.outer_first_compare (hJ : 1 ≤ J)
    (h : GluedSeedJetData J α L K ε δ σ c₁ C₁ A A₁ L₁ L₂ Ω H d Gb gb fb Gc F Ga)
    (θ : Angles) {κ : ℝ} (hκ : κ ∈ Icc (-(1 / 4 : ℝ)) K) (ang : UnitSphere) :
    let G := fun q : ℝ × ℝ × Space ↦ Gc (q.1 • (ε⁻¹ • Ω) + θ, q.2)
    let G₀ := fun q : ℝ × ℝ × Space ↦ Ga (q.1 • (ε⁻¹ • Ω) + θ, q.2)
    let p : ℝ × ℝ × Space := (0, κ, (ang : Space))
    DifferentiableAt ℝ G p ∧
    |phaseGraphRadial G p - phaseGraphRadial G₀ p| ≤ 2 * σ ∧
    ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G 0 κ ang -
      phaseGraphAngularGradient (nullSphereRadius (α * L)) G₀ 0 κ ang‖ ≤ σ ∧
    |fderiv ℝ G p (1, 0, 0) - fderiv ℝ G₀ p (1, 0, 0)| ≤ σ * ‖ε⁻¹ • Ω‖ := by
  intro G G₀ p
  set R := nullSphereRadius (α * L)
  have h1 : (1 : ℕ∞ω) ≤ ((max J 1 : ℕ) : ℕ∞ω) := by exact_mod_cast le_max_right J 1
  have hc : DifferentiableAt ℝ Gc (θ, κ, (ang : Space)) :=
    (h.outer_profile_regular θ κ hκ ang).differentiableAt (ne_of_gt (one_pos.trans_le h1))
  have ha : DifferentiableAt ℝ Ga (θ, κ, (ang : Space)) :=
    (h.approx_regular θ κ hκ ang).differentiableAt (ne_of_gt (one_pos.trans_le h1))
  have hD : DifferentiableAt ℝ (fun q ↦ Gc q - Ga q) (θ, κ, (ang : Space)) := hc.sub ha
  have hσ := norm_fderiv_le_of_iterated hJ fun j hj ↦ h.outer_jets j hj θ κ hκ ang
  have hsub (u : Angles × ℝ × Space) :
      fderiv ℝ (fun q ↦ Gc q - Ga q) (θ, κ, (ang : Space)) u =
        fderiv ℝ Gc (θ, κ, (ang : Space)) u - fderiv ℝ Ga (θ, κ, (ang : Space)) u := by
    rw [fderiv_fun_sub hc ha]
    rfl
  have hjet (t : Angles) (s : ℝ) :
      |fderiv ℝ (fun q ↦ Gc q - Ga q) (θ, κ, (ang : Space)) (t, s, 0)| ≤
        σ * ‖((t, s, 0) : Angles × ℝ × Space)‖ := by
    have e := fderiv_seedOuterChart (J := R) hD t s 0
    rw [inner_zero_right, zero_smul, sub_zero, smul_zero] at e
    rw [← e, ← Real.norm_eq_abs]
    exact ((fderiv ℝ _ 0).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hσ (norm_nonneg _))
  obtain ⟨hcG, hcd⟩ := fderiv_outer_orbit (r := ε⁻¹ • Ω) hc
  obtain ⟨-, had⟩ := fderiv_outer_orbit (r := ε⁻¹ • Ω) ha
  refine ⟨hcG, ?_, ?_, ?_⟩
  · have e₁ : phaseGraphRadial G p - phaseGraphRadial G₀ p =
        2 * fderiv ℝ (fun q ↦ Gc q - Ga q) (θ, κ, (ang : Space)) (0, 1, 0) := by
      rw [phaseGraphRadial, phaseGraphRadial, hcd, had, hsub, zero_smul]
      ring
    have hj := hjet 0 1
    have hn : ‖((0, 1, 0) : Angles × ℝ × Space)‖ = 1 := by simp [Prod.norm_def]
    rw [hn, mul_one] at hj
    rw [e₁, abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left hj zero_le_two
  · have e₂ : phaseGraphAngularGradient R G 0 κ ang - phaseGraphAngularGradient R G₀ 0 κ ang =
        phaseGraphAngularGradient R
          (fun q : ℝ × ℝ × Space ↦ (fun q ↦ Gc q - Ga q) (q.1 • (ε⁻¹ • Ω) + θ, q.2)) 0 κ ang := by
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [inner_sub_left, inner_phaseGraphAngularGradient_eq_seedOuterChart hc,
        inner_phaseGraphAngularGradient_eq_seedOuterChart ha,
        inner_phaseGraphAngularGradient_eq_seedOuterChart hD, fderiv_seedOuterChart hc,
        fderiv_seedOuterChart ha, fderiv_seedOuterChart hD, hsub]
    rw [e₂]
    exact (norm_phaseGraphAngularGradient_le_seedOuterChart hD).trans hσ
  · have e₃ : fderiv ℝ G p (1, 0, 0) - fderiv ℝ G₀ p (1, 0, 0) =
        fderiv ℝ (fun q ↦ Gc q - Ga q) (θ, κ, (ang : Space)) (ε⁻¹ • Ω, 0, 0) := by
      rw [hcd, had, hsub, one_smul]
    have hn : ‖((ε⁻¹ • Ω, 0, 0) : Angles × ℝ × Space)‖ = ‖ε⁻¹ • Ω‖ := by
      have hz : ‖((0 : ℝ), (0 : Space))‖ = 0 := norm_zero
      rw [Prod.norm_mk (ε⁻¹ • Ω) ((0 : ℝ), (0 : Space)), hz, max_eq_left (norm_nonneg _)]
    rw [e₃, ← hn]
    exact hjet _ _

/-- (2.9) for the glued seed: the slow derivative of the outer profile is bounded by a constant, as
needed for `𝐛_r = 1 + O(α)` in (7.18). -/
theorem GluedSeedJetData.abs_slow_deriv_le (hJ : 1 ≤ J)
    (h : GluedSeedJetData J α L K ε δ σ c₁ C₁ A A₁ L₁ L₂ Ω H d Gb gb fb Gc F Ga)
    (θ : Angles) {κ : ℝ} (hκ : κ ∈ Icc (-(1 / 4 : ℝ)) K) (ang : UnitSphere) :
    |fderiv ℝ (fun q : ℝ × ℝ × Space ↦ Gc (q.1 • (ε⁻¹ • Ω) + θ, q.2))
      (0, κ, (ang : Space)) (1, 0, 0)| ≤ A₁ + σ * ‖ε⁻¹ • Ω‖ := by
  have h₁ := (h.outer_first_compare hJ θ hκ ang).2.2.2
  have h₂ := (h.approx_budget θ κ hκ ang).2.2.2
  rw [abs_le] at h₁ h₂ ⊢
  exact ⟨by linarith only [h₁.1, h₂.1], by linarith only [h₁.2, h₂.2]⟩

/-- **Conditional conversion of continued damped jet data** into first-order correction data
(compare Proposition 6.1, Section 6.1): first jets of size `σ`, small against `c₁ / K`, change the
radial budgets by a factor and the other budgets by an additive term. -/
theorem GluedSeedJetData.toGluedSeedScaledCorrectionData {B : ℝ} (hJ : 1 ≤ J) (hα : 0 ≤ α)
    (hsmall : 4 * σ * max 1 K ≤ c₁) (hB : σ ≤ B) (hBt : σ * ‖ε⁻¹ • Ω‖ ≤ B)
    (htime : α * (A₁ + σ * ‖ε⁻¹ • Ω‖) ≤ 1 / 2)
    (h : GluedSeedJetData J α L K ε δ σ c₁ C₁ A A₁ L₁ L₂ Ω H d Gb gb fb Gc F Ga) :
    GluedSeedScaledCorrectionData α L K ε δ B (c₁ / 2) (C₁ + c₁ / 2) (A + σ) L₁ L₂ Ω H d Gb gb
      fb Gc F where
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
  cartesian_residual := h.cartesian_residual
  outer_continued := h.outer_continued
  correction_budget θ y hy := by
    have hd : DifferentiableAt ℝ fb (θ, similarityToHyperboloid y) :=
      (h.fb_regular (θ, y) hy).differentiableAt
        (ne_of_gt (two_pos.trans_le two_le_gluedSeedOrder))
    have hσ := norm_fderiv_le_of_iterated hJ fun j hj ↦ h.ball_jets j hj θ y hy
    refine ⟨?_, ?_⟩
    · simp only [zero_smul, zero_add]
      exact ((norm_hyperboloidDualVector_le_seedBallChart hd).trans hσ).trans hB
    · exact ((abs_fderiv_orbit_le_seedBallChart hd).trans
        (mul_le_mul_of_nonneg_right hσ (norm_nonneg _))).trans hBt
  outer_budget θ κ hκ ang := by
    obtain ⟨h₀, h₁, h₂, h₃⟩ := h.outer_first_compare hJ θ hκ ang
    obtain ⟨g₁, g₂, g₃, -⟩ := h.approx_budget θ κ hκ ang
    have ht := h.abs_slow_deriv_le hJ θ hκ ang
    dsimp only at h₀ h₁ h₂ g₁ g₂ g₃ ⊢
    have hσ : 0 ≤ σ := (norm_nonneg _).trans (h.outer_jets 0 (Nat.zero_le J) θ κ hκ ang)
    have hm : 0 < max 1 κ := one_pos.trans_le (le_max_left _ _)
    have hs : 2 * σ ≤ c₁ / 2 / max 1 κ := by
      rw [le_div_iff₀ hm]
      have := mul_le_mul_of_nonneg_left (max_le_max (le_refl (1 : ℝ)) hκ.2) hσ
      linarith only [this, hsmall]
    rw [abs_le] at h₁
    refine ⟨h₀, ?_, ?_, ?_, ?_⟩
    · have e : c₁ / max 1 κ = c₁ / 2 / max 1 κ + c₁ / 2 / max 1 κ := by ring
      linarith only [h₁.1, g₁, hs, e]
    · rw [add_div]
      linarith only [h₁.2, g₂, hs]
    · have h₄ := norm_le_norm_add_norm_sub
        (phaseGraphAngularGradient (nullSphereRadius (α * L))
          (fun q : ℝ × ℝ × Space ↦ Ga (q.1 • (ε⁻¹ • Ω) + θ, q.2)) 0 κ ang)
        (phaseGraphAngularGradient (nullSphereRadius (α * L))
          (fun q : ℝ × ℝ × Space ↦ Gc (q.1 • (ε⁻¹ • Ω) + θ, q.2)) 0 κ ang)
      rw [norm_sub_rev] at h₄
      linarith only [h₂, g₃, h₄]
    · exact (mul_le_mul_of_nonneg_left ht hα).trans htime

/-- The seam identity of the two graphs, from the gluing fields and the radial background (Section
6.1). -/
theorem GluedSeedJetData.seam_match
    (h : GluedSeedJetData J α L K ε δ σ c₁ C₁ A A₁ L₁ L₂ Ω H d Gb gb fb Gc F Ga)
    (hGb : ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (ang : Space)) = radialXi α L κ + α * Gb κ)
    (θ : Angles) {κ : ℝ} (hκ : κ ∈ Ioo (K / 2) (2 * K)) (y : UnitSphere) :
    gb (Real.sinh (radialXi α L κ) • (y : Space)) +
        (α * ε / 2) * fb (θ, Real.sinh (radialXi α L κ) • (y : Space)) =
      radialXi α L κ + α * Gc (θ, κ, (y : Space)) := by
  rw [hGb κ hκ y, h.glue θ κ hκ y, h.outer_overlap θ κ y hκ]
  ring

end

/-- **Conditional conversion for continued damped jet data**, with the order of quantifiers of
Proposition 6.1: fix the budgets of the approximate profile, a bound `ϖ` for the angular frequency
and an accuracy `a ≥ 2`. For all small `ε`, every exponent parameter `0 < α ≤ ε`, every scale and
every damping, the jet data at accuracy `ε ^ a` give the scaled correction data with correction
budget `ε ^ (a - 2)`. The jet data, with `δ > 0` and continuation to `κ = -1 / 4`, are hypotheses;
this is not Proposition 6.1. -/
theorem eventually_gluedSeedScaledCorrectionData_of_jetData {J a : ℕ} (hJ : 1 ≤ J) (ha : 2 ≤ a)
    {c₁ A₁ ϖ : ℝ} (hc₁ : 0 < c₁) (hA₁ : 0 ≤ A₁) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (α L δ C₁ A L₁ L₂ : ℝ) (Ω : Angles) (H d Gb : ℝ → ℝ)
      (gb : Space → ℝ) (fb : Slow → ℝ) (Gc F Ga : Angles × ℝ × Space → ℝ),
      0 < α → α ≤ ε → ‖Ω‖ ≤ ϖ →
      GluedSeedJetData J α L (radialCut ε) ε δ (ε ^ a) c₁ C₁ A A₁ L₁ L₂ Ω H d Gb gb fb Gc F Ga →
      GluedSeedScaledCorrectionData α L (radialCut ε) ε δ (ε ^ (a - 2)) (c₁ / 2) (C₁ + c₁ / 2)
        (A + ε ^ a) L₁ L₂ Ω H d Gb gb fb Gc F := by
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hid.eventually (Iio_mem_nhds one_pos),
    (hid.const_mul 4).eventually (Iio_mem_nhds (by simpa using hc₁)),
    (tendsto_mul_radialCut_zero.const_mul 4).eventually (Iio_mem_nhds (by simpa using hc₁)),
    (hid.mul_const ϖ).eventually (Iio_mem_nhds (by simp : (0 : ℝ) * ϖ < 1)),
    (hid.mul_const (A₁ + 1)).eventually (Iio_mem_nhds (by simp : (0 : ℝ) * (A₁ + 1) < 1 / 2))]
    with ε hε h1 h4 hK hω₁ hA
  simp only [mem_Ioi] at hε h1 h4 hK hω₁ hA
  intro α L δ C₁ A L₁ L₂ Ω H d Gb gb fb Gc F Ga hα hαε hΩ h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ha
  have en : 2 + n - 2 = n := by omega
  rw [en]
  have hn : 0 ≤ ε ^ n := pow_nonneg hε.le n
  have hn₁ : ε ^ n ≤ 1 := pow_le_one₀ hε.le h1.le
  have hpow : ε ^ (2 + n) = ε * (ε * ε ^ n) := by ring
  have hεε : ε * ε ^ n ≤ 1 := (mul_le_of_le_one_left hn h1.le).trans hn₁
  have hle : ε ^ (2 + n) ≤ ε := by
    rw [hpow]
    exact mul_le_of_le_one_right hε.le hεε
  have ht : ε ^ (2 + n) * ‖ε⁻¹ • Ω‖ ≤ ε ^ n := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.le, hpow]
    have e : ε * (ε * ε ^ n) * (ε⁻¹ * ‖Ω‖) = ε * ‖Ω‖ * ε ^ n := by
      field_simp
    rw [e]
    exact mul_le_of_le_one_left hn
      ((mul_le_mul_of_nonneg_left hΩ hε.le).trans hω₁.le)
  refine h.toGluedSeedScaledCorrectionData hJ hα.le ?_ ?_ ht ?_
  · have hσ : 0 ≤ 4 * ε ^ (2 + n) := by positivity
    rw [mul_max_of_nonneg _ _ hσ]
    refine max_le (by linarith only [hle, h4]) ?_
    have := mul_le_mul_of_nonneg_right hle (radialCut_pos hε).le
    linarith only [this, hK]
  · exact pow_le_pow_of_le_one hε.le h1.le (by omega)
  · calc α * (A₁ + ε ^ (2 + n) * ‖ε⁻¹ • Ω‖) ≤ ε * (A₁ + 1) :=
          mul_le_mul hαε (by linarith only [ht, hn₁]) (by positivity) hε.le
      _ ≤ 1 / 2 := hA.le

end NLW
