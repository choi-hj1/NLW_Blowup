module

public import NLW.Acoustic.VanishCloseSlopeScalar
public import NLW.Acoustic.VanishCloseSlopeSeed
public import NLW.Acoustic.VanishCloseSlopeSymbols
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The core slopes of the glued base

Step 3 of the proof of Lemma 7.6. For the frozen symbols of the glued base and every control bounded
by `C₀`, the core cosine increases along the rays where it is small, at a numerical rate in the
whole core and at rate `≳ L κ₀ / α` on the overlap, where `W ≲ α`. These are the fields `core_slope`
and `core_slope_overlap` of `VanishClosePathEstimates`. The errors are at the scale `e₀ / W²` and
are absorbed by (7.24), after a polynomial gain.

* `glued_core_slope`: both lower bounds.
* `overlap_slope_scale`: the second bound on the scale `1 / α`, on the overlap.

The chart jet bounds of the correction are hypotheses here.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "RayT" => TorusRayPhase Space

/-- Above a null coordinate the exponential of the hyperbolic radius is bounded. -/
theorem exp_vanishCloseHyperbolic_ge {α L κ₀ r : ℝ} (hα : 0 < α) (hL : 0 < L) (hκ₀ : 0 < κ₀)
    (hr : 0 ≤ r) (h : r ≤ interiorSimilarityRadius α L κ₀) :
    α * L * κ₀ ≤ Real.exp (-2 * vanishCloseHyperbolic r) := by
  have hr₁ : r < 1 := h.trans_lt (interiorSimilarityRadius_lt_one hα hL hκ₀)
  have hd : 0 < 1 + α * L * κ₀ := by positivity
  rw [exp_vanishCloseHyperbolic hr hr₁, le_div_iff₀ (by positivity)]
  rw [interiorSimilarityRadius, le_div_iff₀ hd] at h
  linarith only [h]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

section Core

variable (eG : E ≃L[ℝ] (ℝ × ℝ) × Space) (rate : Angles) {L₁ L₂ : ℝ} (δ : ℝ)
  {margin q r : ℝ} {base : E → ℝ} {corr : ℕ → E → ℝ} (hq : 0 < q) (hqr : q < r)
  (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) {η w₀ : ℝ} (hmar : 0 < margin) (hη : 0 ≤ η)
  (hmη : margin ≤ η ^ 2) (hw₀ : 0 < w₀)
  (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    ContDiff ℝ (2 + 1 : ℕ) (trialGraphCoefficient base corr i))
  (h₁ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    Periodic (trialGraphCoefficient base corr i) (eG.symm ((L₁, 0), 0)))
  (h₂ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    Periodic (trialGraphCoefficient base corr i) (eG.symm ((0, L₂), 0)))
  (hgeom : ∀ θ y, y ∈ ball (0 : Space) r →
    (let g := gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) y
     ‖g‖ + η ≤ 1 - ⟪g, y⟫_ℝ) ∧
    w₀ ≤ phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, y))

/-- **The slope of the core cosine for the glued base** (the second equation of (7.25) with (7.24)).
The radial reference solves (3.7); the correction has second-order chart jets at most `σ` up to the
similarity radius `b`, which lies above the null coordinate `κ₀`.
-/
theorem glued_core_slope (R : ℝ) (hq₁ : 1 ≤ q)
    {α L K ε σ b κ₀ s₀ C₀ n₀ : ℝ} {g : ℝ → ℝ} {fb : Angles × Space → ℝ}
    {Gc : Angles × ℝ × Space → ℝ}
    (hbase : base ∘ eG.symm = graphTrialGluedBase α L K ε (hyperboloidReferenceHeight g) fb Gc)
    (hα : 0 < α) (hα₁ : α ≤ 1 / 2) (hL : 0 < L) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2)
    (hε : 0 ≤ ε) (hg : ContDiff ℝ 2 g) (hs₀ : 0 < s₀)
    (hv : ContDiffOn ℝ ∞ (deriv g) (Ioi (-s₀)))
    (hzero : deriv (deriv g) 0 = 2 * (1 - α) / 3)
    (hfield : ∀ x > 0, 0 < deriv g x ∧ deriv g x < 1 - α ∧
      HasDerivAt (deriv g) (radialField α x (deriv g x)) x)
    (hmatch : ∀ θ' : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      hyperboloidReferenceHeight g (Real.sinh (radialXi α L κ) • (y : Space)) +
          (α * ε / 2) * fb (θ', Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc (θ', κ, (y : Space)))
    (hb : b < interiorSimilarityRadius α L (K / 2)) (hκ₀ : 0 < κ₀)
    (hbκ : b ≤ interiorSimilarityRadius α L κ₀)
    (hjets : ∀ θ : Angles, ∀ y : Space, ‖y‖ ≤ b →
      let F := seedBallChart fb θ (similarityToHyperboloid y)
      ContDiffAt ℝ 2 fb (θ, similarityToHyperboloid y) ∧ ‖fderiv ℝ F 0‖ ≤ σ ∧
        ‖fderiv ℝ (fderiv ℝ F) 0‖ ≤ σ)
    (hC₀ : 0 ≤ C₀) (hsmall₁ : ε * σ * (1 + ‖rate‖) ≤ 1 / 8)
    (hsmall₂ : (1 + C₀) * (ε * σ * (1 + ‖rate‖)) * (3 / (L * κ₀) + 2 * α) ≤ 1 / 6000)
    (hn₀ : 4 * n₀ ≤ 1) (hn₁ : 20 * C₀ * n₀ ≤ 1)
    {x : RayT} (hp : x.1 ∈ torusPhaseSet) (hx : x.2.1 ∈ closedBall (0 : Space) R)
    (hx₀ : x.2.1 ≠ 0) (hxb : ‖x.2.1‖ ≤ b) (hζ : x.2.2 ≠ 0) (δ' : ℝ) {v : ℝ} (hvC : |v| ≤ C₀) :
    let Ls := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R
    let W := 1 - deriv g (vanishCloseHyperbolic ‖x.2.1‖) ^ 2
    let D := fderiv ℝ (Ls.pathCosine pathCoreCoordinate) x
      (torusRayVelocity Ls.k Ls.mom Ls.Ω δ' x v)
    |Ls.pathCosine pathCoreCoordinate x| ≤ 2 * n₀ → 1 / 32 ≤ D ∧ α * L * κ₀ / (4 * W ^ 2) ≤ D := by
  intro Ls W D hn
  obtain ⟨p, y, ζ⟩ := x
  have hyr : ‖y‖ < interiorSimilarityRadius α L (K / 2) := hxb.trans_lt hb
  have hy₁ : ‖y‖ < 1 := hyr.trans (interiorSimilarityRadius_lt_one hα hL (half_pos hK))
  have hy₀ : 0 < ‖y‖ := norm_pos_iff.mpr hx₀
  let ξ := vanishCloseHyperbolic ‖y‖
  have hξ : 0 < ξ := vanishCloseHyperbolic_pos hy₀ hy₁
  have hcoth : Real.coth ξ = ‖y‖⁻¹ := coth_vanishCloseHyperbolic hy₀ hy₁
  obtain ⟨hW, hu, hu', hu'', huc, hΓ₁, hΓ₂, hΓ₃⟩ :=
    radial_core_slope_bounds hα hα₁ hs₀ hv hzero hfield hξ
  rw [hcoth] at huc hΓ₁ hΓ₂ hΓ₃
  let Γ := (‖y‖⁻¹ - deriv g ξ * deriv (deriv g) ξ / W) / W
  change α ≤ W at hW
  change deriv (deriv g) ξ ≤ 2 * W at hu''
  change 1 / 4 ≤ Γ at hΓ₁
  change deriv (deriv g) ξ / W ≤ 4 * Γ at hΓ₂
  change 2 * Real.exp (-2 * ξ) / W ^ 2 ≤ Γ at hΓ₃
  have hWp : 0 < W := hα.trans_le hW
  have hs : 0 < α * L * κ₀ := by positivity
  have hexp : α * L * κ₀ ≤ Real.exp (-2 * ξ) :=
    exp_vanishCloseHyperbolic_ge hα hL hκ₀ (norm_nonneg y) (hxb.trans hbκ)
  have hΓ₄ : 2 * (α * L * κ₀) / W ^ 2 ≤ Γ :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp zero_le_two)
      (sq_nonneg W)).trans hΓ₃
  obtain ⟨θ, hsymb⟩ := glued_slopeSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R
    hbase hα hL hK hscale hmatch hp
  obtain ⟨hfd, hj₁, hj₂⟩ := hjets θ y hxb
  have hσ : 0 ≤ σ := (norm_nonneg _).trans hj₁
  let e₀ := α * (ε * σ * (1 + ‖rate‖)) / 2
  have hpos : 0 ≤ ε * σ := mul_nonneg hε hσ
  have hr := norm_nonneg rate
  have ht₁ : α * ε / 2 * σ ≤ e₀ := by
    have h := mul_nonneg hα.le (mul_nonneg hpos hr)
    change _ ≤ α * (ε * σ * (1 + ‖rate‖)) / 2
    linarith only [h]
  have ht₂ : α * ε / 2 * (σ * ‖rate‖) ≤ e₀ := by
    have h := mul_nonneg hα.le hpos
    change _ ≤ α * (ε * σ * (1 + ‖rate‖)) / 2
    linarith only [h]
  have hmain := core_cosine_rate_ge Ls hp hx hx₀ hy₁ hζ hg (t := α * ε / 2) (σ := σ) (e₀ := e₀)
    (r := rate) (θ := θ) (δ := δ') (v := v) (Λ := 1 + C₀) (n₀ := n₀)
    (X := 1 / (2 * (α * L * κ₀))) hfd hj₁ hj₂
    (hsymb y hyr (hy₁.trans_le hq₁)) (by positivity) ht₁ ht₂ (by rwa [add_sub_cancel_left]) hu.le
  have he₀ : e₀ ≤ W / 16 := by
    have h := mul_le_mul_of_nonneg_left hsmall₁ hα.le
    change α * (ε * σ * (1 + ‖rate‖)) / 2 ≤ _
    linarith only [h, hW]
  have hX : 1 / W ^ 2 ≤ 1 / (2 * (α * L * κ₀)) * Γ := by
    have h := mul_le_mul_of_nonneg_left hΓ₄
      (show 0 ≤ 1 / (2 * (α * L * κ₀)) by positivity)
    refine le_trans (le_of_eq ?_) h
    have := hWp.ne'
    have := hs.ne'
    field_simp
  have hsm : (1 + C₀) * e₀ * (3 * (1 / (2 * (α * L * κ₀))) + 1) ≤ 1 / 24000 := by
    have e : (1 + C₀) * e₀ * (3 * (1 / (2 * (α * L * κ₀))) + 1) =
        (1 + C₀) * (ε * σ * (1 + ‖rate‖)) * (3 / (L * κ₀) + 2 * α) / 4 := by
      change (1 + C₀) * (α * (ε * σ * (1 + ‖rate‖)) / 2) * _ = _
      field_simp
      ring
    rw [e]
    linarith only [hsmall₂]
  have h := hmain hWp he₀ hu' hu'' huc ((by norm_num : (0 : ℝ) ≤ 1 / 4).trans hΓ₁) hΓ₂ hX hsm hn₀
    (by rwa [add_sub_cancel_left]) hn
  change Γ / 8 ≤ D at h
  refine ⟨by linarith only [h, hΓ₁], ?_⟩
  have e : α * L * κ₀ / (4 * W ^ 2) = 2 * (α * L * κ₀) / W ^ 2 / 8 := by
    have := hWp.ne'
    field_simp
    ring
  rw [e]
  linarith only [h, hΓ₄]

end Core

/-- On the overlap, where `1 - v_b ≤ B α`, the second bound of `glued_core_slope`
is on the scale `1 / α`. -/
theorem overlap_slope_scale {α B s u D : ℝ} (hα : 0 < α) (hB : 0 < B) (hs : 0 ≤ s) (hu₀ : 0 ≤ u)
    (hu₁ : u < 1) (hu : |1 - u| ≤ B * α) (h : α * s / (4 * (1 - u ^ 2) ^ 2) ≤ D) :
    s / (16 * B ^ 2) / α ≤ D := by
  refine le_trans ?_ h
  have h₁ : 0 < 1 - u ^ 2 := by nlinarith only [hu₀, hu₁]
  have h₂ : 1 - u ^ 2 ≤ 2 * (B * α) := by
    have := (le_abs_self _).trans hu
    nlinarith only [this, sq_nonneg (1 - u)]
  have h₃ := pow_le_pow_left₀ h₁.le h₂ 2
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 4 * s by positivity)
  linarith only [h₄]

end NLW
