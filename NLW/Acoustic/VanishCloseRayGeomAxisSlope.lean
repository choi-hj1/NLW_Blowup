module

public import NLW.Acoustic.VanishCloseRayGeomSeed
public import NLW.Acoustic.VanishCloseRayGeomFrozen
public import NLW.Acoustic.VanishCloseOrderedLow

import NLW.Acoustic.VanishCloseSlopeCore
import NLW.Acoustic.VanishCloseSlopeFields
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slope of the direction cosines near the axis

Lemma 7.6: the mean curvature `A_c' / A_c` of the spheres (`𝔥` in the paper) is at least a constant
times `1 / ξ` near the center, so the core cosine increases at this rate there. The Cartesian cosine
`⟪u, y⟫ / |y|` of the direction `u` increases at the same rate, because the base velocity is close
to `u`. This is used to join the core cosine to the Cartesian cosine near the axis.

* `glued_axis_slope`: the core cosine of the glued base.
* `cartesian_cosine_slope`: the Cartesian cosine.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "RayR" => ResolvedRayPhase Space
local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

section Core

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  (eG : E ≃L[ℝ] (ℝ × ℝ) × Space) (rate : Angles) {L₁ L₂ : ℝ} (δ : ℝ)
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

/-- **The slope of the core cosine near the axis** (7.25): it is at least `(1 / |y| - 2) / 8` where
the absolute value of the cosine is at most `2 n₀`. The hypotheses are those of `glued_core_slope`.
-/
theorem glued_axis_slope (R : ℝ) (hq₁ : 1 ≤ q)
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
    |Ls.pathCosine pathCoreCoordinate x| ≤ 2 * n₀ →
      (‖x.2.1‖⁻¹ - 2) / 8 ≤ fderiv ℝ (Ls.pathCosine pathCoreCoordinate) x
        (torusRayVelocity Ls.k Ls.mom Ls.Ω δ' x v) := by
  intro Ls hn
  let W := 1 - deriv g (vanishCloseHyperbolic ‖x.2.1‖) ^ 2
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
  change Γ / 8 ≤ _ at h
  refine le_trans ?_ h
  have hW₁ : W ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hu₁ : deriv g ξ ≤ 1 := (hfield ξ hξ).2.1.le.trans (by linarith only [hα])
  have h₃ : deriv g ξ * deriv (deriv g) ξ / W ≤ 2 := by
    rw [div_le_iff₀ hWp]
    calc deriv g ξ * deriv (deriv g) ξ ≤ 1 * (2 * W) := mul_le_mul hu₁ hu'' hu' zero_le_one
      _ = 2 * W := one_mul _
  have h₄ : ‖y‖⁻¹ - deriv g ξ * deriv (deriv g) ξ / W ≤ Γ := by
    have hnum : 0 ≤ ‖y‖⁻¹ - deriv g ξ * deriv (deriv g) ξ / W := by
      by_contra! hneg
      have : Γ < 0 := div_neg_of_neg_of_pos hneg hWp
      linarith only [this, hΓ₁]
    exact le_div_self hnum hWp hW₁
  change (‖y‖⁻¹ - 2) / 8 ≤ Γ / 8
  linarith only [h₃, h₄]

end Core

/-- **The slope of the Cartesian cosine near the axis**: along a displacement `(y', u')` of the
position and of the unit direction with `|y' - u| ≤ 1/8` and `|u'| ≤ F`, the derivative of
`⟪u, y⟫ / |y|` is at least `1 / (2 |y|) - F` where `|⟪u, y⟫| / |y| ≤ 1/2`. -/
theorem cartesian_cosine_slope {Y U : ℝ → Space} {y y' u u' : Space} {s F : ℝ}
    (hY : HasDerivAt Y y' s) (hU : HasDerivAt U u' s) (hys : Y s = y) (hus : U s = u) (hy : y ≠ 0)
    (hu : ‖u‖ = 1) (hyu : ‖y' - u‖ ≤ 1 / 8) (hF : ‖u'‖ ≤ F) (hn : |⟪u, y⟫_ℝ / ‖y‖| ≤ 1 / 2) :
    ∃ d : ℝ, HasDerivAt (fun t ↦ ⟪U t, Y t⟫_ℝ / ‖Y t‖) d s ∧ 1 / (2 * ‖y‖) - F ≤ d := by
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hYs : Y s ≠ 0 := by rwa [hys]
  have dN : HasDerivAt (fun t ↦ ‖Y t‖) (⟪y, y'⟫_ℝ / ‖y‖) s := by
    have h := (hY.norm_sq).sqrt (by
      rw [hys]
      positivity)
    have e : (fun t ↦ √(‖Y t‖ ^ 2)) = fun t ↦ ‖Y t‖ := funext fun t ↦ Real.sqrt_sq (norm_nonneg _)
    rw [e, hys, Real.sqrt_sq hyn.le] at h
    refine h.congr_deriv ?_
    field_simp
  refine ⟨_, (hU.inner ℝ hY).fun_div dN (by rw [hys]; exact hyn.ne'), ?_⟩
  rw [hys, hus]
  set n := ⟪u, y⟫_ℝ / ‖y‖ with hndef
  have huy : ⟪u, y⟫_ℝ = n * ‖y‖ := by rw [hndef]; field_simp
  have e : ((⟪u, y'⟫_ℝ + ⟪u', y⟫_ℝ) * ‖y‖ - ⟪u, y⟫_ℝ * (⟪y, y'⟫_ℝ / ‖y‖)) / ‖y‖ ^ 2 =
      (⟪u, y'⟫_ℝ - n * (⟪y, y'⟫_ℝ / ‖y‖)) / ‖y‖ + ⟪u', y⟫_ℝ / ‖y‖ := by
    rw [huy]
    field_simp
    ring
  rw [e]
  have h₁ : 7 / 8 ≤ ⟪u, y'⟫_ℝ := by
    have h : ⟪u, y'⟫_ℝ = 1 + ⟪u, y' - u⟫_ℝ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hu]
      ring
    have h' : |⟪u, y' - u⟫_ℝ| ≤ 1 / 8 := by
      refine (abs_real_inner_le_norm u (y' - u)).trans ?_
      rw [hu, one_mul]
      exact hyu
    linarith only [h, (abs_le.mp h').1]
  have h₂ : |⟪y, y'⟫_ℝ / ‖y‖ - n| ≤ 1 / 8 := by
    have h : ⟪y, y'⟫_ℝ / ‖y‖ - n = ⟪y, y' - u⟫_ℝ / ‖y‖ := by
      rw [inner_sub_right, hndef, real_inner_comm u y]
      ring
    rw [h, abs_div, abs_of_pos hyn, div_le_iff₀ hyn]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    gcongr
  have h₃ : n * (⟪y, y'⟫_ℝ / ‖y‖) ≤ 5 / 16 := by
    have h₄ : |⟪y, y'⟫_ℝ / ‖y‖| ≤ 5 / 8 := by
      have := abs_sub_abs_le_abs_sub (⟪y, y'⟫_ℝ / ‖y‖) n
      linarith only [this, h₂, hn]
    calc n * (⟪y, y'⟫_ℝ / ‖y‖) ≤ |n * (⟪y, y'⟫_ℝ / ‖y‖)| := le_abs_self _
      _ = |n| * |⟪y, y'⟫_ℝ / ‖y‖| := abs_mul _ _
      _ ≤ 1 / 2 * (5 / 8) := mul_le_mul hn h₄ (abs_nonneg _) (by norm_num)
      _ = 5 / 16 := by norm_num
  have h₄ : 1 / (2 * ‖y‖) ≤ (⟪u, y'⟫_ℝ - n * (⟪y, y'⟫_ℝ / ‖y‖)) / ‖y‖ := by
    rw [div_le_div_iff₀ (by positivity) hyn]
    have := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ ⟪u, y'⟫_ℝ - n * (⟪y, y'⟫_ℝ / ‖y‖) by
      linarith only [h₁, h₃]) hyn.le
    linarith only [this]
  have h₅ : -F ≤ ⟪u', y⟫_ℝ / ‖y‖ := by
    have h := (abs_real_inner_le_norm u' y).trans (mul_le_mul_of_nonneg_right hF hyn.le)
    rw [le_div_iff₀ hyn]
    linarith only [(abs_le.mp h).1]
  linarith only [h₄, h₅]

end NLW
