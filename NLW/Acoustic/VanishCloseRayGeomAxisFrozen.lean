module

public import NLW.Acoustic.VanishCloseRayGeomAxisPatch
public import NLW.Acoustic.VanishCloseRayGeomCoreFields

import NLW.Acoustic.VanishCloseRayGeomAxisSlope
import NLW.Acoustic.VanishCloseSlopeFields
import NLW.Acoustic.VanishClosePathEstRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The core cosine near the axis for the glued seed

Lemma 7.6: near the axis the core cosine of the frozen symbols is close to the Cartesian cosine and
increases at a rate comparable to `1 / |y|`. The opening of the cone and the distance of the cosines
are prescribed small numbers; the correction of the seed is small against them for small `ε`.

* `frozen_axis_fields`: `RayGeomAxisFields` for the glued seed.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

section Frozen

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
  (R : ℝ) {ι : Type*} {n : ℕ} {α L K ε Λ d C c : ℝ}
  {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))} {g : ℝ → ℝ}
  {fb : Angles × Space → ℝ} {Gc : Seed → ℝ}
  (hs : RayGeomSeed n α L K ε Λ d C c rate center g fb Gc)
  (hbase : base ∘ eG.symm = graphTrialGluedBase α L K ε (hyperboloidReferenceHeight g) fb Gc)
  (hα : 0 < α) (hα₁ : α ≤ 1 / 1028) (hL : 0 < L) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2)
  (hε : 0 ≤ ε) {B : ℝ} (hB : ε ^ n ≤ B) (hBr : ε ^ n * ‖rate‖ ≤ B)

include hs hbase hα hα₁ hL hK hscale hε hB hBr

/-- **The axis fields for the glued seed**: for prescribed `e₀` and `τ` the core cosine has the
properties `RayGeomAxisFields` on some ball. The smallness conditions are those of the first jet at
the center and of `glued_core_slope`. -/
theorem frozen_axis_fields (hR : 0 ≤ R) (hq₁ : 1 ≤ q) {C₀ n₀ e₀ τ : ℝ} (hC₀ : 0 ≤ C₀)
    (hsmall : (4 + C₀) * (4 * (α * ε * B / 2)) ≤ e₀) (hβ : α * ε * B / 2 ≤ 1 / 128)
    (hτ : 5 * (α * ε * B / 2) < τ / 4) (hτ₁ : τ ≤ 2)
    (hsm₁ : ε * ε ^ n * (1 + ‖rate‖) ≤ 1 / 8)
    (hsm₂ : (1 + C₀) * (ε * ε ^ n * (1 + ‖rate‖)) * (3 / (L * (3 * K / 4)) + 2 * α) ≤ 1 / 6000)
    (hn₀ : 4 * n₀ ≤ 1) (hn₁ : 20 * C₀ * n₀ ≤ 1) :
    let Ls := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R
    ∃ ρ > 0, RayGeomAxisFields Ls δ C₀ (Ls.pathCosine pathCoreCoordinate) e₀ (2 * n₀) τ ρ := by
  intro Ls
  have hB₀ : 0 ≤ B := (pow_nonneg hε n).trans hB
  have hg : ContDiff ℝ 2 g := hs.smooth.of_le (by simp)
  have hK₃ : 0 < 3 * K / 4 := by positivity
  set b := interiorSimilarityRadius α L (3 * K / 4) with hbdef
  have hbp : 0 < b := div_pos (by linarith only [hscale, mul_pos (mul_pos hα hL) hK]) (by positivity)
  have hb₁ : b < 1 := interiorSimilarityRadius_lt_one hα hL hK₃
  have hb₀ : ‖(0 : Space)‖ ≤ b := by
    rw [norm_zero]
    exact hbp.le
  have hzero : similarityToHyperboloid (0 : Space) = 0 := by
    simp [similarityToHyperboloid]
  have hbudget : ∀ θ : Angles,
      let f := fun z : ℝ × Space ↦ fb (z.1 • rate + θ, z.2)
      DifferentiableAt ℝ (hyperboloidReferenceHeight g) 0 ∧ DifferentiableAt ℝ f (0, 0) ∧
      ‖hyperboloidDualVector 0 (gradient (fun u ↦ f (0, u)) 0)‖ ≤ B ∧
      |fderiv ℝ f (0, 0) (1, 0)| ≤ B := by
    intro θ f
    have h := hs.ball_budget hB hBr θ hb₀
    rw [hzero] at h
    exact ⟨(contDiff_hyperboloidReferenceHeight hs.smooth hs.even).contDiffAt.differentiableAt
      (by simp), h⟩
  have hjet := glued_center_jet_le eG rate hf hbase hα hL hK hscale hε hg hs.even hs.matching
    hbudget
  obtain ⟨ρ, hρ, haxis⟩ := frozen_exists_axis_cosine_le eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf
    h₁ h₂ hgeom R (hβ.trans (by norm_num)) (fun θ ↦ (hjet θ).1) (fun θ ↦ (hjet θ).2) (σ := τ / 4)
    hτ (by linarith only [hτ₁])
  refine ⟨min ρ b, lt_min hρ hbp,
    { ρ_pos := lt_min hρ hbp
      cone := fun θ hθ ξ hξ v hv ↦ (glued_center_cone eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁
        h₂ hgeom hR hbase hα hL hK hscale hε (hβ.trans (by norm_num)) hg hs.even hs.matching hbudget
        δ θ hθ ξ hξ v hv).trans hsmall
      regular := fun x hp hxR hx₀ hζ hx ↦ frozen_regular_core eG rate δ hq hqr hL₁ hL₂ hmar hη hmη
        hw₀ hf h₁ h₂ hgeom R hp hxR hx₀ ((hx.trans_le (min_le_right _ _)).trans hb₁) hζ
      close := fun x hp hx₀ hζ hx ↦ (haxis x hp hx₀ hζ (hx.trans_le (min_le_left _ _))).trans
        (by linarith only)
      slope := fun x hp hxR hx₀ hζ hx v hv hn ↦ ?_ }⟩
  exact glued_axis_slope eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R hq₁ hbase hα
    (hα₁.trans (by norm_num)) hL hK hscale hε hg one_pos (hs.smooth.deriv').contDiffOn hs.slope_zero
    (fun x hx ↦ ⟨(hs.range x hx).1, (hs.range x hx).2, hs.ode x hx.ne'⟩) hs.matching
    (interiorSimilarityRadius_lt hα hL (half_pos hK) (by linarith only [hK])) hK₃ le_rfl
    (fun θ y hy ↦ (hs.ball θ y hy).2) hC₀ hsm₁ hsm₂ hn₀ hn₁ hp hxR hx₀
    (hx.trans_le (min_le_right _ _)).le hζ δ hv hn

end Frozen

end NLW
