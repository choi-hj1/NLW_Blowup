module

public import NLW.Acoustic.VanishCloseRayGeomSeed
public import NLW.Acoustic.VanishClosePathEstRegular
public import NLW.Acoustic.VanishClosePathEstAxis
public import NLW.Acoustic.VanishClosePathEstCosine
public import NLW.Acoustic.VanishCloseReadoutPaths

import NLW.Acoustic.VanishCloseSlopeFields
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Core fields of the path estimates for the glued seed

(7.25) and Lemma 7.6: the fields of `VanishClosePathEstimates` on the core side, for the frozen
symbols of a glued seed `RayGeomSeed`.

* `frozen_core_motion_cutoff`: the motion of the hyperbolic radius up to `b`, and the speed of the
  cutoff on the overlap.
* `frozen_center_fields`: the cone at the center, and the core cosine near the axis.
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

/-- (7.25), first equation, over a box of magnitudes, and the speed of the cutoff between the core
and the outer chart. The cutoff bound with constant `Cχ` is the hypothesis `hcut`;
`exists_overlap_cutoff_le` provides such a constant. -/
theorem frozen_core_motion_cutoff (hRq : R ≤ q) (hsmall : ε * B ≤ 1 / 6) {C₀ Cχ lo hi : ℝ}
    (hlo : 0 < lo) (hE : 7 * (1 + C₀) * (ε * B / 2) ≤ 1)
    (hcut : ∀ {α L K : ℝ}, 0 < α → 0 < L → 0 < K → α * L * K ≤ 1 / 2 →
      let a := interiorSimilarityRadius α L K
      let b := interiorSimilarityRadius α L (3 * K / 4)
      ∀ (q Z : RayT), ‖q.2.1‖ ∈ Icc a b → ∀ {u n v E : ℝ}, u ∈ Icc (0 : ℝ) 1 → α ≤ 1 - u ^ 2 →
        |n| ≤ 1 → |v| ≤ C₀ → E ≤ 1 →
        |(1 - u ^ 2) * fderiv ℝ graphBandHyperbolicRadius q Z - (n - v * u)| ≤ E →
        |fderiv ℝ (graphBandCoreWeight a b) q Z| ≤ Cχ / α) :
    let Ls := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R
    let nc := Ls.pathCosine pathCoreCoordinate
    let a := interiorSimilarityRadius α L K
    let b := interiorSimilarityRadius α L (3 * K / 4)
    (∀ x ∈ vanishCloseTorusBox Ls lo hi, x.2.1 ≠ 0 → ‖x.2.1‖ ≤ b → ∀ v, |v| ≤ C₀ →
      |(1 - deriv g (vanishCloseHyperbolic ‖x.2.1‖) ^ 2) * fderiv ℝ graphBandHyperbolicRadius x
        (torusRayVelocity Ls.k Ls.mom Ls.Ω δ x v) -
          (nc x - v * deriv g (vanishCloseHyperbolic ‖x.2.1‖))| ≤ 7 * (1 + C₀) * (ε * B / 2)) ∧
    ∀ x ∈ vanishCloseTorusBox Ls lo hi, ‖x.2.1‖ ∈ Icc a b → ∀ v, |v| ≤ C₀ →
      |fderiv ℝ (graphBandCoreWeight a b) x (torusRayVelocity Ls.k Ls.mom Ls.Ω δ x v)| ≤
        Cχ / α := by
  intro Ls nc a b
  have hB₀ : 0 ≤ B := (pow_nonneg hε n).trans hB
  have hK₃ : 0 < 3 * K / 4 := by positivity
  have hb : b < interiorSimilarityRadius α L (K / 2) :=
    interiorSimilarityRadius_lt hα hL (half_pos hK) (by linarith only [hK])
  have hb₁ : b < 1 := interiorSimilarityRadius_lt_one hα hL hK₃
  have hα' : α ≤ 1 := hα₁.trans (by norm_num)
  have ha : 0 < a := div_pos (by linarith only [hscale]) (by positivity)
  have hmotion : ∀ x ∈ vanishCloseTorusBox Ls lo hi, x.2.1 ≠ 0 → ‖x.2.1‖ ≤ b → ∀ v, |v| ≤ C₀ →
      |(1 - deriv g (vanishCloseHyperbolic ‖x.2.1‖) ^ 2) * fderiv ℝ graphBandHyperbolicRadius x
        (torusRayVelocity Ls.k Ls.mom Ls.Ω δ x v) -
          (nc x - v * deriv g (vanishCloseHyperbolic ‖x.2.1‖))| ≤ 7 * (1 + C₀) * (ε * B / 2) := by
    intro x hx hx₀ hxb v hv
    obtain ⟨hp, hxR, hζ⟩ := vanishCloseTorusBox_base hlo hx
    exact glued_core_motion_le eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R hRq hbase
      hα hL hK hscale hε hB₀ hsmall (hs.smooth.of_le (by simp))
      (fun ξ hξ ↦ (hs.speed_gap hα hα' hξ).2) hs.matching hb
      (fun θ y hy ↦ hs.ball_budget hB hBr θ hy) hp hxR hx₀ hxb hζ δ v hv
  refine ⟨hmotion, fun x hx hxab v hv ↦ ?_⟩
  obtain ⟨hp, hxR, hζ⟩ := vanishCloseTorusBox_base hlo hx
  have hx₀ : x.2.1 ≠ 0 := norm_pos_iff.mp (ha.trans_le hxab.1)
  have hξ : 0 ≤ vanishCloseHyperbolic ‖x.2.1‖ :=
    vanishCloseHyperbolic_nonneg (norm_nonneg _) (hxab.2.trans_lt hb₁)
  obtain ⟨hu₀, hu⟩ := hs.speed_gap hα hα' hξ
  have hu₁ : deriv g (vanishCloseHyperbolic ‖x.2.1‖) ≤ 1 := by
    refine (pow_le_one_iff_of_nonneg hu₀ two_ne_zero).1 ?_
    linarith only [hu, hα]
  exact hcut hα hL hK hscale x _ hxab ⟨hu₀, hu₁⟩ hu
    (Ls.abs_pathCosine_le_one hp hxR (fun u v ↦ graphJoinFrozenSymbols_metric_symm eG rate δ hq hqr
      hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R hp (closedBall_subset_closedBall hRq hxR) u v) _)
    hv hE (hmotion x hx hx₀ hxab.2 v hv)

omit hα₁ in
/-- Lemma 7.6, step 5 of the proof: the cone of directions of motion at the center, and the core
cosine near the axis. -/
theorem frozen_center_fields (hR : 0 ≤ R) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hsmall : (4 + C₀) * (4 * (α * ε * B / 2)) ≤ 1 / 8) :
    let Ls := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R
    (∀ θ ∈ torusPhaseSet, ∀ ξ : Space, ‖ξ‖ = 1 → ∀ v : ℝ, |v| ≤ C₀ →
      ‖(torusRayVelocity Ls.k Ls.mom Ls.Ω δ (θ, 0, ξ) v).2.1 - ξ‖ ≤ 1 / 8) ∧
    ∃ ρ > 0, ∀ x : RayT, x.1 ∈ torusPhaseSet → x.2.1 ≠ 0 → x.2.2 ≠ 0 → ‖x.2.1‖ < ρ →
      |Ls.pathCosine pathCoreCoordinate x - graphBandCartesianCosine x| ≤ 1 / 4 := by
  intro Ls
  have hB₀ : 0 ≤ B := (pow_nonneg hε n).trans hB
  have hβ₀ : 0 ≤ α * ε * B / 2 := by positivity
  have hβ : α * ε * B / 2 ≤ 1 / 128 := by
    have h : 16 * (α * ε * B / 2) ≤ (4 + C₀) * (4 * (α * ε * B / 2)) := by
      have := mul_nonneg hC₀ hβ₀
      linarith only [this]
    linarith only [h, hsmall]
  have hg : ContDiff ℝ 2 g := hs.smooth.of_le (by simp)
  have hb₀ : ‖(0 : Space)‖ ≤ interiorSimilarityRadius α L (3 * K / 4) := by
    rw [norm_zero]
    exact div_nonneg (by linarith only [hscale, mul_pos (mul_pos hα hL) hK]) (by positivity)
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
  refine ⟨fun θ hθ ξ hξ v hv ↦ (glued_center_cone eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂
    hgeom hR hbase hα hL hK hscale hε (hβ.trans (by norm_num)) hg hs.even hs.matching hbudget
    δ θ hθ ξ hξ v hv).trans hsmall, ?_⟩
  have hjet := glued_center_jet_le eG rate hf hbase hα hL hK hscale hε hg hs.even hs.matching
    hbudget
  obtain ⟨ρ, hρ, h⟩ := frozen_exists_axis_cosine_le eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁
    h₂ hgeom R (hβ.trans (by norm_num)) (fun θ ↦ (hjet θ).1) (fun θ ↦ (hjet θ).2) (σ := 1 / 16)
    (by linarith only [hβ]) (by norm_num)
  refine ⟨ρ, hρ, fun x hp hx₀ hζ hx ↦ (h x hp hx₀ hζ hx).trans (by norm_num)⟩

end Frozen

end NLW
