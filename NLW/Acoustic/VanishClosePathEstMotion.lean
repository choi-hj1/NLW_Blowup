module

public import NLW.Acoustic.VanishClosePathEstSymbols
public import NLW.Acoustic.VanishClosePathEstCore
public import NLW.Acoustic.VanishCloseReadoutCenter

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The core motion and the center cone for the glued base

(7.25) and Lemma 7.6. For the frozen symbols of the glued base the hyperbolic radius satisfies the
core motion of `VanishClosePathEstimates` with error `7 (1 + C₀) ε B / 2`, where `B` bounds the
first jet of the ball correction, and the first jet of the base at the center is at most `α ε B /
2`.

* `glued_slice_eventuallyEq_interior`: the interior formula up to null coordinate `K / 2`.
* `glued_core_motion_le`: the core motion.
* `glued_center_jet_le`, `glued_center_cone`: the first jet and the cone at the center.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "RayT" => TorusRayPhase Space

/-- The interior formula holds for the glued base on the ball bounded by the null coordinate
`K / 2`, which includes the overlap with the outer chart. -/
theorem glued_slice_eventuallyEq_interior {α L K ε a : ℝ} {y : Space} (hα : 0 < α) (hL : 0 < L)
    (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2) (rate θ : Angles) {gb : Space → ℝ}
    {fb : Angles × Space → ℝ} {Gc : Angles × ℝ × Space → ℝ}
    (hmatch : ∀ θ' : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (y : Space)) +
          (α * ε / 2) * fb (θ', Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc (θ', κ, (y : Space)))
    (hy : ‖y‖ < interiorSimilarityRadius α L (K / 2)) :
    graphTrialBallSlowSlice rate θ (graphTrialGluedBase α L K ε gb fb Gc) =ᶠ[𝓝 (a, y)]
      interiorSimilarityGraph
        (seedBallGraph α ε gb (fun w : ST ↦ fb (w.1 • rate + θ, w.2))) := by
  have hov (z : ST) (hz : (nullPlaneCoords (α * L) 1 ‖z.2‖).2 ∈ Ioo (K / 2) (2 * K)) :
      interiorSimilarityGraph (seedBallGraph α ε gb (fun w : ST ↦ fb (w.1 • rate + θ, w.2))) z =
        outerSimilarityGraph α L (fun q : ℝ × ℝ × Space ↦ Gc (q.1 • rate + θ, q.2)) z :=
    ballGraph_eq_outerGraph_on_overlap (a := z.1) (y := z.2) hα hL hK hscale
      (hmatch (z.1 • rate + θ)) hz
  rw [graphTrialGluedBase_slice]
  rcases le_or_gt ‖y‖ (interiorSimilarityRadius α L K) with h | h
  · exact seed_similarity_graph_eventuallyEq_interior hα hL hK h hov
  · refine (seed_similarity_graph_eventuallyEq_on_overlap ?_ hov).1
    have hd : 0 < α * L * (1 + ‖y‖) := by positivity
    rw [interiorSimilarityRadius, lt_div_iff₀ (by positivity)] at hy
    rw [interiorSimilarityRadius, div_lt_iff₀ (by positivity)] at h
    change K / 2 < (1 - ‖y‖) / (α * L * (1 + ‖y‖)) ∧ (1 - ‖y‖) / (α * L * (1 + ‖y‖)) < 2 * K
    rw [lt_div_iff₀ hd, div_lt_iff₀ hd]
    exact ⟨by linarith only [hy], by linarith only [h, mul_pos hK hd]⟩

theorem interiorSimilarityRadius_lt_one {α L K : ℝ} (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) :
    interiorSimilarityRadius α L K < 1 := by
  have h : 0 < α * L * K := by positivity
  rw [interiorSimilarityRadius, div_lt_one (by positivity)]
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

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] in
include hf in
/-- The first jet of a centered slice of the glued base is the jet of the interior graph, on the
ball bounded by the null coordinate `K / 2`. -/
theorem glued_interior_jet_eq {α L K ε : ℝ} {gb : Space → ℝ} {fb : Angles × Space → ℝ}
    {Gc : Angles × ℝ × Space → ℝ}
    (hbase : base ∘ eG.symm = graphTrialGluedBase α L K ε gb fb Gc)
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2)
    (hmatch : ∀ θ' : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (y : Space)) +
          (α * ε / 2) * fb (θ', Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc (θ', κ, (y : Space)))
    {y : Space} (hy : ‖y‖ < interiorSimilarityRadius α L (K / 2)) (θ : Angles) :
    let ψ := interiorSimilarityGraph
      (seedBallGraph α ε gb (fun z : ST ↦ fb (z.1 • rate + θ, z.2)))
    DifferentiableAt ℝ ψ (0, y) ∧
      phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, y) =
        phaseGraphSlope 1 ψ (0, y) ∧
      gradient (fun z ↦ (base ∘ eG.symm) (θ, z)) y = gradient (fun u ↦ ψ (0, u)) y := by
  intro ψ
  have hgerm : graphTrialBallSlowSlice rate θ (base ∘ eG.symm) =ᶠ[𝓝 ((0 : ℝ), y)] ψ := by
    rw [hbase]
    exact glued_slice_eventuallyEq_interior hα hL hK hscale rate θ hmatch hy
  refine ⟨hgerm.differentiableAt_iff.mp ?_, ?_, ?_⟩
  · have hb₀ : ContDiff ℝ (2 + 1 : ℕ) base := by
      simpa only [trialGraphCoefficient, ite_true] using hf 0 (Finset.mem_insert_self _ _)
    have h1 : Differentiable ℝ (base ∘ eG.symm) :=
      (hb₀.differentiable (by simp)).comp eG.symm.differentiable
    exact (h1 _).comp ((0 : ℝ), y)
      (((differentiableAt_fst.smul_const rate).add_const θ).prodMk differentiableAt_snd)
  · unfold phaseGraphSlope
    rw [hgerm.fderiv_eq]
  · have h := hgerm.comp_tendsto
      ((continuous_const.prodMk continuous_id).continuousAt (x := y))
    have e : (fun z ↦ (base ∘ eG.symm) (θ, z)) =
        graphTrialBallSlowSlice rate θ (base ∘ eG.symm) ∘ fun z ↦ ((0 : ℝ), id z) := by
      funext z
      simp only [comp_apply, graphTrialBallSlowSlice, zero_smul, zero_add, id_eq]
    rw [e]
    exact h.gradient_eq

/-- (7.25), first equation, for the frozen symbols of the glued base and every control bounded by
`C₀`. The correction budget is required up to the outer end `b` of the overlap. -/
theorem glued_core_motion_le (R : ℝ) (hRq : R ≤ q)
    {α L K ε B b C₀ : ℝ} {g : ℝ → ℝ} {fb : Angles × Space → ℝ} {Gc : Angles × ℝ × Space → ℝ}
    (hbase : base ∘ eG.symm = graphTrialGluedBase α L K ε (hyperboloidReferenceHeight g) fb Gc)
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2) (hε : 0 ≤ ε)
    (hB : 0 ≤ B) (hsmall : ε * B ≤ 1 / 6) (hg : ContDiff ℝ 2 g)
    (hgap : ∀ ξ ≥ 0, α ≤ 1 - deriv g ξ ^ 2)
    (hmatch : ∀ θ' : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      hyperboloidReferenceHeight g (Real.sinh (radialXi α L κ) • (y : Space)) +
          (α * ε / 2) * fb (θ', Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc (θ', κ, (y : Space)))
    (hb : b < interiorSimilarityRadius α L (K / 2))
    (hbudget : ∀ θ : Angles, ∀ y : Space, ‖y‖ ≤ b →
      let f := fun z : ST ↦ fb (z.1 • rate + θ, z.2)
      let x := similarityToHyperboloid y
      DifferentiableAt ℝ f (0, x) ∧
      ‖hyperboloidDualVector x (gradient (fun u ↦ f (0, u)) x)‖ ≤ B ∧
      |fderiv ℝ f (0, x) (1, 0)| ≤ B)
    {x : RayT} (hp : x.1 ∈ torusPhaseSet) (hx : x.2.1 ∈ closedBall (0 : Space) R)
    (hx₀ : x.2.1 ≠ 0) (hxb : ‖x.2.1‖ ≤ b) (hζ : x.2.2 ≠ 0) (δ' v : ℝ) (hv : |v| ≤ C₀) :
    let Ls := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R
    let ξ := vanishCloseHyperbolic ‖x.2.1‖
    |(1 - deriv g ξ ^ 2) * fderiv ℝ graphBandHyperbolicRadius x
        (torusRayVelocity Ls.k Ls.mom Ls.Ω δ' x v) -
      (Ls.pathCosine pathCoreCoordinate x - v * deriv g ξ)| ≤ 7 * (1 + C₀) * (ε * B / 2) := by
  intro Ls ξ
  have hxr := hxb.trans_lt hb
  have hx₁ : ‖x.2.1‖ < 1 := hxr.trans (interiorSimilarityRadius_lt_one hα hL (half_pos hK))
  have hxq : x.2.1 ∈ closedBall (0 : Space) q := closedBall_subset_closedBall hRq hx
  obtain ⟨θ, h⟩ := frozen_core_clock_and_length eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf
    h₁ h₂ hgeom R hp
  obtain ⟨hclock, hlen, -⟩ := h _ hxq hx₀ hx₁
  obtain ⟨hψ, hslope, hgrad⟩ := glued_interior_jet_eq eG rate hf hbase hα hL hK hscale hmatch hxr θ
  obtain ⟨hd, hs, ht⟩ := hbudget θ x.2.1 hxb
  have hξ : 0 ≤ ξ := vanishCloseHyperbolic_nonneg (norm_nonneg _) hx₁
  obtain ⟨hc₁, hc₂⟩ := interior_core_scalars_le hx₀ hx₁ hα.le hε hB hsmall hg
    ⟨hgap ξ hξ, hα.trans_le (hgap ξ hξ)⟩ hd hs ht hψ
  rw [hslope, hgrad] at hclock hlen
  have hmain := Ls.abs_path_motion_le (H := pathCoreCoordinate) (s := 1 - deriv g ξ ^ 2)
    (g₀ := 1) (β := deriv g ξ) (e₁ := 7 * (ε * B / 2)) (e₂ := 7 * (ε * B / 2)) hp hx hζ
    (graphJoinFrozenSymbols_metric_symm eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R
      hp hxq) (hasFDerivAt_pathCoreCoordinate (z := (x.1, x.2.1)) hx₀ hx₁).1 δ' hv
    (by rw [hlen, hclock]; exact hc₂) (by rw [hclock]; exact hc₁)
  rw [one_mul] at hmain
  exact hmain.trans (le_of_eq (by ring))

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] in
include hf in
/-- The first jet of the glued base at the center is at most `α ε B / 2`: the radial reference
is even, so only the correction contributes. -/
theorem glued_center_jet_le {α L K ε B : ℝ} {g : ℝ → ℝ} {fb : Angles × Space → ℝ}
    {Gc : Angles × ℝ × Space → ℝ}
    (hbase : base ∘ eG.symm = graphTrialGluedBase α L K ε (hyperboloidReferenceHeight g) fb Gc)
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2) (hε : 0 ≤ ε)
    (hg : ContDiff ℝ 2 g) (heven : Function.Even g)
    (hmatch : ∀ θ' : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      hyperboloidReferenceHeight g (Real.sinh (radialXi α L κ) • (y : Space)) +
          (α * ε / 2) * fb (θ', Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc (θ', κ, (y : Space)))
    (hbudget : ∀ θ : Angles,
      let f := fun z : ST ↦ fb (z.1 • rate + θ, z.2)
      DifferentiableAt ℝ (hyperboloidReferenceHeight g) 0 ∧ DifferentiableAt ℝ f (0, 0) ∧
      ‖hyperboloidDualVector 0 (gradient (fun u ↦ f (0, u)) 0)‖ ≤ B ∧
      |fderiv ℝ f (0, 0) (1, 0)| ≤ B) (θ : Angles) :
    ‖gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) 0‖ ≤ α * ε * B / 2 ∧
      |fderiv ℝ (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, 0) (1, 0)| ≤
        α * ε * B / 2 := by
  let f : ST → ℝ := fun z ↦ fb (z.1 • rate + θ, z.2)
  let gb := hyperboloidReferenceHeight g
  let G : ST → ℝ := seedBallGraph α ε gb f
  let ψ := interiorSimilarityGraph G
  let t := α * ε / 2
  have ht₀ : 0 ≤ t := by positivity
  obtain ⟨hgbd, hfd, hs, ht⟩ := hbudget θ
  have hrad : 0 < interiorSimilarityRadius α L (K / 2) :=
    div_pos (by linarith only [hscale]) (by positivity)
  have hgerm : graphTrialBallSlowSlice rate θ (base ∘ eG.symm) =ᶠ[𝓝 ((0 : ℝ), (0 : Space))]
      ψ := by
    rw [hbase]
    exact glued_slice_eventuallyEq_interior hα hL hK hscale rate θ hmatch (by rwa [norm_zero])
  have hψ : DifferentiableAt ℝ ψ (0, 0) := by
    refine hgerm.differentiableAt_iff.mp ?_
    have hb₀ : ContDiff ℝ (2 + 1 : ℕ) base := by
      simpa only [trialGraphCoefficient, ite_true] using hf 0 (Finset.mem_insert_self _ _)
    have h1 : Differentiable ℝ (base ∘ eG.symm) :=
      (hb₀.differentiable (by simp)).comp eG.symm.differentiable
    exact (h1 _).comp ((0 : ℝ), (0 : Space))
      (((differentiableAt_fst.smul_const rate).add_const θ).prodMk differentiableAt_snd)
  have hx : similarityToHyperboloid (0 : Space) = 0 := smul_zero _
  have hg₀ : gradient gb 0 = 0 := by
    have h := norm_hyperboloidDualVector_gradient_reference_sq hg heven 0
    have hd : deriv g 0 = 0 := by
      have h1 : deriv g 0 = -deriv g 0 := by
        have h2 := deriv_comp_neg g 0
        rw [neg_zero] at h2
        rw [← h2]
        congr 1
        funext s
        exact (heven s).symm
      linarith only [h1]
    rw [norm_zero, Real.arsinh_zero, hd, norm_hyperboloidDualVector_sq, inner_zero_right] at h
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by linarith only [h]))
  have hslice := hfd.hasFDerivAt.comp (0 : Space)
    ((hasFDerivAt_const (0 : ℝ) (0 : Space)).prodMk (hasFDerivAt_id (0 : Space)))
  have hPeq : gradient (fun z ↦ G (0, z)) 0 = t • gradient (fun u ↦ f (0, u)) 0 := by
    refine ext_inner_right ℝ fun z ↦ ?_
    have h := hgbd.hasFDerivAt.add (hslice.const_mul t)
    change HasFDerivAt (fun z ↦ G (0, z)) _ 0 at h
    change HasFDerivAt (fun z ↦ f (0, z)) _ 0 at hslice
    have h0 : fderiv ℝ gb 0 z = 0 := by rw [← inner_gradient_left, hg₀, inner_zero_left]
    rw [real_inner_smul_left, inner_gradient_left, inner_gradient_left, h.fderiv, hslice.fderiv]
    change fderiv ℝ gb 0 z + _ = _
    rw [h0, zero_add]
    rfl
  have hGfull : HasFDerivAt G ((fderiv ℝ gb 0).comp (ContinuousLinearMap.snd ℝ ℝ Space) +
      t • fderiv ℝ f (0, 0)) (0, 0) := by
    have h1 := hgbd.hasFDerivAt.comp ((0 : ℝ), (0 : Space))
      (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), (0 : Space))))
    have h := h1.add (hfd.hasFDerivAt.const_mul t)
    change HasFDerivAt G _ (0, 0) at h
    exact h
  have hslope : fderiv ℝ ψ (0, 0) (1, 0) = t * fderiv ℝ f (0, 0) (1, 0) := by
    have h := phaseGraphSlope_one_interiorSimilarityGraph (g := G) (a := 0) (y := 0)
      (by rw [hx]; exact hGfull.differentiableAt) hψ
    rw [phaseGraphSlope, phaseGraphSlope, hx, hGfull.fderiv, one_mul, one_mul] at h
    have h' := add_left_cancel h
    rw [h']
    change fderiv ℝ gb 0 0 + t * fderiv ℝ f (0, 0) (1, 0) = _
    rw [map_zero, zero_add]
  have hnorm : ‖gradient (fun u ↦ ψ (0, u)) 0‖ = ‖gradient (fun z ↦ G (0, z)) 0‖ := by
    have h := (interiorSimilarityGraph_numerator_radicand (g := G) (a := 0) (y := 0)
      (by rw [norm_zero]; exact zero_lt_one) (by rw [hx]; exact hGfull.differentiableAt)).2
    rw [hx, norm_hyperboloidDualVector_sq, physicalGraphRadicand] at h
    simp only [inner_zero_right, norm_zero] at h
    change (1 - 0) ^ 2 - ‖gradient (fun u ↦ ψ (0, u)) 0‖ ^ 2 = _ at h
    norm_num at h
    exact h
  constructor
  · have h := hgerm.comp_tendsto
      ((continuous_const.prodMk continuous_id).continuousAt (x := (0 : Space)))
    have e : (fun z ↦ (base ∘ eG.symm) (θ, z)) =
        graphTrialBallSlowSlice rate θ (base ∘ eG.symm) ∘ fun z ↦ ((0 : ℝ), id z) := by
      funext z
      simp only [comp_apply, graphTrialBallSlowSlice, zero_smul, zero_add, id_eq]
    rw [e, h.gradient_eq]
    change ‖gradient (fun u ↦ ψ (0, u)) 0‖ ≤ _
    rw [hnorm, hPeq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₀]
    have hu : ‖gradient (fun u ↦ f (0, u)) 0‖ ≤ B := by
      refine le_trans ?_ hs
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_hyperboloidDualVector_sq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left hu ht₀).trans (le_of_eq (by ring))
  · rw [hgerm.fderiv_eq, hslope, abs_mul, abs_of_nonneg ht₀]
    exact (mul_le_mul_of_nonneg_left ht ht₀).trans (le_of_eq (by ring))

/-- Lemma 7.6, step 5 of the proof, for the glued base: the cone of `VanishClosePathEstimates` with
opening `2 (4 + C₀) α ε B`. -/
theorem glued_center_cone {R : ℝ} (hR : 0 ≤ R) {α L K ε B C₀ : ℝ} {g : ℝ → ℝ}
    {fb : Angles × Space → ℝ} {Gc : Angles × ℝ × Space → ℝ}
    (hbase : base ∘ eG.symm = graphTrialGluedBase α L K ε (hyperboloidReferenceHeight g) fb Gc)
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2) (hε : 0 ≤ ε)
    (hsmall : α * ε * B / 2 ≤ 1 / 16) (hg : ContDiff ℝ 2 g) (heven : Function.Even g)
    (hmatch : ∀ θ' : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      hyperboloidReferenceHeight g (Real.sinh (radialXi α L κ) • (y : Space)) +
          (α * ε / 2) * fb (θ', Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc (θ', κ, (y : Space)))
    (hbudget : ∀ θ : Angles,
      let f := fun z : ST ↦ fb (z.1 • rate + θ, z.2)
      DifferentiableAt ℝ (hyperboloidReferenceHeight g) 0 ∧ DifferentiableAt ℝ f (0, 0) ∧
      ‖hyperboloidDualVector 0 (gradient (fun u ↦ f (0, u)) 0)‖ ≤ B ∧
      |fderiv ℝ f (0, 0) (1, 0)| ≤ B) :
    let Ls := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R
    ∀ (δ' : ℝ), ∀ θ ∈ torusPhaseSet, ∀ ξ : Space, ‖ξ‖ = 1 → ∀ v : ℝ, |v| ≤ C₀ →
      ‖(torusRayVelocity Ls.k Ls.mom Ls.Ω δ' (θ, 0, ξ) v).2.1 - ξ‖ ≤
        (4 + C₀) * (4 * (α * ε * B / 2)) :=
  graphJoinFrozenSymbols_center_cone eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom hR
    hsmall
    (fun θ ↦ (glued_center_jet_le eG rate hf hbase hα hL hK hscale hε hg heven hmatch hbudget
      θ).1)
    (fun θ ↦ (glued_center_jet_le eG rate hf hbase hα hL hK hscale hε hg heven hmatch hbudget
      θ).2)

end Core

end NLW
