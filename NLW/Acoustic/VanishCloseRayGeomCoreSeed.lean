module

public import NLW.Acoustic.VanishCloseRayGeomSeed
public import NLW.Acoustic.VanishCloseRayGeomFrozen
public import NLW.Acoustic.VanishCloseOrderedLow

import NLW.Acoustic.VanishCloseRayGeomCoreRate
import NLW.Acoustic.VanishCloseSlopeCore
import NLW.Acoustic.VanishCloseSlopeFields
import NLW.Scalar.CoreGraphExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The expansion rate in the core for the glued seed (Section 7.7)

Section 7.7: `𝔢 ≥ -o(1)` for `κ > K`, for the frozen symbols of the glued seed. The corrections have
jets at most `ε ^ n`, multiplied by `α ε / 2`. The loss is explicit;
`eventually_rayGeom_core_budget` shows that it is small for small `ε` when `n ≥ 3`. The center is
included by continuity.

* `rayGeomCoreLoss`: the loss.
* `RayGeomSeed.core_error`: the bound.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayR" => ResolvedRayPhase Space
local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

/-- The loss in the lower bound of the expansion rate in the core, for first jets of size `B` and
second time derivatives of size `B₂`. -/
@[expose] def rayGeomCoreLoss (α L K ε B B₂ : ℝ) : ℝ :=
  α * ε * B₂ + 324 * (ε * B / 2) + 200 * (ε * B / 2) ^ 2 / (L * K)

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
  (hgeom : ∀ θ y, y ∈ Metric.ball (0 : Space) r →
    (let g := gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) y
     ‖g‖ + η ≤ 1 - ⟪g, y⟫_ℝ) ∧
    w₀ ≤ phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, y))
  {R : ℝ} {ι : Type*} {n : ℕ} {α L K ε Λ d C c : ℝ}
  {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))} {g : ℝ → ℝ}
  {fb : Angles × Space → ℝ} {Gc : Seed → ℝ}

/-- **The expansion rate in the core** (Section 7.7): at every state over the ball with `κ > K` the
rate `𝔢` is at least minus the loss `rayGeomCoreLoss`, under the smallness conditions of the
statement. -/
theorem RayGeomSeed.core_error (hs : RayGeomSeed n α L K ε Λ d C c rate center g fb Gc)
    (hbase : base ∘ eG.symm = graphTrialGluedBase α L K ε (hyperboloidReferenceHeight g) fb Gc)
    (hα : 0 < α) (hα₁ : α ≤ 1 / 2) (hL : 0 < L) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2)
    (hε : 0 ≤ ε) {B B₂ : ℝ} (hB : ε ^ n ≤ B) (hBr : ε ^ n * ‖rate‖ ≤ B)
    (hB₂ : ε ^ n * ‖rate‖ ^ 2 ≤ B₂) (hx : ε * B / 2 ≤ 1 / 16) (hxE : 22 * (ε * B / 2) ≤ L * K)
    (hR : 0 < R) (hq₁ : 1 ≤ q) {x : RayR} (hp : x.1 ∈ torusPhaseSet)
    (hxR : x.2.1 ∈ closedBall (0 : Space) R)
    (hxK : ‖x.2.1‖ < interiorSimilarityRadius α L K) (hu : x.2.2.2 ≠ 0) :
    let Ls := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R;
    -rayGeomCoreLoss α L K ε B B₂ ≤ resolvedRayError Ls.k Ls.mom Ls.Ω x := by
  intro Ls
  have hB₀ : 0 ≤ B := (pow_nonneg hε n).trans hB
  have hK₃ : 0 < 3 * K / 4 := by positivity
  -- the states off the center
  have hoff : ∀ (p : TorusPhase) (y ζ : Space), p ∈ torusPhaseSet → y ∈ closedBall (0 : Space) R →
      y ≠ 0 → ‖y‖ < interiorSimilarityRadius α L K → ζ ≠ 0 →
      -rayGeomCoreLoss α L K ε B B₂ ≤ torusRayError Ls.k Ls.mom Ls.Ω (p, y, ζ) := by
    intro p y ζ hp hyR hy₀ hyK hζ
    have hyK' : ‖y‖ ≤ interiorSimilarityRadius α L (3 * K / 4) :=
      (hyK.trans (interiorSimilarityRadius_lt hα hL hK₃ (by linarith only [hK]))).le
    have hyr : ‖y‖ < interiorSimilarityRadius α L (K / 2) :=
      hyK.trans (interiorSimilarityRadius_lt hα hL (half_pos hK) (by linarith only [hK]))
    have hy₁ : ‖y‖ < 1 := hyr.trans (interiorSimilarityRadius_lt_one hα hL (half_pos hK))
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy₀
    let ξ := vanishCloseHyperbolic ‖y‖
    have hξ : 0 < ξ := vanishCloseHyperbolic_pos hyn hy₁
    have hcoth : Real.coth ξ = ‖y‖⁻¹ := coth_vanishCloseHyperbolic hyn hy₁
    obtain ⟨hW, hu, hu', hu'', huc, hΓ₁, -, hΓ₃⟩ :=
      radial_core_slope_bounds hα hα₁ one_pos (hs.smooth.deriv').contDiffOn hs.slope_zero
        (fun x hx ↦ ⟨(hs.range x hx).1, (hs.range x hx).2, hs.ode x hx.ne'⟩) hξ
    rw [hcoth] at huc hΓ₁ hΓ₃
    have hWp : 0 < 1 - deriv g ξ ^ 2 := hα.trans_le hW
    have hexp : α * L * K ≤ Real.exp (-2 * ξ) :=
      exp_vanishCloseHyperbolic_ge hα hL hK (norm_nonneg y) hyK.le
    have hgap : 2 * (α * L * K) ≤
        (1 - deriv g ξ ^ 2) * ‖y‖⁻¹ - deriv g ξ * deriv (deriv g) ξ := by
      rw [div_le_iff₀ (by positivity)] at hΓ₃
      have e : (‖y‖⁻¹ - deriv g ξ * deriv (deriv g) ξ / (1 - deriv g ξ ^ 2)) /
          (1 - deriv g ξ ^ 2) * (1 - deriv g ξ ^ 2) ^ 2 =
          (1 - deriv g ξ ^ 2) * ‖y‖⁻¹ - deriv g ξ * deriv (deriv g) ξ := by
        have := hWp.ne'
        field_simp
      rw [e] at hΓ₃
      linarith only [hΓ₃, hexp]
    obtain ⟨θ, hsymb⟩ := glued_slopeSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom
      R hbase hα hL hK hscale hs.matching hp
    obtain ⟨-, hfd, hj₁, hj₂⟩ := hs.ball θ y hyK'
    have ht : 0 ≤ α * ε / 2 := by positivity
    have htσ : α * ε / 2 * ε ^ n ≤ α * (ε * B / 2) := by
      have := mul_le_mul_of_nonneg_left hB ht
      linarith only [this]
    have htr : α * ε / 2 * (ε ^ n * ‖rate‖) ≤ α * (ε * B / 2) := by
      have := mul_le_mul_of_nonneg_left hBr ht
      linarith only [this]
    have hE : 0 < α * L * K := by positivity
    have h := core_expansion_ge Ls hp hyR hy₀ hy₁ hζ (hs.smooth.of_le (by simp)) (t := α * ε / 2)
      (σ := ε ^ n) (α := α) (x := ε * B / 2) (E := α * L * K) (r := rate) (θ := θ) hfd hj₁ hj₂
      (hsymb y hyr (hy₁.trans_le hq₁)) ht hα (hα₁.trans (by norm_num)) htσ htr (by positivity) hx hE
      (by
        have := mul_le_mul_of_nonneg_left hxE hα.le
        linarith only [this])
      hW hu.le hu' hu'' huc hgap
    refine le_trans (neg_le_neg ?_) h
    have e₁ : 200 * (α * (ε * B / 2) ^ 2) / (α * L * K) = 200 * (ε * B / 2) ^ 2 / (L * K) := by
      field_simp
    have h₃ : 2 * (α * ε / 2 * (ε ^ n * ‖rate‖ ^ 2)) ≤ α * ε * B₂ := by
      have := mul_le_mul_of_nonneg_left hB₂ (show 0 ≤ α * ε by positivity)
      linarith only [this]
    rw [e₁, rayGeomCoreLoss]
    linarith only [h₃]
  by_cases hx₀ : x.2.1 = 0
  · -- the center, by continuity
    have hpos : 0 < ⟪Ls.b (Ls.p₀, x.1, x.2.1) x.2.2.2, x.2.2.2⟫_ℝ := Ls.inner_metric_pos hp hxR hu
    have hbd : ContDiffAt ℝ 2 (fun z : TorusPhase × Space ↦ Ls.b (Ls.p₀, z)) (x.1, x.2.1) :=
      (Ls.smooth_metric.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
    have hBd : ContDiffAt ℝ 2 (fun z : TorusPhase × Space ↦ Ls.B (Ls.p₀, z)) (x.1, x.2.1) :=
      (Ls.smooth_drift.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
    have he : ContinuousAt (resolvedRayError Ls.k Ls.mom Ls.Ω) x :=
      (contDiffAt_resolved_rayError (n := 1) Ls.Ω
        (contDiffAt_graph_hamiltonianK (q := resolvedRayUnit x) hbd hpos)
        (contDiffAt_graph_hamiltonianM (q := resolvedRayUnit x) hBd)
        (Real.sqrt_pos.mpr hpos)).continuousAt
    let T : Set RayR := {z | z.1 = x.1 ∧ z.2.1 ∈ closedBall (0 : Space) R ∧ z.2.1 ≠ 0 ∧
      ‖z.2.1‖ < interiorSimilarityRadius α L K ∧ z.2.2.2 = x.2.2.2}
    refine resolved_ray_error_ge_of_mem_closure (S := T) ?_ he fun z hz ↦ ?_
    · have ha : 0 < interiorSimilarityRadius α L K := (norm_nonneg _).trans_lt hxK
      let u := ‖x.2.2.2‖⁻¹ • x.2.2.2
      have hun : ‖u‖ = 1 := norm_smul_inv_norm hu
      have hc : Tendsto (fun s : ℝ ↦ ((x.1, s • u, x.2.2) : RayR)) (𝓝[>] 0) (𝓝 x) := by
        have h : Continuous fun s : ℝ ↦ ((x.1, s • u, x.2.2) : RayR) := by fun_prop
        have h' := h.tendsto (0 : ℝ)
        have e : ((x.1, (0 : ℝ) • u, x.2.2) : RayR) = x := by
          rw [zero_smul, ← hx₀]
        rw [e] at h'
        exact h'.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto hc ?_
      filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hR),
        nhdsWithin_le_nhds (gt_mem_nhds ha)] with s hs hsR hsa
      have hs₀ : (0 : ℝ) < s := hs
      have hn : ‖s • u‖ = s := by rw [norm_smul, hun, mul_one, Real.norm_of_nonneg hs₀.le]
      refine ⟨rfl, ?_, ?_, ?_, rfl⟩
      · rw [mem_closedBall_zero_iff]
        exact hn.le.trans hsR.le
      · exact norm_pos_iff.mp (hs₀.trans_eq hn.symm)
      · exact hn.trans_lt hsa
    · obtain ⟨z₁, z₂, z₃, z₄, z₅⟩ := hz
      exact hoff z.1 z.2.1 z.2.2.2 (z₁ ▸ hp) z₂ z₃ z₄ (z₅ ▸ hu)
  · exact hoff x.1 x.2.1 x.2.2.2 hp hxR hx₀ hxK hu

end Frozen

end NLW
