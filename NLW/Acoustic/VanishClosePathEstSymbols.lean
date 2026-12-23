module

public import NLW.Acoustic.VanishClosePathEstCosine
public import NLW.Acoustic.VanishClosePathEstJet
public import NLW.Acoustic.VanishCloseSymbolsFrozen

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The frozen symbols in terms of the first jet of the base

(7.10), (7.12) and (7.25). On the ball where the spatial cutoff is one, the drift and the inverse
metric of `graphJoinFrozenSymbols` are the vector expressions of `VanishClosePathEstJet` at the
first jet of a centered slice of the base. Outside the support of the cutoff the symbols are
Euclidean, so the restriction to that ball is necessary for the motion estimates.

* `graphJoinFrozenSymbols_exists_jet`: the symbols and the differential of the phase.
* `graphJoinFrozenSymbols_metric_symm`: symmetry of the inverse metric on the ball.
* `frozen_outer_motion_le`: if the function `b` of (7.12) is within `e` of one, the outer coordinate
  moves with speed `n - v` up to `(1 + C₀) e`, for every `|v| ≤ C₀`.
* `frozen_core_clock_and_length`: the two scalars of the core motion.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "RayT" => TorusRayPhase Space
local notation "Base" => TorusPhase × Space

/-- The outer coordinate `r = 2 (log (1 + ‖y‖) - ψ)` as a function of phase and position. -/
@[expose] def pathOuterCoordinate (f : Base → ℝ) (z : Base) : ℝ :=
  2 * (Real.log (1 + ‖z.2‖) - f z)

/-- The hyperbolic radius as a function of phase and position. -/
@[expose] def pathCoreCoordinate (z : Base) : ℝ := Real.log ((1 + ‖z.2‖) / (1 - ‖z.2‖)) / 2

private theorem hasFDerivAt_pathNorm {z : Base} (hz : z.2 ≠ 0) :
    HasFDerivAt (fun z : Base ↦ ‖z.2‖)
      ((‖z.2‖⁻¹ • innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ TorusPhase Space)) z := by
  have h := (hasStrictFDerivAt_norm_sq z.2).hasFDerivAt.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  have h' : HasFDerivAt (fun x : Space ↦ ‖x‖) (‖z.2‖⁻¹ • innerSL ℝ z.2) z.2 := by
    have e : (fun x : Space ↦ Real.sqrt (‖x‖ ^ 2)) = fun x ↦ ‖x‖ :=
      funext fun x ↦ Real.sqrt_sq (norm_nonneg x)
    rw [e, Real.sqrt_sq (norm_nonneg _)] at h
    refine h.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
    change 1 / (2 * ‖z.2‖) * ((2 : ℕ) • ⟪z.2, u⟫_ℝ) = ‖z.2‖⁻¹ * ⟪z.2, u⟫_ℝ
    rw [nsmul_eq_mul, Nat.cast_ofNat]
    field_simp
  exact h'.comp z hasFDerivAt_snd

/-- The differential of the outer coordinate. -/
theorem hasFDerivAt_pathOuterCoordinate {f : Base → ℝ} {z : Base} (hz : z.2 ≠ 0)
    (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℝ (pathOuterCoordinate f) z ∧ ∀ v : Base,
      fderiv ℝ (pathOuterCoordinate f) z v =
        2 * ((1 + ‖z.2‖)⁻¹ * (‖z.2‖⁻¹ * ⟪z.2, v.2⟫_ℝ) - fderiv ℝ f z v) := by
  have hp : 1 + ‖z.2‖ ≠ 0 := by positivity
  have h := ((((hasFDerivAt_pathNorm hz).const_add 1).log hp).sub hf.hasFDerivAt).const_mul 2
  refine ⟨h.differentiableAt, fun v ↦ ?_⟩
  exact congrArg (fun T : Base →L[ℝ] ℝ ↦ T v) h.fderiv

/-- The differential of the hyperbolic radius. -/
theorem hasFDerivAt_pathCoreCoordinate {z : Base} (hz : z.2 ≠ 0) (hz₁ : ‖z.2‖ < 1) :
    DifferentiableAt ℝ pathCoreCoordinate z ∧ ∀ v : Base,
      fderiv ℝ pathCoreCoordinate z v = (1 - ‖z.2‖ ^ 2)⁻¹ * (‖z.2‖⁻¹ * ⟪z.2, v.2⟫_ℝ) := by
  have hm : 0 < 1 - ‖z.2‖ := sub_pos.mpr hz₁
  have hp : 0 < 1 + ‖z.2‖ := by positivity
  have hn := hasFDerivAt_pathNorm hz
  have h2 := (((hn.const_add 1).log hp.ne').sub ((hn.const_sub 1).log hm.ne')).const_mul
    (1 / 2 : ℝ)
  have heq : pathCoreCoordinate =ᶠ[𝓝 z]
      fun z ↦ 1 / 2 * (Real.log (1 + ‖z.2‖) - Real.log (1 - ‖z.2‖)) := by
    filter_upwards [continuous_snd.norm.continuousAt.eventually (Iio_mem_nhds hz₁)] with w hw
    have hw' : 0 < 1 - ‖w.2‖ := sub_pos.mpr hw
    rw [pathCoreCoordinate, Real.log_div (by positivity) hw'.ne']
    ring
  have h4 := h2.congr_of_eventuallyEq heq
  refine ⟨h4.differentiableAt, fun v ↦ ?_⟩
  have h5 : fderiv ℝ pathCoreCoordinate z v =
      1 / 2 * ((1 + ‖z.2‖)⁻¹ * (‖z.2‖⁻¹ * ⟪z.2, v.2⟫_ℝ) -
        (1 - ‖z.2‖)⁻¹ * -(‖z.2‖⁻¹ * ⟪z.2, v.2⟫_ℝ)) :=
    congrArg (fun T : Base →L[ℝ] ℝ ↦ T v) h4.fderiv
  have h3 : (1 - ‖z.2‖ ^ 2 : ℝ) = (1 - ‖z.2‖) * (1 + ‖z.2‖) := by ring
  have hn₀ : ‖z.2‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  rw [h5, h3]
  field_simp
  ring

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]

section Frozen

variable (eG : G ≃L[ℝ] (ℝ × ℝ) × Space) (rate : ℝ × ℝ) {L₁ L₂ : ℝ} (δ : ℝ)
  {margin q r : ℝ} {base : G → ℝ} {corr : ℕ → G → ℝ} (hq : 0 < q) (hqr : q < r)
  (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) {ε w₀ : ℝ} (hm : 0 < margin) (hε : 0 ≤ ε)
  (hmε : margin ≤ ε ^ 2) (hw₀ : 0 < w₀)
  (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    ContDiff ℝ (2 + 1 : ℕ) (trialGraphCoefficient base corr i))
  (h₁ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    Periodic (trialGraphCoefficient base corr i) (eG.symm ((L₁, 0), 0)))
  (h₂ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    Periodic (trialGraphCoefficient base corr i) (eG.symm ((0, L₂), 0)))
  (hgeom : ∀ θ y, y ∈ ball (0 : Space) r →
    (let g := gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) y
     ‖g‖ + ε ≤ 1 - ⟪g, y⟫_ℝ) ∧
    w₀ ≤ phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, y))
  (R : ℝ)

/-- The frozen phase as a function of the torus point and the position. -/
@[expose] def pathFrozenPhase (L₁ L₂ : ℝ) (base : G → ℝ) (corr : ℕ → G → ℝ) (z : Base) : ℝ :=
  graphJoinTorusPhase eG L₁ L₂ base corr (0, z)

include hf h₁ h₂ in
theorem contDiff_pathFrozenPhase : ContDiff ℝ 3 (pathFrozenPhase eG L₁ L₂ base corr) := by
  have hF : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞ω) (graphJoinTorusPhase eG L₁ L₂ base corr) :=
    contDiff_graphJoinTorusPhase hf h₁ h₂
  exact (hF.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)

/-- (7.10) before the choice of a radial coordinate: over each torus point the frozen symbols are
given on the ball where the cutoff is one by the first jet of a centered slice, and the differential
of the frozen phase is that jet. -/
theorem graphJoinFrozenSymbols_exists_jet {p : TorusPhase} (hp : p ∈ torusPhaseSet) :
    let L := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hm hε hmε hw₀ hf h₁ h₂ hgeom R
    ∃ θ : ℝ × ℝ, ∀ y ∈ closedBall (0 : Space) q,
      let w := phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, y)
      let g := gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) y
      ‖g‖ + ε ≤ 1 - ⟪g, y⟫_ℝ ∧ margin ≤ pathJetRadicand g y ∧ w₀ ≤ w ∧
        L.B (L.p₀, p, y) = pathJetDrift w g y ∧
        (∀ ζ, L.b (L.p₀, p, y) ζ = pathJetMetric w g y ζ) ∧
        (∀ u, fderiv ℝ (pathFrozenPhase eG L₁ L₂ base corr) (p, y)
          (torusAngularVelocity L.Ω p, u) = (w - 1) + ⟪g, u⟫_ℝ) ∧
        ∀ u, fderiv ℝ (pathFrozenPhase eG L₁ L₂ base corr) (p, y) (0, u) = ⟪g, u⟫_ℝ := by
  intro L
  have hf₁ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      ContDiff ℝ (1 : ℕ) (trialGraphCoefficient base corr i) :=
    fun i hi ↦ (hf i hi).of_le (by norm_num)
  obtain ⟨θ, hθ⟩ := exists_graphHighPhaseJet_eq_slice (rate := rate) (δ := δ) hL₁ hL₂ hf₁ h₁ h₂ hp
  refine ⟨θ, fun y hy ↦ ?_⟩
  intro w g
  let F := graphJoinTorusPhase eG L₁ L₂ base corr
  let d : ST →L[ℝ] ℝ := graphHighPhaseJet F δ (graphJoinTorusRate rate L₁ L₂) (0, p, y)
  have hd : HasFDerivAt (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) d (0, y) := hθ y
  obtain ⟨hgap, hslope⟩ := hgeom θ y (closedBall_subset_ball hqr hy)
  have hw : w = 1 + d (1, 0) := by
    change phaseGraphSlope 1 _ _ = _
    rw [phaseGraphSlope, one_mul, hd.fderiv]
  have hg (u : Space) : d (0, u) = ⟪g, u⟫_ℝ := by
    have h := hd.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) y)
    have hx : HasFDerivAt (fun x : Space ↦ (base ∘ eG.symm) (θ, x))
        (d.comp (ContinuousLinearMap.inr ℝ ℝ Space)) y := by
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
      simp only [comp_apply, graphTrialBallSlowSlice, zero_smul, zero_add]
    change _ = ⟪(InnerProductSpace.toDual ℝ Space).symm (fderiv ℝ _ y), u⟫_ℝ
    rw [InnerProductSpace.toDual_symm_apply, hx.fderiv]
    rfl
  have hN : margin ≤ pathJetRadicand g y := by
    have hgap' : ‖g‖ + ε ≤ 1 - ⟪g, y⟫_ℝ := hgap
    have h1 := pow_le_pow_left₀ (add_nonneg (norm_nonneg g) hε) hgap' 2
    have h2 : 0 ≤ ‖g‖ * ε := mul_nonneg (norm_nonneg _) hε
    rw [pathJetRadicand]
    linarith only [h1, h2, hmε]
  have hχ : graphSourceCutoff hq hqr y = 1 := (graph_source_cutoff_spec hq hqr).2.2.2.2 y hy
  have hF : DifferentiableAt ℝ F (0, p, y) :=
    (contDiff_graphJoinTorusPhase hf₁ h₁ h₂).differentiable (by simp) _
  have hfd (x : TorusPhase) (u : Space) :
      fderiv ℝ (pathFrozenPhase eG L₁ L₂ base corr) (p, y) (x, u) =
        fderiv ℝ F (0, p, y) (0, x, u) := by
    have h := hF.hasFDerivAt.comp (p, y) (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) (p, y))
    change fderiv ℝ (F ∘ fun z : Base ↦ ((0 : ℝ), z)) (p, y) (x, u) = _
    rw [h.fderiv]
    rfl
  have hjet (s : ℝ) (u : Space) : d (s, u) =
      fderiv ℝ F (0, p, y) (0, s • torusAngularVelocity (graphJoinTorusRate rate L₁ L₂) p, u) := by
    have e : graphHighPhaseTangent δ (graphJoinTorusRate rate L₁ L₂) (0, p, y) (s, u) =
        ((0, s • torusAngularVelocity (graphJoinTorusRate rate L₁ L₂) p, u) :
          ℝ × (TorusPhase × Space)) := by
      change s • ((-δ * (0 : ℝ) / 2, torusAngularVelocity (graphJoinTorusRate rate L₁ L₂) p,
        (0 : Space)) : ℝ × (TorusPhase × Space)) + (0, 0, u) = _
      simp only [mul_zero, zero_div, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add]
    exact congrArg (fderiv ℝ F (0, p, y)) e
  refine ⟨hgap, hN, hslope, ?_, fun ζ ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · rw [hw]
    exact graphHighJetDrift_eq_vector hg hm hN hχ
  · rw [hw]
    exact graphHighJetMetric_eq_vector hg hm hN hχ ζ
  · have h := hjet 1 u
    rw [one_smul] at h
    rw [hfd]
    change fderiv ℝ F (0, p, y) (0, torusAngularVelocity (graphJoinTorusRate rate L₁ L₂) p, u) = _
    rw [← h, hw, ← hg, add_sub_cancel_left, ← map_add]
    simp
  · have h := hjet 0 u
    rw [zero_smul] at h
    rw [hfd, ← h, hg]

/-- The frozen inverse metric is symmetric on the ball where the cutoff is one. -/
theorem graphJoinFrozenSymbols_metric_symm {p : TorusPhase} (hp : p ∈ torusPhaseSet)
    {y : Space} (hy : y ∈ closedBall (0 : Space) q) (u v : Space) :
    let L := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hm hε hmε hw₀ hf h₁ h₂ hgeom R
    ⟪L.b (L.p₀, p, y) u, v⟫_ℝ = ⟪u, L.b (L.p₀, p, y) v⟫_ℝ := by
  intro L
  obtain ⟨θ, h⟩ := graphJoinFrozenSymbols_exists_jet eG rate δ hq hqr hL₁ hL₂ hm hε hmε hw₀ hf
    h₁ h₂ hgeom R hp
  obtain ⟨-, -, -, -, hb, -⟩ := h y hy
  rw [hb, hb]
  exact pathJetMetric_symm _ _ _ _ _

/-- The two scalars of the outer motion: the derivative of the outer coordinate along the unit
timelike direction is the function `b` of (7.12), and the length of its gradient in the inverse
metric is `|2 - b|`. -/
theorem frozen_outer_clock_and_length {p : TorusPhase} (hp : p ∈ torusPhaseSet) :
    let L := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hm hε hmε hw₀ hf h₁ h₂ hgeom R
    let r := pathOuterCoordinate (pathFrozenPhase eG L₁ L₂ base corr)
    ∃ θ : ℝ × ℝ, ∀ y ∈ closedBall (0 : Space) q, y ≠ 0 →
      let w := phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, y)
      let g := gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) y
      L.pathClock r (p, y) =
          2 - 2 * w * (1 - (1 + ‖y‖) * (⟪g, y⟫_ℝ / ‖y‖)) / ((1 + ‖y‖) * pathJetRadicand g y) ∧
        L.pathGradientSq r (p, y) = (2 - L.pathClock r (p, y)) ^ 2 ∧
        GraphJoinPlateauLimitSymbols.pathGradient r (p, y) = pathOuterGradient g y := by
  intro L r
  obtain ⟨θ, h⟩ := graphJoinFrozenSymbols_exists_jet eG rate δ hq hqr hL₁ hL₂ hm hε hmε hw₀ hf
    h₁ h₂ hgeom R hp
  refine ⟨θ, fun y hy hy₀ ↦ ?_⟩
  intro w g
  obtain ⟨-, hN, -, hB, hb, ht, hx⟩ := h y hy
  have hfd := hasFDerivAt_pathOuterCoordinate (f := pathFrozenPhase eG L₁ L₂ base corr)
    (z := (p, y)) hy₀ ((contDiff_pathFrozenPhase eG hf h₁ h₂).differentiable (by simp) _)
  have hgrad : GraphJoinPlateauLimitSymbols.pathGradient r (p, y) = pathOuterGradient g y := by
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [GraphJoinPlateauLimitSymbols.inner_pathGradient, hfd.2, hx, pathOuterGradient,
      inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    ring
  have hclock : L.pathClock r (p, y) =
      -2 * (w - 1) + ⟪pathJetDrift w g y, pathOuterGradient g y⟫_ℝ := by
    rw [GraphJoinPlateauLimitSymbols.pathClock, hfd.2, ht, hB, pathOuterGradient, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm y (pathJetDrift w g y),
      real_inner_comm g (pathJetDrift w g y)]
    ring
  have hN₀ : pathJetRadicand g y ≠ 0 := (hm.trans_le hN).ne'
  refine ⟨hclock.trans (outer_clock_jet_eq hy₀ hN₀), ?_, hgrad⟩
  rw [GraphJoinPlateauLimitSymbols.pathGradientSq, hgrad, hb, hclock]
  exact outer_radial_jet_identity hy₀ hN₀

/-- The first equation of (7.12) for the frozen symbols and every control bounded by `C₀`. The
hypothesis is the estimate `b = 1 + O(α)` of (7.18) at the state, and the outer cosine is the exact
cosine of the outer coordinate. -/
theorem frozen_outer_motion_le {x : RayT} (hp : x.1 ∈ torusPhaseSet) (hqR : R ≤ q)
    (hx : x.2.1 ∈ closedBall (0 : Space) R) (hx₀ : x.2.1 ≠ 0) (hζ : x.2.2 ≠ 0) {e C₀ : ℝ} :
    let L := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hm hε hmε hw₀ hf h₁ h₂ hgeom R
    let r := pathOuterCoordinate (pathFrozenPhase eG L₁ L₂ base corr)
    |L.pathClock r (x.1, x.2.1) - 1| ≤ e → e ≤ 1 → ∀ (δ' v : ℝ), |v| ≤ C₀ →
      |fderiv ℝ (graphBandOuterPrimitive (pathFrozenPhase eG L₁ L₂ base corr)) x
        (torusRayVelocity L.k L.mom L.Ω δ' x v) + v - L.pathCosine r x| ≤ (1 + C₀) * e := by
  intro L r he he₁ δ' v hv
  have hy : x.2.1 ∈ closedBall (0 : Space) q := closedBall_subset_closedBall hqR hx
  obtain ⟨θ, h⟩ := frozen_outer_clock_and_length eG rate δ hq hqr hL₁ hL₂ hm hε hmε hw₀ hf
    h₁ h₂ hgeom R hp
  obtain ⟨-, hsq, -⟩ := h _ hy hx₀
  have hc := abs_le.mp he
  have hlen : |1 * Real.sqrt (L.pathGradientSq r (x.1, x.2.1)) - 1| ≤ e := by
    rw [show L.pathGradientSq r (x.1, x.2.1) = _ from hsq,
      Real.sqrt_sq (show 0 ≤ 2 - L.pathClock r (x.1, x.2.1) by linarith only [hc.2, he₁]),
      one_mul]
    exact abs_le.mpr ⟨by linarith only [hc.2], by linarith only [hc.1]⟩
  have hr : DifferentiableAt ℝ r (x.1, x.2.1) :=
    (hasFDerivAt_pathOuterCoordinate hx₀
      ((contDiff_pathFrozenPhase eG hf h₁ h₂).differentiable (by simp) _)).1
  have he' : |1 * L.pathClock r (x.1, x.2.1) - 1| ≤ e := by rwa [one_mul]
  have hmain := L.abs_path_motion_le hp hx hζ
    (graphJoinFrozenSymbols_metric_symm eG rate δ hq hqr hL₁ hL₂ hm hε hmε hw₀ hf h₁ h₂ hgeom R
      hp hy) hr δ' hv hlen he'
  change |fderiv ℝ (fun q : RayT ↦ r (q.1, q.2.1)) x _ + v - _| ≤ _
  refine le_trans (le_of_eq ?_) (hmain.trans (le_of_eq ?_))
  · congr 1
    ring
  · ring

/-- The two scalars of the core motion: the derivative of the hyperbolic radius along the unit
timelike direction and the length of its gradient in the inverse metric. -/
theorem frozen_core_clock_and_length {p : TorusPhase} (hp : p ∈ torusPhaseSet) :
    let L := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hm hε hmε hw₀ hf h₁ h₂ hgeom R
    ∃ θ : ℝ × ℝ, ∀ y ∈ closedBall (0 : Space) q, y ≠ 0 → ‖y‖ < 1 →
      let w := phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, y)
      let g := gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) y
      L.pathClock pathCoreCoordinate (p, y) =
          w * ((1 - ⟪g, y⟫_ℝ) * ‖y‖ + ⟪g, y⟫_ℝ / ‖y‖) / (pathJetRadicand g y * (1 - ‖y‖ ^ 2)) ∧
        L.pathGradientSq pathCoreCoordinate (p, y) = L.pathClock pathCoreCoordinate (p, y) ^ 2 +
          w ^ 2 / (pathJetRadicand g y * (1 - ‖y‖ ^ 2)) ∧
        GraphJoinPlateauLimitSymbols.pathGradient pathCoreCoordinate (p, y) =
          pathCoreGradient y := by
  intro L
  obtain ⟨θ, h⟩ := graphJoinFrozenSymbols_exists_jet eG rate δ hq hqr hL₁ hL₂ hm hε hmε hw₀ hf
    h₁ h₂ hgeom R hp
  refine ⟨θ, fun y hy hy₀ hy₁ ↦ ?_⟩
  intro w g
  obtain ⟨-, -, -, hB, hb, -, -⟩ := h y hy
  have hfd := hasFDerivAt_pathCoreCoordinate (z := (p, y)) hy₀ hy₁
  have hgrad : GraphJoinPlateauLimitSymbols.pathGradient pathCoreCoordinate (p, y) =
      pathCoreGradient y := by
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [GraphJoinPlateauLimitSymbols.inner_pathGradient, hfd.2, pathCoreGradient,
      real_inner_smul_left]
    ring
  have hclock : L.pathClock pathCoreCoordinate (p, y) =
      ⟪pathJetDrift w g y, pathCoreGradient y⟫_ℝ := by
    rw [GraphJoinPlateauLimitSymbols.pathClock, hfd.2, hB, pathCoreGradient,
      real_inner_smul_right, real_inner_comm y (pathJetDrift w g y)]
    ring
  obtain ⟨h1, h2⟩ := core_radial_jet_identity (w := w) (g := g) hy₀ hy₁
  refine ⟨hclock.trans h1, ?_, hgrad⟩
  rw [GraphJoinPlateauLimitSymbols.pathGradientSq, hgrad, hb, hclock]
  exact h2

end Frozen

end NLW
