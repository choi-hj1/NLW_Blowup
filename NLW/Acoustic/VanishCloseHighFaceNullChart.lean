module

public import NLW.Acoustic.VanishCloseHighFaceNullInverse

import all NLW.Acoustic.GraphSignedNullArc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The null arcs in a chart with two derivatives

Section 7.2: in the physical chart the signed equation is the equation of a null line, and the
magnitude is the pairing with the gradient of the phase. The statements are those of
`GraphSignedNullArc` for a chart with two derivatives.

* `signed_scalar_arc_two`: the arc in the phase time.
* `signed_chart_geometry_two`: the bounds for the gradient of the phase.
* `signed_phase_compact_bounds_two`: the bounds for the graph.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "D" => StrongDual ℝ ST
local notation "Ray" => TorusRayPhase Space

private theorem chart_normal_two
    (Φ : OpenPartialHomeomorph ST ST) (hΦ : ContDiffOn ℝ 2 Φ Φ.source)
    (hInv : ContDiffOn ℝ 2 Φ.symm Φ.target) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlower : ∀ z ∈ Φ.source, let n := lightCovectorComponents (lightChartNormal Φ z)
      (Φ z).1 < 0 ∧ c₀ ≤ -(Φ z).1 * (n.1 - ‖n.2‖)) :
    let A := fderiv ℝ Φ.symm
    let N := fun z ↦ lightCovectorComponents (lightChartNormal Φ z)
    ContDiffOn ℝ 1 A Φ.target ∧
      (∀ z ∈ Φ.target, HasFDerivAt Φ.symm (A z) z) ∧
      (∀ z ∈ Φ.source, IsUnit (fderiv ℝ Φ z)) ∧
      ContDiffOn ℝ 1 N Φ.source ∧
      (∀ z ∈ Φ.source, 0 < lightChartC Φ z) ∧
      (∀ z ∈ Φ.source, DifferentiableAt ℝ (lightChartC Φ) z) := by
  dsimp only
  let A := fderiv ℝ Φ.symm
  have hΦat (z : ST) (hz : z ∈ Φ.source) : ContDiffAt ℝ 2 Φ z :=
    hΦ.contDiffAt (Φ.open_source.mem_nhds hz)
  have hInvAt (z : ST) (hz : z ∈ Φ.target) : ContDiffAt ℝ 2 Φ.symm z :=
    hInv.contDiffAt (Φ.open_target.mem_nhds hz)
  have hA : ContDiffOn ℝ 1 A Φ.target := fun z hz ↦
    ((hInvAt z hz).fderiv_right (m := 1) (by norm_num)).contDiffWithinAt
  have hAd (z : ST) (hz : z ∈ Φ.target) : HasFDerivAt Φ.symm (A z) z :=
    ((hInvAt z hz).differentiableAt (by simp)).hasFDerivAt
  have hunit (z : ST) (hz : z ∈ Φ.source) :=
    graph_signed_inverse_derivative Φ hz ((hΦat z hz).differentiableAt (by simp))
      (hAd _ (Φ.map_source hz)).differentiableAt
  let N := fun z : ST ↦ lightCovectorComponents (lightChartNormal Φ z)
  have hN : ContDiffOn ℝ 1 N Φ.source := by
    have heq (z : ST) (hz : z ∈ Φ.source) :
        lightChartNormal Φ z = (ContinuousLinearMap.fst ℝ ℝ Space).comp (A (Φ z)) := by
      rw [lightChartNormal, lightPhysicalCovector, (hunit z hz).2]
      apply ContinuousLinearMap.ext
      intro w
      change lightChartCovector (1, 0) (A (Φ z) w) = (A (Φ z) w).1
      rw [light_chart_covector_apply, one_mul, inner_zero_left, add_zero]
    have hN' : ContDiffOn ℝ 1 (fun z ↦ lightCovectorComponents
        ((ContinuousLinearMap.fst ℝ ℝ Space).comp (A (Φ z)))) Φ.source :=
      lightCovectorComponents.contDiff.comp_contDiffOn
        ((contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ Space)).clm_comp
          (hA.comp (hΦ.of_le (by simp)) Φ.mapsTo))
    exact hN'.congr fun z hz ↦ congrArg lightCovectorComponents (heq z hz)
  have hc (z : ST) (hz : z ∈ Φ.source) : 0 < lightChartC Φ z := by
    rw [light_chart_c_eq]
    have hl := hc₀.trans_le (hlower z hz).2
    have hdiff := (mul_pos_iff_of_pos_left (neg_pos.mpr (hlower z hz).1)).mp hl
    have hsum : 0 < (N z).1 + ‖(N z).2‖ := by dsimp only [N] at *; linarith [norm_nonneg (N z).2]
    nlinarith only [mul_pos hdiff hsum]
  have hcd (z : ST) (hz : z ∈ Φ.source) : DifferentiableAt ℝ (lightChartC Φ) z := by
    have hn := hN.contDiffAt (Φ.open_source.mem_nhds hz)
    have hdiff := (hn.fst.pow 2).sub
      ((hn.snd.inner ℝ hn.snd))
    have he : (fun z ↦ (N z).1 ^ 2 - ⟪(N z).2, (N z).2⟫_ℝ) = lightChartC Φ := by
      funext w
      rw [light_chart_c_eq, real_inner_self_eq_norm_sq]
    rw [he] at hdiff
    exact hdiff.differentiableAt (by simp)
  exact ⟨hA, hAd, fun z hz ↦ (hunit z hz).1, hN, hc, hcd⟩

/-- Section 7.2: a solution of the signed equation of sign `σ` is a physical null arc in the phase
time, in a chart with two derivatives. -/
theorem signed_scalar_arc_two
    (Φ : OpenPartialHomeomorph ST ST) {q : ℝ → RayPhase Space}
    {k m : RayPhase Space → ℝ} {s t σ δ c₀ C₀ : ℝ}
    (hΦ : ContDiffOn ℝ 2 Φ Φ.source) (hInv : ContDiffOn ℝ 2 Φ.symm Φ.target)
    (hst : s ≠ t) (hσ : σ ^ 2 = 1) (hm : ray_pos_homogeneous m) (hk : ray_pos_homogeneous k)
    (hchart : ∀ u ∈ uIcc s t, ((q u).1, (q u).2.1) ∈ Φ.source)
    (hmd : ∀ u ∈ uIcc s t, ContDiffAt ℝ 1 m (q u))
    (hkd : ∀ u ∈ uIcc s t, ContDiffAt ℝ 1 k (q u))
    (hpos : ∀ u ∈ uIcc s t, 0 < k (q u))
    (hAC : AbsolutelyContinuousOnInterval q s t)
    (hd : ∀ᵐ u ∂volume, u ∈ uIcc s t → HasDerivAt q (rayVelocity k m δ σ (q u)) u)
    (hkChart : ∀ r : RayPhase Space, (r.1, r.2.1) ∈ Φ.source → k r = lightChartK Φ r)
    (hmChart : ∀ r : RayPhase Space, (r.1, r.2.1) ∈ Φ.source → m r = lightChartM Φ r)
    (hc₀ : 0 < c₀)
    (hgeom : ∀ z ∈ Φ.source, let n := lightCovectorComponents (lightChartNormal Φ z)
      (Φ z).1 < 0 ∧ c₀ ≤ -(Φ z).1 * (n.1 - ‖n.2‖) ∧
        -(Φ z).1 * (n.1 + ‖n.2‖) ≤ C₀ ∧
        (c₀ ≤ -(Φ z).1 * Real.exp z.1 ∧ -(Φ z).1 * Real.exp z.1 ≤ C₀)) :
    Nonempty (HighPhysicalNullArc (fun a ↦ k (q (lightScalarParameter s (q s).1 σ a)))
        (q s).1 (q t).1 (-1) δ c₀ C₀) := by
  let A := fderiv ℝ Φ.symm
  let N := fun z ↦ lightCovectorComponents (lightChartNormal Φ z)
  obtain ⟨hA, hAd, hunit, hN, hc, hcd⟩ := chart_normal_two Φ hΦ hInv hc₀
    (fun z hz ↦ ⟨(hgeom z hz).1, (hgeom z hz).2.1⟩)
  have hspec := light_chart_hsymbol hunit hc
  have hsymbol (z : ST) (hz : z ∈ Φ.source) (ξ : D) :
      lightPullbackSymbol Φ lightMinkowskiForm z ξ =
      lightWaveSymbol (lightChartC Φ) m k (lightChartPhase z ξ) := by
    rw [hspec z hz ξ, light_chart_phase_apply, lightWaveSymbol, lightWaveSymbol,
      hkChart _ (by simpa only [Prod.eta] using hz), hmChart _ (by simpa only [Prod.eta] using hz)]
  let p := lightUnscaledRay q s δ σ
  let Q := fun a ↦ lightSheetLift m k σ (p a)
  let x := fun a ↦ lightChartBase (Q a)
  let ξ := fun a ↦ lightChartFiber (Q a)
  obtain ⟨hclock, hx, hcot, hnull, hHam⟩ :=
    light_lift_ae Φ hsymbol hσ hm hk hchart hcd (fun z hz ↦ (hc z hz).ne')
      hmd hkd hpos hAC hd
  let H := lightReducedHamiltonian m k σ
  let V := fun a ↦ (-rayTimeDeriv H (p a), (1 : ℝ), rayFiberGrad H (p a), -rayBaseGrad H (p a))
  let factor := fun a ↦ (2 * lightChartC Φ (x a) * σ * k (p a))⁻¹
  change ∀ a ∈ uIcc (q s).1 (q t).1, (x a).1 = a at hclock
  change MapsTo x (uIcc (q s).1 (q t).1) Φ.source at hx
  change AbsolutelyContinuousOnInterval (fun a ↦ (x a, ξ a)) (q s).1 (q t).1 at hcot
  change ∀ a ∈ uIcc (q s).1 (q t).1,
    ξ a ≠ 0 ∧ lightPullbackSymbol Φ lightMinkowskiForm (x a) (ξ a) = 0 at hnull
  change ∀ᵐ a ∂volume, a ∈ uIcc (q s).1 (q t).1 →
    HasDerivAt x (lightChartBase (V a)) a ∧ HasDerivAt ξ (lightChartFiber (V a)) a ∧
    (∀ ζ : D, ζ (lightChartBase (V a)) = factor a *
      fderiv ℝ (lightPullbackSymbol Φ lightMinkowskiForm (x a)) (ξ a) ζ) ∧
    (∀ v : ST, lightChartFiber (V a) v = -(factor a *
      fderiv ℝ (fun w ↦ lightPullbackSymbol Φ lightMinkowskiForm w (ξ a)) (x a) v)) at hHam
  have hab := graph_signed_endpoints_ne hst hσ hAC hd
  have hpair : ∀ᵐ a ∂volume, a ∈ uIcc (q s).1 (q t).1 →
      let π := lightCovectorComponents (lightPhysicalCovector Φ (x a) (ξ a))
      let n := N (x a)
      k (q (lightScalarParameter s (q s).1 σ a)) =
        Real.exp (-δ * a) * (|π.1 * n.1 - ⟪π.2, n.2⟫_ℝ| / (n.1 ^ 2 - ‖n.2‖ ^ 2)) := by
    filter_upwards with a ha
    exact graph_signed_lift_pairing Φ (m := m) (q := q) (s := s) (δ := δ) (σ := σ) (a := a)
      hk hkChart (hx ha) (hclock a ha) (hunit _ (hx ha)) (hc _ (hx ha)) (hnull a ha).2
  exact graph_signed_chart_transfer Φ A hΦ hA hAd hab hx hcot hHam
    (hnull _ left_mem_uIcc).1 (hnull _ left_mem_uIcc).2 hclock hN.continuousOn hgeom hpair

/-- Section 7.2: the uniform bounds for the gradient of the phase, for a graph with two derivatives.
-/
theorem signed_chart_geometry_two
    (Φ : OpenPartialHomeomorph ST ST) {ψ phase : ST → ℝ} {a₀ M R η w₀ w₁ G : ℝ}
    (hη : 0 < η) (hw₀ : 0 < w₀)
    (hforward : (Φ : ST → ST) = physicalGraphMap ψ)
    (hinv : (Φ.symm : ST → ST) = physicalGraphCoordinates phase)
    (hsource : Φ.source = (Ioi a₀ ×ˢ Metric.ball 0 R) ∩
      physicalGraphMap ψ ⁻¹' physicalGraphTail (a₀ + M) R)
    (htarget : Φ.target = physicalGraphTail (a₀ + M) R)
    (hΦ : ContDiffOn ℝ 2 Φ Φ.source) (hInv : ContDiffOn ℝ 2 Φ.symm Φ.target)
    (hψ : ContDiff ℝ 2 ψ)
    (hb : ∀ z : ST, z.2 ∈ Metric.ball (0 : Space) R → |ψ z| ≤ M)
    (hw : ∀ z : ST, z.2 ∈ Metric.ball (0 : Space) R →
      w₀ ≤ phaseGraphSlope 1 ψ z ∧ phaseGraphSlope 1 ψ z ≤ w₁)
    (hg : ∀ z : ST, z.2 ∈ Metric.ball (0 : Space) R →
      let g := gradient (fun x ↦ ψ (z.1, x)) z.2
      ‖g‖ ≤ G ∧ ‖g‖ + η ≤ 1 - ⟪g, z.2⟫_ℝ) :
    ∀ z ∈ Φ.source, let n := lightCovectorComponents (lightChartNormal Φ z)
      (Φ z).1 < 0 ∧
        min (η / w₁) (Real.exp (-M)) ≤ -(Φ z).1 * (n.1 - ‖n.2‖) ∧
        -(Φ z).1 * (n.1 + ‖n.2‖) ≤ max (Real.exp M) ((1 + G * (R + 1)) / w₀) ∧
        (min (η / w₁) (Real.exp (-M)) ≤ -(Φ z).1 * Real.exp z.1 ∧
          -(Φ z).1 * Real.exp z.1 ≤ max (Real.exp M) ((1 + G * (R + 1)) / w₀)) := by
  intro z hz n
  let p := Φ z
  have hp : p ∈ physicalGraphTail (a₀ + M) R := htarget ▸ Φ.map_source hz
  have hleft : (phase p, (physicalToSimilarity p).2) = z := by
    have he := Φ.left_inv hz
    rwa [hinv] at he
  have hyz : z.2 ∈ Metric.ball (0 : Space) R := (hsource ▸ hz).1.2
  have hgraph : ∀ᶠ p' in 𝓝 p, phase p' + ψ (phase p', (physicalToSimilarity p').2) =
      (physicalToSimilarity p').1 := by
    filter_upwards [(isOpen_physicalGraphTail (E := Space) _ _).mem_nhds hp] with p' hp'
    have he := Φ.right_inv (htarget.symm ▸ hp')
    rw [hforward, hinv] at he
    have he' := congrArg physicalToSimilarity he
    change physicalToSimilarity (similarityToPhysical _) = _ at he'
    rw [physicalToSimilarity_similarityToPhysical] at he'
    exact congrArg Prod.fst he'
  have hi := (hInv.contDiffAt (Φ.open_target.mem_nhds (Φ.map_source hz))).differentiableAt (by simp)
  have hd := (hΦ.contDiffAt (Φ.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hu := (graph_signed_inverse_derivative Φ hz hd hi).1
  have hn := hasFDerivAt_light_chart_time Φ hz hd hu hi
  rw [hinv] at hn
  have hn' : HasFDerivAt phase (lightChartNormal Φ z) p := hn
  have hnorm := graph_signed_normal_components hn'
  have hey := congrArg (fun q : ST ↦ q.2) hleft
  have hea := congrArg (fun q : ST ↦ q.1) hleft
  change (physicalToSimilarity p).2 = z.2 at hey
  change phase p = z.1 at hea
  have hgrad : ‖gradient (fun x ↦ ψ (phase p, x)) (physicalToSimilarity p).2‖ ≤ G ∧
      ‖gradient (fun x ↦ ψ (phase p, x)) (physicalToSimilarity p).2‖ + η ≤
        1 - ⟪gradient (fun x ↦ ψ (phase p, x)) (physicalToSimilarity p).2,
          (physicalToSimilarity p).2⟫_ℝ := by
    rw [hea, hey]
    exact hg z hyz
  obtain ⟨hlo, hhi, hpl, hpu⟩ := physical_graph_signed_time_bounds hp.2.1 hn'.differentiableAt
    (hleft.symm ▸ hψ.differentiable (by simp) z) hgraph hη hw₀
    (hleft.symm ▸ (hw z hyz).1) (hleft.symm ▸ (hw z hyz).2) (hleft.symm ▸ hb z hyz)
    (show ‖(physicalToSimilarity p).2‖ ≤ R from by
      rw [hey]
      exact (mem_ball_zero_iff.mp hyz).le)
    hgrad.1 hgrad.2
  refine ⟨hp.2.1, ?_⟩
  change _ ≤ -p.1 * ((lightCovectorComponents (lightChartNormal Φ z)).1 -
    ‖(lightCovectorComponents (lightChartNormal Φ z)).2‖) ∧ _
  dsimp only [n]
  rw [hnorm.1, hnorm.2, ← hea]
  exact ⟨(min_le_left _ _).trans hlo, hhi.trans (le_max_right _ _),
    (min_le_right _ _).trans hpl, hpu.trans (le_max_left _ _)⟩

/-- A graph with two derivatives and its gradient are bounded over the torus and a ball. -/
theorem signed_phase_compact_bounds_two {F : ℝ × (TorusPhase × Space) → ℝ}
    (hF₀ : ContDiff ℝ 2 (fun p : TorusPhase × Space ↦ F (0, p))) (R : ℝ) :
    ∃ M G : ℝ, 0 ≤ M ∧ ∀ p ∈ torusPhaseSet, ∀ x ∈ Metric.ball (0 : Space) R,
      |F (0, p, x)| ≤ M ∧ ‖gradient (fun y ↦ F (0, p, y)) x‖ ≤ G := by
  let U := torusPhaseSet ×ˢ Metric.closedBall (0 : Space) R
  have hU : IsCompact U := isCompact_torusPhaseSet.prod (isCompact_closedBall 0 R)
  obtain ⟨M, hM⟩ := hU.exists_bound_of_continuousOn hF₀.continuous.continuousOn
  have hgrad : Continuous (fun p : TorusPhase × Space ↦ gradient (fun x ↦ F (0, p.1, x)) p.2) := by
    have hf (p : TorusPhase × Space) :
        fderiv ℝ (fun x ↦ F (0, p.1, x)) p.2 =
          (fderiv ℝ (fun z : TorusPhase × Space ↦ F (0, z)) p).comp (inr ℝ TorusPhase Space) :=
      ((hF₀.differentiable (by simp) p).hasFDerivAt.comp p.2
        (hasFDerivAt_prodMk_right p.1 p.2)).fderiv
    simp_rw [gradient, hf]
    exact (InnerProductSpace.toDual ℝ Space).symm.continuous.comp
      ((hF₀.fderiv_right (m := 0) (by norm_num)).continuous.clm_comp continuous_const)
  obtain ⟨G, hG⟩ := hU.exists_bound_of_continuousOn hgrad.continuousOn
  refine ⟨max 0 M, G, le_max_left _ _, fun p hp x hx ↦ ⟨?_, ?_⟩⟩
  · have hh := hM (p, x) ⟨hp, Metric.ball_subset_closedBall hx⟩
    rw [Real.norm_eq_abs] at hh
    exact hh.trans (le_max_right _ _)
  · exact hG (p, x) ⟨hp, Metric.ball_subset_closedBall hx⟩

end NLW
