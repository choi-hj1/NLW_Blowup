module

public import NLW.Acoustic.VanishCloseRayGeomNullSymbol

import all NLW.Acoustic.GraphSignedNullArc
import all NLW.Acoustic.GraphSignedNullTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Null arcs in a physical chart of finite regularity

Section 7.2: on an interval with one fixed control sign the trajectory is a straight null line in
physical coordinates with a constant covector. The chart is twice differentiable.

* `nullChart_geometry`: the bounds of the physical covector of the phase and of the remaining time.
* `nullChart_scalar_arc`: the arc with its position, covector and pointwise magnitude.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space

/-- The physical covector of the phase is timelike with constants depending only on the gap, the
slope bounds, the radius and the bounds of the profile and its gradient over the ball. -/
theorem nullChart_geometry (Φ : OpenPartialHomeomorph ST ST) {ψ : ST → ℝ}
    {M R η w₀ w₁ G : ℝ} (hη : 0 < η) (hw₀ : 0 < w₀)
    (hforward : (Φ : ST → ST) = physicalGraphMap ψ)
    (hinv : (Φ.symm : ST → ST) = physicalGraphCoordinates (physicalGraphPhase ψ))
    (hsource : Φ.source = {z : ST | z.2 ∈ Metric.ball (0 : Space) R})
    (hΦ : ContDiffOn ℝ 2 Φ Φ.source) (hInv : ContDiffOn ℝ 2 Φ.symm Φ.target)
    (hψ : Differentiable ℝ ψ)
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
  let phase := physicalGraphPhase ψ
  have hp : p.1 < 0 := by
    change (Φ z).1 < 0
    rw [hforward]
    exact neg_neg_of_pos (Real.exp_pos _)
  have hleft : (phase p, (physicalToSimilarity p).2) = z := by
    have he := Φ.left_inv hz
    rwa [hinv] at he
  have hyz : z.2 ∈ Metric.ball (0 : Space) R := by rwa [hsource] at hz
  have hgraph : ∀ᶠ p' in 𝓝 p, phase p' + ψ (phase p', (physicalToSimilarity p').2) =
      (physicalToSimilarity p').1 := by
    filter_upwards [Φ.open_target.mem_nhds (Φ.map_source hz)] with p' hp'
    have he := Φ.right_inv hp'
    rw [hforward, hinv] at he
    have he' := congrArg physicalToSimilarity he
    change physicalToSimilarity (similarityToPhysical _) = _ at he'
    rw [physicalToSimilarity_similarityToPhysical] at he'
    exact congrArg Prod.fst he'
  have hi := (hInv.contDiffAt (Φ.open_target.mem_nhds (Φ.map_source hz))).differentiableAt
    two_ne_zero
  have hd := (hΦ.contDiffAt (Φ.open_source.mem_nhds hz)).differentiableAt two_ne_zero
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
  obtain ⟨hlo, hhi, hpl, hpu⟩ := physical_graph_signed_time_bounds hp hn'.differentiableAt
    (hleft.symm ▸ hψ z) hgraph hη hw₀
    (hleft.symm ▸ (hw z hyz).1) (hleft.symm ▸ (hw z hyz).2) (hleft.symm ▸ hb z hyz)
    (show ‖(physicalToSimilarity p).2‖ ≤ R from by
      rw [hey]
      exact (mem_ball_zero_iff.mp hyz).le)
    hgrad.1 hgrad.2
  refine ⟨hp, ?_⟩
  change _ ≤ -p.1 * ((lightCovectorComponents (lightChartNormal Φ z)).1 -
    ‖(lightCovectorComponents (lightChartNormal Φ z)).2‖) ∧ _
  dsimp only [n]
  rw [hnorm.1, hnorm.2, ← hea]
  exact ⟨(min_le_left _ _).trans hlo, hhi.trans (le_max_right _ _),
    (min_le_right _ _).trans hpl, hpu.trans (le_max_left _ _)⟩

/-- A ray with one fixed sign, in the clock `a`, is a physical null arc. The covector at the
initial point, the position, the phase and the physical jet are those of the chart, and the
magnitude is given by the pairing at every time. -/
theorem nullChart_scalar_arc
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
    let Q := fun a ↦ lightSheetLift m k σ (lightUnscaledRay q s δ σ a)
    let X := fun a ↦ lightChartBase (Q a)
    let N := fun a ↦ lightCovectorComponents (lightChartNormal Φ (X a))
    ∃ arc : HighPhysicalNullArc (fun a ↦ k (q (lightScalarParameter s (q s).1 σ a)))
        (q s).1 (q t).1 (-1) δ c₀ C₀,
      arc.covector (q s).1 = lightCovectorComponents
        (lightPhysicalCovector Φ (X (q s).1) (lightChartFiber (Q (q s).1))) ∧
      arc.position = Φ ∘ X ∧ arc.phase = id ∧
      arc.timeDerivative = (fun a ↦ (N a).1) ∧ arc.gradient = (fun a ↦ (N a).2) ∧
      EqOn (fun a ↦ k (q (lightScalarParameter s (q s).1 σ a)))
        (fun a ↦ Real.exp (-δ * arc.phase a) *
          (|(arc.covector a).1 * arc.timeDerivative a -
            ⟪(arc.covector a).2, arc.gradient a⟫_ℝ| /
            (arc.timeDerivative a ^ 2 - ‖arc.gradient a‖ ^ 2))) (uIcc (q s).1 (q t).1) := by
  intro Q X N
  let A := fderiv ℝ Φ.symm
  obtain ⟨hA, hAd, hunit, hN, hc, hcd⟩ := nullChart_normal Φ hΦ hInv hc₀
    (fun z hz ↦ ⟨(hgeom z hz).1, (hgeom z hz).2.1⟩)
  have hspec := light_chart_hsymbol hunit hc
  have hsymbol (z : ST) (hz : z ∈ Φ.source) (ξ : StrongDual ℝ ST) :
      lightPullbackSymbol Φ lightMinkowskiForm z ξ =
      lightWaveSymbol (lightChartC Φ) m k (lightChartPhase z ξ) := by
    rw [hspec z hz ξ, light_chart_phase_apply, lightWaveSymbol, lightWaveSymbol,
      hkChart _ (by simpa only [Prod.eta] using hz), hmChart _ (by simpa only [Prod.eta] using hz)]
  let p := lightUnscaledRay q s δ σ
  let x := X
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
    (∀ ζ : StrongDual ℝ ST, ζ (lightChartBase (V a)) = factor a *
      fderiv ℝ (lightPullbackSymbol Φ lightMinkowskiForm (x a)) (ξ a) ζ) ∧
    (∀ v : ST, lightChartFiber (V a) v = -(factor a *
      fderiv ℝ (fun w ↦ lightPullbackSymbol Φ lightMinkowskiForm w (ξ a)) (x a) v)) at hHam
  have hab := graph_signed_endpoints_ne hst hσ hAC hd
  let π := fun a ↦ lightCovectorComponents (lightPhysicalCovector Φ (x a) (ξ a))
  have hNx := hN.continuousOn.comp hcot.continuousOn.fst hx
  have hpair (a : ℝ) (ha : a ∈ uIcc (q s).1 (q t).1) :
      k (q (lightScalarParameter s (q s).1 σ a)) =
        Real.exp (-δ * a) * (|(π a).1 * (N a).1 - ⟪(π a).2, (N a).2⟫_ℝ| /
          ((N a).1 ^ 2 - ‖(N a).2‖ ^ 2)) :=
    graph_signed_lift_pairing Φ (m := m) (q := q) (s := s) (δ := δ) (σ := σ) (a := a)
      hk hkChart (hx ha) (hclock a ha) (hunit _ (hx ha)) (hc _ (hx ha)) (hnull a ha).2
  obtain ⟨hz, hη, hvel⟩ := light_minkowski_arc_transfer Φ A hΦ hA hAd hx hcot hHam
  obtain ⟨_, _, hτ, hconst, _, _⟩ := light_minkowski_null_arc_eq_line Φ A
    hΦ hA hAd hab hx hcot hHam
    (hnull _ left_mem_uIcc).1 (hnull _ left_mem_uIcc).2
  have hn : (π (q s).1).1 ^ 2 = ‖(π (q s).1).2‖ ^ 2 := by
    have h := (hnull _ left_mem_uIcc).2
    rwa [light_minkowski_pullback_symbol_eq, sub_eq_zero] at h
  refine ⟨{
    position := Φ ∘ x
    covector := π
    phase := id
    timeDerivative := fun a ↦ (N a).1
    gradient := fun a ↦ (N a).2
    factor := fun a ↦ 2 * factor a
    position_ac := hz
    covector_ac := lightCovectorComponents.lipschitzWith.comp_absolutelyContinuousOnInterval hη
    timeCovector_ne := hτ
    covector_deriv := ?_
    covector_null := ?_
    position_deriv := hvel.mono fun _ hu hmem ↦ (hu hmem).1
    phase_ac := contDiff_id.contDiffOn.absolutelyContinuousOnInterval
    phase_deriv := .of_forall fun a _ ↦ by simpa only [neg_neg] using hasDerivAt_id a
    timeDerivative_continuousOn := hNx.fst
    gradient_continuousOn := hNx.snd
    magnitude_pairing := .of_forall hpair
    timelike_lower := fun a ha ↦ (hgeom _ (hx ha)).2.1
    timelike_upper := fun a ha ↦ (hgeom _ (hx ha)).2.2.1
    phase_bound := fun a ha ↦ by simpa only [Function.comp_apply, hclock a ha, id_eq] using
      (hgeom _ (hx ha)).2.2.2 }, rfl, rfl, rfl, rfl, rfl, fun a ha ↦ hpair a ha⟩
  · filter_upwards [hvel] with a ha hmem
    have h := lightCovectorComponents.hasFDerivAt.comp_hasDerivAt a (ha hmem).2
    rwa [map_zero] at h
  · filter_upwards with a ha
    have h : π a = π (q s).1 := congrArg lightCovectorComponents (hconst ha)
    rwa [h]

end NLW
