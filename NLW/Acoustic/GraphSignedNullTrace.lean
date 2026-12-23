module

public import NLW.Acoustic.GraphNullExcursionCap
import all NLW.Acoustic.GraphSignedNullArc
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Traces of the physical graph along signed torus rays -/

public section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Ray" => TorusRayPhase Space

private theorem physical_arc_comp_signed_clock_trace {l : ℝ → ℝ} {s t σ δ c₀ C₀ : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (p : HighPhysicalNullArc l (-σ * (s - s)) (-σ * (t - s)) (-1) δ c₀ C₀) :
    let a := fun u ↦ -σ * (u - s)
    ∃ p' : HighPhysicalNullArc (l ∘ a) s t σ δ c₀ C₀,
      p'.covector = p.covector ∘ a ∧ p'.position = p.position ∘ a ∧
        p'.phase = p.phase ∘ a ∧ p'.timeDerivative = p.timeDerivative ∘ a ∧
        p'.gradient = p.gradient ∘ a := by
  intro a
  have ha (u : ℝ) : HasDerivAt a (-σ) u := by
    simpa only [mul_one] using ((hasDerivAt_id' u).sub_const s).const_mul (-σ)
  have horder : Monotone a ∨ Antitone a := by
    rcases hσ with rfl | rfl
    · right; intro x y hxy; dsimp only [a]; linarith only [hxy]
    · left; intro x y hxy; dsimp only [a]; linarith only [hxy]
  have hiso : Isometry a := Isometry.of_dist_eq fun x y ↦ by
    simp only [Real.dist_eq, a, show ∀ x y : ℝ, -σ * (x - s) - -σ * (y - s) =
      -σ * (x - y) by intros; ring, abs_mul, abs_neg]
    rcases hσ with rfl | rfl <;> simp
  have hmp : MeasurePreserving a volume volume := by
    rcases hσ with rfl | rfl
    · have he : a = fun u ↦ s - u := by funext u; dsimp only [a]; ring
      rw [he]
      exact Measure.measurePreserving_sub_left volume _
    · have he : a = fun u ↦ -s + u := by funext u; dsimp only [a]; ring
      rw [he]
      exact measurePreserving_add_left volume _
  have hmaps : MapsTo a (uIcc s t) (uIcc (a s) (a t)) :=
    horder.elim (fun hm ↦ hm.mapsTo_uIcc) (fun hm ↦ hm.mapsTo_uIcc)
  refine ⟨{
    position := p.position ∘ a
    covector := p.covector ∘ a
    phase := p.phase ∘ a
    timeDerivative := p.timeDerivative ∘ a
    gradient := p.gradient ∘ a
    factor := fun u ↦ -σ * p.factor (a u)
    position_ac := graph_signed_clock_comp_ac p.position_ac hiso horder
    covector_ac := graph_signed_clock_comp_ac p.covector_ac hiso horder
    timeCovector_ne := p.timeCovector_ne
    covector_deriv := ?_
    covector_null := ?_
    position_deriv := ?_
    phase_ac := graph_signed_clock_comp_ac p.phase_ac hiso horder
    phase_deriv := ?_
    timeDerivative_continuousOn := p.timeDerivative_continuousOn.comp
      hiso.continuous.continuousOn hmaps
    gradient_continuousOn := p.gradient_continuousOn.comp hiso.continuous.continuousOn hmaps
    magnitude_pairing := ?_
    timelike_lower := fun u hu ↦ p.timelike_lower (a u) (hmaps hu)
    timelike_upper := fun u hu ↦ p.timelike_upper (a u) (hmaps hu)
    phase_bound := fun u hu ↦ p.phase_bound (a u) (hmaps hu) }, rfl, rfl, rfl, rfl, rfl⟩
  · filter_upwards [hmp.quasiMeasurePreserving.ae p.covector_deriv] with u hu hmem
    simpa only [smul_zero] using (hu (hmaps hmem)).scomp u (ha u)
  · filter_upwards [hmp.quasiMeasurePreserving.ae p.covector_null] with u hu hmem
    exact hu (hmaps hmem)
  · filter_upwards [hmp.quasiMeasurePreserving.ae p.position_deriv] with u hu hmem
    simpa only [Function.comp_apply, smul_smul] using (hu (hmaps hmem)).scomp u (ha u)
  · filter_upwards [hmp.quasiMeasurePreserving.ae p.phase_deriv] with u hu hmem
    simpa only [neg_neg, smul_eq_mul, mul_one] using (hu (hmaps hmem)).scomp u (ha u)
  · exact (hmp.quasiMeasurePreserving.ae p.magnitude_pairing).mono fun u hu hmem ↦ hu (hmaps hmem)

private theorem graph_signed_scalar_arc_trace
    (Φ : OpenPartialHomeomorph ST ST) {q : ℝ → RayPhase Space}
    {k m : RayPhase Space → ℝ} {s t σ δ c₀ C₀ : ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source) (hInv : ContDiffOn ℝ ∞ Φ.symm Φ.target)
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
  obtain ⟨hA, hAd, hunit, hN, hc, hcd⟩ := graph_signed_chart_normal Φ hΦ hInv hc₀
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
  obtain ⟨hz, hη, hvel⟩ := light_minkowski_arc_transfer Φ A (hΦ.of_le (by simp)) hA hAd hx hcot hHam
  obtain ⟨_, _, hτ, hconst, _, _⟩ := light_minkowski_null_arc_eq_line Φ A
    (hΦ.of_le (by simp)) hA hAd hab hx hcot hHam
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

/-- Invert the phase graph at fixed similarity position. On the physical cone,
the positive graph slope and the bounded profile give a unique inverse. -/
@[expose] noncomputable def physicalGraphPhase (ψ : ST → ℝ) (p : ST) : ℝ :=
  Function.invFun (fun a ↦ a + ψ (a, (physicalToSimilarity p).2)) (physicalToSimilarity p).1

private theorem physical_graph_time_injective {ψ : ST → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {x : Space} (hw : ∀ a, 0 < phaseGraphSlope 1 ψ (a, x)) :
    Function.Injective (fun a : ℝ ↦ a + ψ (a, x)) := by
  apply StrictMono.injective
  apply strictMono_of_deriv_pos
  intro a
  have hline : HasDerivAt (fun u : ℝ ↦ (u, x)) ((1, 0) : ST) a :=
    (hasDerivAt_id' a).prodMk (hasDerivAt_const a x)
  have hd := (hψ.differentiable (by simp) (a, x)).hasFDerivAt.comp_hasDerivAt a hline
  have hadd : HasDerivAt (fun u ↦ u + ψ (u, x)) (1 + fderiv ℝ ψ (a, x) (1, 0)) a :=
    (hasDerivAt_id' a).add hd
  rw [hadd.deriv]
  simpa only [phaseGraphSlope, one_mul] using hw a

private theorem physical_graph_phase_eq_local
    {ψ phase : ST → ℝ} {s₀ R : ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hw : ∀ z : ST, z.2 ∈ Metric.ball (0 : Space) R →
      0 < phaseGraphSlope 1 ψ z)
    (hlocal : ∀ p ∈ physicalGraphTail s₀ R,
      physicalGraphMap ψ (physicalGraphCoordinates phase p) = p) :
    EqOn (physicalGraphPhase ψ) phase (physicalGraphTail s₀ R) := by
  intro p hp
  have hy := (mapsTo_physicalToSimilarity s₀ R hp).2
  have he := congrArg physicalToSimilarity (hlocal p hp)
  rw [physicalGraphMap, physicalToSimilarity_similarityToPhysical] at he
  have htime : phase p + ψ (phase p, (physicalToSimilarity p).2) = (physicalToSimilarity p).1 :=
    congrArg Prod.fst he
  unfold physicalGraphPhase
  rw [← htime]
  exact Function.leftInverse_invFun (physical_graph_time_injective hψ (fun a ↦ hw (a, _) hy))
    (phase p)

/-- The inverse physical phase recovers the time coordinate of a graph point
when the phase-time slope at its similarity position is positive. -/
theorem physicalGraphPhase_physicalGraphMap {ψ : ST → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (z : ST) (hw : ∀ a, 0 < phaseGraphSlope 1 ψ (a, z.2)) :
    physicalGraphPhase ψ (physicalGraphMap ψ z) = z.1 := by
  rw [physicalGraphPhase, physicalGraphMap, physicalToSimilarity_similarityToPhysical]
  exact Function.leftInverse_invFun (physical_graph_time_injective hψ hw) z.1

private theorem fderiv_signed_torus_graph_profile
    {F : ℝ × (TorusPhase × Space) → ℝ} {Ω : ℝ × ℝ} {δ : ℝ}
    (hF : ContDiff ℝ ((2 : ℕ∞ω) + 1) F) (p : TorusPhase) (z : ST) :
    fderiv ℝ (fun w : ST ↦ F (0, graphSignedTorusOrbit Ω p w.1, w.2)) z =
      graphHighPhaseJet F δ Ω (0, graphSignedTorusOrbit Ω p z.1, z.2) :=
  (hasFDerivAt_graph_high_phase_orbit (δ := δ) (ρ := fun _ ↦ 0)
    (by simpa only [mul_zero, zero_div] using hasDerivAt_const z.1 (0 : ℝ))
    (hasDerivAt_graph_signed_torus_orbit Ω p z.1)
    (hF.differentiable (by simp) _)).fderiv

/-- A signed torus ray carries its physical graph position, inverse phase jet,
initial pushed-forward characteristic covector and pointwise magnitude pairing. -/
theorem graph_high_signed_null_arc_with_trace
    {F : ℝ × (TorusPhase × Space) → ℝ} {Ω : ℝ × ℝ} {δ R η w₀ w₁ margin : ℝ}
    {χ : Space → ℝ} {S : Set Ray}
    (hF : ContDiff ℝ ((2 : ℕ∞ω) + 1) F)
    (hF₀ : ContDiff ℝ ∞ (fun p : TorusPhase × Space ↦ F (0, p)))
    (hχ : ContDiff ℝ ∞ χ)
    (hη : 0 < η) (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hm : 0 < margin)
    (hcutoff : ∀ x ∈ Metric.ball (0 : Space) R, χ x = 1)
    (hS : ∀ z ∈ S, z.1 ∈ torusPhaseSet ∧ z.2.1 ∈ Metric.ball (0 : Space) R ∧ z.2.2 ≠ 0)
    (hgeom : ∀ p ∈ torusPhaseSet, ∀ x ∈ Metric.ball (0 : Space) R,
      let d := graphHighPhaseJet F δ Ω (0, p, x)
      let g := gradient (fun x ↦ F (0, p, x)) x
      ‖g‖ + η ≤ 1 - ⟪g, x⟫_ℝ ∧
        w₀ ≤ 1 + d (1, 0) ∧ 1 + d (1, 0) ≤ w₁ ∧
        margin ≤ graphHighJetPrincipal d x 0 0) :
    let b := fun p : TorusPhase × Space ↦
      graphHighJetMetric margin χ (graphHighPhaseJet F δ Ω (0, p)) p.2
    let B := fun p : TorusPhase × Space ↦
      graphHighJetDrift margin χ (graphHighPhaseJet F δ Ω (0, p)) p.2
    let k := graphHamiltonianK b
    let m := graphHamiltonianM B
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
      ∀ (y : ℝ → Ray) (s t σ : ℝ), s ≠ t →
        (σ = 1 ∨ σ = -1) → MapsTo y (uIcc s t) S →
        AbsolutelyContinuousOnInterval y s t →
        (∀ᵐ u ∂volume.restrict (uIcc s t),
          HasDerivAt y (torusRayVelocity k m Ω δ (y u) σ) u) →
        let a := fun u ↦ -σ * (u - s)
        let ψ := fun z : ST ↦ F (0, graphSignedTorusOrbit Ω (y s).1 z.1, z.2)
        let P := fun u ↦ physicalGraphMap ψ (a u, (y u).2.1)
        let phase := physicalGraphPhase ψ
        let N := fun u ↦ lightCovectorComponents (fderiv ℝ phase (P u))
        ∃ arc : HighPhysicalNullArc (fun u ↦ k (y u)) s t σ δ c₀ C₀,
          arc.covector s = lightCovectorComponents
            ((lightChartCovector (σ * k (y s) - m (y s), (y s).2.2)).comp
              (fderiv ℝ (physicalGraphCoordinates phase) (P s))) ∧
          ∀ u ∈ uIcc s t,
            arc.position u = P u ∧ arc.phase u = phase (P u) ∧
            arc.timeDerivative u = (N u).1 ∧ arc.gradient u = (N u).2 ∧
            HasFDerivAt phase (fderiv ℝ phase (P u)) (P u) ∧
            k (y u) = Real.exp (-δ * arc.phase u) *
              (|(arc.covector u).1 * arc.timeDerivative u -
                ⟪(arc.covector u).2, arc.gradient u⟫_ℝ| /
                (arc.timeDerivative u ^ 2 - ‖arc.gradient u‖ ^ 2)) := by
  intro b B k m
  obtain ⟨M, G, hM, hbounds⟩ := graph_signed_phase_compact_bounds hF₀ R
  let c₀ := min (η / w₁) (Real.exp (-M))
  let C₀ := max (Real.exp M) ((1 + G * (R + 1)) / w₀)
  have hc₀ : 0 < c₀ := lt_min (div_pos hη hw₁) (Real.exp_pos _)
  have hcC : c₀ ≤ C₀ := (min_le_right _ _).trans
    ((Real.exp_le_exp.mpr (by linarith only [hM])).trans (le_max_left _ _))
  have hj : ContDiff ℝ 2 (fun p : TorusPhase × Space ↦ graphHighPhaseJet F δ Ω (0, p)) :=
    (contDiff_graphHighPhaseJet (n := 2) hF δ Ω).comp
      (contDiff_const.prodMk contDiff_id)
  obtain ⟨hB, hb⟩ := contDiff_graph_high_jet_coefficients hm (by simp) hj contDiff_snd
    (hχ.of_le (by simp))
  refine ⟨c₀, C₀, hc₀, hcC, ?_⟩
  intro y s t σ hst hσ hy hAC hd a ψ P phaseGlobal N
  have hd₀ := (ae_restrict_iff' measurableSet_uIcc).mp hd
  let θ := graphSignedTorusOrbit Ω (y s).1
  let q := fun u ↦ (a u, (y u).2)
  let L := fun r : RayPhase Space ↦ (θ r.1, r.2)
  let k' := k ∘ L
  let m' := m ∘ L
  have hθ : ContDiff ℝ ∞ θ := contDiff_graph_signed_torus_orbit _ _
  have hθmem (u : ℝ) : θ u ∈ torusPhaseSet :=
    graph_signed_torus_orbit_mem Ω (hS _ (hy left_mem_uIcc)).1 u
  have hEq (u : ℝ) (hu : u ∈ uIcc s t) : L (q u) = y u :=
    Prod.ext (torus_ray_phase_eq_graph_signed_torus_orbit hAC hd₀ u hu).symm rfl
  have hψ : ContDiff ℝ ∞ ψ :=
    hF₀.comp ((hθ.comp contDiff_fst).prodMk contDiff_snd)
  have hjet (z : ST) : fderiv ℝ ψ z = graphHighPhaseJet F δ Ω (0, θ z.1, z.2) :=
    fderiv_signed_torus_graph_profile hF (y s).1 z
  have hw (z : ST) (hz : z.2 ∈ Metric.ball (0 : Space) R) :
      w₀ ≤ phaseGraphSlope 1 ψ z ∧ phaseGraphSlope 1 ψ z ≤ w₁ := by
    simp only [phaseGraphSlope, one_mul, hjet]
    exact ⟨(hgeom _ (hθmem z.1) _ hz).2.1, (hgeom _ (hθmem z.1) _ hz).2.2.1⟩
  have hbound (z : ST) (hz : z.2 ∈ Metric.ball (0 : Space) R) : |ψ z| ≤ M :=
    (hbounds _ (hθmem z.1) _ hz).1
  let a₀ := min (a s) (a t) - 2 * M - 1
  obtain ⟨Φ, phase, hforward, hinv, hsource, htarget, hΦ, hInv⟩ :=
    graph_signed_chart_exists (a₀ := a₀) (B := M) (R := R) hψ.contDiffOn
      (fun z hz ↦ hbound z hz.2) (fun z hz ↦ hw₀.trans_le (hw z hz.2).1)
  have hphase : ContDiffOn ℝ ∞ phase (physicalGraphTail (a₀ + M) R) := by
    rw [htarget, hinv] at hInv
    exact hInv.fst
  have hΦd (z : ST) (hz : z ∈ Φ.source) : DifferentiableAt ℝ Φ z :=
    (hΦ.contDiffAt (Φ.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hP := graph_signed_chart_geometry Φ hη hw₀ hforward hinv hsource htarget hΦ hInv hψ
    hbound hw (fun z hz ↦ ⟨(hbounds _ (hθmem z.1) _ hz).2, (hgeom _ (hθmem z.1) _ hz).1⟩)
  have hchart (u : ℝ) (hu : u ∈ uIcc s t) : ((q u).1, (q u).2.1) ∈ Φ.source := by
    have horder : Monotone a ∨ Antitone a := by
      rcases hσ with rfl | rfl
      · right; intro x y hxy; dsimp only [a]; linarith only [hxy]
      · left; intro x y hxy; dsimp only [a]; linarith only [hxy]
    have hau : a u ∈ uIcc (a s) (a t) :=
      horder.elim (fun h ↦ h.mapsTo_uIcc hu) (fun h ↦ h.mapsTo_uIcc hu)
    have hmin : min (a s) (a t) ≤ a u := hau.1
    have hball := (hS _ (hy hu)).2.1
    rw [hsource]
    refine ⟨⟨?_, hball⟩, physicalGraphMap_mem_physicalGraphTail_iff.mpr ⟨?_, hball⟩⟩
    · change a₀ < a u
      dsimp only [a₀]
      linarith only [hmin, hM]
    · change a₀ + M < a u + ψ (a u, (y u).2.1)
      have hlow := (abs_le.mp (hbound (a u, (y u).2.1) hball)).1
      dsimp only [a₀]
      linarith only [hmin, hlow]
  have hkm (r : RayPhase Space) (hr : (r.1, r.2.1) ∈ Φ.source) :
      m' r = lightChartM Φ r ∧ k' r = lightChartK Φ r := by
    let z : ST := (r.1, r.2.1)
    have hz : z.2 ∈ Metric.ball (0 : Space) R := (hsource ▸ hr).1.2
    have hh := graph_high_jet_hamiltonians_eq_light_chart Φ hr (hΦd z hr) hphase
      hinv htarget hforward (hψ.differentiable (by simp) z)
      (hw₀.trans_le (hw z hz).1).ne' hm
      (by rw [hjet]; exact (hgeom _ (hθmem z.1) _ hz).2.2.2) (hcutoff _ hz) r.2.2
    change ⟪graphHighJetDrift margin χ (graphHighPhaseJet F δ Ω (0, θ r.1, r.2.1))
        r.2.1, r.2.2⟫_ℝ = lightChartM Φ r ∧
      Real.sqrt ⟪graphHighJetMetric margin χ (graphHighPhaseJet F δ Ω (0, θ r.1, r.2.1))
        r.2.1 r.2.2, r.2.2⟫_ℝ = lightChartK Φ r
    simpa only [hjet, z, Prod.mk.eta] using hh
  have hpos (u : ℝ) (hu : u ∈ uIcc s t) : 0 < k' (q u) := by
    have hz := hchart u hu
    let z : ST := ((q u).1, (q u).2.1)
    have hi := (hInv.contDiffAt (Φ.open_target.mem_nhds (Φ.map_source hz))).differentiableAt (by simp)
    have hunit := (graph_signed_inverse_derivative Φ hz (hΦd z hz) hi).1
    have htimelike := hc₀.trans_le (hP z hz).2.1
    have hdiff := (mul_pos_iff_of_pos_left (neg_pos.mpr (hP z hz).1)).mp htimelike
    have hC : 0 < lightChartC Φ z := by
      rw [light_chart_c_eq]
      have hsum : 0 < (lightCovectorComponents (lightChartNormal Φ z)).1 +
          ‖(lightCovectorComponents (lightChartNormal Φ z)).2‖ := by
        linarith only [hdiff, norm_nonneg (lightCovectorComponents (lightChartNormal Φ z)).2]
      nlinarith only [mul_pos hdiff hsum]
    rw [(hkm _ hz).2]
    exact light_chart_k_pos _ hunit hC (hS _ (hy hu)).2.2
  have hkDiff (u : ℝ) (hu : u ∈ uIcc s t) : ContDiffAt ℝ 2 k (y u) := by
    apply contDiffAt_graph_hamiltonianK hb.contDiffAt
    apply Real.sqrt_pos.mp
    have hp := hpos u hu
    rwa [show k' (q u) = k (y u) from congrArg k (hEq u hu)] at hp
  have hmDiff : ContDiff ℝ 2 m := contDiff_graph_hamiltonianM hB
  have hL : ContDiff ℝ 1 L := ((hθ.of_le (by simp)).comp contDiff_fst).prodMk contDiff_snd
  have hkh : ray_pos_homogeneous k' := fun v hv r ↦ graph_hamiltonianK_pos_homogeneous b v hv (L r)
  have hmh : ray_pos_homogeneous m' := fun v hv r ↦ graph_hamiltonianM_pos_homogeneous B v hv (L r)
  have hdq := graph_signed_torus_ray_lift hAC hd₀
    (fun u hu ↦ (hkDiff u hu).differentiableAt (by simp)) (fun u _ ↦ hmDiff.differentiable (by simp) (y u))
  have hv : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨arc, hcov, hposition, haphase, hb, hg, hpair⟩ := graph_signed_scalar_arc_trace Φ hΦ hInv hst hv hmh hkh hchart
    (fun u _ ↦ (hmDiff.of_le (by simp)).contDiffAt.comp (q u) hL.contDiffAt)
    (fun u hu ↦ by
      have h := hkDiff u hu
      rw [← hEq u hu] at h
      exact (h.of_le (by simp)).comp (q u) hL.contDiffAt)
    hpos (graph_signed_ray_ac hAC) hdq (fun r hr ↦ (hkm r hr).2)
    (fun r hr ↦ (hkm r hr).1) hc₀ hP
  obtain ⟨arc', hcov', hposition', haphase', hb', hg'⟩ :=
    physical_arc_comp_signed_clock_trace hσ arc
  have hclock (u : ℝ) : lightScalarParameter s (a s) σ (a u) = u := by
    simp only [lightScalarParameter, a, sub_self, mul_zero, sub_zero]
    have hh : σ * σ = 1 := by rwa [← pow_two]
    calc
      _ = s + (σ * σ) * (u - s) := by ring
      _ = u := by rw [hh]; ring
  have ha (u : ℝ) (hu : u ∈ uIcc s t) : a u ∈ uIcc (a s) (a t) := by
    have horder : Monotone a ∨ Antitone a := by
      rcases hσ with rfl | rfl
      · right; intro x y hxy; dsimp only [a]; linarith only [hxy]
      · left; intro x y hxy; dsimp only [a]; linarith only [hxy]
    exact horder.elim (fun h ↦ h.mapsTo_uIcc hu) (fun h ↦ h.mapsTo_uIcc hu)
  have hmag : EqOn (fun u ↦ k (y u))
      (fun u ↦ k' (q (lightScalarParameter s (a s) σ (a u)))) (uIcc s t) := by
    intro u hu
    change k (y u) = k' (q (lightScalarParameter s (a s) σ (a u)))
    rw [hclock]
    exact (congrArg k (hEq u hu)).symm
  let z := fun u ↦ (a u, (y u).2.1)
  let Q := fun v ↦ lightSheetLift m' k' σ (lightUnscaledRay q s δ σ v)
  have hbase (u : ℝ) : lightChartBase (Q (a u)) = z u := by
    change ((q (lightScalarParameter s (a s) σ (a u))).1,
      (q (lightScalarParameter s (a s) σ (a u))).2.1) = z u
    rw [hclock]
  have hpoint (u : ℝ) : Φ (z u) = P u := by rw [hforward]
  have hright (p : ST) (hp : p ∈ physicalGraphTail (a₀ + M) R) :
      physicalGraphMap ψ (physicalGraphCoordinates phase p) = p := by
    rw [← hforward, ← hinv]
    exact Φ.right_inv (htarget.symm ▸ hp)
  have he := physical_graph_phase_eq_local hψ (fun q hq ↦ hw₀.trans_le (hw q hq).1) hright
  have hglobal (u : ℝ) (hu : u ∈ uIcc s t) :
      phaseGlobal (P u) = a u ∧
        HasFDerivAt phaseGlobal (lightChartNormal Φ (z u)) (P u) ∧
        fderiv ℝ (physicalGraphCoordinates phaseGlobal) (P u) =
          Ring.inverse (fderiv ℝ Φ (z u)) := by
    have hz := hchart u hu
    have hp := Φ.map_source hz
    rw [hpoint u, htarget] at hp
    have hev : ∀ᶠ p in 𝓝 (P u), p ∈ physicalGraphTail (a₀ + M) R :=
      (show IsOpen (physicalGraphTail (a₀ + M) R : Set ST) from
      isOpen_physicalGraphTail _ _).mem_nhds hp
    have he' : phaseGlobal =ᶠ[𝓝 (P u)] phase := hev.mono fun p hp ↦ he hp
    have hi := (hInv.contDiffAt (Φ.open_target.mem_nhds (Φ.map_source hz))).differentiableAt (by simp)
    have hu' := graph_signed_inverse_derivative Φ hz (hΦd _ hz) hi
    have hcoord : (phase (P u), (physicalToSimilarity (P u)).2) = z u := by
      have h := Φ.left_inv hz
      rwa [hinv, hpoint u] at h
    have hnormal := hasFDerivAt_light_chart_time Φ hz (hΦd _ hz) hu'.1 hi
    rw [hinv, hpoint u] at hnormal
    have hnormal' : HasFDerivAt phase (lightChartNormal Φ (z u)) (P u) := hnormal
    have hcoords : physicalGraphCoordinates phaseGlobal =ᶠ[𝓝 (P u)] Φ.symm := by
      rw [hinv]
      exact he'.mono fun p hp ↦ Prod.ext hp rfl
    refine ⟨(he hp).trans (congrArg Prod.fst hcoord), hnormal'.congr_of_eventuallyEq he', ?_⟩
    rw [hcoords.fderiv_eq, ← hpoint u, hu'.2]
  have hfiber : lightChartFiber (Q (a s)) =
      lightChartCovector (σ * k (y s) - m (y s), (y s).2.2) := by
    have hzero : a s = 0 := by simp only [a, sub_self, mul_zero]
    have hp : lightUnscaledRay q s δ σ (a s) = q s := by
      change rayFiberScale (Real.exp (δ * (q (lightScalarParameter s (a s) σ (a s))).1))
        (q (lightScalarParameter s (a s) σ (a s))) = q s
      rw [hclock s]
      change (a s, (y s).2.1, Real.exp (δ * a s) • (y s).2.2) = q s
      simp only [hzero, mul_zero, Real.exp_zero, one_smul, q, Prod.mk.eta]
    change lightChartCovector ((Q (a s)).1, (Q (a s)).2.2.2) = _
    dsimp only [Q]
    rw [hp, lightSheetLift, lightReducedHamiltonian]
    change lightChartCovector (-(m' (q s) - σ * k' (q s)), (y s).2.2) = _
    rw [show m' (q s) = m (y s) from congrArg m (hEq s left_mem_uIcc),
      show k' (q s) = k (y s) from congrArg k (hEq s left_mem_uIcc), neg_sub]
  refine ⟨graph_signed_magnitude_congr arc' hmag, ?_, ?_⟩
  · change arc'.covector s = _
    rw [hcov']
    change arc.covector (a s) = _
    rw [hcov]
    change lightCovectorComponents
      (lightPhysicalCovector Φ (lightChartBase (Q (a s))) (lightChartFiber (Q (a s)))) = _
    rw [hbase s, hfiber, (hglobal s left_mem_uIcc).2.2, lightPhysicalCovector]
  · intro u hu
    obtain ⟨hphaseu, hder, _⟩ := hglobal u hu
    have hNu : lightCovectorComponents (lightChartNormal Φ (z u)) = N u :=
      congrArg lightCovectorComponents hder.fderiv.symm
    refine ⟨?_, ?_, ?_, ?_, (by simpa only [hder.fderiv] using hder), ?_⟩
    · change arc'.position u = _
      rw [hposition', hposition]
      change Φ (lightChartBase (Q (a u))) = _
      rw [hbase u, hpoint u]
    · change arc'.phase u = _
      rw [haphase', haphase]
      exact hphaseu.symm
    · change arc'.timeDerivative u = _
      rw [hb', hb]
      change (lightCovectorComponents (lightChartNormal Φ (lightChartBase (Q (a u))))).1 = _
      rw [hbase u, hNu]
    · change arc'.gradient u = _
      rw [hg', hg]
      change (lightCovectorComponents (lightChartNormal Φ (lightChartBase (Q (a u))))).2 = _
      rw [hbase u, hNu]
    · change k (y u) = Real.exp (-δ * arc'.phase u) *
        (|(arc'.covector u).1 * arc'.timeDerivative u -
          ⟪(arc'.covector u).2, arc'.gradient u⟫_ℝ| /
          (arc'.timeDerivative u ^ 2 - ‖arc'.gradient u‖ ^ 2))
      rw [haphase', hcov', hb', hg']
      exact (hmag hu).trans (hpair (ha u hu))


/-- The null radius of a similarity point, computed at unit remaining time. -/
@[expose] noncomputable def graphNullRadius (α L : ℝ) (x : Space) : ℝ :=
  (nullPlaneCoords (α * L) 1 ‖x‖).2

private theorem null_radius_smul {α L T : ℝ} (hT : 0 < T) (x : Space) :
    (nullPlaneCoords (α * L) T ‖T • x‖).2 = graphNullRadius α L x := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hT]
  change (T - T * ‖x‖) / (α * L * (T + T * ‖x‖)) =
    (1 - ‖x‖) / (α * L * (1 + ‖x‖))
  rw [show T - T * ‖x‖ = T * (1 - ‖x‖) by ring,
    show α * L * (T + T * ‖x‖) = T * (α * L * (1 + ‖x‖)) by ring,
    mul_div_mul_left _ _ hT.ne']

/-- The outer and core estimates on the inverse phase of the limiting graph.
The starting phase ranges over the torus, and the graph time is measured from
that phase. The inverse phase is evaluated at the graph point itself. -/
structure GraphNullExcursionGeometry
    (F : ℝ × (TorusPhase × Space) → ℝ) (Ω : ℝ × ℝ)
    (R α L K B D : ℝ) : Prop where
  clock : (∀ p ∈ torusPhaseSet, ∀ z : ST, z.2 ∈ Metric.ball (0 : Space) R →
    -(1 / 8) ≤ graphNullRadius α L z.2 →
    |F (0, graphSignedTorusOrbit Ω p z.1, z.2)| ≤ B)
  outer : (∀ p ∈ torusPhaseSet, ∀ z : ST, z.2 ∈ Metric.ball (0 : Space) R →
    ∀ e : Space, ‖e‖ = 1 →
      let κ := graphNullRadius α L z.2;
      let ψ := fun w : ST ↦ F (0, graphSignedTorusOrbit Ω p w.1, w.2);
      let P := physicalGraphMap ψ z;
      let T := Real.exp (-(z.1 + ψ z));
      let n := lightCovectorComponents (fderiv ℝ (physicalGraphPhase ψ) P);
      let Q := 1 - ⟪e, radialDirection P.2⟫_ℝ + L * (1 + max κ 0);
      -(1 / 8) ≤ κ → κ ≤ K →
        T * Q ≤ D * highLightQuotient n.1 e n.2 ∧
        highLightQuotient n.1 e n.2 ≤ D * (T * Q))
  core : (∀ p ∈ torusPhaseSet, ∀ z : ST, z.2 ∈ Metric.ball (0 : Space) R →
    let ψ := fun w : ST ↦ F (0, graphSignedTorusOrbit Ω p w.1, w.2);
    let P := physicalGraphMap ψ z;
    let T := Real.exp (-(z.1 + ψ z));
    let n := lightCovectorComponents (fderiv ℝ (physicalGraphPhase ψ) P);
    K < graphNullRadius α L z.2 → n.1 + ‖n.2‖ ≤ D / (T * L * K))

/-- The magnitude cap for the actual Cartesian graph of a complete torus ray.
On each above-threshold component the physical subarcs use a single initial
cotangent vector and the exact graph phase, position, and physical jet. -/
theorem graph_torus_ray_magnitude_le_of_null_excursion
    {F : ℝ × (TorusPhase × Space) → ℝ} {Ω : ℝ × ℝ}
    {δ R η w₀ w₁ margin α L A K B D M : ℝ}
    {χ : Space → ℝ} {S : Set Ray}
    (hF : ContDiff ℝ ((2 : ℕ∞ω) + 1) F)
    (hF₀ : ContDiff ℝ ∞ (fun p : TorusPhase × Space ↦ F (0, p)))
    (hχ : ContDiff ℝ ∞ χ)
    (hη : 0 < η) (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hm : 0 < margin)
    (hcutoff : ∀ x ∈ Metric.ball (0 : Space) R, χ x = 1)
    (hS : ∀ z ∈ S, z.1 ∈ torusPhaseSet ∧ z.2.1 ∈ Metric.ball (0 : Space) R ∧ z.2.2 ≠ 0)
    (hgeom : ∀ p ∈ torusPhaseSet, ∀ x ∈ Metric.ball (0 : Space) R,
      let d := graphHighPhaseJet F δ Ω (0, p, x)
      let g := gradient (fun x ↦ F (0, p, x)) x
      ‖g‖ + η ≤ 1 - ⟪g, x⟫_ℝ ∧
        w₀ ≤ 1 + d (1, 0) ∧ 1 + d (1, 0) ≤ w₁ ∧
        margin ≤ graphHighJetPrincipal d x 0 0)
    (hα : 0 < α) (hα₈ : α ≤ 1 / 8) (hL : 0 < L) (hlam : α * L < 1)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hB : 0 ≤ B) (hD : 1 ≤ D) (hM : 0 < M)
    (hA : 2 ≤ A) (hK : 1 + A < K) (hsmall : α * L * K < 1)
    (geo : GraphNullExcursionGeometry F Ω R α L K B D)
    (y : ℝ → Ray) (hy : ∀ u, y u ∈ S)
    (hyac : ∀ s t, AbsolutelyContinuousOnInterval y s t)
    (hwall : ∀ u, -(1 / 8) ≤ graphNullRadius α L (y u).2.1) :
    let k := graphHamiltonianK (fun p : TorusPhase × Space ↦
      graphHighJetMetric margin χ (graphHighPhaseJet F δ Ω (0, p)) p.2)
    let m := graphHamiltonianM (fun p : TorusPhase × Space ↦
      graphHighJetDrift margin χ (graphHighPhaseJet F δ Ω (0, p)) p.2)
    BddAbove (range (k ∘ y)) →
    (∀ s, M < k (y s) → ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ᵐ u ∂volume.restrict (connectedComponentIn {u | M < k (y u)} s),
        HasDerivAt y (torusRayVelocity k m Ω δ (y u) σ) u) →
    ∀ s, graphNullRadius α L (y s).2.1 ≤ A →
      k (y s) ≤ (12 * D ^ 2 * Real.exp (2 * B + 1)) * M := by
  intro k m hkbd hsign s hslab
  obtain ⟨c₀, C₀, hc₀, _, harc⟩ :=
    graph_high_signed_null_arc_with_trace hF hF₀ hχ hη hw₀ hw₁ hm hcutoff hS hgeom
  have hj : ContDiff ℝ 2 (fun p : TorusPhase × Space ↦ graphHighPhaseJet F δ Ω (0, p)) :=
    (contDiff_graphHighPhaseJet (n := 2) hF δ Ω).comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨_, hb⟩ := contDiff_graph_high_jet_coefficients hm (by simp) hj contDiff_snd
    (hχ.of_le (by simp))
  have hyc : Continuous y := by
    refine continuous_iff_continuousAt.mpr fun u ↦ ?_
    have hlo : u - 1 < u := sub_lt_self _ zero_lt_one
    have hhi : u < u + 1 := lt_add_of_pos_right _ zero_lt_one
    have hJ : uIcc (u - 1) (u + 1) ∈ 𝓝 u := by
      rw [uIcc_of_le (hlo.trans hhi).le]
      exact Icc_mem_nhds hlo hhi
    exact (hyac (u - 1) (u + 1)).continuousOn.continuousAt hJ
  have hk : Continuous (k ∘ y) := (continuous_graph_hamiltonianK hb.continuous).comp hyc
  let I := connectedComponentIn {u | M < k (y u)} s
  have hI : IsOpen I := (isOpen_lt continuous_const hk).connectedComponentIn
  by_cases hs : M < k (y s)
  · obtain ⟨σ, hσ, hd⟩ := hsign s hs
    have hsI : s ∈ I := mem_connectedComponentIn hs
    let a := fun u ↦ -σ * (u - s)
    let ψ := fun z : ST ↦ F (0, graphSignedTorusOrbit Ω (y s).1 z.1, z.2)
    let z := fun u ↦ (a u, (y u).2.1)
    let T := fun u ↦ Real.exp (-((z u).1 + ψ (z u)))
    let x := fun u ↦ T u • (y u).2.1
    let P := fun u ↦ physicalGraphMap ψ (z u)
    let phase := physicalGraphPhase ψ
    let n := fun u ↦ lightCovectorComponents (fderiv ℝ phase (P u))
    let ξ := lightCovectorComponents
      ((lightChartCovector (σ * k (y s) - m (y s), (y s).2.2)).comp
        (fderiv ℝ (physicalGraphCoordinates phase) (P s)))
    have hT (u : ℝ) : 0 < T u := Real.exp_pos _
    have hnull (u : ℝ) : (nullPlaneCoords (α * L) (T u) ‖x u‖).2 =
        graphNullRadius α L (y u).2.1 := null_radius_smul (hT u) _
    have hθ : ContDiff ℝ ∞ (graphSignedTorusOrbit Ω (y s).1) :=
      contDiff_graph_signed_torus_orbit _ _
    have hψ : ContDiff ℝ ∞ ψ := hF₀.comp ((hθ.comp contDiff_fst).prodMk contDiff_snd)
    have ha : Continuous a := continuous_const.mul (continuous_id.sub continuous_const)
    have hz : Continuous z := ha.prodMk hyc.snd.fst
    have hTc : Continuous T := Real.continuous_exp.comp (hz.fst.add (hψ.continuous.comp hz)).neg
    have htrace (t : ℝ) (ht : t ∈ I) (hst : s ≠ t) :
        ∃ arc : HighPhysicalNullArc (k ∘ y) s t σ δ c₀ C₀, arc.covector s = ξ ∧
          ∀ u ∈ uIcc s t, arc.position u = P u ∧ arc.phase u = phase (P u) ∧
            arc.timeDerivative u = (n u).1 ∧ arc.gradient u = (n u).2 ∧
            HasFDerivAt phase (fderiv ℝ phase (P u)) (P u) := by
      have hsub : uIcc s t ⊆ I := isPreconnected_connectedComponentIn.ordConnected.uIcc_subset hsI ht
      obtain ⟨arc, hξ, htr⟩ := harc y s t σ hst hσ (fun u _ ↦ hy u) (hyac s t)
        (ae_restrict_of_ae_restrict_of_subset hsub hd)
      exact ⟨arc, hξ, fun u hu ↦
        ⟨(htr u hu).1, (htr u hu).2.1, (htr u hu).2.2.1,
          (htr u hu).2.2.2.1, (htr u hu).2.2.2.2.1⟩⟩
    have hder (u : ℝ) (hu : u ∈ I) : HasFDerivAt phase (fderiv ℝ phase (P u)) (P u) := by
      rcases eq_or_ne s u with rfl | hsu
      · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI s hsI
        let t := s + ε / 2
        have hst : s < t := by dsimp only [t]; linarith only [hε]
        have ht : t ∈ I := hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst.le)]
          dsimp only [t]
          linarith only [hε])
        obtain ⟨_, _, h⟩ := htrace t ht hst.ne
        exact (h s left_mem_uIcc).2.2.2.2
      · obtain ⟨_, _, h⟩ := htrace u hu hsu
        exact (h u right_mem_uIcc).2.2.2.2
    have hphase (u : ℝ) : phase (P u) = a u := by
      apply physicalGraphPhase_physicalGraphMap hψ (z u)
      intro v
      simp only [phaseGraphSlope, one_mul]
      have hj' : fderiv ℝ ψ (v, (z u).2) =
          graphHighPhaseJet F δ Ω (0, graphSignedTorusOrbit Ω (y s).1 v, (z u).2) :=
        fderiv_signed_torus_graph_profile hF (y s).1 (v, (z u).2)
      rw [hj']
      exact hw₀.trans_le (hgeom _ (graph_signed_torus_orbit_mem Ω (hS _ (hy s)).1 v)
        _ (hS _ (hy u)).2.1).2.1
    refine graph_null_excursion_cap_of_physical_arcs
      (k := k ∘ y) (T := T) (x := x) (phase := phase) (C := C₀)
      (b := fun u ↦ (n u).1) (g := fun u ↦ (n u).2) (ξ := ξ)
      hk hkbd hTc hσ hα hα₈ hL hlam hδ hδ₁ hB hD hM hc₀ hA hK hsmall
      ((hnull s).symm ▸ hslab) ?_ ?_ ?_ ?_ ?_ ?_
    · intro t ht hst
      obtain ⟨arc, hξ, htr⟩ := htrace t ht hst
      exact ⟨arc, hξ, fun u hu ↦
        ⟨(htr u hu).1, (htr u hu).2.1, (htr u hu).2.2.1, (htr u hu).2.2.2.1⟩⟩
    · intro u hu
      refine ⟨fderiv ℝ phase (P u), hder u hu, fun e ↦ ?_⟩
      rw [light_covector_apply_eq, mul_neg, mul_one]
    · intro u _
      rw [hnull]
      exact hwall u
    · intro u _
      change |phase (P u) + Real.log (T u)| ≤ B
      rw [hphase u, show Real.log (T u) = -((z u).1 + ψ (z u)) from Real.log_exp _]
      change |(z u).1 + -((z u).1 + ψ (z u))| ≤ B
      rw [show (z u).1 + -((z u).1 + ψ (z u)) = -(ψ (z u)) by ring, abs_neg]
      exact geo.clock (y s).1 (hS _ (hy s)).1 (z u) (hS _ (hy u)).2.1 (hwall u)
    · intro u _ e he
      rw [hnull]
      exact geo.outer (y s).1 (hS _ (hy s)).1 (z u) (hS _ (hy u)).2.1 e he (hwall u)
    · intro u _
      rw [hnull]
      exact geo.core (y s).1 (hS _ (hy s)).1 (z u) (hS _ (hy u)).2.1
  · apply (le_of_not_gt hs).trans
    apply le_mul_of_one_le_left hM.le
    have hE := Real.one_le_exp (show 0 ≤ 2 * B + 1 by linarith only [hB])
    have hDsq : 1 ≤ D ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hD) (add_nonneg (zero_le_one.trans hD) zero_le_one), hD]
    nlinarith only [mul_le_mul_of_nonneg_left hE (sq_nonneg D), hDsq]


/-- For a round packet representation of the complete torus ray, the physical
graph excursion estimate supplies the momentum bound in the cosine argument. -/
theorem packet_ray_cosine_gt_of_graph_null_excursion
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] {ι : Type*}
    {F : ℝ × (TorusPhase × Space) → ℝ} {Ω : ℝ × ℝ}
    {R gap w₀ w₁ margin L K : ℝ} {χ : Space → ℝ} {S : Set Ray}
    {α δ Λ J B Cnear Cgrowth c₁ c₅ n₀ A ε cA d T Bclock D M : ℝ}
    (hF : ContDiff ℝ ((2 : ℕ∞ω) + 1) F)
    (hF₀ : ContDiff ℝ ∞ (fun p : TorusPhase × Space ↦ F (0, p)))
    (hχ : ContDiff ℝ ∞ χ)
    (hgap : 0 < gap) (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hm : 0 < margin)
    (hcutoff : ∀ x ∈ Metric.ball (0 : Space) R, χ x = 1)
    (hS : ∀ z ∈ S, z.1 ∈ torusPhaseSet ∧ z.2.1 ∈ Metric.ball (0 : Space) R ∧ z.2.2 ≠ 0)
    (hgeom : ∀ p ∈ torusPhaseSet, ∀ x ∈ Metric.ball (0 : Space) R,
      let d := graphHighPhaseJet F δ Ω (0, p, x)
      let g := gradient (fun x ↦ F (0, p, x)) x
      ‖g‖ + gap ≤ 1 - ⟪g, x⟫_ℝ ∧
        w₀ ≤ 1 + d (1, 0) ∧ 1 + d (1, 0) ≤ w₁ ∧
        margin ≤ graphHighJetPrincipal d x 0 0)
    (hα₈ : α ≤ 1 / 8) (hL : 0 < L) (hlam : α * L < 1)
    (hδ₀ : 0 ≤ δ) (hBclock : 0 ≤ Bclock)
    (hK : 1 + A < K) (hsmall : α * L * K < 1)
    (geo : GraphNullExcursionGeometry F Ω R α L K Bclock D)
    (ray : ℝ → Ray) (hray : ∀ u, ray u ∈ S)
    (hrayac : ∀ s t, AbsolutelyContinuousOnInterval ray s t)
    (hwall : ∀ u, -(1 / 8) ≤ graphNullRadius α L (ray u).2.1)
    (jet : ℝ → PacketRayJet E) (τ κ v : ℝ → ℝ) (η : ℝ → E)
    (y : ℝ → Metric.sphere (0 : E) J) (center : ι → Metric.sphere (0 : E) J)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hΛ : 0 < Λ) (hJ : 0 < J) (hB : 1 ≤ B)
    (hδ : |δ| ≤ 1) (hc₁ : 0 < c₁) (hc₅ : 0 < c₅) (hD : 1 ≤ D) (hM : 0 < M)
    (hcA : 0 < cA) (hd : 0 < d) (hT : 0 ≤ T) (hA : 2 < A)
    (hn₀ : n₀ ≤ 1 / 2) (hκ₀ : κ 0 ≤ 2)
    (hCnear : (jet 0).C ≤ Cnear) (hsize : Cnear * (2 * c₁) ^ 2 ≤ 3 * c₅ ^ 2 / 4)
    (hκ : ContinuousOn κ (Icc 0 T))
    (hτ : AbsolutelyContinuousOnInterval τ 0 T)
    (hη : AbsolutelyContinuousOnInterval η 0 T)
    (hcenters : ∀ ⦃i j⦄, i ≠ j → d ≤ J * packetRoundAngle (center i) (center j))
    (hcoeff : ∀ s ∈ Icc 0 T, κ s ≤ A →
      let j := jet s
      |v s| ≤ 2 ∧ j.b ≤ 3 / 2 ∧ |j.b - 1| ≤ B * α ∧
        1 / B ≤ j.C ∧ j.C ≤ B ∧ ‖j.U‖ ≤ B ∧
        ‖j.Cy‖ ≤ B / Λ ∧ ‖j.byy‖ ≤ B * α ∧ ‖j.Uy‖ ≤ B ∧
        |j.br| ≤ B ∧ ‖j.Ur‖ ≤ B / α)
    (hCgrowth : ∀ s ∈ Icc 0 T, κ s ≤ A →
      Cgrowth * (1 + max (κ s) 0) ≤ (jet s).C)
    (hAforce : ((12 * D ^ 2 * Real.exp (2 * Bclock + 1)) * M) ^ 2 < Cgrowth * (1 + A) * c₁ ^ 2)
    (houtside : ∀ s ∈ Icc 0 T, κ s ≤ A →
      (∀ i, d / 4 ≤ J * packetRoundAngle (y s) (center i)) → (jet s).Cr ≤ -(cA * ε ^ 2 / α))
    (hstart : c₅ ≤ (jet 0).magnitude α (τ 0, η 0))
    (hHamilton : ∀ᵐ s ∂volume.restrict (Icc 0 T), κ s ≤ A →
      let j := jet s
      let p := (τ s, η s)
      ∃ (dy dη : E) (dτ : ℝ),
        HasDerivAt (fun t ↦ (y t : E)) dy s ∧
        HasDerivAt τ dτ s ∧ HasDerivAt η dη s ∧
        (∀ w : E, ⟪dy, w⟫_ℝ =
          fderiv ℝ (rayFiberHamiltonian α j.b j.C (v s) j.U) p (0, (√α)⁻¹ • w)) ∧
        (∀ (r : ℝ) (w : E),
          dτ * r + √α * ⟪dη + (⟪dy, η s⟫_ℝ / J ^ 2) • (y s : E), w⟫_ℝ =
            -deriv (j.baseHamiltonian α (v s) p r w) 0 +
            δ * v s * (τ s * r + √α * ⟪η s, w⟫_ℝ)))
    (hposition : AbsolutelyContinuousOnInterval (fun t ↦ (y t : E)) 0 T) :
    let k := graphHamiltonianK (fun p : TorusPhase × Space ↦
      graphHighJetMetric margin χ (graphHighPhaseJet F δ Ω (0, p)) p.2)
    let m := graphHamiltonianM (fun p : TorusPhase × Space ↦
      graphHighJetDrift margin χ (graphHighPhaseJet F δ Ω (0, p)) p.2)
    BddAbove (range (k ∘ ray)) →
    (∀ s, M < k (ray s) → ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ᵐ u ∂volume.restrict (connectedComponentIn {u | M < k (ray u)} s),
        HasDerivAt ray (torusRayVelocity k m Ω δ (ray u) σ) u) →
    (∀ s ∈ Icc 0 T, κ s = graphNullRadius α L (ray s).2.1) →
    (∀ s ∈ Icc 0 T, (jet s).magnitude α (τ s, η s) = k (ray s)) →
    (∀ s ∈ Icc 0 T, 1 ≤ k (ray s)) →
    let kMax := (12 * D ^ 2 * Real.exp (2 * Bclock + 1)) * M
    let Z := 2 * (1 + B ^ 2)
    let speedMax := B ^ 2 + 3 * B
    let errorBound := (3 * (B * Z + B ^ 2) + 2 * Z) * kMax
    let angularBound := (B ^ 3 / (2 * Λ) + (3 * (B * Z + B ^ 2) + 2 * B) * √α +
        speedMax * B / J) * kMax / √α
    2 * d ≤ c₁ / (2 * B * kMax * √α) * T →
    angularBound * T ≤ c₁ / 100 →
    3 * B ≤ c₁ / (100 * B * kMax * √α) →
    errorBound * √α ≤ cA * ε ^ 2 * c₁ ^ 2 / (4 * kMax) →
    80 * kMax * speedMax * (Z * kMax) * √α < cA * ε ^ 2 * c₁ ^ 2 * d →
    n₀ < |(jet 0).cosine α (τ 0, η 0)| := by
  intro k m hkbd hsign hκgraph hmag hpositive
  have hcap := graph_torus_ray_magnitude_le_of_null_excursion hF hF₀ hχ hgap hw₀ hw₁ hm
    hcutoff hS hgeom hα hα₈ hL hlam hδ₀ (abs_le.mp hδ).2 hBclock hD hM hA.le hK hsmall
    geo ray hray hrayac hwall hkbd hsign
  exact packet_ray_cosine_gt_of_round_excursion_cap jet τ κ v η y center
    hα hα₁ hΛ hJ hB hδ hc₁ hc₅ hD hM hcA hd hT hA hn₀ hκ₀ hCnear hsize
    hκ hτ hη hcenters hcoeff hCgrowth hAforce houtside
    (k ∘ ray) hmag hpositive (fun s hs hAs ↦ hcap s ((hκgraph s hs) ▸ hAs))
    hstart hHamilton hposition

end NLW
