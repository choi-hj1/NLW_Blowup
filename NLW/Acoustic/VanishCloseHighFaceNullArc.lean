module

public import NLW.Acoustic.VanishCloseHighFaceNullChart
public import NLW.Acoustic.VanishCloseHighFaceNullJet

import all NLW.Acoustic.GraphSignedNullArc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Null arcs of a graph with finitely many derivatives

Section 7.2: the solutions of the signed equation, that is (7.2) with `v = ±1`, are the null lines
of the physical space-time. The frozen graph of the construction is not known to have all
derivatives; the argument uses two derivatives of the coefficients, hence three of the graph in all
variables.

* `graph_high_signed_null_arc_two`: under the geometric bounds on the graph, the arcs, with
  constants independent of the arc. -/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "D" => StrongDual ℝ ST
local notation "Ray" => TorusRayPhase Space

/-- Section 7.2: the statement of `graph_high_signed_null_arc` for a graph with three derivatives.
No further regularity at the frozen parameter is assumed. -/
theorem graph_high_signed_null_arc_two
    {F : ℝ × (TorusPhase × Space) → ℝ} {Ω : ℝ × ℝ} {δ R η w₀ w₁ margin : ℝ}
    {χ : Space → ℝ} {S : Set Ray}
    (hF : ContDiff ℝ ((2 : ℕ∞ω) + 1) F)
    (hχ : ContDiff ℝ 2 χ)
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
        Nonempty (HighPhysicalNullArc (fun u ↦ k (y u)) s t σ δ c₀ C₀) := by
  intro b B k m
  have hF₀ : ContDiff ℝ 2 fun p : TorusPhase × Space ↦ F (0, p) :=
    (hF.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨M, G, hM, hbounds⟩ := signed_phase_compact_bounds_two hF₀ R
  let c₀ := min (η / w₁) (Real.exp (-M))
  let C₀ := max (Real.exp M) ((1 + G * (R + 1)) / w₀)
  have hc₀ : 0 < c₀ := lt_min (div_pos hη hw₁) (Real.exp_pos _)
  have hcC : c₀ ≤ C₀ := (min_le_right _ _).trans
    ((Real.exp_le_exp.mpr (by linarith only [hM])).trans (le_max_left _ _))
  have hj : ContDiff ℝ 2 (fun p : TorusPhase × Space ↦ graphHighPhaseJet F δ Ω (0, p)) :=
    (contDiff_graphHighPhaseJet (n := 2) hF δ Ω).comp
      (contDiff_const.prodMk contDiff_id)
  obtain ⟨hB, hb⟩ := contDiff_graph_high_jet_coefficients hm (by simp) hj contDiff_snd hχ
  refine ⟨c₀, C₀, hc₀, hcC, ?_⟩
  intro y s t σ hst hσ hy hAC hd
  have hd₀ := (ae_restrict_iff' measurableSet_uIcc).mp hd
  let a := fun u ↦ -σ * (u - s)
  let θ := graphSignedTorusOrbit Ω (y s).1
  let ψ := fun z : ST ↦ F (0, θ z.1, z.2)
  let q := fun u ↦ (a u, (y u).2)
  let L := fun r : RayPhase Space ↦ (θ r.1, r.2)
  let k' := k ∘ L
  let m' := m ∘ L
  have hθ : ContDiff ℝ ∞ θ := contDiff_graph_signed_torus_orbit _ _
  have hθmem (u : ℝ) : θ u ∈ torusPhaseSet :=
    graph_signed_torus_orbit_mem Ω (hS _ (hy left_mem_uIcc)).1 u
  have hEq (u : ℝ) (hu : u ∈ uIcc s t) : L (q u) = y u :=
    Prod.ext (torus_ray_phase_eq_graph_signed_torus_orbit hAC hd₀ u hu).symm rfl
  have hψ : ContDiff ℝ 2 ψ :=
    hF₀.comp (((hθ.of_le (by simp)).comp contDiff_fst).prodMk contDiff_snd)
  have hjet (z : ST) : fderiv ℝ ψ z = graphHighPhaseJet F δ Ω (0, θ z.1, z.2) :=
    (hasFDerivAt_graph_high_phase_orbit (δ := δ) (ρ := fun _ ↦ 0)
      (by simpa only [mul_zero, zero_div] using hasDerivAt_const z.1 (0 : ℝ))
      (hasDerivAt_graph_signed_torus_orbit Ω (y s).1 z.1)
      (hF.differentiable (by simp) (0, θ z.1, z.2))).fderiv
  have hw (z : ST) (hz : z.2 ∈ Metric.ball (0 : Space) R) :
      w₀ ≤ phaseGraphSlope 1 ψ z ∧ phaseGraphSlope 1 ψ z ≤ w₁ := by
    simp only [phaseGraphSlope, one_mul, hjet]
    exact ⟨(hgeom _ (hθmem z.1) _ hz).2.1, (hgeom _ (hθmem z.1) _ hz).2.2.1⟩
  have hbound (z : ST) (hz : z.2 ∈ Metric.ball (0 : Space) R) : |ψ z| ≤ M :=
    (hbounds _ (hθmem z.1) _ hz).1
  let a₀ := min (a s) (a t) - 2 * M - 1
  obtain ⟨Φ, phase, hforward, hinv, hsource, htarget, hΦ, hInv⟩ :=
    exists_signed_chart_two (a₀ := a₀) (B := M) (R := R) hψ.contDiffOn
      (fun z hz ↦ hbound z hz.2) (fun z hz ↦ hw₀.trans_le (hw z hz.2).1)
  have hphase : ContDiffOn ℝ 2 phase (physicalGraphTail (a₀ + M) R) := by
    rw [htarget, hinv] at hInv
    exact hInv.fst
  have hΦd (z : ST) (hz : z ∈ Φ.source) : DifferentiableAt ℝ Φ z :=
    (hΦ.contDiffAt (Φ.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hP := signed_chart_geometry_two Φ hη hw₀ hforward hinv hsource htarget hΦ hInv hψ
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
    have hh := graph_high_jet_hamiltonians_eq_light_chart_two Φ hr (hΦd z hr) hphase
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
  obtain ⟨arc⟩ := signed_scalar_arc_two Φ hΦ hInv hst hv hmh hkh hchart
    (fun u _ ↦ (hmDiff.of_le (by simp)).contDiffAt.comp (q u) hL.contDiffAt)
    (fun u hu ↦ by
      have h := hkDiff u hu
      rw [← hEq u hu] at h
      exact (h.of_le (by simp)).comp (q u) hL.contDiffAt)
    hpos (graph_signed_ray_ac hAC) hdq (fun r hr ↦ (hkm r hr).2)
    (fun r hr ↦ (hkm r hr).1) hc₀ hP
  obtain ⟨arc'⟩ := arc.comp_signed_clock hσ
  refine ⟨graph_signed_magnitude_congr arc' ?_⟩
  intro u hu
  have hu' : lightScalarParameter s (a s) σ (a u) = u := by
    simp only [lightScalarParameter, a, sub_self, mul_zero, sub_zero]
    have hh : σ * σ = 1 := by rwa [← pow_two]
    calc
      _ = s + (σ * σ) * (u - s) := by ring
      _ = u := by rw [hh]; ring
  change k (y u) = k' (q (lightScalarParameter s (a s) σ (a u)))
  rw [hu']
  exact (congrArg k (hEq u hu)).symm

end NLW
