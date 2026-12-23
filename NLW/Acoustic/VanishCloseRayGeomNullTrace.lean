module

public import NLW.Acoustic.VanishCloseRayGeomNullArc

import all NLW.Acoustic.GraphSignedNullArc
import all NLW.Acoustic.GraphSignedNullTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fixed-sign torus rays are null lines, in finite regularity

Section 7.2, for the limiting Hamiltonians of a frozen phase with three continuous derivatives. On
an interval where the control is one fixed sign the ray is a physical null arc. The library theorem
`graph_high_signed_null_arc_with_trace` requires an infinitely differentiable phase, while the seed
and the trial have only finitely many derivatives.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Ray" => TorusRayPhase Space

private theorem exists_profile_bounds {F : ℝ × (TorusPhase × Space) → ℝ}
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
      ((hF₀.differentiable two_ne_zero p).hasFDerivAt.comp p.2
        (hasFDerivAt_prodMk_right p.1 p.2)).fderiv
    simp_rw [gradient, hf]
    exact (InnerProductSpace.toDual ℝ Space).symm.continuous.comp
      ((hF₀.fderiv_right (m := 1) one_add_one_eq_two.le).continuous.clm_comp continuous_const)
  obtain ⟨G, hG⟩ := hU.exists_bound_of_continuousOn hgrad.continuousOn
  refine ⟨max 0 M, G, le_max_left _ _, fun p hp x hx ↦ ⟨?_, ?_⟩⟩
  · have hh := hM (p, x) ⟨hp, Metric.ball_subset_closedBall hx⟩
    rw [Real.norm_eq_abs] at hh
    exact hh.trans (le_max_right _ _)
  · exact hG (p, x) ⟨hp, Metric.ball_subset_closedBall hx⟩

/-- Section 7.2: a ray of (7.2) with control identically `1` or `-1` on an interval is a physical
null arc, with constants `c₀ ≤ C₀` chosen before the arc. The frozen phase `F` has three continuous
derivatives and the spatial cutoff two. The arc carries its initial physical covector, its position,
the phase and the physical jet of the phase, and the magnitude is the pairing of the covector with
that jet at every time. -/
theorem exists_nullArc_trace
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
  have hF₀ : ContDiff ℝ 2 (fun p : TorusPhase × Space ↦ F (0, p)) :=
    (hF.of_le le_self_add).comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨M, G, hM, hbounds⟩ := exists_profile_bounds hF₀ R
  let c₀ := min (η / w₁) (Real.exp (-M))
  let C₀ := max (Real.exp M) ((1 + G * (R + 1)) / w₀)
  have hc₀ : 0 < c₀ := lt_min (div_pos hη hw₁) (Real.exp_pos _)
  have hcC : c₀ ≤ C₀ := (min_le_right _ _).trans
    ((Real.exp_le_exp.mpr (by linarith only [hM])).trans (le_max_left _ _))
  have hj : ContDiff ℝ 2 (fun p : TorusPhase × Space ↦ graphHighPhaseJet F δ Ω (0, p)) :=
    (contDiff_graphHighPhaseJet (n := 2) hF δ Ω).comp
      (contDiff_const.prodMk contDiff_id)
  obtain ⟨hB, hb⟩ := contDiff_graph_high_jet_coefficients hm (by simp) hj contDiff_snd
    hχ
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
  have hψ : ContDiff ℝ 2 ψ :=
    hF₀.comp (((hθ.of_le (by simp)).comp contDiff_fst).prodMk contDiff_snd)
  have hjet (z : ST) : fderiv ℝ ψ z = graphHighPhaseJet F δ Ω (0, θ z.1, z.2) :=
    fderiv_signed_torus_graph_profile hF (y s).1 z
  have hw (z : ST) (hz : z.2 ∈ Metric.ball (0 : Space) R) :
      w₀ ≤ phaseGraphSlope 1 ψ z ∧ phaseGraphSlope 1 ψ z ≤ w₁ := by
    simp only [phaseGraphSlope, one_mul, hjet]
    exact ⟨(hgeom _ (hθmem z.1) _ hz).2.1, (hgeom _ (hθmem z.1) _ hz).2.2.1⟩
  have hbound (z : ST) (hz : z.2 ∈ Metric.ball (0 : Space) R) : |ψ z| ≤ M :=
    (hbounds _ (hθmem z.1) _ hz).1
  obtain ⟨Φ, hforward, hinv, hsource, hΦ, hInv⟩ := exists_nullChart (R := R) one_le_two
    (by simp) hψ (fun z hz ↦ hw₀.trans_le (hw z hz).1)
  have hΦd (z : ST) (hz : z ∈ Φ.source) : DifferentiableAt ℝ Φ z :=
    (hΦ.contDiffAt (Φ.open_source.mem_nhds hz)).differentiableAt two_ne_zero
  have hId (z : ST) (hz : z ∈ Φ.source) : DifferentiableAt ℝ Φ.symm (Φ z) :=
    (hInv.contDiffAt (Φ.open_target.mem_nhds (Φ.map_source hz))).differentiableAt two_ne_zero
  have hψd : Differentiable ℝ ψ := hψ.differentiable two_ne_zero
  have hP := nullChart_geometry Φ hη hw₀ hforward hinv hsource hΦ hInv hψd
    hbound hw (fun z hz ↦ ⟨(hbounds _ (hθmem z.1) _ hz).2, (hgeom _ (hθmem z.1) _ hz).1⟩)
  have hchart (u : ℝ) (hu : u ∈ uIcc s t) : ((q u).1, (q u).2.1) ∈ Φ.source := by
    rw [hsource]
    exact (hS _ (hy hu)).2.1
  have hkm (r : RayPhase Space) (hr : (r.1, r.2.1) ∈ Φ.source) :
      m' r = lightChartM Φ r ∧ k' r = lightChartK Φ r := by
    let z : ST := (r.1, r.2.1)
    have hz : z.2 ∈ Metric.ball (0 : Space) R := by rwa [hsource] at hr
    have hh := nullChart_hamiltonians Φ hr (hΦd z hr) (hId z hr) hforward hinv (hψd z)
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
    have hunit := (graph_signed_inverse_derivative Φ hz (hΦd z hz) (hId z hz)).1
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
    (fun u hu ↦ (hkDiff u hu).differentiableAt two_ne_zero)
    (fun u _ ↦ hmDiff.differentiable two_ne_zero (y u))
  have hv : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨arc, hcov, hposition, haphase, hb, hg, hpair⟩ :=
    nullChart_scalar_arc Φ hΦ hInv hst hv hmh hkh hchart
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
  have hglobal (u : ℝ) (hu : u ∈ uIcc s t) :
      phaseGlobal (P u) = a u ∧
        HasFDerivAt phaseGlobal (lightChartNormal Φ (z u)) (P u) ∧
        fderiv ℝ (physicalGraphCoordinates phaseGlobal) (P u) =
          Ring.inverse (fderiv ℝ Φ (z u)) := by
    have hz := hchart u hu
    have hi := hId _ hz
    have hu' := graph_signed_inverse_derivative Φ hz (hΦd _ hz) hi
    have hcoord : (phaseGlobal (P u), (physicalToSimilarity (P u)).2) = z u := by
      have h := Φ.left_inv hz
      rwa [hinv, hpoint u] at h
    have hnormal := hasFDerivAt_light_chart_time Φ hz (hΦd _ hz) hu'.1 hi
    rw [hinv, hpoint u] at hnormal
    have hnormal' : HasFDerivAt phaseGlobal (lightChartNormal Φ (z u)) (P u) := hnormal
    refine ⟨congrArg Prod.fst hcoord, hnormal', ?_⟩
    rw [← hinv, ← hpoint u, hu'.2]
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

end NLW
