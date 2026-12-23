module

public import NLW.Acoustic.VanishCloseRayGeomNullTrace

import all NLW.Acoustic.GraphSignedNullArc
import all NLW.Acoustic.GraphSignedNullTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The bound of the magnitude near the boundary of the cone

Lemma 7.3: complete paths of class (i) satisfy `k ≤ C_* M` where `-1/8 ≤ κ ≤ A`, with `C_*`
numerical. Here the paths stay in `κ ≥ -1/8` and have bounded magnitude, `0 ≤ δ ≤ 1`, `2 ≤ A < K -
1`, and `C_* = 12 D² exp (2 B + 1)`. The estimates (7.8) are the hypothesis
`GraphNullExcursionGeometry`. The frozen phase has three continuous derivatives. The control is only
used on the intervals with magnitude above `M`, where it is a fixed sign, so its bound elsewhere
does not enter.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Ray" => TorusRayPhase Space

/-- Lemma 7.3, for a frozen phase `F` with three continuous derivatives: a complete path with
bounded magnitude, which has one fixed sign on each interval with magnitude above `M`, has magnitude
at most `12 D² exp (2 B + 1) M` where `κ ≤ A`. Here `B` and `D` are the constants of (7.8),
collected in `GraphNullExcursionGeometry`. -/
theorem nullExcursion_magnitude_le
    {F : ℝ × (TorusPhase × Space) → ℝ} {Ω : ℝ × ℝ}
    {δ R η w₀ w₁ margin α L A K B D M : ℝ}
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
    exists_nullArc_trace hF hχ hη hw₀ hw₁ hm hcutoff hS hgeom
  have hj : ContDiff ℝ 2 (fun p : TorusPhase × Space ↦ graphHighPhaseJet F δ Ω (0, p)) :=
    (contDiff_graphHighPhaseJet (n := 2) hF δ Ω).comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨_, hb⟩ := contDiff_graph_high_jet_coefficients hm (by simp) hj contDiff_snd
    hχ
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
    have hF₀ : ContDiff ℝ 2 (fun p : TorusPhase × Space ↦ F (0, p)) :=
      (hF.of_le le_self_add).comp (contDiff_const.prodMk contDiff_id)
    have hψ : ContDiff ℝ 2 ψ :=
      hF₀.comp (((hθ.of_le (by simp)).comp contDiff_fst).prodMk contDiff_snd)
    have ha : Continuous a := continuous_const.mul (continuous_id.sub continuous_const)
    have hz : Continuous z := ha.prodMk hyc.snd.fst
    have hTc : Continuous T := Real.continuous_exp.comp (hz.fst.add (hψ.continuous.comp hz)).neg
    have htrace (t : ℝ) (ht : t ∈ I) (hst : s ≠ t) :
        ∃ arc : HighPhysicalNullArc (k ∘ y) s t σ δ c₀ C₀, arc.covector s = ξ ∧
          ∀ u ∈ uIcc s t, arc.position u = P u ∧ arc.phase u = phase (P u) ∧
            arc.timeDerivative u = (n u).1 ∧ arc.gradient u = (n u).2 ∧
            HasFDerivAt phase (fderiv ℝ phase (P u)) (P u) := by
      have hsub : uIcc s t ⊆ I :=
        isPreconnected_connectedComponentIn.ordConnected.uIcc_subset hsI ht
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
      apply physicalGraphPhase_physicalGraphMap_of_differentiable
        (hψ.differentiable two_ne_zero) (z u)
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
      nlinarith only [mul_nonneg (sub_nonneg.mpr hD)
        (add_nonneg (zero_le_one.trans hD) zero_le_one), hD]
    nlinarith only [mul_le_mul_of_nonneg_left hE (sq_nonneg D), hDsq]

end NLW
