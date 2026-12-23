module

public import NLW.Acoustic.GraphJoinSignedChartTransport
public import NLW.Scalar.HighGraphTransportLimit

/-! # The limiting transport field of the joined graph on the compact carrier

The graph-join sign measures live on the compact carrier
`weylPolynomialTestSet`, whose points are a pair of complex phases, a position,
a direction and the two compactified scale coordinates. The logarithmic chart
probe `graphJoinLogChartProbe` reads a carrier point in the resolved compact ray
chart through the linear map `graphJoinCarrierChart`.

This module defines the limiting transport field of the joined graph in carrier
coordinates, `graphJoinCarrierTransport`. It is built from the limiting
homogeneous symbols of the joined graph: the metric magnitude
`graphHamiltonianK (b (p, ·))` and the drift momentum `graphHamiltonianM (B (p, ·))`.
The field
* is carried by the chart map exactly onto the compact high ray field
  (`graphJoinCarrierChart_carrierTransport`);
* is the push-forward of the physical chart derivatives `highGraphChartTransport`
  (`graph_join_chart_transport_eq_carrier`), including at reciprocal magnitude
  zero, i.e. on the compactified face;
* is tangent to every level of the finite-scale coordinate and to both ends of the
  logarithmic coordinate (`graphJoinCarrierTransport_scale_eq_zero`,
  `graphJoinCarrierTransport_log_eq_zero_of_face`);
* is jointly smooth in the carrier point and the control up to and including
  the faces wherever the metric is positive on the direction
  (`contDiffAt_graphJoinCarrierTransport`).
-/

public section

noncomputable section

open Filter Set ContinuousLinearMap
open scoped ContDiff InnerProductSpace Topology

namespace NLW

/-- The sine-cosine chart phase as a continuous real-linear map. -/
@[expose] def graphJoinChartPhaseCLM : WeylPhaseAmbient →L[ℝ] TorusPhase :=
  ((Complex.imCLM.comp (fst ℝ ℂ ℂ)).prod (Complex.reCLM.comp (fst ℝ ℂ ℂ))).prod
    ((Complex.imCLM.comp (snd ℝ ℂ ℂ)).prod (Complex.reCLM.comp (snd ℝ ℂ ℂ)))

theorem graphJoinChartPhaseCLM_apply (ph : WeylPhaseAmbient) :
    graphJoinChartPhaseCLM ph = graphJoinChartPhase ph := rfl

/-- The carrier chart: phase, position, logarithmic compact radius and direction.
This is exactly the argument at which `graphJoinLogChartProbe` evaluates its
compact ray test. -/
@[expose] def graphJoinCarrierChart : WeylTestAmbient →L[ℝ] ResolvedRayPhase Space :=
  let R := snd ℝ WeylPhaseAmbient (Space × Space × (ℝ × ℝ))
  let rest := (snd ℝ Space (Space × (ℝ × ℝ))).comp R
  (graphJoinChartPhaseCLM.comp (fst ℝ WeylPhaseAmbient (Space × Space × (ℝ × ℝ)))).prod
    (((fst ℝ Space (Space × (ℝ × ℝ))).comp R).prod
      (((snd ℝ ℝ ℝ).comp ((snd ℝ Space (ℝ × ℝ)).comp rest)).prod
        ((fst ℝ Space (ℝ × ℝ)).comp rest)))

theorem graphJoinCarrierChart_apply (w : WeylTestAmbient) :
    graphJoinCarrierChart w = (graphJoinChartPhase w.1, w.2.1, w.2.2.2.2, w.2.2.1) := rfl

/-- The logarithmic chart probe is the compact test composed with the carrier chart. -/
theorem graphJoinLogChartProbe_eq_comp (Q : ResolvedRayPhase Space → ℝ) :
    graphJoinLogChartProbe Q = Q ∘ graphJoinCarrierChart := rfl

/-- Linear section of the carrier chart for tangent vectors: no finite-scale velocity. -/
@[expose] def graphJoinCarrierLift (V : ResolvedRayPhase Space) : WeylTestAmbient :=
  ((Complex.equivRealProdCLM.symm (V.1.1.2, V.1.1.1),
      Complex.equivRealProdCLM.symm (V.1.2.2, V.1.2.1)),
    V.2.1, V.2.2.2, ((0 : ℝ), V.2.2.1))

theorem graphJoinCarrierChart_lift (V : ResolvedRayPhase Space) :
    graphJoinCarrierChart (graphJoinCarrierLift V) = V := by
  rw [graphJoinCarrierChart_apply]
  simp only [graphJoinCarrierLift, graphJoinChartPhase,
    Complex.equivRealProdCLM_symm_apply_re, Complex.equivRealProdCLM_symm_apply_im]

theorem contDiff_graphJoinCarrierLift {n : ℕ∞ω} : ContDiff ℝ n graphJoinCarrierLift := by
  let e := Complex.equivRealProdCLM.symm
  exact ((e.contDiff.comp (contDiff_fst.fst.snd.prodMk contDiff_fst.fst.fst)).prodMk
    (e.contDiff.comp (contDiff_fst.snd.snd.prodMk contDiff_fst.snd.fst))).prodMk
    (contDiff_snd.fst.prodMk (contDiff_snd.snd.snd.prodMk
      (contDiff_const.prodMk contDiff_snd.snd.fst)))

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Limiting homogeneous magnitude symbol of the joined graph at parameter `p`. -/
@[expose] def graphJoinLimitMagnitude (b : P × (TorusPhase × Space) → Space →L[ℝ] Space)
    (p : P) : TorusRayPhase Space → ℝ :=
  graphHamiltonianK (fun w ↦ b (p, w))

/-- Limiting drift momentum symbol of the joined graph at parameter `p`. -/
@[expose] def graphJoinLimitMomentum (B : P × (TorusPhase × Space) → Space)
    (p : P) : TorusRayPhase Space → ℝ :=
  graphHamiltonianM (fun w ↦ B (p, w))

/-- The limiting controlled transport field of the joined graph in carrier
coordinates: the compact high ray field of the limiting symbols, read in the
carrier chart, with zero velocity in the finite-scale coordinate. -/
@[expose] def graphJoinCarrierTransport (b : P × (TorusPhase × Space) → Space →L[ℝ] Space)
    (B : P × (TorusPhase × Space) → Space) (p : P) (Ω : ℝ × ℝ) (δ : ℝ)
    (w : WeylTestAmbient) (v : ℝ) : WeylTestAmbient :=
  graphJoinCarrierLift (highCompactRayVelocity (graphJoinLimitMagnitude b p)
    (graphJoinLimitMomentum B p) Ω δ (graphJoinCarrierChart w) v)

variable {b : P × (TorusPhase × Space) → Space →L[ℝ] Space}
  {B : P × (TorusPhase × Space) → Space}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The carrier chart carries the carrier field to the compact high ray field. -/
theorem graphJoinCarrierChart_carrierTransport (p : P) (Ω : ℝ × ℝ) (δ : ℝ)
    (w : WeylTestAmbient) (v : ℝ) :
    graphJoinCarrierChart (graphJoinCarrierTransport b B p Ω δ w v) =
      highCompactRayVelocity (graphJoinLimitMagnitude b p) (graphJoinLimitMomentum B p)
        Ω δ (graphJoinCarrierChart w) v :=
  graphJoinCarrierChart_lift _

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Differentiating a logarithmic chart probe along the carrier field is
differentiating the compact test along the compact ray field. -/
theorem fderiv_graphJoinLogChartProbe_carrierTransport (p : P) (Ω : ℝ × ℝ) (δ : ℝ)
    {Q : ResolvedRayPhase Space → ℝ} {w : WeylTestAmbient} (v : ℝ)
    (hQ : DifferentiableAt ℝ Q (graphJoinCarrierChart w)) :
    fderiv ℝ (graphJoinLogChartProbe Q) w (graphJoinCarrierTransport b B p Ω δ w v) =
      fderiv ℝ Q (graphJoinCarrierChart w)
        (highCompactRayVelocity (graphJoinLimitMagnitude b p) (graphJoinLimitMomentum B p)
          Ω δ (graphJoinCarrierChart w) v) := by
  rw [graphJoinLogChartProbe_eq_comp,
    fderiv_comp w hQ graphJoinCarrierChart.differentiableAt,
    ContinuousLinearMap.fderiv, comp_apply, graphJoinCarrierChart_carrierTransport]

/-- Push-forward of the physical chart transport ((7.2) and Section 8.10). At zero inhomogeneous
correction and zero parameter and scale-rate velocities, the Hamilton derivative minus `v` times the
slow derivative of the normalized chart test equals the derivative of the logarithmic carrier probe
along the carrier field, at every carrier point lying over the compact chart point. This includes
reciprocal magnitude `τ = 0`, where the carrier point lies on the compactified face `x.2.2.2.2 = 1`.
-/
theorem graph_join_chart_transport_eq_carrier
    {Q : ResolvedRayPhase Space → ℝ} (Ω : ℝ × ℝ) (δ v : ℝ) (p : P)
    (hb : ContDiff ℝ ∞ b) (hB : ContDiff ℝ ∞ B) (hQ : ContDiff ℝ ∞ Q)
    {q : ResolvedRayPhase Space} (hr : 0 < q.2.2.1) (hu : ‖q.2.2.2‖ = 1)
    (hs : 0 < ⟪b (p, q.1, q.2.1) q.2.2.2, q.2.2.2⟫_ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) {w : WeylTestAmbient}
    (hw : graphJoinCarrierChart w =
      (q.1, q.2.1, graphJoinLimitMagnitude b p (resolvedRayBlowDown q) /
        (τ + graphJoinLimitMagnitude b p (resolvedRayBlowDown q)), q.2.2.2)) :
    (highGraphChartTransport b B Q Ω δ (((p, τ, 0), 0, 0), resolvedRayBlowDown q)).1 -
      v * (highGraphChartTransport b B Q Ω δ (((p, τ, 0), 0, 0), resolvedRayBlowDown q)).2 =
      fderiv ℝ (graphJoinLogChartProbe Q) w (graphJoinCarrierTransport b B p Ω δ w v) := by
  rw [fderiv_graphJoinLogChartProbe_carrierTransport p Ω δ v
    ((hQ.differentiable (by simp)) _), hw]
  exact high_graph_chart_transport_eq_compact_ray Ω δ v p hb hB hQ hr hu hs hτ

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The carrier field has no velocity in the finite-scale coordinate, so it is
tangent to the finite-scale face `x.2.2.2.1 = 1`. -/
theorem graphJoinCarrierTransport_scale_eq_zero (p : P) (Ω : ℝ × ℝ) (δ : ℝ)
    (w : WeylTestAmbient) (v : ℝ) :
    (graphJoinCarrierTransport b B p Ω δ w v).2.2.2.1 = 0 := rfl

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The logarithmic coordinate velocity vanishes on both of its ends, in
particular on the logarithmic face `x.2.2.2.2 = 0` and at reciprocal magnitude
zero `x.2.2.2.2 = 1`. -/
theorem graphJoinCarrierTransport_log_eq_zero_of_face (p : P) (Ω : ℝ × ℝ) (δ : ℝ)
    {w : WeylTestAmbient} (v : ℝ) (hw : w.2.2.2.2 = 0 ∨ w.2.2.2.2 = 1) :
    (graphJoinCarrierTransport b B p Ω δ w v).2.2.2.2 = 0 := by
  change w.2.2.2.2 * (1 - w.2.2.2.2) * _ * v = 0
  rcases hw with h | h <;> rw [h] <;> ring

/-- The carrier field extends smoothly to both faces: it is jointly `C^n` in
the carrier point and the control wherever the limiting metric is positive on
the direction, from `C^(n+1)` metric and drift. -/
theorem contDiffAt_graphJoinCarrierTransport {n : ℕ∞ω} (p : P) (Ω : ℝ × ℝ) (δ : ℝ)
    (hb : ContDiff ℝ (n + 1) b) (hB : ContDiff ℝ (n + 1) B)
    {w : WeylTestAmbient} {v : ℝ}
    (hs : 0 < ⟪b (p, graphJoinChartPhase w.1, w.2.1) w.2.2.1, w.2.2.1⟫_ℝ) :
    ContDiffAt ℝ n (fun x : WeylTestAmbient × ℝ ↦ graphJoinCarrierTransport b B p Ω δ x.1 x.2)
      (w, v) := by
  let k := graphJoinLimitMagnitude b p
  let m := graphJoinLimitMomentum B p
  let q := graphJoinCarrierChart w
  have hb₀ : ContDiff ℝ (n + 1) (fun u : TorusPhase × Space ↦ b (p, u)) :=
    hb.comp (contDiff_const.prodMk contDiff_id)
  have hB₀ : ContDiff ℝ (n + 1) (fun u : TorusPhase × Space ↦ B (p, u)) :=
    hB.comp (contDiff_const.prodMk contDiff_id)
  have hk : ContDiffAt ℝ (n + 1) k (resolvedRayUnit q) :=
    contDiffAt_graph_hamiltonianK hb₀.contDiffAt hs
  have hm : ContDiffAt ℝ (n + 1) m (resolvedRayUnit q) :=
    contDiffAt_graph_hamiltonianM hB₀.contDiffAt
  have hW := contDiffAt_resolved_rayVelocity Ω δ (p := (q, v)) hk hm
  have hE := contDiffAt_resolved_rayError Ω hk hm (graph_hamiltonianK_pos hs)
  have hr : ContDiffAt ℝ n (fun z : ResolvedRayPhase Space × ℝ ↦ highCompactRadius z.1) (q, v) :=
    ((highCompactRadius (E := Space)).contDiff.comp contDiff_fst).contDiffAt
  have hG : ContDiffAt ℝ n (fun z : ResolvedRayPhase Space × ℝ ↦
      highCompactRayVelocity k m Ω δ z.1 z.2) (q, v) := by
    have h := hW.fst.prodMk (hW.snd.fst.prodMk
      ((((hr.mul ((contDiffAt_const (c := (1 : ℝ))).sub hr)).mul
        ((contDiffAt_const (c := δ)).add (hE.comp (q, v) contDiffAt_fst))).mul
          contDiffAt_snd).prodMk
        hW.snd.snd.snd))
    exact h
  have hchart : ContDiffAt ℝ n (fun x : WeylTestAmbient × ℝ ↦ (graphJoinCarrierChart x.1, x.2))
      (w, v) :=
    ((graphJoinCarrierChart.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
  have hGc : ContDiffAt ℝ n (fun x : WeylTestAmbient × ℝ ↦
      highCompactRayVelocity k m Ω δ (graphJoinCarrierChart x.1) x.2) (w, v) := by
    have h := ContDiffAt.comp (g := fun z : ResolvedRayPhase Space × ℝ ↦
      highCompactRayVelocity k m Ω δ z.1 z.2) (w, v) hG hchart
    exact h
  exact contDiff_graphJoinCarrierLift.contDiffAt.comp (w, v) hGc

end NLW
