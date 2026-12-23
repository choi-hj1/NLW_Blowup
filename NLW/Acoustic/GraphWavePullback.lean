module

public import NLW.Acoustic.GraphClosure
public import NLW.Acoustic.PhysicalGraphMetric

/-! # Cartesian wave derivatives in physical graph coordinates -/

public section

open Filter Function Metric Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

/-- The graph-coordinate velocity of the Cartesian direction `v`.
The spatial component differentiates `y = x / (-t)`, and the time component
solves the differentiated relation `-log (-t) = a + ψ(a,y)`. -/
@[expose] noncomputable def graphPhysicalVector (ψ : ℝ × Space → ℝ)
    (v z : ℝ × Space) : ℝ × Space :=
  let T := Real.exp (-(z.1 + ψ z))
  let w := v.2 + v.1 • z.2
  ((v.1 - fderiv ℝ ψ z (0, w)) / (T * phaseGraphSlope 1 ψ z), T⁻¹ • w)

/-- A Cartesian directional derivative written entirely in graph coordinates. -/
@[expose] noncomputable def graphPhysicalDerivative (ψ : ℝ × Space → ℝ)
    (v : ℝ × Space) (U : ℝ × Space → ℝ) (z : ℝ × Space) : ℝ :=
  fderiv ℝ U z (graphPhysicalVector ψ v z)

/-- The wave operator on the graph cylinder, with sign convention `∂ₜ² - Δₓ`. -/
@[expose] noncomputable def graphWaveOperator (ψ U : ℝ × Space → ℝ)
    (z : ℝ × Space) : ℝ :=
  graphPhysicalDerivative ψ (1, 0) (graphPhysicalDerivative ψ (1, 0) U) z -
    ∑ i : Fin 3,
      let v : ℝ × Space := (0, EuclideanSpace.basisFun (Fin 3) ℝ i)
      graphPhysicalDerivative ψ v (graphPhysicalDerivative ψ v U) z

/-- The inverse differential field is smooth wherever the graph is smooth and its
phase-time slope is nonzero. -/
theorem contDiffAt_graphPhysicalVector {ψ : ℝ × Space → ℝ} {z : ℝ × Space}
    (hψ : ContDiffAt ℝ ∞ ψ z) (hslope : phaseGraphSlope 1 ψ z ≠ 0)
    (v : ℝ × Space) : ContDiffAt ℝ ∞ (graphPhysicalVector ψ v) z := by
  have hT : ContDiffAt ℝ ∞ (fun r => Real.exp (-(r.1 + ψ r))) z :=
    Real.contDiff_exp.contDiffAt.comp z ((contDiffAt_fst.add hψ).neg)
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ ψ) z := hψ.fderiv_right (by simp)
  have hw : ContDiffAt ℝ ∞ (fun r : ℝ × Space => v.2 + v.1 • r.2) z :=
    contDiffAt_const.add (contDiffAt_snd.const_smul v.1)
  have hS : ContDiffAt ℝ ∞ (phaseGraphSlope 1 ψ) z := by
    change ContDiffAt ℝ ∞ (fun r => 1 + (1 : ℝ) * fderiv ℝ ψ r (1, 0)) z
    simp only [one_mul]
    exact (contDiffAt_const (c := (1 : ℝ))).add
      (hD.clm_apply (contDiffAt_const (c := ((1, 0) : ℝ × Space))))
  have hTne : Real.exp (-(z.1 + ψ z)) ≠ 0 := Real.exp_ne_zero _
  exact ((contDiffAt_const.sub (hD.clm_apply (contDiffAt_const.prodMk hw))).div
    (hT.mul hS) (mul_ne_zero hTne hslope)).prodMk ((hT.inv hTne).smul hw)

/-- Differentiating a smooth graph profile in a physical direction gives another
smooth graph profile wherever the graph slope is nonzero. -/
theorem contDiffAt_graphPhysicalDerivative {ψ U : ℝ × Space → ℝ} {z : ℝ × Space}
    (hψ : ContDiffAt ℝ ∞ ψ z) (hU : ContDiffAt ℝ ∞ U z)
    (hslope : phaseGraphSlope 1 ψ z ≠ 0) (v : ℝ × Space) :
    ContDiffAt ℝ ∞ (graphPhysicalDerivative ψ v U) z :=
  (hU.fderiv_right (by simp)).clm_apply (contDiffAt_graphPhysicalVector hψ hslope v)

/-- The graph wave operator preserves smoothness wherever the graph slope is nonzero. -/
theorem contDiffAt_graphWaveOperator {ψ U : ℝ × Space → ℝ} {z : ℝ × Space}
    (hψ : ContDiffAt ℝ ∞ ψ z) (hU : ContDiffAt ℝ ∞ U z)
    (hslope : phaseGraphSlope 1 ψ z ≠ 0) :
    ContDiffAt ℝ ∞ (graphWaveOperator ψ U) z := by
  have hsecond (v : ℝ × Space) :
      ContDiffAt ℝ ∞ (graphPhysicalDerivative ψ v (graphPhysicalDerivative ψ v U)) z :=
    contDiffAt_graphPhysicalDerivative hψ (contDiffAt_graphPhysicalDerivative hψ hU hslope v)
      hslope v
  exact (hsecond (1, 0)).sub (ContDiffAt.sum fun i _ =>
    hsecond (0, EuclideanSpace.basisFun (Fin 3) ℝ i))

/-- The derivative of the inverse chart equals the explicit graph velocity.
The inverse relation is used on a physical neighborhood to derive the phase equation. -/
theorem fderiv_physicalGraphCoordinates_apply {ψ phase : ℝ × Space → ℝ}
    {s₀ R : ℝ} {p : ℝ × Space} (hp : p ∈ physicalGraphTail s₀ R)
    (hphase : ContDiffOn ℝ ∞ phase (physicalGraphTail s₀ R))
    (hinverse : ∀ q ∈ physicalGraphTail s₀ R,
      physicalGraphMap ψ (physicalGraphCoordinates phase q) = q)
    (hψ : DifferentiableAt ℝ ψ (physicalGraphCoordinates phase p))
    (hslope : phaseGraphSlope 1 ψ (physicalGraphCoordinates phase p) ≠ 0)
    (v : ℝ × Space) :
    fderiv ℝ (physicalGraphCoordinates phase) p v =
      graphPhysicalVector ψ v (physicalGraphCoordinates phase p) := by
  have hopen := isOpen_physicalGraphTail (E := Space) s₀ R
  have ha := (hphase.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by simp)
  have hsim : DifferentiableAt ℝ physicalToSimilarity p :=
    ((contDiffOn_physicalToSimilarity s₀ R).contDiffAt (hopen.mem_nhds hp)).differentiableAt
      (by simp)
  have hgraph : ∀ᶠ q in 𝓝 p, phase q + ψ (phase q, (physicalToSimilarity q).2) =
      (physicalToSimilarity q).1 := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    have heq := congrArg physicalToSimilarity (hinverse q hq)
    rw [physicalGraphMap, physicalToSimilarity_similarityToPhysical] at heq
    exact congrArg Prod.fst heq
  have hcoords := ha.hasFDerivAt.prodMk hsim.hasFDerivAt.snd
  change HasFDerivAt (physicalGraphCoordinates phase) _ p at hcoords
  have hT : Real.exp (-((physicalGraphCoordinates phase p).1 +
      ψ (physicalGraphCoordinates phase p))) = -p.1 := by
    simpa only [physicalGraphMap, similarityToPhysical, neg_neg] using
      congrArg (fun q : ℝ × Space => -q.1) (hinverse p hp)
  rw [hcoords.fderiv]
  change (fderiv ℝ phase p v, (fderiv ℝ physicalToSimilarity p v).2) = _
  rw [fderiv_physical_graph_phase_apply hp.2.1 ha hψ hslope hgraph,
    fderiv_physicalToSimilarity_apply hp.2.1, graphPhysicalVector, hT]
  rfl

/-- The first Cartesian directional derivative of a graph pullback is the
pullback of the explicit graph directional derivative. -/
theorem fderiv_physicalGraphPullback_apply {ψ phase U : ℝ × Space → ℝ}
    {s₀ R : ℝ} {p : ℝ × Space} (hp : p ∈ physicalGraphTail s₀ R)
    (hphase : ContDiffOn ℝ ∞ phase (physicalGraphTail s₀ R))
    (hinverse : ∀ q ∈ physicalGraphTail s₀ R,
      physicalGraphMap ψ (physicalGraphCoordinates phase q) = q)
    (hψ : DifferentiableAt ℝ ψ (physicalGraphCoordinates phase p))
    (hU : DifferentiableAt ℝ U (physicalGraphCoordinates phase p))
    (hslope : phaseGraphSlope 1 ψ (physicalGraphCoordinates phase p) ≠ 0)
    (v : ℝ × Space) :
    fderiv ℝ (uncurry (physicalGraphPullback phase U)) p v =
      graphPhysicalDerivative ψ v U (physicalGraphCoordinates phase p) := by
  have hopen := isOpen_physicalGraphTail (E := Space) s₀ R
  have hcoords : ContDiffAt ℝ ∞ (physicalGraphCoordinates phase) p :=
    (hphase.prodMk (contDiffOn_physicalToSimilarity (E := Space) s₀ R).snd).contDiffAt
      (hopen.mem_nhds hp)
  change fderiv ℝ (U ∘ physicalGraphCoordinates phase) p v = _
  rw [fderiv_comp p hU (hcoords.differentiableAt (by simp)), ContinuousLinearMap.comp_apply,
    fderiv_physicalGraphCoordinates_apply hp hphase hinverse hψ hslope, graphPhysicalDerivative]

/-- The second Cartesian derivative in arbitrary ordered directions pulls back
to the two corresponding graph derivatives, with the outer derivative acting
on the coefficients of the inner derivative as well. -/
theorem fderiv_two_physicalGraphPullback_apply {ψ phase U : ℝ × Space → ℝ}
    {a₀ s₀ R : ℝ} {p : ℝ × Space} (hp : p ∈ physicalGraphTail s₀ R)
    (hphase : ContDiffOn ℝ ∞ phase (physicalGraphTail s₀ R))
    (hmaps : MapsTo (physicalGraphCoordinates phase) (physicalGraphTail s₀ R)
      (Ioi a₀ ×ˢ ball 0 R))
    (hinverse : ∀ q ∈ physicalGraphTail s₀ R,
      physicalGraphMap ψ (physicalGraphCoordinates phase q) = q)
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi a₀ ×ˢ ball 0 R))
    (hU : ContDiffOn ℝ ∞ U (Ioi a₀ ×ˢ ball 0 R))
    (hslope : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R, phaseGraphSlope 1 ψ z ≠ 0)
    (v w : ℝ × Space) :
    fderiv ℝ (fun q => fderiv ℝ (uncurry (physicalGraphPullback phase U)) q w) p v =
      graphPhysicalDerivative ψ v (graphPhysicalDerivative ψ w U)
        (physicalGraphCoordinates phase p) := by
  have hdom : IsOpen (Ioi a₀ ×ˢ ball (0 : Space) R) := isOpen_Ioi.prod isOpen_ball
  have hψat q (hq : q ∈ physicalGraphTail s₀ R) :=
    hψ.contDiffAt (hdom.mem_nhds (hmaps hq))
  have hUat q (hq : q ∈ physicalGraphTail s₀ R) :=
    hU.contDiffAt (hdom.mem_nhds (hmaps hq))
  have heq : (fun q => fderiv ℝ (uncurry (physicalGraphPullback phase U)) q w) =ᶠ[𝓝 p]
      uncurry (physicalGraphPullback phase (graphPhysicalDerivative ψ w U)) := by
    filter_upwards [(isOpen_physicalGraphTail (E := Space) s₀ R).mem_nhds hp] with q hq
    exact fderiv_physicalGraphPullback_apply hq hphase hinverse
      ((hψat q hq).differentiableAt (by simp)) ((hUat q hq).differentiableAt (by simp))
      (hslope _ (hmaps hq)) w
  rw [heq.fderiv_eq]
  exact fderiv_physicalGraphPullback_apply hp hphase hinverse
    ((hψat p hp).differentiableAt (by simp))
    ((contDiffAt_graphPhysicalDerivative (hψat p hp) (hUat p hp)
      (hslope _ (hmaps hp)) w).differentiableAt (by simp)) (hslope _ (hmaps hp)) v

/-- The Cartesian wave operator is the time derivative iterated twice minus the
spatial trace, with all the derivatives taken on uncurried spacetime. -/
theorem waveOperator_eq_directional_trace {u : ℝ → Space → ℝ} {t : ℝ} {x : Space}
    (hu : ContDiffAt ℝ 2 (uncurry u) (t, x)) :
    waveOperator u t x =
      fderiv ℝ (fun p => fderiv ℝ (uncurry u) p (1, 0)) (t, x) (1, 0) -
      ∑ i : Fin 3,
        let v : ℝ × Space := (0, EuclideanSpace.basisFun (Fin 3) ℝ i)
        fderiv ℝ (fun p => fderiv ℝ (uncurry u) p v) (t, x) v := by
  have hdiff : ∀ᶠ p in 𝓝 (t, x), DifferentiableAt ℝ (uncurry u) p :=
    (hu.eventually (by simp)).mono fun _ hp => hp.differentiableAt (by simp)
  have hD (v : ℝ × Space) :
      DifferentiableAt ℝ (fun p => fderiv ℝ (uncurry u) p v) (t, x) :=
    ((hu.fderiv_right (m := 1) le_rfl).clm_apply
      (contDiffAt_const (c := v))).differentiableAt one_ne_zero
  have htime (s : ℝ) : HasDerivAt (fun r => (r, x)) (1, 0) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s x)
  have hspace (y : Space) := hasFDerivAt_prodMk_right (𝕜 := ℝ) t y
  have ht : deriv (u · x) =ᶠ[𝓝 t] fun s => fderiv ℝ (uncurry u) (s, x) (1, 0) :=
    ((htime t).continuousAt.tendsto.eventually hdiff).mono fun s hs => by
      change DifferentiableAt ℝ (uncurry u) (s, x) at hs
      exact (hs.hasFDerivAt.comp_hasDerivAt s (htime s)).deriv
  have ht₂ : deriv (deriv (u · x)) t =
      fderiv ℝ (fun p => fderiv ℝ (uncurry u) p (1, 0)) (t, x) (1, 0) := by
    rw [ht.deriv_eq]
    have hd := (hD (1, 0)).hasFDerivAt.comp_hasDerivAt t (htime t)
    exact hd.deriv
  rw [waveOperator, ht₂, congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (u t) (EuclideanSpace.basisFun (Fin 3) ℝ)) x]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  let e := EuclideanSpace.basisFun (Fin 3) ℝ i
  have hx : (fun y => fderiv ℝ (u t) y e) =ᶠ[𝓝 x]
      fun y => fderiv ℝ (uncurry u) (t, y) (0, e) :=
    ((hspace x).continuousAt.tendsto.eventually hdiff).mono fun y hy =>
      DFunLike.congr_fun (hy.hasFDerivAt.comp y (hspace y)).fderiv e
  have hslice : ContDiffAt ℝ 2 (u t) x :=
    hu.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hsliceD := ((hslice.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  have heval := (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x hsliceD.hasFDerivAt
  change HasFDerivAt (fun y => fderiv ℝ (u t) y e) _ x at heval
  have hout := (hD (0, e)).hasFDerivAt.comp x (hspace x)
  change HasFDerivAt (fun y => fderiv ℝ (uncurry u) (t, y) (0, e)) _ x at hout
  have hderiv := hx.fderiv_eq (𝕜 := ℝ)
  rw [heval.fderiv, hout.fderiv] at hderiv
  rw [iteratedFDeriv_two_apply]
  exact DFunLike.congr_fun hderiv e

/-- On the physical tail the wave operator on a pullback equals the graph
operator evaluated in inverse coordinates. -/
theorem waveOperator_physicalGraphPullback_eq {ψ phase U : ℝ × Space → ℝ}
    {a₀ s₀ R t : ℝ} {x : Space} (hp : (t, x) ∈ physicalGraphTail s₀ R)
    (hphase : ContDiffOn ℝ ∞ phase (physicalGraphTail s₀ R))
    (hmaps : MapsTo (physicalGraphCoordinates phase) (physicalGraphTail s₀ R)
      (Ioi a₀ ×ˢ ball 0 R))
    (hinverse : ∀ q ∈ physicalGraphTail s₀ R,
      physicalGraphMap ψ (physicalGraphCoordinates phase q) = q)
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi a₀ ×ˢ ball 0 R))
    (hU : ContDiffOn ℝ ∞ U (Ioi a₀ ×ˢ ball 0 R))
    (hslope : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R, phaseGraphSlope 1 ψ z ≠ 0) :
    waveOperator (physicalGraphPullback phase U) t x =
      graphWaveOperator ψ U (physicalGraphCoordinates phase (t, x)) := by
  have h := (contDiffOn_physicalGraphPullback hU hphase hmaps).contDiffAt
    ((isOpen_physicalGraphTail (E := Space) s₀ R).mem_nhds hp)
  rw [waveOperator_eq_directional_trace (h.of_le (by simp)), graphWaveOperator]
  simp only [fderiv_two_physicalGraphPullback_apply hp hphase hmaps hinverse hψ hU hslope]

/-- At the forward image of a graph point in the physical tail, the wave
operator is evaluated by graph derivatives directly at that point. -/
theorem waveOperator_physicalGraphPullback_at_map {ψ phase U : ℝ × Space → ℝ}
    {a₀ s₀ R : ℝ} {z : ℝ × Space} (hz : z ∈ Ioi a₀ ×ˢ ball 0 R)
    (hp : physicalGraphMap ψ z ∈ physicalGraphTail s₀ R)
    (hphase : ContDiffOn ℝ ∞ phase (physicalGraphTail s₀ R))
    (hmaps : MapsTo (physicalGraphCoordinates phase) (physicalGraphTail s₀ R)
      (Ioi a₀ ×ˢ ball 0 R))
    (hright : ∀ q ∈ physicalGraphTail s₀ R,
      physicalGraphMap ψ (physicalGraphCoordinates phase q) = q)
    (hleft : ∀ r ∈ Ioi a₀ ×ˢ ball 0 R, physicalGraphMap ψ r ∈ physicalGraphTail s₀ R →
      physicalGraphCoordinates phase (physicalGraphMap ψ r) = r)
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi a₀ ×ˢ ball 0 R))
    (hU : ContDiffOn ℝ ∞ U (Ioi a₀ ×ˢ ball 0 R))
    (hslope : ∀ r ∈ Ioi a₀ ×ˢ ball 0 R, phaseGraphSlope 1 ψ r ≠ 0) :
    waveOperator (physicalGraphPullback phase U) (physicalGraphMap ψ z).1
      (physicalGraphMap ψ z).2 = graphWaveOperator ψ U z := by
  exact (waveOperator_physicalGraphPullback_eq
    (t := (physicalGraphMap ψ z).1) (x := (physicalGraphMap ψ z).2)
    hp hphase hmaps hright hψ hU hslope).trans (congrArg (graphWaveOperator ψ U) (hleft z hz hp))

end NLW

end
