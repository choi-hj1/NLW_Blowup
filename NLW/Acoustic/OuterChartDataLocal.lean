module

public import NLW.Acoustic.OuterChartDataEquation

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The difference system for solutions near the graph

Section 4.4, (4.19): the exact solution and the outgoing approximation are smooth only on a
neighbourhood of the graphs. The difference system is an identity of germs. Hence it holds on an
open set over which `w`, `p` agree with the differences, given the trace of the approximation, the
flat equation and the residual there, and nonvanishing velocities.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

/-- A function which is smooth on a neighbourhood of a point has the germ of a
globally smooth function there. -/
theorem outerChart_exists_germ {W : Set OuterChartPoint} (hW : IsOpen W)
    {f : OuterChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f W) {q : OuterChartPoint} (hq : q ∈ W) :
    ∃ g : OuterChartPoint → ℝ, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 q] f := by
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp hW q hq
  let φ : ContDiffBump q := ⟨r / 4, r / 2, by linarith, by linarith⟩
  refine ⟨fun x ↦ φ x * f x, contDiff_iff_contDiffAt.mpr fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ W
    · exact φ.contDiff.contDiffAt.mul (hf.contDiffAt (hW.mem_nhds hx))
    · have h₀ : x ∉ tsupport φ := fun h ↦ hx (hrW (by
        rw [φ.tsupport_eq] at h
        exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp h).trans_lt (by
          change r / 2 < r
          linarith))))
      have h₁ : (fun x ↦ φ x * f x) =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h₀] with y hy
        rw [hy, Pi.zero_apply, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h₁
  · filter_upwards [φ.eventuallyEq_one] with x hx
    rw [hx, Pi.one_apply, one_mul]

namespace OuterProfile

variable {O : OuterProfile} {F : OuterFrame} {ε : ℝ}

/-- The point of the graph over a chart point. -/
@[expose] def graphPoint (O : OuterProfile) (ε : ℝ) (z : OuterChartPoint) : OuterChartPoint :=
  (O.height ε z, z.2)

theorem contDiff_graphPoint (hQ : ContDiff ℝ ∞ O.Q) : ContDiff ℝ ∞ (O.graphPoint ε) :=
  (contDiff_height hQ).prodMk contDiff_snd

/-- The velocity `2 ∂_κ G` of a flat potential. -/
@[expose] noncomputable def radialVelocity (G : OuterChartPoint → ℝ) (q : OuterChartPoint) : ℝ :=
  2 * fderiv ℝ G q (1, 0)

/-- The flat residual of a potential in the frame of the chart. -/
@[expose] noncomputable def flatResidual (F : OuterFrame) (ε L : ℝ) (G : OuterChartPoint → ℝ)
    (q : OuterChartPoint) : ℝ :=
  flatGraphResidual ε q.1 (radialVelocity G q) (fderiv ℝ (radialVelocity G) q (1, 0)) L
    (fderiv ℝ (radialVelocity G) q (0, F.D))
    (graphSecond G q (0, F.Y ε 0) + graphSecond G q (0, F.Y ε 1))

theorem radialVelocity_germ {G G' : OuterChartPoint → ℝ} {q : OuterChartPoint}
    (h : G =ᶠ[𝓝 q] G') : radialVelocity G =ᶠ[𝓝 q] radialVelocity G' := by
  filter_upwards [h.eventuallyEq_nhds] with x hx
  unfold radialVelocity
  rw [hx.fderiv_eq]

theorem flatResidual_germ {G G' : OuterChartPoint → ℝ} {q : OuterChartPoint}
    (h : G =ᶠ[𝓝 q] G') (L : ℝ) : flatResidual F ε L G q = flatResidual F ε L G' q := by
  have hs (V : OuterChartPoint) : graphSecond G q V = graphSecond G' q V := by
    have h₁ : (fun x ↦ fderiv ℝ G x V) =ᶠ[𝓝 q] fun x ↦ fderiv ℝ G' x V := by
      filter_upwards [h.eventuallyEq_nhds] with x hx
      rw [hx.fderiv_eq]
    unfold graphSecond
    rw [h₁.fderiv_eq]
  unfold flatResidual
  rw [(radialVelocity_germ h).fderiv_eq, (radialVelocity_germ h).eq_of_nhds, hs, hs]

theorem contDiff_radialVelocity {G : OuterChartPoint → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (radialVelocity G) :=
  contDiff_const.mul ((hG.fderiv_right (by simp)).clm_apply contDiff_const)

private theorem dir_germ {f g : OuterChartPoint → ℝ} {z : OuterChartPoint} (h : f =ᶠ[𝓝 z] g)
    (v : OuterChartPoint) : inwardTraceDirectional v f z = inwardTraceDirectional v g z := by
  unfold inwardTraceDirectional
  rw [h.fderiv_eq]

private theorem dir_germ' {f g : OuterChartPoint → ℝ} {z : OuterChartPoint} (h : f =ᶠ[𝓝 z] g)
    (v : OuterChartPoint) : inwardTraceDirectional v f =ᶠ[𝓝 z] inwardTraceDirectional v g := by
  filter_upwards [h.eventuallyEq_nhds] with x hx
  exact dir_germ hx v

/-- The difference of the traces of two functions on the graph. -/
@[expose] def graphDifference (O : OuterProfile) (ε : ℝ) (G G' : OuterChartPoint → ℝ)
    (z : OuterChartPoint) : ℝ := G (O.graphPoint ε z) - G' (O.graphPoint ε z)

private theorem difference_germ (hQ : ContDiff ℝ ∞ O.Q) {G G' g g' : OuterChartPoint → ℝ}
    {z : OuterChartPoint} (h : g =ᶠ[𝓝 (O.graphPoint ε z)] G)
    (h' : g' =ᶠ[𝓝 (O.graphPoint ε z)] G') :
    O.graphDifference ε g g' =ᶠ[𝓝 z] O.graphDifference ε G G' := by
  have hc := (contDiff_graphPoint (ε := ε) hQ).continuous.continuousAt (x := z)
  filter_upwards [hc.eventually h, hc.eventually h'] with x hx hx'
  unfold graphDifference
  rw [hx, hx']

private theorem contDiff_difference (hQ : ContDiff ℝ ∞ O.Q) {g g' : OuterChartPoint → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g') : ContDiff ℝ ∞ (O.graphDifference ε g g') :=
  (hg.comp (contDiff_graphPoint hQ)).sub (hg'.comp (contDiff_graphPoint hQ))

/-- The radial derivative of the outgoing velocity on the graph. -/
private theorem point_velocity (hO : O.Smooth) {g : OuterChartPoint → ℝ} (hg : ContDiff ℝ ∞ g)
    {z : OuterChartPoint}
    (ht : (fun q ↦ radialVelocity g (O.graphPoint ε q)) =ᶠ[𝓝 z] O.speed F ε) :
    outerChartTime (O.speed F ε) z =
      -(O.d ε z * fderiv ℝ (radialVelocity g) (O.graphPoint ε z) (1, 0)) := by
  have hR := contDiff_radialVelocity hg
  have hc := hR.comp (contDiff_graphPoint (ε := ε) hO.1)
  have h₀ : outerChartTime (O.speed F ε) z =
      outerChartTime (fun q ↦ radialVelocity g (O.graphPoint ε q)) z := (dir_germ ht _).symm
  rw [h₀]
  have h := (hasDerivAt_outerChartTime hc z).unique
    ((hR.differentiable (by simp) (O.height ε z, z.2)).hasFDerivAt.comp_hasDerivAt z.1
      ((time_height hO.1 z).prodMk (hasDerivAt_const z.1 z.2)))
  refine h.trans ?_
  have hv : ((-O.d ε z, 0) : OuterChartPoint) = (-O.d ε z) • ((1 : ℝ), (0 : _)) := by simp
  rw [hv, map_smul, smul_eq_mul, neg_mul]
  rfl

/-- The momentum equation at one point for globally smooth potentials. -/
private theorem point_momentum (hO : O.Smooth) {g g' : OuterChartPoint → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g') (z : OuterChartPoint) (v : Fin 2) :
    outerChartTime (fun q ↦ outerDir (F.Y ε v) (O.graphDifference ε g g') q / ε) z =
      -(outerDir (F.Y ε v) (fun q ↦ O.d ε q *
        O.graphDifference ε (radialVelocity g) (radialVelocity g') q) z) / (2 * ε) := by
  have hH := contDiff_difference (ε := ε) hO.1 hg hg'
  have hw := contDiff_difference (ε := ε) hO.1 (contDiff_radialVelocity hg)
    (contDiff_radialVelocity hg')
  have hp (s : ℝ) (y : InwardTraceParameters) :
      outgoingGradient ε (outgoingGraphDifference (O.height ε) g g') s y (F.Y ε v) =
        outerDir (F.Y ε v) (O.graphDifference ε g g') (s, y) / ε := by
    unfold outgoingGradient
    exact congrArg (· / ε) (outerDir_slice hH (F.Y ε v) (s, y))
  have h := hasDerivAt_outgoing_graph_gradient (B := O.height ε) (G := g) (Gout := g')
    (R := radialVelocity g) (Rout := radialVelocity g') (ε := ε) (s := z.1)
    (dB := fun y ↦ O.d ε (z.1, y)) ((contDiff_height hO.1).of_le (by simp))
    (hg.of_le (by simp)) (hg'.of_le (by simp)) (fun y ↦ time_height hO.1 (z.1, y))
    (fun _ ↦ rfl) (fun _ ↦ rfl) z.2 (F.Y ε v)
  simp only [hp] at h
  rw [(hasDerivAt_outerChartTime ((contDiff_outerDir hH _).div_const ε) z).unique h]
  exact congrArg (fun a ↦ -a / (2 * ε)) (outerDir_slice (hO.d.mul hw) (F.Y ε v) z)

/-- The velocity equation at one point for globally smooth potentials. -/
private theorem point_speed (hε : ε ≠ 0) (hO : O.Smooth) {g g' : OuterChartPoint → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g') {L : ℝ} {z : OuterChartPoint}
    (h₀ : radialVelocity g (O.graphPoint ε z) ≠ 0)
    (h₁ : radialVelocity g' (O.graphPoint ε z) ≠ 0)
    (hf : flatResidual F ε L g (O.graphPoint ε z) = 0) :
    outgoingTimeCoeff ε (O.height ε z) (radialVelocity g (O.graphPoint ε z))
          (outerDir F.D (O.height ε) z)
          (outerDir (F.Y ε 0) (O.height ε) z, outerDir (F.Y ε 1) (O.height ε) z) *
        outerChartTime (O.graphDifference ε (radialVelocity g) (radialVelocity g')) z +
      O.d ε z * (outerDir F.D (O.graphDifference ε (radialVelocity g) (radialVelocity g')) z / ε -
        planarDot (outerDir (F.Y ε 0) (O.height ε) z, outerDir (F.Y ε 1) (O.height ε) z)
          (outerDir (F.Y ε 0) (O.graphDifference ε (radialVelocity g) (radialVelocity g')) z,
            outerDir (F.Y ε 1) (O.graphDifference ε (radialVelocity g) (radialVelocity g')) z) /
          (2 * ε ^ 2)) +
      O.d ε z / (2 * ε) *
        (outerDir (F.Y ε 0) (fun q ↦ outerDir (F.Y ε 0) (O.graphDifference ε g g') q / ε) z +
          outerDir (F.Y ε 1) (fun q ↦ outerDir (F.Y ε 1) (O.graphDifference ε g g') q / ε) z) +
      outgoingReaction ε (O.d ε z)
        (outerDir (F.Y ε 0) (outerDir (F.Y ε 0) (O.height ε)) z +
          outerDir (F.Y ε 1) (outerDir (F.Y ε 1) (O.height ε)) z)
        (radialVelocity g' (O.graphPoint ε z)) (radialVelocity g (O.graphPoint ε z))
        (fderiv ℝ (radialVelocity g') (O.graphPoint ε z) (1, 0)) *
          O.graphDifference ε (radialVelocity g) (radialVelocity g') z =
      -O.d ε z * flatResidual F ε L g' (O.graphPoint ε z) := by
  have hB := contDiff_height (ε := ε) hO.1
  have hH := contDiff_difference (ε := ε) hO.1 hg hg'
  have hw := contDiff_difference (ε := ε) hO.1 (contDiff_radialVelocity hg)
    (contDiff_radialVelocity hg')
  have h := flat_graph_outgoing_difference (B := O.height ε) (G := g) (Gout := g')
    (R := radialVelocity g) (Rout := radialVelocity g') (hg.of_le (by simp))
    (hg'.of_le (by simp)) ((contDiff_radialVelocity hg).of_le (by simp))
    ((contDiff_radialVelocity hg').of_le (by simp)) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (ε := ε) (s := z.1) (dB := O.d ε z) L z.2 F.D (F.Y ε 0) (F.Y ε 1)
    ((hB.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)) (time_height hO.1 z) hε
    h₀ h₁ hf
  dsimp only at h
  have e₁ (V : InwardTraceParameters) : fderiv ℝ (fun y ↦ outgoingGraphDifference (O.height ε)
      (radialVelocity g) (radialVelocity g') (z.1, y)) z.2 V =
      outerDir V (O.graphDifference ε (radialVelocity g) (radialVelocity g')) z :=
    outerDir_slice hw V z
  have e₂ : deriv (fun t ↦ outgoingGraphDifference (O.height ε) (radialVelocity g)
      (radialVelocity g') (t, z.2)) z.1 =
      outerChartTime (O.graphDifference ε (radialVelocity g) (radialVelocity g')) z :=
    (hasDerivAt_outerChartTime hw z).deriv
  have e₃ (v : Fin 2) : fderiv ℝ (fun y ↦ outgoingGradient ε (outgoingGraphDifference
      (O.height ε) g g') z.1 y (F.Y ε v)) z.2 (F.Y ε v) = outerDir (F.Y ε v)
        (fun q ↦ outerDir (F.Y ε v) (O.graphDifference ε g g') q / ε) z := by
    have e : (fun y ↦ outgoingGradient ε (outgoingGraphDifference (O.height ε) g g') z.1 y
        (F.Y ε v)) = fun y ↦ (fun q ↦ outerDir (F.Y ε v) (O.graphDifference ε g g') q / ε)
          (z.1, y) := by
      funext y
      unfold outgoingGradient
      exact congrArg (· / ε) (outerDir_slice hH (F.Y ε v) (z.1, y))
    rw [e]
    exact outerDir_slice ((contDiff_outerDir hH _).div_const ε) _ z
  simp only [outerDir_slice hB, outerDir_slice_second hB, e₁, e₂, e₃] at h
  exact h

/-- Section 4.4, (4.19), for potentials which are smooth near the graph. The unknowns `w` and `p`
are any smooth functions which agree on the open set `Ω` with the differences of the velocities and
of the scaled gradients. The flat equation, the trace and the residual are used only over `Ω`. -/
theorem solves_of_local (hε : ε ≠ 0) (hO : O.Smooth) (hU : ∀ z, O.speed F ε z ≠ 0) {L : ℝ}
    {G Gout : OuterChartPoint → ℝ} {W : Set OuterChartPoint} (hW : IsOpen W)
    (hG : ContDiffOn ℝ ∞ G W) (hGout : ContDiffOn ℝ ∞ Gout W) {w : OuterChartPoint → ℝ}
    {p : Fin 2 → OuterChartPoint → ℝ} (hUw : ∀ z, O.speed F ε z + w z ≠ 0)
    {Ω : Set OuterChartPoint} (hΩ : IsOpen Ω) (hmem : ∀ z ∈ Ω, O.graphPoint ε z ∈ W)
    (htrace : ∀ z ∈ Ω, radialVelocity Gout (O.graphPoint ε z) = O.speed F ε z)
    (hw : ∀ z ∈ Ω, w z = O.graphDifference ε (radialVelocity G) (radialVelocity Gout) z)
    (hp : ∀ z ∈ Ω, ∀ v, p v z = outerDir (F.Y ε v) (O.graphDifference ε G Gout) z / ε)
    (hflat : ∀ z ∈ Ω, flatResidual F ε L G (O.graphPoint ε z) = 0)
    (hout : ∀ z ∈ Ω, flatResidual F ε L Gout (O.graphPoint ε z) = ε ^ 2 * O.e z) :
    (O.system F ε w p).Solves ε (fun j v ↦ outerCoeff (F.Y ε v) j) Ω := by
  have germ (z) (hz : z ∈ Ω) := outerChart_exists_germ hW hG (hmem z hz)
  have germ' (z) (hz : z ∈ Ω) := outerChart_exists_germ hW hGout (hmem z hz)
  refine solves_of_difference (V := fun z ↦ fderiv ℝ (radialVelocity Gout)
    (O.graphPoint ε z) (1, 0)) hε hO hU hUw (fun z hz ↦ ?_) (fun z hz ↦ ?_) fun z hz v ↦ ?_
  · obtain ⟨g', hg', e'⟩ := germ' z hz
    have hc := (contDiff_graphPoint (ε := ε) hO.1).continuous.continuousAt (x := z)
    have ht : (fun q ↦ radialVelocity g' (O.graphPoint ε q)) =ᶠ[𝓝 z] O.speed F ε := by
      filter_upwards [hc.eventually (radialVelocity_germ e'), hΩ.mem_nhds hz] with q hq hq'
      rw [hq, htrace q hq']
    rw [point_velocity hO hg' ht, (radialVelocity_germ e').fderiv_eq]
  · obtain ⟨g, hg, e⟩ := germ z hz
    obtain ⟨g', hg', e'⟩ := germ' z hz
    have hw' : w =ᶠ[𝓝 z] O.graphDifference ε (radialVelocity g) (radialVelocity g') := by
      filter_upwards [hΩ.mem_nhds hz, difference_germ hO.1 (radialVelocity_germ e)
        (radialVelocity_germ e')] with q hq hq'
      rw [hw q hq, hq']
    have hp' (v) : p v =ᶠ[𝓝 z] fun q ↦ outerDir (F.Y ε v) (O.graphDifference ε g g') q / ε := by
      filter_upwards [hΩ.mem_nhds hz, dir_germ' (difference_germ hO.1 e e') (0, F.Y ε v)]
        with q hq hq'
      rw [hp q hq v]
      exact congrArg (· / ε) hq'.symm
    have hs' : radialVelocity g' (O.graphPoint ε z) = O.speed F ε z :=
      (radialVelocity_germ e').eq_of_nhds.trans (htrace z hz)
    have hs : radialVelocity g (O.graphPoint ε z) = O.speed F ε z + w z := by
      rw [hw'.eq_of_nhds, graphDifference, hs', add_sub_cancel]
    have h := point_speed hε hO hg hg' (F := F) (L := L) (z := z) (by rw [hs]; exact hUw z)
      (by rw [hs']; exact hU z) ((flatResidual_germ e L).trans (hflat z hz))
    rw [(flatResidual_germ e' L).trans (hout z hz), hs, hs',
      (radialVelocity_germ e').fderiv_eq] at h
    have d₁ (v) : outerDir v w z = _ := dir_germ hw' (0, v)
    have d₂ : outerChartTime w z = _ := dir_germ hw' _
    have d₃ (v) : outerDir (F.Y ε v) (p v) z = _ := dir_germ (hp' v) (0, F.Y ε v)
    rw [d₁, d₁, d₁, d₂, d₃, d₃, hw'.eq_of_nhds]
    rw [hw'.eq_of_nhds] at h
    exact h
  · obtain ⟨g, hg, e⟩ := germ z hz
    obtain ⟨g', hg', e'⟩ := germ' z hz
    have hw' : (fun q ↦ O.d ε q * w q) =ᶠ[𝓝 z] fun q ↦ O.d ε q *
        O.graphDifference ε (radialVelocity g) (radialVelocity g') q := by
      filter_upwards [hΩ.mem_nhds hz, difference_germ hO.1 (radialVelocity_germ e)
        (radialVelocity_germ e')] with q hq hq'
      rw [hw q hq, hq']
    have hp' : p v =ᶠ[𝓝 z] fun q ↦ outerDir (F.Y ε v) (O.graphDifference ε g g') q / ε := by
      filter_upwards [hΩ.mem_nhds hz, dir_germ' (difference_germ hO.1 e e') (0, F.Y ε v)]
        with q hq hq'
      rw [hp q hq v]
      exact congrArg (· / ε) hq'.symm
    have d₁ : outerChartTime (p v) z = _ := dir_germ hp' _
    have d₂ : outerDir (F.Y ε v) (fun q ↦ O.d ε q * w q) z = _ := dir_germ hw' (0, F.Y ε v)
    rw [d₁, d₂]
    exact point_momentum hO hg hg' z v

end OuterProfile

end NLW
