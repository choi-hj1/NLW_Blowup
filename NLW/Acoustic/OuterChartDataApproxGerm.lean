module

public import NLW.Acoustic.OuterChartDataApprox
public import NLW.Angular.OutgoingSelectedCauchyJets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The coefficients of the Cauchy comparison near an initial point

Section 4.4. For an approximate solution and an exact solution near one point of the initial
section, globally smooth functions with the same germs are chosen. The speed, slopes and curvature
of the graph in the comparison of the Cauchy data are then, near the initial point, given by
derivatives of `A` at `(s / ε², y, θ)`. The other coefficients are treated in
`OuterChartDataApproxLayer`.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

/-- Globally smooth functions with the germs of the graph `κ = 1 + e² A(s / e², ·)` at the
initial point `(e² R, x)` and of the potentials `G`, `Gl` at the point of the graph over it. -/
structure OuterChartGerms (F : OuterFrame) (e L R : ℝ) (A G Gl : OuterChartPoint → ℝ)
    (x : InwardTraceParameters) (g : OutgoingInitialGraph InwardTraceParameters) : Prop where
  smooth_graph : ContDiff ℝ ∞ g.graph
  smooth_potential : ContDiff ℝ ∞ g.potential
  smooth_layer : ContDiff ℝ ∞ g.layerPotential
  graph : g.graph =ᶠ[𝓝 (e ^ 2 * R, x)] fun q ↦ 1 + e ^ 2 * A (outerChartUnscaleTime e q)
  potential : g.potential =ᶠ[𝓝 (outerChartHeightPoint e A (R, x))] G
  layer : g.layerPotential =ᶠ[𝓝 (outerChartHeightPoint e A (R, x))] Gl
  velocity : g.velocity = OuterProfile.radialVelocity g.potential
  layerVelocity : g.layerVelocity = OuterProfile.radialVelocity g.layerPotential
  lowerOrder : g.lowerOrder = fun _ ↦ L
  fast : g.fast = F.D
  angular₁ : g.angular₁ = F.Y e 0
  angular₂ : g.angular₂ = F.Y e 1

theorem exists_outerChartGerms {F : OuterFrame} {e L R : ℝ} {A G Gl : OuterChartPoint → ℝ}
    {x : InwardTraceParameters} {V : Set OuterChartPoint} (hV : IsOpen V)
    (hA : ContDiffOn ℝ ∞ A V) (hx : ((R, x) : OuterChartPoint) ∈ V) (he : e ≠ 0)
    (hG : ∀ᶠ p in 𝓝 (outerChartHeightPoint e A (R, x)), ContDiffAt ℝ ∞ G p)
    (hGl : ∀ᶠ p in 𝓝 (outerChartHeightPoint e A (R, x)), ContDiffAt ℝ ∞ Gl p) :
    ∃ g, OuterChartGerms F e L R A G Gl x g := by
  have hc := contDiff_outerChartUnscaleTime e
  have h₁ : ContDiffOn ℝ ∞ (fun q ↦ 1 + e ^ 2 * A (outerChartUnscaleTime e q))
      (outerChartUnscaleTime e ⁻¹' V) :=
    contDiffOn_const.add (contDiffOn_const.mul (hA.comp hc.contDiffOn fun _ hq ↦ hq))
  obtain ⟨B, hB, hBe⟩ := outerChart_exists_germ (hV.preimage hc.continuous) h₁
    (q := (e ^ 2 * R, x)) (by
      change outerChartUnscaleTime e _ ∈ V
      rw [outerChartUnscaleTime_start he]
      exact hx)
  obtain ⟨g, hg, hge⟩ := outerChart_exists_germ_of_eventually hG
  obtain ⟨gl, hgl, hgle⟩ := outerChart_exists_germ_of_eventually hGl
  exact ⟨⟨B, g, OuterProfile.radialVelocity g, gl, OuterProfile.radialVelocity gl, fun _ ↦ L,
    F.D, F.Y e 0, F.Y e 1⟩, hB, hg, hgl, hBe, hge, hgle, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Directional derivatives of a function which near a point is `c + k h(s / e², ·)`. -/
theorem outerChart_directional_unscaleTime {e : ℝ} (he : e ≠ 0) {V : Set OuterChartPoint}
    (hV : IsOpen V) {h f : OuterChartPoint → ℝ} (hh : ContDiffOn ℝ ∞ h V) {c k : ℝ}
    {q₀ : OuterChartPoint} (hq₀ : outerChartUnscaleTime e q₀ ∈ V)
    (hf : f =ᶠ[𝓝 q₀] fun q ↦ c + k * h (outerChartUnscaleTime e q)) (d : OuterChartPoint) :
    inwardTraceDirectional d f =ᶠ[𝓝 q₀] fun q ↦
      0 + k * fderiv ℝ h (outerChartUnscaleTime e q) (d.1 / e ^ 2, d.2) := by
  have hc := (contDiff_outerChartUnscaleTime e)
  filter_upwards [hf.eventuallyEq_nhds, hc.continuous.continuousAt.eventually
    (hV.mem_nhds hq₀)] with q hq hq'
  have h₁ : DifferentiableAt ℝ (fun q ↦ h (outerChartUnscaleTime e q)) q :=
    (((hh.contDiffAt (hV.mem_nhds hq')).comp q hc.contDiffAt)).differentiableAt (by simp)
  have h₂ : fderiv ℝ f q = k • fderiv ℝ (fun q ↦ h (outerChartUnscaleTime e q)) q := by
    rw [hq.fderiv_eq, fderiv_const_add, fderiv_const_mul h₁]
  unfold inwardTraceDirectional
  rw [h₂, zero_add, ← outerChart_fderiv_unscaleTime he]
  rfl

namespace OuterChartGerms

variable {F : OuterFrame} {e L R : ℝ} {A G Gl : OuterChartPoint → ℝ} {x : InwardTraceParameters}
  {g : OutgoingInitialGraph InwardTraceParameters} (h : OuterChartGerms F e L R A G Gl x g)
  {V : Set OuterChartPoint} (hV : IsOpen V) (hA : ContDiffOn ℝ ∞ A V)
  (hx : ((R, x) : OuterChartPoint) ∈ V) (he : e ≠ 0)
include h

include he in
theorem start : g.graph (e ^ 2 * R, x) = (outerChartHeightPoint e A (R, x)).1 := by
  rw [h.graph.eq_of_nhds, outerChartUnscaleTime_start he]
  rfl

include he in
/-- Near the initial point the point of the graph is near the initial point of the graph. -/
theorem tendsto_point : Tendsto (fun q : OuterChartPoint ↦ (g.graph q, q.2))
    (𝓝 (e ^ 2 * R, x)) (𝓝 (outerChartHeightPoint e A (R, x))) := by
  have h₁ : Continuous fun q : OuterChartPoint ↦ (g.graph q, q.2) :=
    h.smooth_graph.continuous.prodMk continuous_snd
  have h₂ := h₁.tendsto (e ^ 2 * R, x)
  have h₃ : ((g.graph (e ^ 2 * R, x), x) : OuterChartPoint) =
      outerChartHeightPoint e A (R, x) := Prod.ext (h.start he) rfl
  rwa [h₃] at h₂

theorem point : (fun q : OuterChartPoint ↦ (g.graph q, q.2)) =ᶠ[𝓝 (e ^ 2 * R, x)]
    fun q ↦ outerChartHeightPoint e A (outerChartUnscaleTime e q) := by
  filter_upwards [h.graph] with q hq
  exact Prod.ext hq rfl

include hV hA hx he

theorem speed : g.speed =ᶠ[𝓝 (e ^ 2 * R, x)]
    fun q ↦ -fderiv ℝ A (outerChartUnscaleTime e q) (1, 0) := by
  filter_upwards [outerChart_directional_unscaleTime he hV hA
    (by rw [outerChartUnscaleTime_start he]; exact hx) h.graph (1, 0)] with q hq
  unfold OutgoingInitialGraph.speed
  rw [hq]
  have h₁ : (((1 : ℝ) / e ^ 2, (0 : InwardTraceParameters)) : OuterChartPoint) =
      (e ^ 2)⁻¹ • ((1, 0) : OuterChartPoint) := by
    refine Prod.ext ?_ (smul_zero _).symm
    change 1 / e ^ 2 = (e ^ 2)⁻¹ * 1
    rw [one_div, mul_one]
  rw [h₁, map_smul, smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero 2 he), zero_add]

/-- The tangential derivatives of the graph. -/
theorem tangential (v : InwardTraceParameters) : inwardTraceDirectional (0, v) g.graph
    =ᶠ[𝓝 (e ^ 2 * R, x)] fun q ↦ 0 + e ^ 2 * outerDir v A (outerChartUnscaleTime e q) := by
  filter_upwards [outerChart_directional_unscaleTime he hV hA
    (by rw [outerChartUnscaleTime_start he]; exact hx) h.graph (0, v)] with q hq
  rw [hq]
  rw [zero_div]
  rfl

theorem slope (v : InwardTraceParameters) : g.slope e v =ᶠ[𝓝 (e ^ 2 * R, x)]
    fun q ↦ outerDir v A (outerChartUnscaleTime e q) := by
  filter_upwards [h.tangential hV hA hx he v] with q hq
  unfold OutgoingInitialGraph.slope
  rw [hq, zero_add, mul_div_cancel_left₀ _ (pow_ne_zero 2 he)]

theorem curvature : g.curvature e =ᶠ[𝓝 (e ^ 2 * R, x)] fun q ↦
    outerDir (F.Y e 0) (outerDir (F.Y e 0) A) (outerChartUnscaleTime e q) +
      outerDir (F.Y e 1) (outerDir (F.Y e 1) A) (outerChartUnscaleTime e q) := by
  have h₁ (v : InwardTraceParameters) : ContDiffOn ℝ ∞ (outerDir v A) V :=
    (hA.fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const
  have h₂ (v : InwardTraceParameters) := outerChart_directional_unscaleTime he hV (h₁ v)
    (by rw [outerChartUnscaleTime_start he]; exact hx) (h.tangential hV hA hx he v) (0, v)
  filter_upwards [h₂ (F.Y e 0), h₂ (F.Y e 1)] with q hq hq'
  unfold OutgoingInitialGraph.curvature
  rw [h.angular₁, h.angular₂, hq, hq']
  rw [zero_div, zero_add, zero_add, ← mul_add, mul_div_cancel_left₀ _ (pow_ne_zero 2 he)]
  rfl

end OuterChartGerms

end NLW
