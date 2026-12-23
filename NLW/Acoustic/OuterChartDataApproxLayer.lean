module

public import NLW.Acoustic.OuterChartDataApproxGerm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The layer coefficients of the Cauchy comparison near an initial point

Section 4.4. The velocity of the approximate solution on the graph, its radial derivative, the
normalized time coefficient and the residual divided by `e^j` are, near an initial point, the
bounded functions of `(s / e², y, θ)` given with the approximate solution.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

namespace OuterChartGerms

variable {F : OuterFrame} {e L R : ℝ} {A G Gl : OuterChartPoint → ℝ} {x : InwardTraceParameters}
  {g : OutgoingInitialGraph InwardTraceParameters} (h : OuterChartGerms F e L R A G Gl x g)
  {V : Set OuterChartPoint} (hV : IsOpen V) (hx : ((R, x) : OuterChartPoint) ∈ V) (he : e ≠ 0)
include h he

/-- Properties which hold near the initial point of the graph hold on the graph over a
neighbourhood of the initial point. -/
theorem on_graph {p : OuterChartPoint → Prop}
    (hp : ∀ᶠ z in 𝓝 (outerChartHeightPoint e A (R, x)), p z) :
    ∀ᶠ q in 𝓝 ((e ^ 2 * R, x) : OuterChartPoint), p (g.graph q, q.2) ∧
      ((g.graph q, q.2) : OuterChartPoint) =
        outerChartHeightPoint e A (outerChartUnscaleTime e q) := by
  filter_upwards [(h.tendsto_point he).eventually hp, h.point] with q hq hq'
  exact ⟨hq, hq'⟩

omit h in
include hV hx in
theorem unscale_mem : ∀ᶠ q in 𝓝 ((e ^ 2 * R, x) : OuterChartPoint),
    outerChartUnscaleTime e q ∈ V :=
  (contDiff_outerChartUnscaleTime e).continuous.continuousAt.eventually
    (hV.mem_nhds (by rw [outerChartUnscaleTime_start he]; exact hx))

include hV hx

theorem layerTrace {U : OuterChartPoint → ℝ} (hU : ∀ q ∈ V,
    OuterProfile.radialVelocity Gl (outerChartHeightPoint e A q) = U q) :
    g.layerTrace =ᶠ[𝓝 (e ^ 2 * R, x)] fun q ↦ U (outerChartUnscaleTime e q) := by
  filter_upwards [h.on_graph he (OuterProfile.radialVelocity_germ h.layer),
    unscale_mem hV hx he] with q hq hq'
  unfold OutgoingInitialGraph.layerTrace
  rw [h.layerVelocity, hq.1, hq.2, hU _ hq']

theorem layerRadial {W : OuterChartPoint → ℝ} (hW : ∀ q ∈ V, fderiv ℝ
    (OuterProfile.radialVelocity Gl) (outerChartHeightPoint e A q) (1, 0) = W q) :
    g.layerRadial =ᶠ[𝓝 (e ^ 2 * R, x)] fun q ↦ W (outerChartUnscaleTime e q) := by
  filter_upwards [h.on_graph he (OuterProfile.radialVelocity_germ h.layer).eventuallyEq_nhds,
    unscale_mem hV hx he] with q hq hq'
  unfold OutgoingInitialGraph.layerRadial inwardTraceDirectional
  rw [h.layerVelocity, hq.1.fderiv_eq, hq.2, hW _ hq']

theorem layerResidual {E : OuterChartPoint → ℝ} {j : ℕ} (hE : ∀ q ∈ V,
    OuterProfile.flatResidual F e L Gl (outerChartHeightPoint e A q) = e ^ j * E q) :
    (fun q ↦ g.layerResidual e q / e ^ j) =ᶠ[𝓝 (e ^ 2 * R, x)]
      fun q ↦ E (outerChartUnscaleTime e q) := by
  filter_upwards [h.on_graph he h.layer.eventuallyEq_nhds, unscale_mem hV hx he] with q hq hq'
  have h₁ : g.layerResidual e q =
      OuterProfile.flatResidual F e L g.layerPotential (g.graph q, q.2) := by
    unfold OutgoingInitialGraph.layerResidual OuterProfile.flatResidual
      OutgoingInitialGraph.layerTrace OutgoingInitialGraph.layerRadial
    rw [h.layerVelocity, h.lowerOrder, h.fast, h.angular₁, h.angular₂]
    rfl
  rw [h₁, OuterProfile.flatResidual_germ hq.1, hq.2, hE _ hq',
    mul_div_cancel_left₀ _ (pow_ne_zero j he)]

theorem evaluatedResidual {E U : OuterChartPoint → ℝ} {b : ℝ} (hb : 0 < b)
    (hU : ∀ q ∈ V, OuterProfile.radialVelocity Gl (outerChartHeightPoint e A q) = U q)
    (hbU : ∀ q ∈ V, b ≤ U q) {j : ℕ} (hE : ∀ q ∈ V,
      OuterProfile.flatResidual F e L Gl (outerChartHeightPoint e A q) = e ^ j * E q) :
    g.evaluatedInitialLayerResidual b e j =ᶠ[𝓝 (e ^ 2 * R, x)]
      fun q ↦ E (outerChartUnscaleTime e q) := by
  have h₁ : b ≤ g.layerTrace (e ^ 2 * R, x) := by
    rw [(h.layerTrace hV hx he hU).eq_of_nhds, outerChartUnscaleTime_start he]
    exact hbU _ hx
  have h₂ : Continuous g.layerVelocity := by
    rw [h.layerVelocity]
    exact (OuterProfile.contDiff_radialVelocity h.smooth_layer).continuous
  exact (g.evaluatedInitialLayerResidual_eventuallyEq hb j h₁ h.smooth_graph.continuous
    h₂).trans (h.layerResidual hV hx he hE)

variable (hA : ContDiffOn ℝ ∞ A V)
include hA

/-- The part of the tilt of the graph without the velocity. -/
theorem tiltPart : (fun q ↦ g.graph q - inwardTraceDirectional (0, g.fast) g.graph q / e +
      planarNormSq (inwardTraceDirectional (0, g.angular₁) g.graph q,
        inwardTraceDirectional (0, g.angular₂) g.graph q) / (4 * e ^ 2)) =ᶠ[𝓝 (e ^ 2 * R, x)]
    fun q ↦ outerChartTiltPart F e A (outerChartUnscaleTime e q) := by
  filter_upwards [h.graph, h.tangential hV hA hx he F.D, h.tangential hV hA hx he (F.Y e 0),
    h.tangential hV hA hx he (F.Y e 1)] with q h₀ h₁ h₂ h₃
  rw [h.fast, h.angular₁, h.angular₂, h₀, h₁, h₂, h₃]
  unfold planarNormSq outerChartTiltPart
  field_simp
  ring

theorem layerTimeMass {U M : OuterChartPoint → ℝ}
    (hU : ∀ q ∈ V, OuterProfile.radialVelocity Gl (outerChartHeightPoint e A q) = U q)
    (hM : ∀ q ∈ V, 1 - U q * outerChartTiltPart F e A q = e ^ 2 * M q) :
    g.layerTimeMass e =ᶠ[𝓝 (e ^ 2 * R, x)] fun q ↦ M (outerChartUnscaleTime e q) := by
  filter_upwards [h.layerTrace hV hx he hU, h.tiltPart hV hx he hA, unscale_mem hV hx he]
    with q h₁ h₂ h₃
  unfold OutgoingInitialGraph.layerTimeMass
  rw [h₁, h₂, hM _ h₃, mul_div_cancel_left₀ _ (pow_ne_zero 2 he)]

/-- The normalized time coefficient at the initial point, where the exact velocity is
that of the approximate solution. -/
theorem timeCoeff {U : ℝ}
    (hG : OuterProfile.radialVelocity G (outerChartHeightPoint e A (R, x)) = U) :
    g.timeCoeff e (e ^ 2 * R, x) = U⁻¹ - outerChartTiltPart F e A (R, x) := by
  have h₁ := (h.tiltPart hV hx he hA).eq_of_nhds
  have h₂ : g.velocity (g.graph (e ^ 2 * R, x), x) = U := by
    rw [h.velocity, h.start he, ← hG]
    exact (OuterProfile.radialVelocity_germ h.potential).eq_of_nhds
  rw [outerChartUnscaleTime_start he] at h₁
  unfold OutgoingInitialGraph.timeCoeff outgoingTimeCoeff graphTilt
  rw [h₂, ← h₁]
  ring

end OuterChartGerms

end NLW
