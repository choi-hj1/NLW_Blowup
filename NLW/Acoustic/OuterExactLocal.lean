module

public import NLW.Acoustic.ScaledEquation
import NLW.Angular.SphereExtension

/-! # The scaled equation depends on the graph near the point only

Section 3.1, (3.5). Two graphs which are equal near a point give the same value of the scaled
equation there. No regularity and no nondegeneracy is assumed.
-/

public section

open Filter Set
open scoped Topology

namespace NLW

local notation "Chart" => ℝ × ℝ × Space

private theorem outerExact_slice_eventuallyEq {G₁ G₂ : Chart → ℝ} {a κ : ℝ} {y : Space}
    (h : G₁ =ᶠ[𝓝 (a, κ, y)] G₂) : (fun z ↦ G₁ (a, κ, z)) =ᶠ[𝓝 y] fun z ↦ G₂ (a, κ, z) :=
  (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt.eventually h

private theorem outerExact_gradient_congr {G₁ G₂ : Chart → ℝ} {a κ : ℝ} {y : UnitSphere} (J : ℝ)
    (h : G₁ =ᶠ[𝓝 (a, κ, (y : Space))] G₂) :
    phaseGraphAngularGradient J G₁ a κ y = phaseGraphAngularGradient J G₂ a κ y := by
  have h₁ := (outerExact_slice_eventuallyEq h).gradient_eq
  simp only [phaseGraphAngularGradient, sphericalGradientAtRadius, sphericalGradientAt, h₁]

/-- The value of the scaled equation at a point depends on the graph near the point. -/
theorem outerExact_scaledAcousticGraphRhs_congr {α L δ a κ : ℝ} {y : UnitSphere}
    {G₁ G₂ : Chart → ℝ} (h : G₁ =ᶠ[𝓝 (a, κ, (y : Space))] G₂) :
    scaledAcousticGraphRhs α L δ G₁ a κ y = scaledAcousticGraphRhs α L δ G₂ a κ y := by
  let p : Chart := (a, κ, (y : Space))
  have hR : phaseGraphRadial G₁ =ᶠ[𝓝 p] phaseGraphRadial G₂ := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with q hq
    simp only [phaseGraphRadial, hq]
  have hw : phaseGraphSlope α G₁ =ᶠ[𝓝 p] phaseGraphSlope α G₂ := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with q hq
    simp only [phaseGraphSlope, hq]
  -- The metric numerator, read at the normalized direction.
  have hN {q : Chart} {v : UnitSphere} (hq : G₁ =ᶠ[𝓝 (q.1, q.2.1, (v : Space))] G₂) :
      phaseGraphMetricNumerator α L G₁ q.1 q.2.1 v = phaseGraphMetricNumerator α L G₂ q.1 q.2.1 v := by
    simp only [phaseGraphMetricNumerator, phaseGraphRadial, hq.fderiv_eq (𝕜 := ℝ),
      outerExact_gradient_congr _ hq]
  have hne : (y : Space) ≠ 0 := norm_ne_zero_iff.mp (by
    rw [mem_sphere_zero_iff_norm.mp y.property]
    exact one_ne_zero)
  have hH : phaseGraphMetricLift α L G₁ =ᶠ[𝓝 p] phaseGraphMetricLift α L G₂ := by
    have hc : ContinuousAt (fun q : Chart ↦ ((q.1, q.2.1, (sphereNormalize q.2.2 : Space)) : Chart))
        p := by
      have hs : ContinuousAt (fun q : Chart ↦ (sphereNormalize q.2.2 : Space)) p :=
        ContinuousAt.comp (f := fun q : Chart ↦ q.2.2)
          (contDiffAt_sphereNormalize (show p.2.2 ≠ 0 from hne)).continuousAt
          continuous_snd.snd.continuousAt
      exact continuousAt_fst.prodMk (continuous_snd.fst.continuousAt.prodMk hs)
    have hv : ((p.1, p.2.1, (sphereNormalize p.2.2 : Space)) : Chart) = p := by
      change ((a, κ, (sphereNormalize (y : Space) : Space)) : Chart) = _
      rw [sphereNormalize_coe]
    have ht : Tendsto (fun q : Chart ↦ ((q.1, q.2.1, (sphereNormalize q.2.2 : Space)) : Chart))
        (𝓝 p) (𝓝 p) := by
      have h' := hc.tendsto
      simp only [hv] at h'
      exact h'
    filter_upwards [ht.eventually h.eventually_nhds] with q hq
    exact hN hq
  have hq : (fun u ↦ phaseGraphMetricLift α L G₁ u / phaseGraphSlope α G₁ u) =ᶠ[𝓝 p]
      fun u ↦ phaseGraphMetricLift α L G₂ u / phaseGraphSlope α G₂ u := hH.div hw
  have hΔ : sphericalLaplaceAt (fun z ↦ G₁ (a, κ, z)) (y : Space) =
      sphericalLaplaceAt (fun z ↦ G₂ (a, κ, z)) (y : Space) := by
    have hs := outerExact_slice_eventuallyEq h
    simp only [sphericalLaplaceAt, (InnerProductSpace.laplacian_congr_nhds hs).self_of_nhds,
      (hs.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ), hs.fderiv_eq (𝕜 := ℝ)]
  have e₁ : fderiv ℝ (phaseGraphRadial G₁) (a, κ, (y : Space)) =
      fderiv ℝ (phaseGraphRadial G₂) (a, κ, (y : Space)) := hR.fderiv_eq
  have e₂ : phaseGraphRadial G₁ (a, κ, (y : Space)) = phaseGraphRadial G₂ (a, κ, (y : Space)) :=
    hR.self_of_nhds
  have e₃ : fderiv ℝ (phaseGraphMetricLift α L G₁) (a, κ, (y : Space)) =
      fderiv ℝ (phaseGraphMetricLift α L G₂) (a, κ, (y : Space)) := hH.fderiv_eq
  have e₄ : phaseGraphMetricLift α L G₁ (a, κ, (y : Space)) =
      phaseGraphMetricLift α L G₂ (a, κ, (y : Space)) := hH.self_of_nhds
  have e₅ : phaseGraphSlope α G₁ (a, κ, (y : Space)) = phaseGraphSlope α G₂ (a, κ, (y : Space)) :=
    hw.self_of_nhds
  have e₆ : fderiv ℝ (fun u ↦ phaseGraphMetricLift α L G₁ u / phaseGraphSlope α G₁ u)
      (a, κ, (y : Space)) = fderiv ℝ (fun u ↦ phaseGraphMetricLift α L G₂ u /
        phaseGraphSlope α G₂ u) (a, κ, (y : Space)) := hq.fderiv_eq
  simp only [scaledAcousticGraphRhs, sphericalLaplaceAtRadius, hΔ, e₁, e₂, e₃, e₄, e₅, e₆,
    outerExact_gradient_congr _ h, outerExact_gradient_congr _ hH]

end NLW
