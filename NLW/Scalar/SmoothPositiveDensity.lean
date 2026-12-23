module

public import NLW.Scalar.MollifiedControl
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Positive smooth densities and compactly supported mollifiers -/

public section

namespace NLW

open Filter Function MeasureTheory Metric Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E]

section MollifiedSupport

variable [MeasurableSpace E] {K : Set E} {μ : Measure E} {ρ : E → ℝ} {r : ℝ}

/-- Convolution of a measure carried by `K` with a kernel supported in the open radius-`r`
ball vanishes outside the open radius-`r` thickening of `K`. -/
theorem mollifiedDensity_eq_zero_of_notMem_thickening
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hρ : support ρ ⊆ ball (0 : E) r)
    {x : E} (hx : x ∉ thickening r K) : mollifiedDensity μ ρ x = 0 := by
  have hz : (fun y => ρ (x - y)) =ᵐ[μ] fun _ => 0 := by
    filter_upwards [hμ] with y hy
    by_contra hne
    have hb : x - y ∈ ball (0 : E) r := hρ hne
    have hd : dist x y < r := by
      rw [mem_ball, dist_eq_norm, sub_zero] at hb
      rwa [dist_eq_norm]
    exact hx (mem_thickening_iff.mpr ⟨y, hy, hd⟩)
  rw [mollifiedDensity, integral_congr_ae hz, integral_zero]

/-- The topological support of the convolution lies in the closed radius-`r` thickening. -/
theorem tsupport_mollifiedDensity_subset_cthickening
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hρ : support ρ ⊆ ball (0 : E) r) :
    tsupport (mollifiedDensity μ ρ) ⊆ cthickening r K := by
  have hsub : support (mollifiedDensity μ ρ) ⊆ thickening r K := by
    intro x hx
    by_contra hout
    exact hx (mollifiedDensity_eq_zero_of_notMem_thickening hμ hρ hout)
  exact (closure_mono hsub).trans (closure_thickening_subset_cthickening r K)

end MollifiedSupport

section Construction

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem exists_normalized_bump (c : E) {R : ℝ} (hR : 0 < R) :
    ∃ b : E → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      (∀ x, 0 ≤ b x) ∧ (∫ x, b x) = 1 ∧ support b = ball c R := by
  let η : ContDiffBump c := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  have hi : Integrable (η : E → ℝ) := η.continuous.integrable_of_hasCompactSupport η.hasCompactSupport
  have hm : 0 < ∫ x, η x := by
    apply (integral_pos_iff_support_of_nonneg η.nonneg' hi).mpr
    rw [η.support_eq]
    exact measure_ball_pos volume c hR
  let b : E → ℝ := fun x => η x / ∫ y, η y
  have hs : support b = ball c R := by
    rw [← η.support_eq]
    ext x
    change η x / (∫ y, η y) ≠ 0 ↔ η x ≠ 0
    rw [div_ne_zero_iff]
    exact and_iff_left hm.ne'
  have hc : HasCompactSupport b := by
    rw [hasCompactSupport_def, hs, closure_ball c hR.ne']
    exact isCompact_closedBall c R
  refine ⟨b, η.contDiff.div_const _, hc, fun x => div_nonneg η.nonneg hm.le, ?_, hs⟩
  change (∫ x, η x / (∫ y, η y)) = 1
  rw [integral_div, div_self hm.ne']

/-- Every compact set has a nonnegative smooth compactly supported probability density
that is strictly positive throughout its closed radius-one thickening. -/
theorem exists_smooth_probability_density_pos_on_cthickening {K : Set E} (hK : IsCompact K) :
    ∃ b : E → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      (∀ x, 0 ≤ b x) ∧ (∫ x, b x) = 1 ∧ ∀ x ∈ cthickening 1 K, 0 < b x := by
  obtain ⟨R, hR, hsub⟩ := (hK.cthickening (r := 1)).isBounded.subset_ball_lt 0 (0 : E)
  obtain ⟨b, hb, hc, hn, hm, hs⟩ := exists_normalized_bump (0 : E) hR
  refine ⟨b, hb, hc, hn, hm, fun x hx => (hn x).lt_of_ne ?_⟩
  have hmem : x ∈ support b := hs ▸ hsub hx
  exact (mem_support.mp hmem).symm

/-- For each positive radius, a nonnegative smooth mollifier of mass one has compact
topological support inside the open ball of that radius. -/
theorem exists_smooth_mollifier {r : ℝ} (hr : 0 < r) :
    ∃ ρ : E → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      (∀ x, 0 ≤ ρ x) ∧ (∫ x, ρ x) = 1 ∧ tsupport ρ ⊆ ball 0 r := by
  obtain ⟨ρ, hρ, hc, hn, hm, hs⟩ := exists_normalized_bump (0 : E) (half_pos hr)
  refine ⟨ρ, hρ, hc, hn, hm, ?_⟩
  rw [tsupport, hs, closure_ball _ (half_pos hr).ne']
  exact closedBall_subset_ball (half_lt_self hr)

end Construction

end NLW
