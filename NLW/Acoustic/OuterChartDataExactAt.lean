module

public import NLW.Acoustic.OuterChartDataApprox
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! # Exact flat solutions near a point of the initial section

Section 4.4: an exact solution is given for `s > s₀` near one point of the initial section, with
prescribed values and velocity on the section. By continuity the flat equation holds also on the
section, if the velocity is not zero there.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

/-- An exact flat solution `G` near the point over `(R, x)` of the graph `κ = 1 + e² A`, on the
side `r > R`, with the data `Φ` and `U` of the potential and of the velocity on the section
`r = R` near `x`. The function `G` is smooth on both sides of the section. -/
structure OuterChartExactAt (F : OuterFrame) (e L R : ℝ) (A U Φ G : OuterChartPoint → ℝ)
    (x : InwardTraceParameters) : Prop where
  smooth : ∀ᶠ p in 𝓝 (outerChartHeightPoint e A (R, x)), ContDiffAt ℝ ∞ G p
  flat : ∀ᶠ q in 𝓝 ((R, x) : OuterChartPoint), R < q.1 →
    OuterProfile.flatResidual F e L G (outerChartHeightPoint e A q) = 0
  potential : ∀ᶠ y in 𝓝 x, G (outerChartHeightPoint e A (R, y)) = Φ (R, y)
  velocity : ∀ᶠ y in 𝓝 x,
    OuterProfile.radialVelocity G (outerChartHeightPoint e A (R, y)) = U (R, y)

private theorem contDiffAt_velocity {G : OuterChartPoint → ℝ} {p : OuterChartPoint}
    (hG : ContDiffAt ℝ ∞ G p) : ContDiffAt ℝ ∞ (OuterProfile.radialVelocity G) p :=
  contDiffAt_const.mul ((hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)

/-- The flat residual of a smooth potential is continuous where the velocity is not zero. -/
theorem continuousAt_outerChart_flatResidual {F : OuterFrame} {e L : ℝ}
    {G : OuterChartPoint → ℝ} {p : OuterChartPoint} (hG : ContDiffAt ℝ ∞ G p)
    (hU : OuterProfile.radialVelocity G p ≠ 0) :
    ContinuousAt (OuterProfile.flatResidual F e L G) p := by
  have h₁ := contDiffAt_velocity hG
  have h₂ (d : OuterChartPoint) : ContinuousAt (fun p ↦
      fderiv ℝ (OuterProfile.radialVelocity G) p d) p :=
    ((h₁.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).continuousAt
  have h₃ (d : OuterChartPoint) : ContinuousAt (fun p ↦ graphSecond G p d) p :=
    ((((hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).fderiv_right
      (m := ∞) (by simp)).clm_apply contDiffAt_const).continuousAt
  unfold OuterProfile.flatResidual flatGraphResidual
  exact ((((h₂ _).div_const e).add ((continuousAt_fst.sub (continuousAt_const.div
    h₁.continuousAt hU)).mul (h₂ _))).add continuousAt_const).add
      (((h₃ _).add (h₃ _)).div_const _)

/-- An exact solution for `r > R` near a point of the section satisfies the flat equation for
`r ≥ R` near this point, if the velocity `U` at the point is not zero. -/
theorem OuterChartExactAt.flat_closed {F : OuterFrame} {e L R : ℝ}
    {A U Φ G : OuterChartPoint → ℝ} {x : InwardTraceParameters}
    (h : OuterChartExactAt F e L R A U Φ G x) {V : Set OuterChartPoint} (hV : IsOpen V)
    (hA : ContDiffOn ℝ ∞ A V) (hx : ((R, x) : OuterChartPoint) ∈ V) (hU : U (R, x) ≠ 0) :
    ∀ᶠ q in 𝓝 ((R, x) : OuterChartPoint), R ≤ q.1 →
      OuterProfile.flatResidual F e L G (outerChartHeightPoint e A q) = 0 := by
  have hp (q) (hq : q ∈ V) : ContinuousAt (outerChartHeightPoint e A) q :=
    (continuousAt_const.add (continuousAt_const.mul
      ((hA.contDiffAt (hV.mem_nhds hq)).continuousAt))).prodMk continuousAt_snd
  have h₁ : ∀ᶠ p in 𝓝 (outerChartHeightPoint e A (R, x)),
      ContDiffAt ℝ ∞ G p ∧ OuterProfile.radialVelocity G p ≠ 0 := by
    refine h.smooth.and ((contDiffAt_velocity h.smooth.self_of_nhds).continuousAt.eventually_ne ?_)
    rw [h.velocity.self_of_nhds]
    exact hU
  filter_upwards [(hp _ hx).eventually h₁, h.flat.eventually_nhds, hV.mem_nhds hx]
    with q hq hq' hqV hle
  rcases hle.lt_or_eq with hlt | heq
  · exact hq'.self_of_nhds hlt
  · have hc : ContinuousAt (fun q ↦ OuterProfile.flatResidual F e L G
        (outerChartHeightPoint e A q)) q :=
      ContinuousAt.comp (f := outerChartHeightPoint e A) (x := q)
        (continuousAt_outerChart_flatResidual hq.1 hq.2) (hp q hqV)
    have hseq : Tendsto (fun t : ℝ ↦ ((q.1 + t, q.2) : OuterChartPoint)) (𝓝[>] 0) (𝓝 q) := by
      have h₂ : Continuous fun t : ℝ ↦ ((q.1 + t, q.2) : OuterChartPoint) := by fun_prop
      have h₃ := h₂.tendsto 0
      rw [add_zero] at h₃
      exact h₃.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (hc.tendsto.comp hseq) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hseq.eventually hq', self_mem_nhdsWithin] with t ht ht₀
    have ht₁ : (0 : ℝ) < t := ht₀
    exact (ht (by linarith)).symm

end NLW
