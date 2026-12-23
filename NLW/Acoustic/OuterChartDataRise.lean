module

public import NLW.Acoustic.OuterChartDataLead

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The height of the outgoing graphs

Section 4.1, (4.8): the graph is `B(s) = 1 - s + ε² (Q^out(s) + c₀) + ε³ B₁`. Under
`OuterChartInputBounds`, `OuterChartShiftBounds`, `N ≥ 2457600` and `Λ ≥ 4`, the height `Q = Q^out +
c₀ + ε B₁` is bounded with its scaled derivatives, its derivative along `∂_Ω` is `q^out(1 - s) + ε
∂_Ω B₁`, and the torus mean of its evolution derivative is of order one. The bounds of the shift
include `Q^out + c₀ ≤ -2`; hence for small `ε` the height stays below `-1`, so that the graph is on
the outgoing side.
-/

public section

namespace NLW

open Set Filter Function
open scoped BigOperators Topology ContDiff

/-- If the torus mean of a periodic function vanishes, so does the torus mean
of its evolution derivative. -/
theorem outerMean_outerChartTime {f : OuterChartPoint → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : OuterChartPeriodic f) (hm : ∀ z, outerMean f z = 0) (z : OuterChartPoint) :
    outerMean (outerChartTime f) z = 0 := by
  have hq := contDiff_outerPrimitive (J := 1) (ε := 1) hf hp
  have h₁ : f = outerDir (0, (1 / ((1 : ℕ) : ℝ), √2 / ((1 : ℕ) : ℝ))) (outerPrimitive 1 1 f) := by
    funext q
    rw [outerDir_outerPrimitive one_pos one_ne_zero hf hp q, hm q, sub_zero]
  have h₂ : outerChartTime f = outerDir (0, (1 / ((1 : ℕ) : ℝ), √2 / ((1 : ℕ) : ℝ)))
      (outerChartTime (outerPrimitive 1 1 f)) := by
    conv_lhs => rw [h₁]
    exact outerChartWord_directional (δ := fun _ : Unit ↦ ((1, 0) : OuterChartPoint)) hq [()] _
  rw [h₂]
  exact outerMean_fast (contDiff_outerChartTime hq) (outerPrimitive_periodic.directional _) _ z

/-- The constant `c₀`, the bounded correction `B₁` and the clamp of one graph. -/
structure OuterChartShift where
  c₀ : ℝ
  H : OuterChartPoint → ℝ
  σ : ℝ → ℝ

/-- The height `Q = Q^out + c₀ + ε B₁` of the graph `B = 1 - s + ε² Q`. -/
@[expose] noncomputable def outerChartRise (N Λ : ℕ) (e : ℝ) (I : OuterChartInput) (g : OuterChartShift)
    (z : OuterChartPoint) : ℝ := (outerChartShape N Λ e I g.σ z + g.c₀) + e * g.H z

variable {P : Type*} {n N Λ : ℕ} {ε a : P → ℝ} {I : P → OuterChartInput} {g : P → OuterChartShift}

/-- Uniform bounds for the constants and the corrections of a family of graphs. The last condition
is the paper's choice of `c₀`. -/
structure OuterChartShiftBounds (N Λ : ℕ) (ε a : P → ℝ) (I : P → OuterChartInput) (g : P → OuterChartShift) :
    Prop where
  clamp : ∀ i, OuterChartClamp (a i) (g i).σ
  const : ∃ C, ∀ i, |(g i).c₀| ≤ C
  H : ∀ n, OuterBounded n ε (fun i ↦ outerChartGraphRegion (a i)) fun i ↦ (g i).H
  periodic : ∀ i, OuterChartPeriodic (g i).H
  top : ∀ i, ∀ z ∈ outerChartGraphRegion (a i),
    outerChartShape N Λ (ε i) (I i) (g i).σ z + (g i).c₀ ≤ -2

variable (h : OuterChartInputBounds ε I) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
  (hg : OuterChartShiftBounds N Λ ε a I g)
include h hN hΛ hg

/-- The height is bounded in all scaled derivatives, uniformly over the family. -/
theorem outerChartRise_bounded : OuterBounded n ε (fun i ↦ outerChartGraphRegion (a i))
    fun i ↦ outerChartRise N Λ (ε i) (I i) (g i) :=
  ((h.shape_bounded hN hΛ hg.clamp).add (OuterBounded.const hg.const.choose_spec)).add
    ((hg.H n).const_mul h.abs_le)

omit h hN hΛ in
theorem outerChartRise_periodic (i : P) : OuterChartPeriodic (outerChartRise N Λ (ε i) (I i) (g i)) :=
  (outerPrimitive_periodic.map₂ (outerChartPeriodic_const (g i).c₀) (· + ·)).map₂ (hg.periodic i)
    fun u v ↦ u + ε i * v

omit h hN hΛ hg in
private theorem dir_rise {f k : OuterChartPoint → ℝ} (hf : ContDiff ℝ ∞ f) (hk : ContDiff ℝ ∞ k)
    (c e : ℝ) (v z : OuterChartPoint) :
    inwardTraceDirectional v (fun q ↦ (f q + c) + e * k q) z =
      inwardTraceDirectional v f z + e * inwardTraceDirectional v k z := by
  have h₁ := ((hf.differentiable (by simp) z).hasFDerivAt.add_const c).add
    ((hk.differentiable (by simp) z).hasFDerivAt.const_mul e)
  exact congrArg (fun L : OuterChartPoint →L[ℝ] ℝ ↦ L v) h₁.fderiv

/-- The derivative of the height along `∂_Ω`. -/
theorem outerChartRise_time (i : P) (z : OuterChartPoint) :
    outerDir (0, (1 / ((10 * N : ℕ) : ℝ), √2 / ((10 * N : ℕ) : ℝ)))
      (outerChartRise N Λ (ε i) (I i) (g i)) z = outerChartSource N Λ (ε i) (I i) (g i).σ z +
        ε i * outerDir (0, (1 / ((10 * N : ℕ) : ℝ), √2 / ((10 * N : ℕ) : ℝ))) (g i).H z :=
  (dir_rise ((h.shape_bounded (n := 0) hN hΛ hg.clamp).1 i) ((hg.H 0).1 i) _ _ _ _).trans
    (congrArg (· + _) (h.shape_time hN hΛ hg.clamp i z))

/-- The torus mean of the evolution derivative of the height is of order one: only the correction `ε
B₁` contributes. -/
theorem outerChartRise_slow : OuterBounded n ε (fun i ↦ outerChartGraphRegion (a i))
    fun i ↦ outerMean (outerChartTime (outerChartRise N Λ (ε i) (I i) (g i))) := by
  have h₀ : (fun i ↦ outerMean (outerChartTime (outerChartRise N Λ (ε i) (I i) (g i)))) =
      fun i ↦ outerMean fun z ↦ ε i * outerChartTime (g i).H z := by
    funext i z
    have hs := (h.shape_bounded (n := 0) hN hΛ hg.clamp).1 i
    have h₁ : outerChartTime (outerChartRise N Λ (ε i) (I i) (g i)) = fun q ↦
        1 * outerChartTime (outerChartShape N Λ (ε i) (I i) (g i).σ) q +
          ε i * outerChartTime (g i).H q := by
      funext q
      rw [one_mul]
      exact dir_rise hs ((hg.H 0).1 i) _ _ _ _
    rw [h₁, outerMean_linear (contDiff_outerChartTime hs).continuous
      (contDiff_outerChartTime ((hg.H 0).1 i)).continuous,
      outerMean_outerChartTime hs outerPrimitive_periodic (h.shape_mean hN hΛ hg.clamp i),
      outerMean_const_mul, mul_zero, zero_add]
  rw [h₀]
  exact (hg.H _).time.mean (fun i ↦ ((hg.periodic i).directional _).map₂
    (outerChartPeriodic_const 0) fun u _ ↦ ε i * u) (fun i ↦ (h.small i).1.ne')
      fun _ ↦ isPhaseTube_outerChartGraphRegion _

/-- For small `ε` the height takes values in a fixed compact interval below
`-1` on the graph regions. The interval is uniform over the family. -/
theorem exists_outerChartRise_mem : ∃ C : ℝ, 1 ≤ C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ i, ε i ≤ ε₀ →
    ∀ z ∈ outerChartGraphRegion (a i), outerChartRise N Λ (ε i) (I i) (g i) z ∈ Icc (-C) (-1) := by
  obtain ⟨C, hC₀, hC⟩ := (outerChartRise_bounded (n := 0) h hN hΛ hg).bound
  obtain ⟨D, hD₀, hD⟩ := (hg.H 0).bound
  refine ⟨C + 1, by linarith, (D + 1)⁻¹, by positivity, fun i hi z hz ↦ ⟨?_, ?_⟩⟩
  · linarith [neg_abs_le (outerChartRise N Λ (ε i) (I i) (g i) z), hC i z hz]
  · have h₁ : ε i * (g i).H z ≤ 1 := by
      have h₂ : ε i * (g i).H z ≤ (D + 1)⁻¹ * (D + 1) := by
        refine mul_le_mul_of_nonneg hi ((le_abs_self _).trans ((hD i z hz).trans ?_))
          (h.small i).1.le (by positivity)
        linarith
      rwa [inv_mul_cancel₀ (by positivity)] at h₂
    unfold outerChartRise
    linarith [hg.top i z hz]

end NLW
