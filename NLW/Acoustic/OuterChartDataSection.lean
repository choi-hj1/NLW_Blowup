module

public import NLW.Acoustic.OuterChartDataMatched
public import NLW.Acoustic.OuterChartDataActual

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The second free trace and the gap of the potentials

Section 4.3: on the initial section the transition potential is `G^in + ε⁴ h`. This file defines the
value of the first free trace and the pair of free traces, and proves their bounds. The second trace
prescribes the part with zero torus mean of the remaining difference. The resulting gap, `ε⁴` times
a function of the slow position plus `ε⁵` times a bounded function, is proved in
`OuterChartDataGapMean`.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {n N Λ : ℕ} {ε : P → ℝ} {lam : P → ℝ × ℝ → ℝ}
  {Y₁ Y : P → Set (ℝ × ℝ)} {χ heat : P → ℝ × ℝ → ℝ} {E : OuterChartEntry P} {M ℓ : ℝ}
  {f : P → InwardTraceParameters → ℝ}

/-- The outgoing potential in terms of the potential without mean and traces. -/
theorem outerChartPotential_split (e : ℝ) (I : OuterChartInput) (x : OutgoingJetPoint) :
    outerChartPotential N Λ e I x = outerChartPotential N Λ e (outerChartBare I.lam) x +
      I.mean x.2.1 + e ^ 3 * outerChartTrace (10 * N) Λ e (I.c false) x +
        e ^ 4 * outerChartTrace (10 * N) Λ e (I.c true) x := by
  have h₀ (b : Bool) : outerChartTrace (10 * N) Λ e ((outerChartBare I.lam).c b) x = 0 := by
    change (outgoingTraceSeries _ _ _ _ _ fun _ ↦ (0 : ℂ)).re = 0
    simp [outgoingTraceSeries]
  rw [outerChartPotential_eq, outerChartPotential_eq]
  dsimp only
  rw [h₀, h₀]
  change _ = (e / 2 * x.1 + 0 + 0 + _ + _ + _) + _ + _ + _
  simp only [outerChartBare]
  ring

/-- The two trace adjustments as one pair of coefficients: the first is prescribed
by the function `u`, the second by the function `v`, at the reference radius. -/
@[expose] noncomputable def outerChartPairCoeff (N Λ : ℕ) (ε : P → ℝ)
    (u v : P → InwardTraceParameters → ℝ) (i : P) : Bool → (ℝ × ℝ) → OutgoingLabel → ℂ
  | false => outerChartRefCoeff (10 * N) Λ (ε i) (u i)
  | true => outerChartRefCoeff (10 * N) Λ (ε i) (v i)

/-- The function of zero torus mean which is prescribed as the first trace. -/
@[expose] noncomputable def outerChartFirstValue (χ : P → ℝ × ℝ → ℝ)
    (f : P → InwardTraceParameters → ℝ) (i : P) : InwardTraceParameters → ℝ :=
  outerChartCentered (outerChartCut (χ i) (f i))

section Value

variable (hc : OuterChartCutoffs Y₁ Y χ) (hY : ∀ i, IsOpen (Y i))
  (hf : OuterChartSlabBounded Y f)
  (hft : ∀ i, ∀ z ∈ outerChartSlab (Y i), ∀ k, f i (z + (outerChartTurn k).2) = f i z)
include hc hY hf

theorem outerChartFirstValue_smooth (i : P) : ContDiff ℝ ∞ (outerChartFirstValue χ f i) :=
  contDiff_outerChartCentered (hc.contDiff_cut hY i ((hf 0).1 i))

theorem outerChartFirstValue_bounded (k : ℕ) :
    ∃ C, ∀ i z, ‖iteratedFDeriv ℝ k (outerChartFirstValue χ f i) z‖ ≤ C :=
  outerChartCentered_bounded (fun i ↦ hc.contDiff_cut hY i ((hf 0).1 i)) (hc.cut_bounded hY hf) k

theorem outerChartFirstValue_mean (i : P) (y : ℝ × ℝ) :
    outerChartAngleMean (outerChartFirstValue χ f i) y = 0 :=
  outerChartAngleMean_centered (hc.contDiff_cut hY i ((hf 0).1 i)) y

omit hY hf in
include hft in
theorem outerChartFirstValue_periodic (i : P) :
    OuterChartAnglePeriodic (outerChartFirstValue χ f i) := by
  refine outerChartCentered_periodic (OuterChartCutoffs.cut_periodic (χ i) (Y := Y i)
    (fun y hy ↦ (hc.eq_zero i y hy).eq_of_nhds) (fun y hy t s ↦ ?_) fun y hy s t ↦ ?_)
  · have h := hft i (y, (s, t)) hy 0
    have e : ((y, (s, t)) : InwardTraceParameters) + (outerChartTurn 0).2 =
        (y, (s + 2 * Real.pi, t)) := by simp [outerChartTurn]
    rwa [e] at h
  · have h := hft i (y, (s, t)) hy 1
    have e : ((y, (s, t)) : InwardTraceParameters) + (outerChartTurn 1).2 =
        (y, (s, t + 2 * Real.pi)) := by simp [outerChartTurn]
    rwa [e] at h

theorem outerChartFirstValue_traces (hft : ∀ i, ∀ z ∈ outerChartSlab (Y i), ∀ k,
    f i (z + (outerChartTurn k).2) = f i z) (N Λ : ℕ) (e : P → ℝ) :
    OuterChartTraces fun i ↦ outerChartRefCoeff (10 * N) Λ (e i) (outerChartFirstValue χ f i) :=
  outerChartTraces_ref _ _ _ (outerChartFirstValue_smooth hc hY hf)
    (outerChartFirstValue_bounded hc hY hf) (outerChartFirstValue_periodic hc hft)

end Value

/-- Functions of the slow position and the angles which are constant zero. -/
theorem outerChartTraces_zero (J Λ : ℕ) (e : P → ℝ) :
    OuterChartTraces fun i ↦ outerChartRefCoeff J Λ (e i) fun _ ↦ 0 :=
  outerChartTraces_ref J Λ e (fun _ ↦ contDiff_const) (fun k ↦ ⟨0, fun _ z ↦ by
    rw [iteratedFDeriv_fun_zero]
    exact norm_zero.le⟩) fun _ ↦ ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

end NLW
