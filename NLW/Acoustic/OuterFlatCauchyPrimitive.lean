module

public import NLW.Acoustic.OuterChartDataExact

import NLW.Angular.WithinIntegration
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The potential difference on the graphs

Section 4.4, (4.19): on the graphs the difference of the potentials changes at the rate `-d_B w₁ /
2`. It is recovered from `w₁` and from its values at `s₀` by integration, and by the second equation
of the system its scaled gradient is then `p₁`, if this holds at `s₀`.
-/

public section

namespace NLW

open Set Filter MeasureTheory
open scoped Topology ContDiff

/-- Integration in the evolution variable from `s₀`. -/
@[expose] noncomputable def chartPrimitive (s₀ : ℝ) (f : OuterChartPoint → ℝ) (z : OuterChartPoint) : ℝ :=
  ∫ τ in s₀..z.1, f (τ, z.2)

variable {s₀ : ℝ} {f : OuterChartPoint → ℝ}

theorem contDiff_chartPrimitive (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (chartPrimitive s₀ f) := by
  have h₁ : ContDiff ℝ ∞ fun z : OuterChartPoint ↦
      ∫ θ in (0 : ℝ)..1, f (s₀ + θ * (z.1 - s₀), z.2) := by
    rw [← contDiffOn_univ]
    refine contDiffOn_unit_intervalIntegral (F := fun (z : OuterChartPoint) θ ↦ f (s₀ + θ * (z.1 - s₀), z.2))
      convex_univ uniqueDiffOn_univ (ContDiff.contDiffOn ?_)
    exact hf.comp ((contDiff_const.add (contDiff_snd.mul
      ((contDiff_fst.comp contDiff_fst).sub contDiff_const))).prodMk (contDiff_snd.comp contDiff_fst))
  have e : chartPrimitive s₀ f = fun z ↦ (z.1 - s₀) *
      ∫ θ in (0 : ℝ)..1, f (s₀ + θ * (z.1 - s₀), z.2) := by
    funext z
    have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
      (fun τ ↦ f (τ, z.2)) (z.1 - s₀) s₀
    rw [mul_zero, add_zero, mul_one, add_sub_cancel] at h
    refine h.symm.trans ?_
    rw [smul_eq_mul]
    simp only [mul_comm]
  rw [e]
  exact (contDiff_fst.sub contDiff_const).mul h₁

theorem chartPrimitive_start (Y : InwardTraceParameters) : chartPrimitive s₀ f (s₀, Y) = 0 :=
  intervalIntegral.integral_same

theorem chartPrimitive_periodic (hf : OuterChartPeriodic f) :
    OuterChartPeriodic (chartPrimitive s₀ f) := by
  constructor
  · intro t y b a
    unfold chartPrimitive
    simp only [hf.first _ y b a]
  · intro t y a b
    unfold chartPrimitive
    simp only [hf.second _ y a b]

theorem outerChartTime_chartPrimitive (hf : ContDiff ℝ ∞ f) :
    outerChartTime (chartPrimitive s₀ f) = f := by
  funext z
  have h₁ := hasDerivAt_outerChartTime (contDiff_chartPrimitive (s₀ := s₀) hf) z
  have hc : Continuous fun τ : ℝ ↦ f (τ, z.2) := hf.continuous.comp (by fun_prop)
  exact h₁.unique (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt)

/-- The difference of the potentials on the graphs, from the velocity difference
and the values at `s₀`. -/
@[expose] noncomputable def graphPotential (O : OuterProfile) (ε s₀ : ℝ) (g₀ : InwardTraceParameters → ℝ)
    (w : OuterChartPoint → ℝ) (z : OuterChartPoint) : ℝ :=
  g₀ z.2 + chartPrimitive s₀ (fun z ↦ -(O.d ε z * w z) / 2) z

variable {O : OuterProfile} {F : OuterFrame} {ε : ℝ} {g₀ : InwardTraceParameters → ℝ}
  {w : OuterChartPoint → ℝ} {p : Fin 2 → OuterChartPoint → ℝ}

theorem contDiff_graphPotential (hO : O.Smooth) (hg₀ : ContDiff ℝ ∞ g₀) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (graphPotential O ε s₀ g₀ w) :=
  (hg₀.comp contDiff_snd).add
    (contDiff_chartPrimitive (((hO.d.mul hw).neg).div_const 2))

theorem graphPotential_periodic (hd : OuterChartPeriodic (O.d ε))
    (hg₀ : OuterChartPeriodic fun z ↦ g₀ z.2) (hw : OuterChartPeriodic w) :
    OuterChartPeriodic (graphPotential O ε s₀ g₀ w) :=
  hg₀.map₂ (chartPrimitive_periodic (hd.map₂ hw fun a b ↦ -(a * b) / 2)) (· + ·)

theorem graphPotential_start (Y : InwardTraceParameters) :
    graphPotential O ε s₀ g₀ w (s₀, Y) = g₀ Y := by
  unfold graphPotential
  rw [chartPrimitive_start, add_zero]

theorem outerChartTime_graphPotential (hO : O.Smooth) (hg₀ : ContDiff ℝ ∞ g₀)
    (hw : ContDiff ℝ ∞ w) (z : OuterChartPoint) :
    outerChartTime (graphPotential O ε s₀ g₀ w) z = -(O.d ε z * w z) / 2 := by
  have hf : ContDiff ℝ ∞ fun z ↦ -(O.d ε z * w z) / 2 := ((hO.d.mul hw).neg).div_const 2
  have h₁ := hasDerivAt_outerChartTime
    (contDiff_graphPotential (s₀ := s₀) (ε := ε) hO hg₀ hw) z
  have h₂ := (hasDerivAt_outerChartTime (contDiff_chartPrimitive (s₀ := s₀) hf) z).const_add
    (g₀ z.2)
  rw [outerChartTime_chartPrimitive hf] at h₂
  exact h₁.unique h₂

/-- Section 4.4, the second equation of (4.19): the scaled gradient of the recovered potential
difference is `p₁` along each segment in the evolution variable on which the system holds, if this
is true at `s₀`. -/
theorem gradient_graphPotential (hε : ε ≠ 0) (hO : O.Smooth) (hg₀ : ContDiff ℝ ∞ g₀)
    (hw : ContDiff ℝ ∞ w) (hp : ∀ v, ContDiff ℝ ∞ (p v)) {t : ℝ} (ht : s₀ ≤ t)
    {Y : InwardTraceParameters} (v : Fin 2)
    (h₀ : p v (s₀, Y) = outerDir (F.Y ε v) (fun z ↦ g₀ z.2) (s₀, Y) / ε)
    (hsol : ∀ τ ∈ Ioo s₀ t, (O.system F ε w p).Solves ε (fun j v ↦ outerCoeff (F.Y ε v) j) {(τ, Y)}) :
    p v (t, Y) = outerDir (F.Y ε v) (graphPotential O ε s₀ g₀ w) (t, Y) / ε := by
  set g := graphPotential O ε s₀ g₀ w with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_graphPotential hO hg₀ hw
  have hdw : ContDiff ℝ ∞ fun z ↦ O.d ε z * w z := hO.d.mul hw
  have hD : ContDiff ℝ ∞ (outerDir (F.Y ε v) g) := contDiff_outerDir hgs _
  -- The difference is constant in the evolution variable.
  let φ : ℝ → ℝ := fun τ ↦ p v (τ, Y) - outerDir (F.Y ε v) g (τ, Y) / ε
  have hφ (τ : ℝ) : HasDerivAt φ (outerChartTime (p v) (τ, Y) -
      outerChartTime (outerDir (F.Y ε v) g) (τ, Y) / ε) τ :=
    (hasDerivAt_outerChartTime (hp v) (τ, Y)).sub
      ((hasDerivAt_outerChartTime hD (τ, Y)).div_const ε)
  have hswap (z : OuterChartPoint) : outerChartTime (outerDir (F.Y ε v) g) z =
      -(outerDir (F.Y ε v) (fun q ↦ O.d ε q * w q) z) / 2 := by
    have h₁ : outerChartTime (outerDir (F.Y ε v) g) = outerDir (F.Y ε v) (outerChartTime g) :=
      outerChartDirectional_swap _ _ hgs
    have h₂ : outerChartTime g = fun z ↦ (-1 / 2) * (O.d ε z * w z) := funext fun z ↦ by
      rw [hg, outerChartTime_graphPotential hO hg₀ hw]
      ring
    rw [h₁, h₂]
    have h₃ := ((hdw.differentiable (by simp) z).hasFDerivAt.const_mul (-1 / 2 : ℝ)).fderiv
    refine (congrArg (fun L : OuterChartPoint →L[ℝ] ℝ ↦ L (0, F.Y ε v)) h₃).trans ?_
    change (-1 / 2 : ℝ) * outerDir (F.Y ε v) (fun q ↦ O.d ε q * w q) z = _
    ring
  have hzero (τ : ℝ) (hτ : τ ∈ Ioo s₀ t) : outerChartTime (p v) (τ, Y) -
      outerChartTime (outerDir (F.Y ε v) g) (τ, Y) / ε = 0 := by
    have h₁ := (hsol τ hτ).gradient (τ, Y) rfl v
    have e₁ : ∑ j, outerCoeff (F.Y ε v) j * outerChartSpace j
        (fun x ↦ (O.system F ε w p).d x * (O.system F ε w p).w x) (τ, Y) =
        outerDir (F.Y ε v) (fun x ↦ O.d ε x * w x) (τ, Y) :=
      (outerDir_eq_sum _ _ _).symm
    rw [e₁] at h₁
    change outerChartTime (p v) (τ, Y) + _ = 0 at h₁
    rw [hswap, eq_neg_of_add_eq_zero_left h₁]
    field_simp
    ring
  have hstart : φ s₀ = 0 := by
    have h₂ : outerDir (F.Y ε v) g (s₀, Y) = outerDir (F.Y ε v) (fun z ↦ g₀ z.2) (s₀, Y) := by
      have hg₀' : ContDiff ℝ ∞ fun z : OuterChartPoint ↦ g₀ z.2 := hg₀.comp contDiff_snd
      rw [← outerDir_slice hgs (F.Y ε v) (s₀, Y), ← outerDir_slice hg₀' (F.Y ε v) (s₀, Y)]
      have e : (fun y ↦ g ((s₀, Y).1, y)) = fun y ↦ g₀ y := funext fun y ↦ graphPotential_start y
      rw [e]
    change p v (s₀, Y) - outerDir (F.Y ε v) g (s₀, Y) / ε = 0
    rw [h₀, h₂, sub_self]
  have hend : φ t = 0 := by
    rcases ht.eq_or_lt with h | h
    · rw [← h, hstart]
    · obtain ⟨τ, hτ, hs⟩ := exists_hasDerivAt_eq_slope φ _ h
        (fun τ _ ↦ (hφ τ).continuousAt.continuousWithinAt) fun τ _ ↦ hφ τ
      rw [hzero τ hτ, hstart, sub_zero, eq_comm, div_eq_zero_iff] at hs
      exact hs.resolve_right (sub_pos.mpr h).ne'
  exact sub_eq_zero.mp hend

end NLW
