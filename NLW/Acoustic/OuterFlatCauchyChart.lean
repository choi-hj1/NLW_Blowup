module

public import NLW.Acoustic.OuterFlatCauchySystem
public import NLW.Acoustic.OuterFlatCauchyTrig
public import NLW.Acoustic.OuterFlatCauchyCutoff
public import NLW.Acoustic.OuterChartDataProfile

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Functions on the outgoing chart as functions on the flat torus

Lemma B.4(iii), shrinking domains: the slow variables are read in units of the side `L` of a box
about a point `o`, through a smooth periodic map which is affine near the center of the box. Smooth
functions on the chart which are periodic in the angles become smooth periodic functions, and near
the center of the box their derivatives agree up to the factor `flatScale L`.
-/

public section

namespace NLW

open Set
open scoped Topology ContDiff

/-- The chart point of a point of the flat torus. -/
@[expose] noncomputable def flatChart (o : ℝ × ℝ) (L : ℝ) (x : FlatPoint) : InwardTraceParameters :=
  ((o.1 + L * flatSaw x.1.1, o.2 + L * flatSaw x.1.2),
    (2 * Real.pi * x.2.1, 2 * Real.pi * x.2.2))

/-- The point of the flat torus of a chart point. -/
@[expose] noncomputable def flatUnchart (o : ℝ × ℝ) (L : ℝ) (Y : InwardTraceParameters) : FlatPoint :=
  (((Y.1.1 - o.1) / L + 1 / 2, (Y.1.2 - o.2) / L + 1 / 2),
    (Y.2.1 / (2 * Real.pi), Y.2.2 / (2 * Real.pi)))

/-- The part of the torus where the chart map is affine in the slow variables. -/
@[expose] def flatInner : Set FlatPoint := {x | |x.1.1 - 1 / 2| < 1 / 8 ∧ |x.1.2 - 1 / 2| < 1 / 8}

theorem isOpen_flatInner : IsOpen flatInner := by
  have h₁ : IsOpen {x : FlatPoint | |x.1.1 - 1 / 2| < 1 / 8} :=
    isOpen_lt (by fun_prop) continuous_const
  have h₂ : IsOpen {x : FlatPoint | |x.1.2 - 1 / 2| < 1 / 8} :=
    isOpen_lt (by fun_prop) continuous_const
  exact h₁.inter h₂

/-- The length of the image of a coordinate direction. -/
@[expose] def flatScale (L : ℝ) : BootLetter → ℝ
  | Sum.inl _ => 1
  | Sum.inr _ => L

variable {o : ℝ × ℝ} {L : ℝ}

theorem flatChart_inner {x : FlatPoint} (hx : x ∈ flatInner) :
    flatChart o L x = ((o.1 + L * (x.1.1 - 1 / 2), o.2 + L * (x.1.2 - 1 / 2)),
      (2 * Real.pi * x.2.1, 2 * Real.pi * x.2.2)) := by
  unfold flatChart
  rw [flatSaw_eq hx.1.le, flatSaw_eq hx.2.le]

theorem flatChart_unchart (hL : L ≠ 0) {Y : InwardTraceParameters}
    (hY : flatUnchart o L Y ∈ flatInner) : flatChart o L (flatUnchart o L Y) = Y := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  rw [flatChart_inner hY]
  unfold flatUnchart
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change o.1 + L * ((Y.1.1 - o.1) / L + 1 / 2 - 1 / 2) = Y.1.1
    field_simp
    ring
  · change o.2 + L * ((Y.1.2 - o.2) / L + 1 / 2 - 1 / 2) = Y.1.2
    field_simp
    ring
  · exact mul_div_cancel₀ _ hpi
  · exact mul_div_cancel₀ _ hpi

theorem contDiff_flatChart (o : ℝ × ℝ) (L : ℝ) : ContDiff ℝ ∞ (flatChart o L) := by
  have h₁ : ContDiff ℝ ∞ fun x : FlatPoint ↦ flatSaw x.1.1 := contDiff_flatSaw.comp (by fun_prop)
  have h₂ : ContDiff ℝ ∞ fun x : FlatPoint ↦ flatSaw x.1.2 := contDiff_flatSaw.comp (by fun_prop)
  exact ((contDiff_const.add (contDiff_const.mul h₁)).prodMk
    (contDiff_const.add (contDiff_const.mul h₂))).prodMk (by fun_prop)

theorem contDiff_flatUnchart (o : ℝ × ℝ) (L : ℝ) : ContDiff ℝ ∞ (flatUnchart o L) := by
  unfold flatUnchart
  fun_prop

/-- A function on the chart at a fixed time, read on the flat torus. -/
@[expose] noncomputable def flatPull (o : ℝ × ℝ) (L : ℝ) (f : OuterChartPoint → ℝ) (t : ℝ)
    (x : FlatPoint) : ℝ := f (t, flatChart o L x)

/-- A function on the flat torus, read on the chart. -/
@[expose] noncomputable def flatPush (o : ℝ × ℝ) (L : ℝ) (u : ℝ → FlatPoint → ℝ)
    (z : OuterChartPoint) : ℝ := u z.1 (flatUnchart o L z.2)

theorem contDiff_flatPull {f : OuterChartPoint → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun p : ℝ × FlatPoint ↦ flatPull o L f p.1 p.2 :=
  hf.comp (contDiff_fst.prodMk ((contDiff_flatChart o L).comp contDiff_snd))

theorem flatPull_periodic {f : OuterChartPoint → ℝ} (hp : OuterChartPeriodic f) (t : ℝ)
    (l : BootLetter) (x : FlatPoint) : flatPull o L f t (x + flatDir l) = flatPull o L f t x := by
  unfold flatPull
  rcases l with i | i <;> fin_cases i
  · have e : flatChart o L (x + flatDir (Sum.inl 0)) =
        ((flatChart o L x).1, ((flatChart o L x).2.1 + 2 * Real.pi, (flatChart o L x).2.2)) := by
      simp [flatChart, flatDir, mul_add]
    change f (t, flatChart o L (x + flatDir (Sum.inl 0))) = _
    rw [e]
    exact hp.first t _ _ _
  · have e : flatChart o L (x + flatDir (Sum.inl 1)) =
        ((flatChart o L x).1, ((flatChart o L x).2.1, (flatChart o L x).2.2 + 2 * Real.pi)) := by
      simp [flatChart, flatDir, mul_add]
    change f (t, flatChart o L (x + flatDir (Sum.inl 1))) = _
    rw [e]
    exact hp.second t _ _ _
  · have e : flatChart o L (x + flatDir (Sum.inr 0)) = flatChart o L x := by
      have := periodic_flatSaw x.1.1
      simp [flatChart, flatDir, this]
    change f (t, flatChart o L (x + flatDir (Sum.inr 0))) = _
    rw [e]
  · have e : flatChart o L (x + flatDir (Sum.inr 1)) = flatChart o L x := by
      have := periodic_flatSaw x.1.2
      simp [flatChart, flatDir, this]
    change f (t, flatChart o L (x + flatDir (Sum.inr 1))) = _
    rw [e]

theorem isFlat_pull {f : OuterChartPoint → ℝ} (hf : ContDiff ℝ ∞ f) (hp : OuterChartPeriodic f)
    (t : ℝ) : IsFlat (flatPull o L f t) :=
  ⟨(contDiff_flatPull hf).comp (contDiff_const.prodMk contDiff_id), fun l x ↦
    flatPull_periodic hp t l x⟩

/-- The derivatives of the two readings agree near the center of the box. -/
theorem flatWord_pull {f : OuterChartPoint → ℝ} (hf : ContDiff ℝ ∞ f) (hp : OuterChartPeriodic f)
    (t : ℝ) (l : BootLetter) {x : FlatPoint} (hx : x ∈ flatInner) :
    flatWord [l] (flatPull o L f t) x =
      flatScale L l * outerChartSpace l f (t, flatChart o L x) := by
  refine flatWord_single_eq (isFlat_pull hf hp t) l x ?_
  have hline : HasDerivAt (fun s : ℝ ↦ ((t, flatChart o L (x + s • flatDir l)) : OuterChartPoint))
      (flatScale L l • ((0 : ℝ), outerChartDirection l)) 0 := by
    have hnear : ∀ᶠ s : ℝ in 𝓝 0, x + s • flatDir l ∈ flatInner := by
      have hc : Continuous fun s : ℝ ↦ x + s • flatDir l := by fun_prop
      exact hc.continuousAt.eventually_mem (isOpen_flatInner.mem_nhds (by simpa using hx))
    have haff : HasDerivAt (fun s : ℝ ↦ ((t, flatChart o L x) : OuterChartPoint) +
        s • (flatScale L l • ((0 : ℝ), outerChartDirection l)))
          (flatScale L l • ((0 : ℝ), outerChartDirection l)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (flatScale L l • ((0 : ℝ), outerChartDirection l))).const_add
          ((t, flatChart o L x) : OuterChartPoint)
    refine haff.congr_of_eventuallyEq (hnear.mono fun s hs ↦ ?_)
    change ((t, flatChart o L (x + s • flatDir l)) : OuterChartPoint) = _
    rw [flatChart_inner hs, flatChart_inner hx]
    rcases l with i | i <;> fin_cases i <;>
      simp [flatDir, flatScale, outerChartDirection] <;> ring
  have h₁ := (hf.differentiable (by simp) (t, flatChart o L x)).hasFDerivAt
  have h₂ : HasFDerivAt f (fderiv ℝ f (t, flatChart o L x))
      ((fun s : ℝ ↦ ((t, flatChart o L (x + s • flatDir l)) : OuterChartPoint)) 0) := by
    simpa using h₁
  refine (h₂.comp_hasDerivAt (0 : ℝ) hline).congr_deriv ?_
  rw [map_smul, smul_eq_mul]
  rfl

end NLW
