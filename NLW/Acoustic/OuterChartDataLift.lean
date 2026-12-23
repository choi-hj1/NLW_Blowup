module

public import NLW.Acoustic.BaseFamilyOuterBootGeometry
public import NLW.Acoustic.OuterChartDataWord

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Descent of periodic chart functions

Section 4.4, Domains: the angular profiles are `2π`-periodic functions of two real angles, while the
chart energies live on the product of the phase torus and the slow plane. A periodic function
descends to that product, and its derivatives along the coordinate curves are the descended
directional derivatives.
-/

public section

namespace NLW

open Function Set
open scoped Topology ContDiff

/-- The evolution variable, the two slow variables and two real angles. -/
abbrev OuterChartPoint := ℝ × InwardTraceParameters

variable {β : Type*}

/-- Periodicity with period `2π` in each of the two angles. -/
structure OuterChartPeriodic (f : OuterChartPoint → β) : Prop where
  first : ∀ t y b, Periodic (fun a ↦ f (t, (y, (a, b)))) (2 * Real.pi)
  second : ∀ t y a, Periodic (fun b ↦ f (t, (y, (a, b)))) (2 * Real.pi)

/-- The slow point and representatives of the two angles of a chart point. -/
@[expose] noncomputable def outerChartSection (x : BootPlane) : InwardTraceParameters :=
  (x.2, (2 * Real.pi * (AddCircle.equivIco 1 0 x.1.1 : ℝ),
    2 * Real.pi * (AddCircle.equivIco 1 0 x.1.2 : ℝ)))

/-- The chart point with given slow variables and real angles. -/
@[expose] noncomputable def outerChartCover (Y : InwardTraceParameters) : BootPlane :=
  ((((Y.2.1 / (2 * Real.pi) : ℝ) : UnitAddCircle),
    ((Y.2.2 / (2 * Real.pi) : ℝ) : UnitAddCircle)), Y.1)

/-- The function on the chart defined by a periodic function of the real angles. -/
@[expose] noncomputable def outerChartField (f : OuterChartPoint → β) (t : ℝ)
    (x : BootPlane) : β := f (t, outerChartSection x)

/-- The coordinate directions of the chart in the real angles. The first two
letters differentiate in the angles of period one. -/
@[expose] noncomputable def outerChartDirection : BootLetter → InwardTraceParameters
  | Sum.inl i => (0, (if i = 0 then 2 * Real.pi else 0, if i = 0 then 0 else 2 * Real.pi))
  | Sum.inr i => ((if i = 0 then 1 else 0, if i = 0 then 0 else 1), 0)

/-- The letters `ε² ∂ₛ` and the four coordinate derivatives. -/
@[expose] noncomputable def outerChartLetter (ε : ℝ) : Option BootLetter → OuterChartPoint
  | none => (ε ^ 2, 0)
  | some j => (0, outerChartDirection j)

private theorem two_pi_ne : (2 * Real.pi : ℝ) ≠ 0 :=
  mul_ne_zero two_ne_zero Real.pi_ne_zero

theorem outerChartCover_section (x : BootPlane) : outerChartCover (outerChartSection x) = x := by
  rcases x with ⟨⟨a, b⟩, y⟩
  simp only [outerChartCover, outerChartSection, mul_div_cancel_left₀ _ two_pi_ne, AddCircle.coe_equivIco]

private theorem section_angle (a : ℝ) : ∃ n : ℤ,
    2 * Real.pi * (AddCircle.equivIco 1 0 ((a / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℝ) =
      a + n * (2 * Real.pi) := by
  set b := (AddCircle.equivIco 1 0 ((a / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℝ)
  have hb : ((b - a / (2 * Real.pi) : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_equivIco, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hb
  refine ⟨n, ?_⟩
  rw [zsmul_eq_mul, mul_one] at hn
  rw [hn]
  field_simp [two_pi_ne]
  ring

/-- A periodic function takes the same value at every representative. -/
theorem outerChartField_cover {f : OuterChartPoint → β} (hf : OuterChartPeriodic f) (t : ℝ)
    (Y : InwardTraceParameters) : outerChartField f t (outerChartCover Y) = f (t, Y) := by
  rcases Y with ⟨y, a, b⟩
  obtain ⟨n, hn⟩ := section_angle a
  obtain ⟨m, hm⟩ := section_angle b
  simp only [outerChartField, outerChartSection, outerChartCover, hn, hm]
  exact ((hf.first t y _).int_mul n a).trans ((hf.second t y a).int_mul m b)

theorem outerChartCover_add (Y : InwardTraceParameters) (j : BootLetter) (r : ℝ) :
    outerChartCover (Y + r • outerChartDirection j) = outerChartCover Y + bootCurve j r := by
  have h (a : ℝ) : (a + r * (2 * Real.pi)) / (2 * Real.pi) = a / (2 * Real.pi) + r := by
    field_simp [two_pi_ne]
  rcases Y with ⟨y, a, b⟩
  rcases j with i | i <;> fin_cases i <;>
    simp [outerChartCover, outerChartDirection, bootCurve, h]

private theorem isOpenQuotientMap_outerChartCover :
    IsOpenQuotientMap fun z : OuterChartPoint ↦ (z.1, outerChartCover z.2) := by
  have hc : IsOpenQuotientMap fun a : ℝ ↦ ((a / (2 * Real.pi) : ℝ) : UnitAddCircle) :=
    (QuotientAddGroup.isOpenQuotientMap_mk
      (N := AddSubgroup.zmultiples (1 : ℝ))).comp
      (Homeomorph.mulRight₀ (2 * Real.pi)⁻¹ (inv_ne_zero two_pi_ne)).isOpenQuotientMap
  have h₁ := (hc.prodMap hc).prodMap (IsOpenQuotientMap.id (X := ℝ × ℝ))
  exact (IsOpenQuotientMap.id (X := ℝ)).prodMap
    (h₁.comp (Homeomorph.prodComm (ℝ × ℝ) (ℝ × ℝ)).isOpenQuotientMap)

/-- A continuous periodic function descends to a continuous function. -/
theorem continuous_outerChartField [TopologicalSpace β] {f : OuterChartPoint → β}
    (hf : OuterChartPeriodic f) (hc : Continuous f) :
    Continuous fun z : ℝ × BootPlane ↦ outerChartField f z.1 z.2 := by
  apply isOpenQuotientMap_outerChartCover.isQuotientMap.continuous_iff.mpr
  exact hc.congr fun z ↦ (outerChartField_cover hf z.1 z.2).symm

/-- The evolution derivative of a descended function. -/
theorem hasDerivAt_outerChartField_time {f : OuterChartPoint → ℝ}
    (hf : ContDiff ℝ ∞ f) (t : ℝ) (x : BootPlane) :
    HasDerivAt (outerChartField f · x) (outerChartField (inwardTraceDirectional (1, 0) f) t x) t :=
  ((hf.differentiable (by simp) (t, outerChartSection x)).hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t _))

/-- The derivative of a descended function along a coordinate curve. -/
theorem hasDerivAt_outerChartField_space {f : OuterChartPoint → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : OuterChartPeriodic f)
    (hd : ∀ j, OuterChartPeriodic (inwardTraceDirectional ((0 : ℝ), outerChartDirection j) f))
    (t : ℝ) (j : BootLetter) (s : ℝ) (x : BootPlane) :
    HasDerivAt (fun r ↦ outerChartField f t (x + bootCurve j r))
      (outerChartField (inwardTraceDirectional (0, outerChartDirection j) f) t (x + bootCurve j s)) s := by
  rw [← outerChartCover_section x]
  set Y := outerChartSection x
  have hline : HasDerivAt (fun r : ℝ ↦ (t, Y + r • outerChartDirection j)) (0, outerChartDirection j) s := by
    have h := ((hasDerivAt_id s).smul_const (outerChartDirection j)).const_add Y
    rw [one_smul] at h
    exact (hasDerivAt_const s t).prodMk h
  simp only [← outerChartCover_add, outerChartField_cover hp, outerChartField_cover (hd j)]
  exact ((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s hline

section Periodic

variable {f : OuterChartPoint → ℝ}

theorem outerChartPeriodic_const (c : β) : OuterChartPeriodic fun _ ↦ c :=
  ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- A function of the evolution variable is periodic in the angles. -/
theorem outerChartPeriodic_time (g : ℝ → β) : OuterChartPeriodic fun z ↦ g z.1 :=
  ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- Pointwise operations preserve periodicity. -/
theorem OuterChartPeriodic.map₂ {γ δ : Type*} {f : OuterChartPoint → β}
    {g : OuterChartPoint → γ} (hf : OuterChartPeriodic f) (hg : OuterChartPeriodic g)
    (F : β → γ → δ) : OuterChartPeriodic fun z ↦ F (f z) (g z) :=
  ⟨fun t y b a ↦ congrArg₂ F (hf.first t y b a) (hg.first t y b a),
    fun t y a b ↦ congrArg₂ F (hf.second t y a b) (hg.second t y a b)⟩

/-- Pointwise families of periodic functions are periodic. -/
theorem OuterChartPeriodic.pi {κ : Type*} {γ : κ → Type*}
    {f : ∀ k, OuterChartPoint → γ k} (hf : ∀ k, OuterChartPeriodic (f k)) :
    OuterChartPeriodic fun z k ↦ f k z :=
  ⟨fun t y b a ↦ funext fun k ↦ (hf k).first t y b a,
    fun t y a b ↦ funext fun k ↦ (hf k).second t y a b⟩

/-- Finite sums preserve periodicity. -/
theorem OuterChartPeriodic.sum {κ : Type*} (s : Finset κ)
    {f : κ → OuterChartPoint → ℝ} (hf : ∀ k, OuterChartPeriodic (f k)) :
    OuterChartPeriodic fun z ↦ ∑ k ∈ s, f k z :=
  ⟨fun t y b a ↦ Finset.sum_congr rfl fun k _ ↦ (hf k).first t y b a,
    fun t y a b ↦ Finset.sum_congr rfl fun k _ ↦ (hf k).second t y a b⟩

/-- Sums over lists preserve periodicity. -/
theorem OuterChartPeriodic.list_sum {κ : Type*} (l : List κ)
    {f : κ → OuterChartPoint → ℝ} (hf : ∀ k, OuterChartPeriodic (f k)) :
    OuterChartPeriodic fun z ↦ (l.map fun k ↦ f k z).sum := by
  constructor
  · intro t y b a
    exact congrArg List.sum (List.map_congr_left fun k _ ↦ (hf k).first t y b a)
  · intro t y a b
    exact congrArg List.sum (List.map_congr_left fun k _ ↦ (hf k).second t y a b)

/-- Directional derivatives preserve periodicity. -/
theorem OuterChartPeriodic.directional (hf : OuterChartPeriodic f) (v : OuterChartPoint) :
    OuterChartPeriodic (inwardTraceDirectional v f) := by
  have key (c : OuterChartPoint) (hc : ∀ z, f (z + c) = f z) (z) :
      inwardTraceDirectional v f (z + c) = inwardTraceDirectional v f z := by
    have h := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := z) c
    rw [funext hc] at h
    exact congrArg (fun L : OuterChartPoint →L[ℝ] ℝ ↦ L v) h.symm
  constructor
  · intro t y b a
    have h := key (0, (0, (2 * Real.pi, 0))) (fun z ↦ by
      rcases z with ⟨t, y, a, b⟩
      simpa only [Prod.mk_add_mk, add_zero] using hf.first t y b a) (t, (y, (a, b)))
    simpa only [Prod.mk_add_mk, add_zero] using h
  · intro t y a b
    have h := key (0, (0, (0, 2 * Real.pi))) (fun z ↦ by
      rcases z with ⟨t, y, a, b⟩
      simpa only [Prod.mk_add_mk, add_zero] using hf.second t y a b) (t, (y, (a, b)))
    simpa only [Prod.mk_add_mk, add_zero] using h

/-- Words of chart derivatives preserve periodicity. -/
theorem OuterChartPeriodic.word {α : Type*} (hf : OuterChartPeriodic f)
    (δ : α → OuterChartPoint) (w : List α) : OuterChartPeriodic (outerChartWord δ w f) := by
  induction w with
  | nil => exact hf
  | cons a w ih => exact ih.directional (δ a)

end Periodic

end NLW
