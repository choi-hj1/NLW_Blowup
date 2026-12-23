module

public import NLW.Acoustic.OuterChartDataWord
public import NLW.Acoustic.BaseFamilyOuterBootGeometry
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smooth functions on the flat four-dimensional torus

Appendix B.2: smooth functions on the space of two slow variables and two angles with period one in
each variable, their coordinate derivatives, the integral over one period cell and integration by
parts.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped Topology ContDiff

/-- Two slow variables and two angles. -/
abbrev FlatPoint := (ℝ × ℝ) × (ℝ × ℝ)

/-- The coordinate directions. -/
@[expose] def flatDir : BootLetter → FlatPoint
  | Sum.inl i => (0, (if i = 0 then 1 else 0, if i = 0 then 0 else 1))
  | Sum.inr i => ((if i = 0 then 1 else 0, if i = 0 then 0 else 1), 0)

/-- A word of coordinate derivatives. -/
@[expose] noncomputable def flatWord (w : List BootLetter) (f : FlatPoint → ℝ) : FlatPoint → ℝ :=
  outerChartWord flatDir w f

/-- Smooth functions with period one in each variable. -/
structure IsFlat (f : FlatPoint → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  periodic : ∀ l x, f (x + flatDir l) = f x

namespace IsFlat

variable {f g : FlatPoint → ℝ}

theorem continuous (hf : IsFlat f) : Continuous f := hf.smooth.continuous

theorem const (c : ℝ) : IsFlat fun _ ↦ c := ⟨contDiff_const, fun _ _ ↦ rfl⟩

theorem add (hf : IsFlat f) (hg : IsFlat g) : IsFlat fun x ↦ f x + g x :=
  ⟨hf.smooth.add hg.smooth, fun l x ↦ by rw [hf.periodic, hg.periodic]⟩

theorem sub (hf : IsFlat f) (hg : IsFlat g) : IsFlat fun x ↦ f x - g x :=
  ⟨hf.smooth.sub hg.smooth, fun l x ↦ by rw [hf.periodic, hg.periodic]⟩

theorem mul (hf : IsFlat f) (hg : IsFlat g) : IsFlat fun x ↦ f x * g x :=
  ⟨hf.smooth.mul hg.smooth, fun l x ↦ by rw [hf.periodic, hg.periodic]⟩

theorem const_mul (c : ℝ) (hf : IsFlat f) : IsFlat fun x ↦ c * f x := (const c).mul hf

theorem sum {κ : Type*} (s : Finset κ) {F : κ → FlatPoint → ℝ} (hF : ∀ k, IsFlat (F k)) :
    IsFlat fun x ↦ ∑ k ∈ s, F k x :=
  ⟨ContDiff.sum fun k _ ↦ (hF k).smooth, fun l x ↦
    Finset.sum_congr rfl fun k _ ↦ (hF k).periodic l x⟩

theorem directional (hf : IsFlat f) (v : FlatPoint) : IsFlat (inwardTraceDirectional v f) := by
  refine ⟨contDiff_inwardTraceDirectional hf.smooth v, fun l x ↦ ?_⟩
  have h : (fun x ↦ f (x + flatDir l)) = f := funext (hf.periodic l)
  have h₁ := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := x) (flatDir l)
  rw [h] at h₁
  exact congrArg (fun L : FlatPoint →L[ℝ] ℝ ↦ L v) h₁.symm

theorem word (hf : IsFlat f) (w : List BootLetter) : IsFlat (flatWord w f) := by
  induction w with
  | nil => exact hf
  | cons l w ih => exact ih.directional _

end IsFlat

variable {f g : FlatPoint → ℝ}

@[simp] theorem flatWord_nil (f : FlatPoint → ℝ) : flatWord [] f = f := rfl

theorem flatWord_cons (l : BootLetter) (w : List BootLetter) (f : FlatPoint → ℝ) :
    flatWord (l :: w) f = flatWord [l] (flatWord w f) := rfl

theorem flatWord_append (u v : List BootLetter) (f : FlatPoint → ℝ) :
    flatWord (u ++ v) f = flatWord u (flatWord v f) := outerChartWord_append u v f

theorem flatWord_perm (hf : IsFlat f) {u v : List BootLetter} (h : u.Perm v) :
    flatWord u f = flatWord v f := outerChartWord_perm hf.smooth h

theorem flatWord_comm (hf : IsFlat f) (u v : List BootLetter) :
    flatWord u (flatWord v f) = flatWord v (flatWord u f) := by
  rw [← flatWord_append, ← flatWord_append]
  exact flatWord_perm hf List.perm_append_comm

theorem flatWord_add (hf : IsFlat f) (hg : IsFlat g) (w : List BootLetter) :
    flatWord w (fun x ↦ f x + g x) = fun x ↦ flatWord w f x + flatWord w g x :=
  outerChartWord_add hf.smooth hg.smooth w

theorem flatWord_const_mul (c : ℝ) (hf : IsFlat f) (w : List BootLetter) :
    flatWord w (fun x ↦ c * f x) = fun x ↦ c * flatWord w f x :=
  outerChartWord_const_mul c hf.smooth w

theorem flatWord_sub (hf : IsFlat f) (hg : IsFlat g) (w : List BootLetter) :
    flatWord w (fun x ↦ f x - g x) = fun x ↦ flatWord w f x - flatWord w g x := by
  have e : (fun x ↦ f x - g x) = fun x ↦ f x + (-1) * g x := by
    funext x
    ring
  rw [e, flatWord_add hf (hg.const_mul _), flatWord_const_mul _ hg]
  funext x
  ring

theorem flatWord_sum {κ : Type*} (s : Finset κ) {F : κ → FlatPoint → ℝ} (hF : ∀ k, IsFlat (F k))
    (w : List BootLetter) :
    flatWord w (fun x ↦ ∑ k ∈ s, F k x) = fun x ↦ ∑ k ∈ s, flatWord w (F k) x :=
  outerChartWord_sum s (fun k ↦ (hF k).smooth) w

/-- The product rule, with the undifferentiated first factor separated. -/
theorem flatWord_mul (hf : IsFlat f) (hg : IsFlat g) (w : List BootLetter) :
    flatWord w (fun x ↦ f x * g x) = fun x ↦ f x * flatWord w g x +
      ((outerChartSplits w).map fun q ↦ flatWord q.1 f x * flatWord q.2 g x).sum :=
  outerChartWord_mul hf.smooth hg.smooth w

/-- The derivative along a coordinate line. -/
theorem hasDerivAt_flatWord (hf : IsFlat f) (l : BootLetter) (x : FlatPoint) (s : ℝ) :
    HasDerivAt (fun s ↦ f (x + s • flatDir l)) (flatWord [l] f (x + s • flatDir l)) s := by
  have h₁ := (hf.smooth.differentiable (by simp) (x + s • flatDir l)).hasFDerivAt
  have h₂ : HasDerivAt (fun s : ℝ ↦ x + s • flatDir l) (flatDir l) s := by
    simpa using ((hasDerivAt_id s).smul_const (flatDir l)).const_add x
  exact h₁.comp_hasDerivAt s h₂

/-- One period cell. -/
@[expose] def flatCube : Set FlatPoint :=
  (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)

theorem isCompact_flatCube : IsCompact flatCube :=
  (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)

/-- Lebesgue measure on the unit interval. -/
@[expose] noncomputable def flatUnit : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance instIsProbabilityMeasureFlatUnitOuterFlatCauchyBasic : IsProbabilityMeasure flatUnit :=
  ⟨by simp [flatUnit]⟩

/-- Lebesgue measure on the period cell. -/
@[expose] noncomputable def flatMeasure : Measure FlatPoint := volume.restrict flatCube

theorem flatMeasure_eq :
    flatMeasure = (flatUnit.prod flatUnit).prod (flatUnit.prod flatUnit) := by
  unfold flatMeasure flatCube flatUnit
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.volume_eq_prod,
    ← Measure.prod_restrict]

instance instIsProbabilityMeasureFlatMeasureOuterFlatCauchyBasic :
    IsProbabilityMeasure flatMeasure := by
  rw [flatMeasure_eq]
  infer_instance

theorem integrable_flat {h : FlatPoint → ℝ} (hh : Continuous h) : Integrable h flatMeasure :=
  hh.continuousOn.integrableOn_compact isCompact_flatCube

private theorem integral_deriv_unit {φ φ' : ℝ → ℝ} (h : ∀ s, HasDerivAt φ (φ' s) s)
    (hc : Continuous φ') (hp : φ 1 = φ 0) : ∫ s, φ' s ∂flatUnit = 0 := by
  unfold flatUnit
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ h s) (hc.intervalIntegrable _ _), hp,
    sub_self]

private theorem integrable_square {h : ℝ × ℝ → ℝ} (hh : Continuous h) :
    Integrable h (flatUnit.prod flatUnit) := by
  have e : flatUnit.prod flatUnit = volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    unfold flatUnit
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  rw [e]
  exact hh.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private theorem integral_square_zero {h : ℝ × ℝ → ℝ} (hh : Continuous h)
    (h₀ : (∀ b, ∫ a, h (a, b) ∂flatUnit = 0) ∨ ∀ a, ∫ b, h (a, b) ∂flatUnit = 0) :
    ∫ p, h p ∂(flatUnit.prod flatUnit) = 0 := by
  rcases h₀ with h₀ | h₀
  · rw [integral_prod_symm _ (integrable_square hh)]
    simp only [h₀, integral_zero]
  · rw [integral_prod _ (integrable_square hh)]
    simp only [h₀, integral_zero]

/-- The integral of a derivative over a period cell vanishes. -/
theorem integral_flatWord_single (hf : IsFlat f) (l : BootLetter) :
    ∫ x, flatWord [l] f x ∂flatMeasure = 0 := by
  have hc : Continuous (flatWord [l] f) := (hf.word [l]).continuous
  have hi := integrable_flat hc
  -- The integral along one line.
  have line (x : FlatPoint) : ∫ s, flatWord [l] f (x + s • flatDir l) ∂flatUnit = 0 := by
    refine integral_deriv_unit (fun s ↦ hasDerivAt_flatWord hf l x s) (hc.comp (by fun_prop)) ?_
    simp only [one_smul, zero_smul, add_zero]
    exact hf.periodic l x
  rw [flatMeasure_eq] at hi ⊢
  rcases l with i | i
  · rw [integral_prod _ hi]
    have h₀ (p : ℝ × ℝ) : ∫ r, flatWord [Sum.inl i] f (p, r) ∂(flatUnit.prod flatUnit) = 0 := by
      refine integral_square_zero (hc.comp (by fun_prop)) ?_
      fin_cases i
      · exact Or.inl fun b ↦ by simpa [flatDir] using line (p, (0, b))
      · exact Or.inr fun a ↦ by simpa [flatDir] using line (p, (a, 0))
    simp only [h₀, integral_zero]
  · rw [integral_prod_symm _ hi]
    have h₀ (r : ℝ × ℝ) : ∫ p, flatWord [Sum.inr i] f (p, r) ∂(flatUnit.prod flatUnit) = 0 := by
      refine integral_square_zero (hc.comp (by fun_prop)) ?_
      fin_cases i
      · exact Or.inl fun b ↦ by simpa [flatDir] using line ((0, b), r)
      · exact Or.inr fun a ↦ by simpa [flatDir] using line ((a, 0), r)
    simp only [h₀, integral_zero]

/-- Integration by parts for one derivative. -/
theorem integral_flatWord_single_mul (hf : IsFlat f) (hg : IsFlat g) (l : BootLetter) :
    ∫ x, flatWord [l] f x * g x ∂flatMeasure = -∫ x, f x * flatWord [l] g x ∂flatMeasure := by
  have h := integral_flatWord_single (hf.mul hg) l
  have e : flatWord [l] (fun x ↦ f x * g x) =
      fun x ↦ f x * flatWord [l] g x + flatWord [l] f x * g x := by
    rw [flatWord_mul hf hg]
    funext x
    simp [outerChartSplits]
  have h₂ : ∫ x, (f x * flatWord [l] g x + flatWord [l] f x * g x) ∂flatMeasure =
      ∫ x, f x * flatWord [l] g x ∂flatMeasure + ∫ x, flatWord [l] f x * g x ∂flatMeasure :=
    integral_add (integrable_flat (hf.continuous.mul (hg.word _).continuous))
      (integrable_flat ((hf.word _).continuous.mul hg.continuous))
  rw [e] at h
  linarith only [h, h₂]

/-- Integration by parts for a word. -/
theorem integral_flatWord_mul (hf : IsFlat f) (hg : IsFlat g) (w : List BootLetter) :
    ∫ x, flatWord w f x * g x ∂flatMeasure =
      (-1) ^ w.length * ∫ x, f x * flatWord w g x ∂flatMeasure := by
  induction w generalizing g with
  | nil => simp
  | cons l w ih =>
    rw [flatWord_cons, integral_flatWord_single_mul (hf.word w) hg, ih (hg.word [l]),
      flatWord_comm hg w [l], ← flatWord_cons, List.length_cons, pow_succ]
    ring

end NLW
