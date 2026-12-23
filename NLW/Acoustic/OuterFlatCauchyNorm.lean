module

public import NLW.Acoustic.OuterFlatCauchyBasic

import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The square integral norm on the period cell

Appendix B.2: the norm in `L²` of a period cell, the Cauchy-Schwarz inequality and the triangle
inequality for continuous functions.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped Topology ContDiff

/-- The norm in `L²` of the period cell. -/
@[expose] noncomputable def flatNorm (f : FlatPoint → ℝ) : ℝ := √(∫ x, f x ^ 2 ∂flatMeasure)

variable {f g : FlatPoint → ℝ} {M : ℝ}

theorem flatNorm_nonneg (f : FlatPoint → ℝ) : 0 ≤ flatNorm f := Real.sqrt_nonneg _

theorem sq_flatNorm (f : FlatPoint → ℝ) : flatNorm f ^ 2 = ∫ x, f x ^ 2 ∂flatMeasure :=
  Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

/-- The Cauchy-Schwarz inequality. -/
theorem abs_integral_mul_le_flatNorm (hf : Continuous f) (hg : Continuous g) :
    |∫ x, f x * g x ∂flatMeasure| ≤ flatNorm f * flatNorm g := by
  have h (t : ℝ) : 0 ≤ (∫ x, f x ^ 2 ∂flatMeasure) * (t * t) +
      2 * (∫ x, f x * g x ∂flatMeasure) * t + ∫ x, g x ^ 2 ∂flatMeasure := by
    have h₀ : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂flatMeasure := integral_nonneg fun x ↦ sq_nonneg _
    have e : ∫ x, (t * f x + g x) ^ 2 ∂flatMeasure = ∫ x, (t * t * f x ^ 2 +
        (2 * t * (f x * g x) + g x ^ 2)) ∂flatMeasure := by
      congr 1
      funext x
      ring
    have h₁ : ∫ x, (t * t * f x ^ 2 + (2 * t * (f x * g x) + g x ^ 2)) ∂flatMeasure =
        ∫ x, t * t * f x ^ 2 ∂flatMeasure + ∫ x, (2 * t * (f x * g x) + g x ^ 2) ∂flatMeasure :=
      integral_add (integrable_flat (by fun_prop)) (integrable_flat (by fun_prop))
    have h₂ : ∫ x, (2 * t * (f x * g x) + g x ^ 2) ∂flatMeasure =
        ∫ x, 2 * t * (f x * g x) ∂flatMeasure + ∫ x, g x ^ 2 ∂flatMeasure :=
      integral_add (integrable_flat (by fun_prop)) (integrable_flat (by fun_prop))
    rw [e, h₁, h₂, integral_const_mul, integral_const_mul] at h₀
    linarith only [h₀]
  have hd := discrim_le_zero h
  unfold discrim at hd
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (flatNorm_nonneg _) (flatNorm_nonneg _))
  rw [mul_pow, sq_flatNorm, sq_flatNorm]
  linarith only [hd]

theorem flatNorm_add_le (hf : Continuous f) (hg : Continuous g) :
    flatNorm (fun x ↦ f x + g x) ≤ flatNorm f + flatNorm g := by
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (flatNorm_nonneg _) (flatNorm_nonneg _), ?_⟩
  have h₁ : ∫ x, (f x + g x) ^ 2 ∂flatMeasure = ∫ x, (f x ^ 2 +
      (2 * (f x * g x) + g x ^ 2)) ∂flatMeasure := by
    congr 1
    funext x
    ring
  have h₂ : ∫ x, (f x ^ 2 + (2 * (f x * g x) + g x ^ 2)) ∂flatMeasure =
      ∫ x, f x ^ 2 ∂flatMeasure + ∫ x, (2 * (f x * g x) + g x ^ 2) ∂flatMeasure :=
    integral_add (integrable_flat (by fun_prop)) (integrable_flat (by fun_prop))
  have h₃ : ∫ x, (2 * (f x * g x) + g x ^ 2) ∂flatMeasure =
      ∫ x, 2 * (f x * g x) ∂flatMeasure + ∫ x, g x ^ 2 ∂flatMeasure :=
    integral_add (integrable_flat (by fun_prop)) (integrable_flat (by fun_prop))
  rw [h₁, h₂, h₃, integral_const_mul]
  have h₄ := (le_abs_self _).trans (abs_integral_mul_le_flatNorm hf hg)
  have h₅ := sq_flatNorm f
  have h₆ := sq_flatNorm g
  linarith only [h₄, h₅, h₆]

/-- Monotonicity with a constant factor. -/
theorem flatNorm_le_mul (hf : Continuous f) (hg : Continuous g) (hM : 0 ≤ M)
    (h : ∀ x, |f x| ≤ M * |g x|) : flatNorm f ≤ M * flatNorm g := by
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hM (flatNorm_nonneg _), ?_⟩
  rw [mul_pow, sq_flatNorm, ← integral_const_mul]
  refine integral_mono (integrable_flat (hf.pow 2)) (integrable_flat ((hg.pow 2).const_mul _))
    fun x ↦ ?_
  have := pow_le_pow_left₀ (abs_nonneg _) (h x) 2
  rwa [mul_pow, sq_abs, sq_abs] at this

theorem flatNorm_mul_le (hf : Continuous f) (hg : Continuous g) (h : ∀ x, |f x| ≤ M) :
    flatNorm (fun x ↦ f x * g x) ≤ M * flatNorm g :=
  flatNorm_le_mul (hf.mul hg) hg ((abs_nonneg _).trans (h 0)) fun x ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (h x) (abs_nonneg _)

theorem flatNorm_const_mul (c : ℝ) (f : FlatPoint → ℝ) :
    flatNorm (fun x ↦ c * f x) = |c| * flatNorm f := by
  unfold flatNorm
  simp only [mul_pow]
  rw [integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem flatNorm_one : flatNorm (fun _ ↦ 1) = 1 := by
  simp [flatNorm]

theorem flatNorm_le_of_abs_le (hf : Continuous f) (h : ∀ x, |f x| ≤ M) : flatNorm f ≤ M := by
  have h₁ := flatNorm_le_mul (g := fun _ ↦ 1) hf continuous_const ((abs_nonneg _).trans (h 0))
    fun x ↦ (h x).trans_eq (by rw [abs_one, mul_one])
  rwa [flatNorm_one, mul_one] at h₁

theorem integral_abs_le_flatNorm (hf : Continuous f) : ∫ x, |f x| ∂flatMeasure ≤ flatNorm f := by
  have h := (le_abs_self _).trans (abs_integral_mul_le_flatNorm (g := fun _ ↦ 1) hf.abs
    continuous_const)
  rw [flatNorm_one, mul_one] at h
  simp only [mul_one] at h
  refine h.trans_eq ?_
  unfold flatNorm
  simp only [sq_abs]

theorem flatNorm_sum_le {κ : Type*} (s : Finset κ) {F : κ → FlatPoint → ℝ}
    (hF : ∀ k ∈ s, Continuous (F k)) :
    flatNorm (fun x ↦ ∑ k ∈ s, F k x) ≤ ∑ k ∈ s, flatNorm (F k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [flatNorm]
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    have hs := fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    exact (flatNorm_add_le (hF k (Finset.mem_insert_self k s)) (continuous_finsetSum s hs)).trans
      (add_le_add le_rfl (ih hs))

theorem flatNorm_list_sum_le {κ : Type*} (l : List κ) {F : κ → FlatPoint → ℝ}
    (hF : ∀ k ∈ l, Continuous (F k)) (hM : ∀ k ∈ l, flatNorm (F k) ≤ M) :
    Continuous (fun x ↦ (l.map fun k ↦ F k x).sum) ∧
      flatNorm (fun x ↦ (l.map fun k ↦ F k x).sum) ≤ l.length * M := by
  induction l with
  | nil =>
    refine ⟨by simpa using continuous_const, ?_⟩
    simp [flatNorm]
  | cons k l ih =>
    obtain ⟨hc, hle⟩ := ih (fun i hi ↦ hF i (List.mem_cons_of_mem k hi))
      fun i hi ↦ hM i (List.mem_cons_of_mem k hi)
    have hk := hF k List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    refine ⟨hk.add hc, (flatNorm_add_le hk hc).trans ?_⟩
    have := hM k List.mem_cons_self
    push_cast
    linarith only [this, hle]

end NLW
