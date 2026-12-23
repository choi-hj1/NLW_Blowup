module

public import NLW.Acoustic.OuterFlatCauchySystem
public import NLW.Acoustic.OuterFlatCauchyIntegral
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Trigonometric polynomials on the flat torus

Appendix B.2: the spaces of trigonometric polynomials of bounded degree are finite dimensional and
invariant under the derivatives. They replace the symmetric averages in the construction of
approximate solutions.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped Topology ContDiff

/-- The coordinate belonging to a letter. -/
@[expose] def flatCoord (l : BootLetter) (x : FlatPoint) : ℝ :=
  match l with
  | Sum.inl i => if i = 0 then x.2.1 else x.2.2
  | Sum.inr i => if i = 0 then x.1.1 else x.1.2

theorem flatCoord_add (l : BootLetter) (x y : FlatPoint) :
    flatCoord l (x + y) = flatCoord l x + flatCoord l y := by
  rcases l with i | i <;> fin_cases i <;> simp [flatCoord]

theorem flatCoord_smul (l : BootLetter) (r : ℝ) (x : FlatPoint) :
    flatCoord l (r • x) = r * flatCoord l x := by
  rcases l with i | i <;> fin_cases i <;> simp [flatCoord]

theorem flatCoord_dir (l m : BootLetter) : flatCoord l (flatDir m) = if l = m then 1 else 0 := by
  rcases l with i | i <;> rcases m with k | k <;> fin_cases i <;> fin_cases k <;>
    simp [flatCoord, flatDir]

theorem contDiff_flatCoord (l : BootLetter) : ContDiff ℝ ∞ (flatCoord l) := by
  rcases l with i | i <;> fin_cases i <;> (unfold flatCoord; simp; fun_prop)

/-- The two trigonometric functions of one coordinate. -/
@[expose] noncomputable def flatCos (l : BootLetter) (x : FlatPoint) : ℝ :=
  Real.cos (2 * Real.pi * flatCoord l x)

@[expose] noncomputable def flatSin (l : BootLetter) (x : FlatPoint) : ℝ :=
  Real.sin (2 * Real.pi * flatCoord l x)

private theorem angle_dir (l m : BootLetter) (x : FlatPoint) :
    2 * Real.pi * flatCoord l (x + flatDir m) = 2 * Real.pi * flatCoord l x ∨
      2 * Real.pi * flatCoord l (x + flatDir m) = 2 * Real.pi * flatCoord l x + 2 * Real.pi := by
  rw [flatCoord_add, flatCoord_dir]
  split_ifs
  · exact Or.inr (by ring)
  · exact Or.inl (by ring)

theorem isFlat_cos (l : BootLetter) : IsFlat (flatCos l) :=
  ⟨Real.contDiff_cos.comp (contDiff_const.mul (contDiff_flatCoord l)), fun m x ↦ by
    unfold flatCos
    rcases angle_dir l m x with h | h <;> rw [h]
    exact Real.cos_add_two_pi _⟩

theorem isFlat_sin (l : BootLetter) : IsFlat (flatSin l) :=
  ⟨Real.contDiff_sin.comp (contDiff_const.mul (contDiff_flatCoord l)), fun m x ↦ by
    unfold flatSin
    rcases angle_dir l m x with h | h <;> rw [h]
    exact Real.sin_add_two_pi _⟩

/-- A coordinate derivative is computed along one line. -/
theorem flatWord_single_eq {f : FlatPoint → ℝ} (hf : IsFlat f) (l : BootLetter) (x : FlatPoint)
    {d : ℝ} (h : HasDerivAt (fun s : ℝ ↦ f (x + s • flatDir l)) d 0) : flatWord [l] f x = d := by
  have h₁ := hasDerivAt_flatWord hf l x 0
  rw [zero_smul, add_zero] at h₁
  exact h₁.unique h

private theorem hasDerivAt_angle (l m : BootLetter) (x : FlatPoint) :
    HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * flatCoord l (x + s • flatDir m))
      (if l = m then 2 * Real.pi else 0) 0 := by
  simp only [flatCoord_add, flatCoord_smul, flatCoord_dir]
  have h := (((hasDerivAt_id (0 : ℝ)).mul_const (if l = m then (1 : ℝ) else 0)).const_add
    (flatCoord l x)).const_mul (2 * Real.pi)
  refine h.congr_deriv ?_
  split_ifs <;> simp

theorem flatWord_cos (l m : BootLetter) :
    flatWord [m] (flatCos l) = fun x ↦ (if l = m then -(2 * Real.pi) else 0) * flatSin l x := by
  funext x
  refine flatWord_single_eq (isFlat_cos l) m x ((hasDerivAt_angle l m x).cos.congr_deriv ?_)
  rw [zero_smul, add_zero]
  unfold flatSin
  split_ifs <;> ring

theorem flatWord_sin (l m : BootLetter) :
    flatWord [m] (flatSin l) = fun x ↦ (if l = m then 2 * Real.pi else 0) * flatCos l x := by
  funext x
  refine flatWord_single_eq (isFlat_sin l) m x ((hasDerivAt_angle l m x).sin.congr_deriv ?_)
  rw [zero_smul, add_zero]
  unfold flatCos
  ring

/-- Trigonometric polynomials of degree at most one. -/
@[expose] noncomputable def flatGen : Submodule ℝ (FlatPoint → ℝ) :=
  Submodule.span ℝ (insert 1 (range flatCos ∪ range flatSin))

theorem one_mem_flatGen : (1 : FlatPoint → ℝ) ∈ flatGen := Submodule.subset_span (mem_insert _ _)

theorem flatCos_mem (l : BootLetter) : flatCos l ∈ flatGen :=
  Submodule.subset_span (mem_insert_of_mem _ (Or.inl ⟨l, rfl⟩))

theorem flatSin_mem (l : BootLetter) : flatSin l ∈ flatGen :=
  Submodule.subset_span (mem_insert_of_mem _ (Or.inr ⟨l, rfl⟩))

private theorem word_add_mem {V : Submodule ℝ (FlatPoint → ℝ)} {f g : FlatPoint → ℝ}
    (hf : IsFlat f ∧ ∀ l, flatWord [l] f ∈ V) (hg : IsFlat g ∧ ∀ l, flatWord [l] g ∈ V) :
    IsFlat (f + g) ∧ ∀ l, flatWord [l] (f + g) ∈ V :=
  ⟨hf.1.add hg.1, fun l ↦ by
    have h : flatWord [l] (f + g) = flatWord [l] f + flatWord [l] g := flatWord_add hf.1 hg.1 [l]
    rw [h]
    exact V.add_mem (hf.2 l) (hg.2 l)⟩

private theorem word_smul_mem {V : Submodule ℝ (FlatPoint → ℝ)} {f : FlatPoint → ℝ} (r : ℝ)
    (hf : IsFlat f ∧ ∀ l, flatWord [l] f ∈ V) :
    IsFlat (r • f) ∧ ∀ l, flatWord [l] (r • f) ∈ V :=
  ⟨hf.1.const_mul r, fun l ↦ by
    have h : flatWord [l] (r • f) = r • flatWord [l] f := flatWord_const_mul r hf.1 [l]
    rw [h]
    exact V.smul_mem r (hf.2 l)⟩

private theorem word_const (r : ℝ) (l : BootLetter) :
    flatWord [l] (fun _ ↦ r) = (0 : FlatPoint → ℝ) :=
  outerChartWord_const r (by simp)

private theorem gen_trial (f : FlatPoint → ℝ) (hf : f ∈ flatGen) :
    IsFlat f ∧ ∀ l, flatWord [l] f ∈ flatGen := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rcases hf with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine ⟨IsFlat.const 1, fun l ↦ ?_⟩
      have h : flatWord [l] (1 : FlatPoint → ℝ) = 0 := word_const 1 l
      rw [h]
      exact Submodule.zero_mem _
    · refine ⟨isFlat_cos m, fun l ↦ ?_⟩
      rw [flatWord_cos]
      exact flatGen.smul_mem _ (flatSin_mem m)
    · refine ⟨isFlat_sin m, fun l ↦ ?_⟩
      rw [flatWord_sin]
      exact flatGen.smul_mem _ (flatCos_mem m)
  | zero =>
    refine ⟨IsFlat.const 0, fun l ↦ ?_⟩
    have h : flatWord [l] (0 : FlatPoint → ℝ) = 0 := word_const 0 l
    rw [h]
    exact Submodule.zero_mem _
  | add f g _ _ hf hg => exact word_add_mem hf hg
  | smul r f _ hf => exact word_smul_mem r hf

/-- Trigonometric polynomials of degree at most `n`. -/
@[expose] noncomputable def flatTrig (n : ℕ) : Submodule ℝ (FlatPoint → ℝ) := flatGen ^ n

theorem isFlatTrial_trig (n : ℕ) : IsFlatTrial (flatTrig n) := by
  have main : ∀ f ∈ flatTrig n, IsFlat f ∧ ∀ l, flatWord [l] f ∈ flatTrig n := by
    unfold flatTrig
    induction n with
    | zero =>
      intro f hf
      rw [pow_zero, Submodule.mem_one] at hf
      obtain ⟨r, rfl⟩ := hf
      refine ⟨IsFlat.const r, fun l ↦ ?_⟩
      have h : flatWord [l] (algebraMap ℝ (FlatPoint → ℝ) r) = 0 := word_const r l
      rw [h]
      exact Submodule.zero_mem _
    | succ n ih =>
      intro f hf
      rw [pow_succ] at hf ⊢
      induction hf using Submodule.mul_induction_on' with
      | mem_mul_mem f hf g hg =>
        have h₁ := ih f hf
        have h₂ := gen_trial g hg
        refine ⟨h₁.1.mul h₂.1, fun l ↦ ?_⟩
        have h : flatWord [l] (f * g) = f * flatWord [l] g + flatWord [l] f * g := by
          have := flatWord_mul h₁.1 h₂.1 [l]
          refine this.trans ?_
          funext x
          simp [outerChartSplits]
        rw [h]
        exact Submodule.add_mem _ (Submodule.mul_mem_mul hf (h₂.2 l))
          (Submodule.mul_mem_mul (h₁.2 l) hg)
      | add f _ g _ hf hg => exact word_add_mem hf hg
  exact ⟨fun f hf ↦ (main f hf).1, fun f hf ↦ (main f hf).2⟩

theorem finite_flatTrig (n : ℕ) : Module.Finite ℝ (flatTrig n) := by
  refine Module.Finite.iff_fg.mpr (Submodule.FG.pow (Submodule.fg_span ?_) n)
  exact ((finite_range flatCos).union (finite_range flatSin)).insert 1

theorem flatTrig_mono {m n : ℕ} (h : m ≤ n) : flatTrig m ≤ flatTrig n := by
  unfold flatTrig
  exact pow_le_pow_right₀ (Submodule.one_le.mpr one_mem_flatGen) h

end NLW
