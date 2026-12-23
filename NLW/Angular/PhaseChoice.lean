module

public import NLW.Angular.Triples
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Phase offsets for angular sum triples

The two input families have phase offset zero. The sum family has phase offset `π / 2`.
-/

public section

namespace NLW

/-- The phase offset on the angular families A, B, and C. -/
@[expose] noncomputable def angularOffset (N : ℕ) : AngularIndex N → ℝ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr _) => Real.pi / 2

/-- The phase offset on family A is zero. -/
@[simp] theorem angular_offset_inl (N : ℕ) (i : Fin N) :
    angularOffset N (.inl i) = 0 := rfl

/-- The phase offset on family B is zero. -/
@[simp] theorem angular_offset_inr_inl (N : ℕ) (j : Fin N) :
    angularOffset N (.inr (.inl j)) = 0 := rfl

/-- The phase offset on family C is `π / 2`. -/
@[simp] theorem angular_offset_inr_inr (N : ℕ) (k : Fin (2 * N - 1)) :
    angularOffset N (.inr (.inr k)) = Real.pi / 2 := rfl

/-- In a sum triple both summands have offset zero and the sum has offset `π / 2`. -/
theorem angular_offsets_of_label_add_eq {N : ℕ} (hN : 1 ≤ N) {i j k : AngularIndex N}
    (h : angularLabel N i + angularLabel N j = angularLabel N k) :
    angularOffset N i = 0 ∧ angularOffset N j = 0 ∧ angularOffset N k = Real.pi / 2 := by
  obtain ⟨a, b, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl⟩ := (angular_label_add_eq_iff hN i j k).1 h
  all_goals exact ⟨rfl, rfl, rfl⟩

/-- The output label of a sum triple cannot be added to either input to yield the other. -/
theorem angular_label_add_ne_of_add_eq {N : ℕ} (hN : 1 ≤ N) {i j k : AngularIndex N}
    (h : angularLabel N i + angularLabel N j = angularLabel N k) :
    (angularLabel N i + angularLabel N k ≠ angularLabel N j) ∧
      (angularLabel N j + angularLabel N k ≠ angularLabel N i) := by
  have hi := angular_label_snd_pos hN i
  have hj := angular_label_snd_pos hN j
  have hsum : (angularLabel N i).2 + (angularLabel N j).2 = (angularLabel N k).2 :=
    congrArg Prod.snd h
  constructor
  · intro heq
    have hy : (angularLabel N i).2 + (angularLabel N k).2 = (angularLabel N j).2 :=
      congrArg Prod.snd heq
    omega
  · intro heq
    have hy : (angularLabel N j).2 + (angularLabel N k).2 = (angularLabel N i).2 :=
      congrArg Prod.snd heq
    omega

end NLW
