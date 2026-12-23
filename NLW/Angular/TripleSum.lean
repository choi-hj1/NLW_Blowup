module

public import NLW.Angular.Triples
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Finite sums over angular label triples

The sum of two angular labels selects one index from each input family and fixes
the output index. Permuting the summation variables gives the three possible
positions of the output in an ordered triple.
-/

public section

open scoped BigOperators

namespace NLW

/-- An indicator for the third label being the sum of the first two selects the two
input orders for each pair of indices in the input progressions. -/
theorem sum_angular_label_add_eq {N : ℕ} (hN : 1 ≤ N)
    (F : AngularIndex N → AngularIndex N → AngularIndex N → ℝ) :
    (∑ i, ∑ j, ∑ k, if angularLabel N i + angularLabel N j = angularLabel N k
      then F i j k else 0) =
    ∑ a : Fin N, ∑ b : Fin N,
      (F (.inl a) (.inr (.inl b)) (.inr (.inr (angularSumIndex a b))) +
       F (.inr (.inl b)) (.inl a) (.inr (.inr (angularSumIndex a b)))) := by
  let slice (i j : AngularIndex N) : ℝ :=
    ∑ k, if angularLabel N i + angularLabel N j = angularLabel N k then F i j k else 0
  have slice_at (i j k₀ : AngularIndex N)
      (h : angularLabel N i + angularLabel N j = angularLabel N k₀) :
      slice i j = F i j k₀ := by
    have htest (k : AngularIndex N) :
        angularLabel N i + angularLabel N j = angularLabel N k ↔ k₀ = k := by
      rw [h]
      exact (angular_label_injective hN).eq_iff
    dsimp only [slice]
    simp_rw [htest]
    exact Fintype.sum_ite_eq k₀ (F i j)
  have slice_zero (i j : AngularIndex N)
      (h : ¬ ∃ a b : Fin N,
        (i = .inl a ∧ j = .inr (.inl b)) ∨ (i = .inr (.inl b) ∧ j = .inl a)) :
      slice i j = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    apply ite_eq_right
    intro he
    obtain ⟨a, b, hab, _⟩ := (angular_label_add_eq_iff hN i j k).mp he
    exact h ⟨a, b, hab⟩
  have slice_eq (i j : AngularIndex N) : slice i j =
      match i, j with
      | .inl a, .inr (.inl b) =>
        F (.inl a) (.inr (.inl b)) (.inr (.inr (angularSumIndex a b)))
      | .inr (.inl b), .inl a =>
        F (.inr (.inl b)) (.inl a) (.inr (.inr (angularSumIndex a b)))
      | _, _ => 0 := by
    rcases i with a | (b | c) <;> rcases j with a' | (b' | c')
    all_goals
      first
      | exact slice_at _ _ _ (angular_label_inl_add_inr_inl a b')
      | exact slice_at _ _ _ ((add_comm _ _).trans (angular_label_inl_add_inr_inl a' b))
      | exact slice_zero _ _ (by simp)
  change (∑ i : AngularIndex N, ∑ j : AngularIndex N, slice i j) = _
  simp only [Fintype.sum_sum_type, slice_eq, Finset.sum_const_zero, add_zero, zero_add]
  rw [Finset.sum_comm (f := fun b a =>
    F (.inr (.inl b)) (.inl a) (.inr (.inr (angularSumIndex a b))))]
  simp only [Finset.sum_add_distrib]

/-- The sum of the three addition indicators against a common weight evaluates
that weight at all six permutations of each input pair and its output. -/
theorem sum_angular_label_add_eq_permutations {N : ℕ} (hN : 1 ≤ N)
    (F : AngularIndex N → AngularIndex N → AngularIndex N → ℝ) :
    (∑ i, ∑ j, ∑ k,
      ((if angularLabel N i + angularLabel N j = angularLabel N k then F i j k else 0) +
       (if angularLabel N i + angularLabel N k = angularLabel N j then F i j k else 0) +
       (if angularLabel N j + angularLabel N k = angularLabel N i then F i j k else 0))) =
    ∑ a : Fin N, ∑ b : Fin N,
      (let i : AngularIndex N := .inl a
       let j : AngularIndex N := .inr (.inl b)
       let k : AngularIndex N := .inr (.inr (angularSumIndex a b))
       (F i j k + F i k j + F k i j) + (F j i k + F j k i + F k j i)) := by
  have swap_inner :
      (∑ i, ∑ j, ∑ k, if angularLabel N i + angularLabel N j = angularLabel N k
        then F i k j else 0) =
      ∑ i, ∑ j, ∑ k, if angularLabel N i + angularLabel N k = angularLabel N j
        then F i j k else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  have cycle :
      (∑ i, ∑ j, ∑ k, if angularLabel N i + angularLabel N j = angularLabel N k
        then F k i j else 0) =
      ∑ i, ∑ j, ∑ k, if angularLabel N j + angularLabel N k = angularLabel N i
        then F i j k else 0 :=
    Finset.sum_comm_cycle
  calc
    _ = ∑ i, ∑ j, ∑ k,
        ((if angularLabel N i + angularLabel N j = angularLabel N k then F i j k else 0) +
         (if angularLabel N i + angularLabel N j = angularLabel N k then F i k j else 0) +
         (if angularLabel N i + angularLabel N j = angularLabel N k then F k i j else 0)) := by
      simp only [Finset.sum_add_distrib, swap_inner, cycle]
    _ = ∑ i, ∑ j, ∑ k, if angularLabel N i + angularLabel N j = angularLabel N k
        then F i j k + F i k j + F k i j else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : angularLabel N i + angularLabel N j = angularLabel N k
      · simp only [ite_eq_left h]
      · simp only [ite_eq_right h, add_zero]
    _ = _ := sum_angular_label_add_eq hN (fun i j k => F i j k + F i k j + F k i j)

end NLW
