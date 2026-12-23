module

public import NLW.Angular.Directions
public import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Ring.Int.Defs

/-!
# Sum triples of integer angular labels

The second coordinate identifies the two input families and the output family.
The first coordinate then determines the index in the output family.
-/

public section

namespace NLW

/-- The output index obtained by adding an index from each input progression. -/
@[expose] def angularSumIndex {N : ℕ} (i j : Fin N) : Fin (2 * N - 1) :=
  ⟨i.val + j.val, by omega⟩

/-- The output index has value equal to the sum of the two input index values. -/
@[simp] theorem angular_sum_index_val {N : ℕ} (i j : Fin N) :
    (angularSumIndex i j).val = i.val + j.val := rfl

/-- Adding one label from each input family gives the corresponding output label. -/
theorem angular_label_inl_add_inr_inl {N : ℕ} (i j : Fin N) :
    angularLabel N (.inl i) + angularLabel N (.inr (.inl j)) =
      angularLabel N (.inr (.inr (angularSumIndex i j))) := by
  rw [angular_label_inl, angular_label_inr_inl, angular_label_inr_inr]
  apply Prod.ext
  · change 10 * (N : ℤ) + (i.val : ℤ) + (j.val : ℤ) =
      10 * (N : ℤ) + ((angularSumIndex i j).val : ℤ)
    rw [angular_sum_index_val]
    omega
  · change 10 * (N : ℤ) + 3 * (10 * (N : ℤ)) = 4 * (10 * (N : ℤ))
    omega

/-- A sum triple consists of one input from each of the first two families,
in either order, with its output in the third family. -/
theorem angular_label_add_eq_iff {N : ℕ} (hN : 1 ≤ N) (u v w : AngularIndex N) :
    angularLabel N u + angularLabel N v = angularLabel N w ↔
      ∃ i j : Fin N,
        ((u = .inl i ∧ v = .inr (.inl j)) ∨ (u = .inr (.inl j) ∧ v = .inl i)) ∧
          w = .inr (.inr (angularSumIndex i j)) := by
  constructor
  · intro h
    have hy : (angularLabel N u).2 + (angularLabel N v).2 = (angularLabel N w).2 :=
      congrArg Prod.snd h
    rcases u with i | (i | i) <;> rcases v with j | (j | j) <;>
      rcases w with k | (k | k) <;>
      simp only [angular_label_inl, angular_label_inr_inl, angular_label_inr_inr] at hy <;>
      try omega
    · refine ⟨i, j, Or.inl ⟨rfl, rfl⟩, angular_label_injective hN ?_⟩
      exact h.symm.trans (angular_label_inl_add_inr_inl i j)
    · refine ⟨j, i, Or.inr ⟨rfl, rfl⟩, angular_label_injective hN ?_⟩
      rw [← angular_label_inl_add_inr_inl j i, add_comm]
      exact h.symm
  · rintro ⟨i, j, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl⟩
    · exact angular_label_inl_add_inr_inl i j
    · rw [add_comm]
      exact angular_label_inl_add_inr_inl i j

/-- The sum of three angular labels has positive second coordinate and is nonzero. -/
theorem angular_label_add_add_ne_zero {N : ℕ} (hN : 1 ≤ N) (u v w : AngularIndex N) :
    angularLabel N u + angularLabel N v + angularLabel N w ≠ 0 := by
  intro h
  have hy : (angularLabel N u).2 + (angularLabel N v).2 + (angularLabel N w).2 = 0 :=
    congrArg Prod.snd h
  exact (add_pos (add_pos (angular_label_snd_pos hN u) (angular_label_snd_pos hN v))
    (angular_label_snd_pos hN w)).ne' hy

/-- Every output index is the sum of two input indices. -/
theorem exists_angular_sum_index_eq {N : ℕ} (k : Fin (2 * N - 1)) :
    ∃ i j : Fin N, angularSumIndex i j = k := by
  have hk := k.isLt
  by_cases h : k.val < N
  · refine ⟨⟨k.val, h⟩, ⟨0, by omega⟩, Fin.ext ?_⟩
    rw [angular_sum_index_val, Nat.add_zero]
  · refine ⟨⟨N - 1, by omega⟩, ⟨k.val - (N - 1), by omega⟩, Fin.ext ?_⟩
    rw [angular_sum_index_val]
    change N - 1 + (k.val - (N - 1)) = k.val
    omega

end NLW
