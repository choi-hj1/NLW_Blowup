module

public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Ring.Int.Defs

/-!
# Integer labels for the angular progressions

The two input progressions have `N` labels each. Their sum progression has
`2 * N - 1` labels. The common scale `10 * N` separates the slopes of the three
families.
-/

public section

namespace NLW

/-- Indices for the two input progressions and the sum progression, in that order. -/
abbrev AngularIndex (N : ℕ) := Fin N ⊕ (Fin N ⊕ Fin (2 * N - 1))

/-- Integer labels for the three angular progressions, with common scale `10 * N`. -/
@[expose] def angularLabel (N : ℕ) : AngularIndex N → ℤ × ℤ :=
  let P : ℤ := 10 * (N : ℤ)
  fun
  | .inl i => (P + (i.val : ℤ), P)
  | .inr (.inl j) => ((j.val : ℤ), 3 * P)
  | .inr (.inr k) => (P + (k.val : ℤ), 4 * P)

/-- The label of an index in the first input progression. -/
@[simp] theorem angular_label_inl (N : ℕ) (i : Fin N) :
    angularLabel N (.inl i) = (10 * (N : ℤ) + (i.val : ℤ), 10 * (N : ℤ)) := rfl

/-- The label of an index in the second input progression. -/
@[simp] theorem angular_label_inr_inl (N : ℕ) (j : Fin N) :
    angularLabel N (.inr (.inl j)) = ((j.val : ℤ), 3 * (10 * (N : ℤ))) := rfl

/-- The label of an index in the sum progression. -/
@[simp] theorem angular_label_inr_inr (N : ℕ) (k : Fin (2 * N - 1)) :
    angularLabel N (.inr (.inr k)) = (10 * (N : ℤ) + (k.val : ℤ), 4 * (10 * (N : ℤ))) := rfl

/-- The three families contain `4 * N - 1` indices in total. -/
theorem card_angular_index {N : ℕ} (hN : 1 ≤ N) :
    Fintype.card (AngularIndex N) = 4 * N - 1 := by
  change Fintype.card (Fin N ⊕ (Fin N ⊕ Fin (2 * N - 1))) = 4 * N - 1
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Every angular label has a strictly positive second coordinate. -/
theorem angular_label_snd_pos {N : ℕ} (hN : 1 ≤ N) (i : AngularIndex N) :
    0 < (angularLabel N i).2 := by
  rcases i with i | (i | i) <;>
    simp only [angular_label_inl, angular_label_inr_inl, angular_label_inr_inr] <;> omega

/-- Distinct angular indices give labels with nonzero integer determinant. -/
theorem angular_label_det_ne_zero {N : ℕ} (hN : 1 ≤ N) {i j : AngularIndex N}
    (hij : i ≠ j) :
    (angularLabel N i).1 * (angularLabel N j).2 -
      (angularLabel N j).1 * (angularLabel N i).2 ≠ 0 := by
  intro hdet
  have hP : (10 * (N : ℤ)) ≠ 0 := by omega
  have assoc_three (x : ℤ) : x * (3 * (10 * (N : ℤ))) = (x * 3) * (10 * (N : ℤ)) :=
    (mul_assoc _ _ _).symm
  have assoc_four (x : ℤ) : x * (4 * (10 * (N : ℤ))) = (x * 4) * (10 * (N : ℤ)) :=
    (mul_assoc _ _ _).symm
  rw [sub_eq_zero] at hdet
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  all_goals
    have hi := i.isLt
    have hj := j.isLt
    simp only [angular_label_inl, angular_label_inr_inl, angular_label_inr_inr,
      assoc_three, assoc_four] at hdet
    have hcross := mul_right_cancel₀ hP hdet
    -- With the common factor removed, unequal families have disjoint slope ranges.
    first
    | omega
    | apply hij
      congr 2
      exact Fin.ext (by omega)

/-- The angular labels are injective. -/
theorem angular_label_injective {N : ℕ} (hN : 1 ≤ N) :
    Function.Injective (angularLabel N) := by
  intro i j h
  by_contra hij
  apply angular_label_det_ne_zero hN hij
  rw [h, sub_self]

end NLW
