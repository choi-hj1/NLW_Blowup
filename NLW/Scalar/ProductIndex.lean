module

public import Mathlib.Algebra.BigOperators.Fin

/-! # Finite products indexed by field position

These identities put the coefficient term and the field terms of the spatial product estimate in
Section 9.4 into `Fin`-indexed form.
-/

public section

namespace NLW

open scoped BigOperators

/-- Erasing one position in a list built from a finite family skips that position
in the indexing family. -/
theorem eraseIdx_ofFn_eq_ofFn_succAbove {α : Type*} {n : ℕ}
    (f : Fin (n + 1) → α) (i : Fin (n + 1)) :
    (List.ofFn f).eraseIdx i = List.ofFn (fun j => f (i.succAbove j)) := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.eq_zero i
    subst i
    simp only [List.ofFn_succ, Fin.val_zero, List.eraseIdx_cons_zero, Fin.zero_succAbove]
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [List.ofFn_succ, Fin.val_zero, List.eraseIdx_cons_zero, Fin.zero_succAbove]
    · rw [List.ofFn_succ (f := f), Fin.val_succ, List.eraseIdx_cons_succ, ih, List.ofFn_succ]
      simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]

/-- A product of mapped list entries is the product over their finite index type. -/
theorem prod_map_ofFn_eq_prod {α M : Type*} [CommMonoid M] {l : ℕ}
    (f : Fin l → α) (mass : α → M) :
    ((List.ofFn f).map mass).prod = ∏ i : Fin l, mass (f i) := by
  simp only [List.map_ofFn, Fin.prod_ofFn, Function.comp_apply]

/-- A product after erasing one list position is a product over all the other
indices, including those with the same field value as the erased entry. -/
theorem prod_map_eraseIdx_ofFn_eq_prod_erase {α M : Type*} [CommMonoid M] {l : ℕ}
    (f : Fin l → α) (mass : α → M) (i : Fin l) :
    (((List.ofFn f).eraseIdx i).map mass).prod =
      ∏ j ∈ Finset.univ.erase i, mass (f j) := by
  cases l with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [eraseIdx_ofFn_eq_ofFn_succAbove, prod_map_ofFn_eq_prod,
      Fin.univ_succAbove n i, Finset.erase_cons, Finset.prod_map]
    rfl

/-- The field terms with one weighted entry reindex from the list length to the
original finite index type. -/
theorem sum_mul_prod_map_eraseIdx_ofFn_eq_sum_mul_prod_erase
    {α R : Type*} [CommSemiring R] {l : ℕ} (f : Fin l → α) (mass weighted : α → R) :
    (∑ i : Fin (List.ofFn f).length,
      weighted (List.ofFn f)[i] * (((List.ofFn f).eraseIdx i).map mass).prod) =
      ∑ i : Fin l, weighted (f i) * ∏ j ∈ Finset.univ.erase i, mass (f j) := by
  refine Fintype.sum_equiv (finCongr List.length_ofFn) _ _ (fun i => ?_)
  let j : Fin l := finCongr List.length_ofFn i
  change weighted (List.ofFn f)[i.val] * (((List.ofFn f).eraseIdx j).map mass).prod =
    weighted (f j) * ∏ k ∈ Finset.univ.erase j, mass (f k)
  rw [List.getElem_ofFn, prod_map_eraseIdx_ofFn_eq_prod_erase]
  rfl

/-- Reindex the spatial product bound with a separate coefficient. The coefficient
term uses all the field masses and each weighted field term uses the other masses. -/
theorem coefficient_mul_prod_add_mul_sum_eraseIdx_ofFn_eq
    {α β R : Type*} [CommSemiring R] {l : ℕ} (c : α) (f : Fin l → β)
    (coeffMass coeffWeighted : α → R) (fieldMass fieldWeighted : β → R) :
    coeffWeighted c * ((List.ofFn f).map fieldMass).prod +
      coeffMass c * (∑ i : Fin (List.ofFn f).length,
        fieldWeighted (List.ofFn f)[i] * (((List.ofFn f).eraseIdx i).map fieldMass).prod) =
    coeffWeighted c * (∏ i : Fin l, fieldMass (f i)) +
      coeffMass c * ∑ i : Fin l, fieldWeighted (f i) *
        ∏ j ∈ Finset.univ.erase i, fieldMass (f j) := by
  rw [prod_map_ofFn_eq_prod, sum_mul_prod_map_eraseIdx_ofFn_eq_sum_mul_prod_erase]

end NLW
