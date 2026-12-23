module

public import NLW.Radial.SmallProductOuterActual
public import NLW.Radial.JoinedHighOrderActualPerturbed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two sets of letters

Section 5.5. The commuted equations use the two torus derivatives and the three scaled rotations.
For the problem on the line, Proposition 5.3(ii), only the derivative `D₀` and the rotations are
used, and the coefficients are controlled only along these fields. A calculus with fewer letters is
the calculus with all letters in which the missing letters are zero. Its norms and its words are the
same.
-/

public section

open Finset
open scoped ContDiff

namespace NLW

namespace JoinedOuterCalculus

variable {J A : Type*} [Fintype J] [CommRing A] [Algebra ℝ A]

/-- The calculus `d` with five letters contains the letters of `d'` through `ι`,
and its other letters are zero. -/
structure Widening (d' : JoinedOuterCalculus J A) (d : JoinedOuterCalculus (Fin 2 ⊕ Fin 3) A)
    (ι : J → Fin 2 ⊕ Fin 3) : Prop where
  injective : Function.Injective ι
  dx : d.dx = d'.dx
  theta : d.θ = d'.θ
  letter : ∀ j a, d.Y (ι j) a = d'.Y j a
  zero : ∀ i, i ∉ Set.range ι → ∀ a, d.Y i a = 0
  D₀ : ∀ a, d.D₀ a = d'.D₀ a
  rot : ∀ j, d.rot (ι j) = d'.rot j

theorem Widening.refl (d : JoinedOuterCalculus (Fin 2 ⊕ Fin 3) A) : d.Widening d id where
  injective := Function.injective_id
  dx := rfl
  theta := rfl
  letter _ _ := rfl
  zero i hi := absurd (Set.mem_range_self (f := id) i) hi
  D₀ _ := rfl
  rot _ := rfl

namespace Widening

variable {d' : JoinedOuterCalculus J A} {d : JoinedOuterCalculus (Fin 2 ⊕ Fin 3) A}
  {ι : J → Fin 2 ⊕ Fin 3} {N : Seminorm ℝ A}

theorem D (h : d'.Widening d ι) (i : ℕ) : d.D i = d'.D i := by
  rw [JoinedOuterCalculus.D, JoinedOuterCalculus.D, h.dx]

theorem W (h : d'.Widening d ι) (b : List J) (a : A) : d.W (b.map ι) a = d'.W b a := by
  induction b with
  | nil => rfl
  | cons j b ih =>
    change d.Y (ι j) (d.W (b.map ι) a) = d'.Y j (d'.W b a)
    rw [ih, h.letter]

theorem W_eq_zero (h : d'.Widening d ι) {b : List (Fin 2 ⊕ Fin 3)}
    (hb : ∃ i ∈ b, i ∉ Set.range ι) (a : A) : d.W b a = 0 := by
  induction b with
  | nil => simp at hb
  | cons j b ih =>
    change d.Y j (d.W b a) = 0
    by_cases hj : j ∈ Set.range ι
    · obtain ⟨i, hi, hi'⟩ := hb
      rcases List.mem_cons.1 hi with rfl | hi
      · exact absurd hj hi'
      · rw [ih ⟨i, hi, hi'⟩, map_zero]
    · exact h.zero j hj _

private theorem sum_rot (h : d'.Widening d ι) (i : ℕ) (a : A) :
    ∑ j, |d.rot j| * N (d.D i (d.Y j a)) = ∑ j, |d'.rot j| * N (d'.D i (d'.Y j a)) := by
  classical
  have h₁ : ∑ j ∈ univ.image ι, |d.rot j| * N (d.D i (d.Y j a)) =
      ∑ j, |d'.rot j| * N (d'.D i (d'.Y j a)) := by
    rw [sum_image h.injective.injOn]
    exact sum_congr rfl fun j _ => by rw [h.rot, h.letter, h.D]
  rw [← h₁]
  refine (sum_subset (subset_univ _) fun j _ hj => ?_).symm
  rw [h.zero j (fun ⟨i, hi⟩ => hj (mem_image.2 ⟨i, mem_univ _, hi⟩)), map_zero, map_zero, mul_zero]

theorem orderTerm (h : d'.Widening d ι) (F : A) (i : ℕ) (b : List J) :
    d.orderTerm N F i (b.map ι) = d'.orderTerm N F i b := by
  unfold JoinedOuterCalculus.orderTerm
  rw [h.W, h.sum_rot, h.D, h.D, h.D₀]

theorem orderTerm_eq_zero (h : d'.Widening d ι) (F : A) (i : ℕ) {b : List (Fin 2 ⊕ Fin 3)}
    (hb : ∃ i ∈ b, i ∉ Set.range ι) : d.orderTerm N F i b = 0 := by
  unfold JoinedOuterCalculus.orderTerm
  simp only [h.W_eq_zero hb, map_zero, mul_zero, sum_const_zero, add_zero]

/-- The norms of order `m` of the two calculi agree. -/
theorem orderNorm (h : d'.Widening d ι) (m : ℕ) (F : A) :
    d.orderNorm N m F = d'.orderNorm N m F := by
  classical
  have hword (i k : ℕ) : joinedWordSum (d.orderTerm N F) i k =
      joinedWordSum (d'.orderTerm N F) i k := by
    unfold joinedWordSum
    have hinj : Function.Injective fun b : Fin k → J => ι ∘ b := h.injective.comp_left
    have h₁ : ∑ b ∈ univ.image fun b : Fin k → J => ι ∘ b, d.orderTerm N F i (List.ofFn b) =
        ∑ b : Fin k → J, d'.orderTerm N F i (List.ofFn b) := by
      rw [sum_image hinj.injOn]
      refine sum_congr rfl fun b _ => ?_
      rw [← h.orderTerm, List.map_ofFn]
    rw [← h₁]
    refine (sum_subset (subset_univ _) fun b _ hb => h.orderTerm_eq_zero F i ?_).symm
    by_contra hc
    push Not at hc
    have hc' (n : Fin k) : ∃ j, ι j = b n := hc (b n) (List.mem_ofFn.2 ⟨n, rfl⟩)
    choose g hg using hc'
    exact hb (mem_image.2 ⟨g, mem_univ _, funext hg⟩)
  have h₂ : joinedWordSum (d.orderTerm N F) = joinedWordSum (d'.orderTerm N F) :=
    funext fun i => funext fun k => hword i k
  unfold JoinedOuterCalculus.orderNorm
  rw [h₂]

end Widening

/-- The calculus with the letter `D₀` and the rotations, written with five
letters. The second torus letter is zero. -/
@[expose] noncomputable def widen (d : JoinedOuterCalculus (Unit ⊕ Fin 3) A) :
    JoinedOuterCalculus (Fin 2 ⊕ Fin 3) A where
  dx := d.dx
  Y := Sum.elim (fun i => if i = 0 then d.Y (Sum.inl ()) else 0) fun r => d.Y (Sum.inr r)
  time := Sum.elim (fun i => if i = 0 then d.time (Sum.inl ()) else 0) fun r => d.time (Sum.inr r)
  rot := Sum.elim (fun i => if i = 0 then d.rot (Sum.inl ()) else 0) fun r => d.rot (Sum.inr r)
  av := d.av
  k := d.k
  e := d.e
  P := d.P
  b := d.b
  q := d.q
  P₁ := d.P₁
  θ := d.θ
  dx_Y j a := by
    rcases j with i | r
    · fin_cases i
      · exact d.dx_Y (Sum.inl ()) a
      · exact map_zero d.dx
    · exact d.dx_Y (Sum.inr r) a
  Y_time j a := by
    have h (j) := d.Y_time j a
    simp only [Fintype.sum_sum_type, univ_unique, sum_singleton] at h
    rcases j with i | r
    · fin_cases i
      · simpa [Fintype.sum_sum_type, Fin.sum_univ_two] using h (Sum.inl ())
      · simp
    · simpa [Fintype.sum_sum_type, Fin.sum_univ_two] using h (Sum.inr r)
  Y_lap j a := by
    have h (j) := d.Y_lap j a
    simp only [Fintype.sum_sum_type, univ_unique, sum_singleton] at h
    rcases j with i | r
    · fin_cases i
      · simpa [Fintype.sum_sum_type, Fin.sum_univ_two] using h (Sum.inl ())
      · simp
    · simpa [Fintype.sum_sum_type, Fin.sum_univ_two] using h (Sum.inr r)
  dx_av := d.dx_av
  Y_av j a := by
    rcases j with i | r
    · fin_cases i
      · exact d.Y_av (Sum.inl ()) a
      · exact (map_zero d.av).symm
    · exact d.Y_av (Sum.inr r) a
  Y_P j := by
    rcases j with i | r
    · fin_cases i
      · exact d.Y_P (Sum.inl ())
      · rfl
    · exact d.Y_P (Sum.inr r)
  Y_b j := by
    rcases j with i | r
    · fin_cases i
      · exact d.Y_b (Sum.inl ())
      · rfl
    · exact d.Y_b (Sum.inr r)
  Y_q j := by
    rcases j with i | r
    · fin_cases i
      · exact d.Y_q (Sum.inl ())
      · rfl
    · exact d.Y_q (Sum.inr r)
  Y_θ j := by
    rcases j with i | r
    · fin_cases i
      · exact d.Y_θ (Sum.inl ())
      · rfl
    · exact d.Y_θ (Sum.inr r)

theorem widening_widen (d : JoinedOuterCalculus (Unit ⊕ Fin 3) A) :
    d.Widening d.widen (Sum.map (fun _ => 0) id) where
  injective a b h := by
    rcases a with a | a <;> rcases b with b | b <;> simp_all
  dx := rfl
  theta := rfl
  letter j a := by
    rcases j with i | r <;> rfl
  zero i hi a := by
    rcases i with i | r
    · fin_cases i
      · exact absurd ⟨Sum.inl (), rfl⟩ hi
      · rfl
    · exact absurd ⟨Sum.inr r, rfl⟩ hi
  D₀ a := by
    simp only [D₀_apply, Fintype.sum_sum_type, univ_unique, sum_singleton, Fin.sum_univ_two, widen]
    simp
  rot j := by
    rcases j with i | r <;> rfl

end JoinedOuterCalculus

end NLW
