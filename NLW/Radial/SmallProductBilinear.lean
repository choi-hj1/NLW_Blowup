module

public import NLW.Radial.JoinedHighOrderActualSmall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Products with coefficients of finite differentiability

Proposition 5.8, (5.43). The predicate `ProductBound` assumes a bound, in a seminorm, for all
products of a differentiated coefficient and a differentiated field with limits on the total number
of derivatives and on the number which fall on the field. It replaces a bound of the coefficient in
the supremum of all its derivatives. The bounds of the Leibniz rule and of the commutator with a
word follow from these bounds of the products alone.
-/

public section

namespace NLW

namespace JoinedOuterCalculus

variable {J A : Type*} [Fintype J] [CommRing A] [Algebra ℝ A] {d : JoinedOuterCalculus J A}
  {N : Seminorm ℝ A}

/-- The products of the derivatives of `e` and `v` of total order at most `n`,
with at most `p` derivatives on `v`, are bounded by `B`. -/
@[expose] def ProductBound (d : JoinedOuterCalculus J A) (N : Seminorm ℝ A) (n p : ℕ) (B : ℝ)
    (e v : A) : Prop :=
  ∀ i a k b, i + a.length + (k + b.length) ≤ n → k + b.length ≤ p →
    N (d.D i (d.W a e) * d.D k (d.W b v)) ≤ B

namespace ProductBound

theorem mono {n n' p p' : ℕ} {B : ℝ} {e v : A} (h : d.ProductBound N n' p' B e v) (hn : n ≤ n')
    (hp : p ≤ p') : d.ProductBound N n p B e v :=
  fun i a k b h₁ h₂ => h i a k b (h₁.trans hn) (h₂.trans hp)

theorem dx_left {n p : ℕ} {B : ℝ} {e v : A} (h : d.ProductBound N (n + 1) p B e v) :
    d.ProductBound N n p B (d.dx e) v := fun i a k b h₁ h₂ => by
  rw [← D_succ_W]
  exact h (i + 1) a k b (by omega) h₂

theorem dx_right {n p : ℕ} {B : ℝ} {e v : A} (h : d.ProductBound N (n + 1) (p + 1) B e v) :
    d.ProductBound N n p B e (d.dx v) := fun i a k b h₁ h₂ => by
  rw [← D_succ_W]
  exact h i a (k + 1) b (by omega) (by omega)

theorem letter_left {n p : ℕ} {B : ℝ} {e v : A} (h : d.ProductBound N (n + 1) p B e v) (j : J) :
    d.ProductBound N n p B (d.Y j e) v := fun i a k b h₁ h₂ => by
  rw [← W_concat]
  exact h i (a ++ [j]) k b (by rw [List.length_append, List.length_singleton]; omega) h₂

theorem letter_right {n p : ℕ} {B : ℝ} {e v : A} (h : d.ProductBound N (n + 1) (p + 1) B e v)
    (j : J) : d.ProductBound N n p B e (d.Y j v) := fun i a k b h₁ h₂ => by
  rw [← W_concat]
  exact h i a k (b ++ [j]) (by rw [List.length_append, List.length_singleton]; omega)
    (by rw [List.length_append, List.length_singleton]; omega)

omit [Fintype J] in
private theorem exists_concat {b : List J} {n : ℕ} (hb : b.length = n + 1) :
    ∃ c j, b = c ++ [j] ∧ c.length = n := by
  have h : b ≠ [] := by
    rintro rfl
    simp at hb
  refine ⟨b.dropLast, b.getLast h, (List.dropLast_append_getLast h).symm, ?_⟩
  rw [List.length_dropLast, hb]
  rfl

private theorem leibniz_eq (D : Derivation ℝ A A) (e v : A) : D (e * v) = e * D v + D e * v := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm v]

/-- The Leibniz rule: a derivative of order `n` of the product is at most `2 ^ n * B`. -/
theorem mul_le {B : ℝ} (n : ℕ) : ∀ {e v : A}, d.ProductBound N n n B e v →
    ∀ i b, i + b.length = n → N (d.D i (d.W b (e * v))) ≤ 2 ^ n * B := by
  induction n with
  | zero =>
    intro e v h i b hib
    obtain ⟨rfl, hb⟩ : i = 0 ∧ b.length = 0 := by omega
    obtain rfl := List.length_eq_zero_iff.1 hb
    rw [pow_zero, one_mul]
    exact h 0 [] 0 [] le_rfl le_rfl
  | succ n ih =>
    intro e v h i b hib
    have key {x y : A} (hx : N x ≤ 2 ^ n * B) (hy : N y ≤ 2 ^ n * B) :
        N (x + y) ≤ 2 ^ (n + 1) * B := by
      refine (map_add_le_add N x y).trans ((add_le_add hx hy).trans (le_of_eq ?_))
      ring
    cases i with
    | succ i =>
      rw [D_succ_W, leibniz_eq, map_add, map_add]
      exact key (ih h.dx_right i b (by omega)) (ih (h.dx_left.mono le_rfl n.le_succ) i b (by omega))
    | zero =>
      obtain ⟨c, j, rfl, hc⟩ := exists_concat (n := n) (by omega : b.length = n + 1)
      rw [W_concat, leibniz_eq, map_add, map_add]
      exact key (ih (h.letter_right j) 0 c (by omega))
        (ih ((h.letter_left j).mono le_rfl n.le_succ) 0 c (by omega))

/-- The commutator of a coefficient with a derivative of order `n` is at most `2 ^ n * B`, if
the products with at most `n - 1` derivatives on the field are bounded by `B`. -/
theorem comm_le {B : ℝ} (hB : 0 ≤ B) (n : ℕ) : ∀ {e v : A}, d.ProductBound N n (n - 1) B e v →
    ∀ i b, i + b.length = n →
      N (d.D i (d.W b (e * v)) - e * d.D i (d.W b v)) ≤ 2 ^ n * B := by
  induction n with
  | zero =>
    intro e v h i b hib
    obtain ⟨rfl, hb⟩ : i = 0 ∧ b.length = 0 := by omega
    obtain rfl := List.length_eq_zero_iff.1 hb
    change N (e * v - e * v) ≤ _
    rw [sub_self, map_zero]
    positivity
  | succ n ih =>
    intro e v h i b hib
    have key {x y z : A} (hx : N (x - z) ≤ 2 ^ n * B) (hy : N y ≤ 2 ^ n * B) :
        N (x + y - z) ≤ 2 ^ (n + 1) * B := by
      rw [add_sub_right_comm]
      refine (map_add_le_add N _ y).trans ((add_le_add hx hy).trans (le_of_eq ?_))
      ring
    have h' : d.ProductBound N (n + 1) n B e v := h
    have hright {w : A} (hw : ∀ p, d.ProductBound N (n + 1) (p + 1) B e v →
        d.ProductBound N n p B e w) (i : ℕ) (b : List J) (hib : i + b.length = n) :
        N (d.D i (d.W b (e * w)) - e * d.D i (d.W b w)) ≤ 2 ^ n * B := by
      cases n with
      | zero =>
        obtain ⟨rfl, hb⟩ : i = 0 ∧ b.length = 0 := by omega
        obtain rfl := List.length_eq_zero_iff.1 hb
        change N (e * w - e * w) ≤ _
        rw [sub_self, map_zero]
        positivity
      | succ n => exact ih (hw n h') i b hib
    cases i with
    | succ i =>
      rw [D_succ_W, D_succ_W, leibniz_eq, map_add, map_add]
      exact key (hright (fun _ h => h.dx_right) i b (by omega)) (mul_le n h'.dx_left i b (by omega))
    | zero =>
      obtain ⟨c, j, rfl, hc⟩ := exists_concat (n := n) (by omega : b.length = n + 1)
      rw [W_concat, W_concat, leibniz_eq, map_add, map_add]
      exact key (hright (fun _ h => h.letter_right j) 0 c (by omega))
        (mul_le n (h'.letter_left j) 0 c (by omega))

end ProductBound

end JoinedOuterCalculus

end NLW
