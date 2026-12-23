module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The pairing of a small operator of second order with a first-order test

Lemma 5.6, (5.38). The field `F` has first derivatives `u i = Y_i F` and second derivatives `w i j =
Y_i Y_j F`, and the operator is `E F = ∑ e i j (Y_i Y_j F) + ∑ b i (Y_i F) + c F` with a symmetric
array of symmetric coefficients. The test is `S (Y_k F)` for one of the derivatives `Y_k`. Two
derivatives of the field are never estimated: the principal part is integrated by parts once, and
the remaining form is antisymmetric up to the commutators of `Y_k` and `S` with the coefficients. As
in the proof of the lemma this rests on the identity `2 e^{ij} (Y_i F) (Y_j V F) = V (e^{ij} Y_i F
Y_j F) - (V e^{ij}) Y_i F Y_j F + ...` when `S` is a multiplication, and on the identity `e^{ij} S
∂ₓ - ∂ₓ S e^{ij} = [e^{ij}, S] ∂ₓ - [∂ₓ, S] e^{ij} - S (∂ₓ e^{ij})` when `S` is the nonlocal
additional test.

A derivative is a relation `R u u'` on a real inner product space, read as
"`u` is in the domain and `u'` is its derivative". The only facts used about it
are the three properties below.
-/

public section

open scoped InnerProductSpace

namespace NLW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The derivative `R` is antisymmetric up to a bounded form of size `κ`. The
number `κ` is the size of the divergence of the vector field with respect to the
density of the inner product. -/
@[expose] def SmallSkew (R : H → H → Prop) (κ : ℝ) : Prop :=
  ∀ ⦃u u' v v' : H⦄, R u u' → R v v' → |⟪u', v⟫_ℝ + ⟪u, v'⟫_ℝ| ≤ κ * (‖u‖ * ‖v‖)

/-- The bounded operator `A` preserves the domain of the derivative `R`, and the
commutator `[R, A]` is bounded by `c`. -/
@[expose] def SmallComm (R : H → H → Prop) (A : H →L[ℝ] H) (c : ℝ) : Prop :=
  ∀ ⦃u u' : H⦄, R u u' → ∃ v, R (A u) v ∧ ‖v - A u'‖ ≤ c * ‖u‖

/-- The operator `[A, B] R` is bounded by `c`: the commutator of `A` and `B`
gains the derivative `R`. -/
@[expose] def SmallGain (R : H → H → Prop) (A B : H →L[ℝ] H) (c : ℝ) : Prop :=
  ∀ ⦃u u' : H⦄, R u u' → ‖A (B u') - B (A u')‖ ≤ c * ‖u‖

/-- The first and second derivatives of the field `F`. -/
structure SmallJet {ι : Type*} (R : ι → H → H → Prop) (F : H) (u : ι → H) (w : ι → ι → H) :
    Prop where
  /-- `u i = Y_i F`. -/
  first : ∀ i, R i F (u i)
  /-- `w i j = Y_i Y_j F`. -/
  second : ∀ i j, R i (u j) (w i j)

/-- The operator `E F = ∑ e i j (Y_i Y_j F) + ∑ b i (Y_i F) + c F` applied to a
field with given derivatives. -/
@[expose] noncomputable def smallOperator {ι : Type*} [Fintype ι] (e : ι → ι → H →L[ℝ] H)
    (b : ι → H →L[ℝ] H) (c : H →L[ℝ] H) (F : H) (u : ι → H) (w : ι → ι → H) : H :=
  (∑ i, ∑ j, e i j (w i j)) + (∑ i, b i (u i)) + c F

private theorem norm_apply_le {A : H →L[ℝ] H} {a N : ℝ} {u : H} (ha : ‖A‖ ≤ a) (hu : ‖u‖ ≤ N) :
    ‖A u‖ ≤ a * N :=
  (A.le_opNorm u).trans
    (mul_le_mul ha hu (norm_nonneg _) ((norm_nonneg _).trans ha))

private theorem abs_inner_le {u v : H} {a b : ℝ} (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) :
    |⟪u, v⟫_ℝ| ≤ a * b :=
  (abs_real_inner_le_norm u v).trans
    (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))

/-- One integration by parts: `(A Y v, S z) + (A v, S Y z)` is bounded without a
derivative of the coefficient `A` other than its commutator. -/
theorem abs_inner_small_parts_le {R : H → H → Prop} {κ δ P a s N : ℝ} (hR : SmallSkew R κ)
    (hκ : 0 ≤ κ) {A S : H →L[ℝ] H} (hA : ‖A‖ ≤ δ) (hAR : SmallComm R A a) (ha : 0 ≤ a)
    (hS : ‖S‖ ≤ P) (hSR : SmallComm R S s) (hs : 0 ≤ s) {v v' z z' : H}
    (hv : R v v') (hz : R z z') (hvN : ‖v‖ ≤ N) (hzN : ‖z‖ ≤ N) :
    |⟪A v', S z⟫_ℝ + ⟪A v, S z'⟫_ℝ| ≤ (a * P + δ * s + κ * (δ * P)) * N ^ 2 := by
  have hN : 0 ≤ N := (norm_nonneg _).trans hvN
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hA
  have hP : 0 ≤ P := (norm_nonneg _).trans hS
  obtain ⟨p, hp, hpv⟩ := hAR hv
  obtain ⟨q, hq, hqz⟩ := hSR hz
  have hAv := norm_apply_le hA hvN
  have hSz := norm_apply_le hS hzN
  have h₁ := hR hp hq
  have h₂ : κ * (‖A v‖ * ‖S z‖) ≤ κ * (δ * P) * N ^ 2 := by
    calc
      _ ≤ κ * ((δ * N) * (P * N)) := by gcongr
      _ = _ := by ring
  have h₃ : |⟪p - A v', S z⟫_ℝ| ≤ (a * N) * (P * N) :=
    abs_inner_le (hpv.trans (mul_le_mul_of_nonneg_left hvN ha)) hSz
  have h₄ : |⟪A v, q - S z'⟫_ℝ| ≤ (δ * N) * (s * N) :=
    abs_inner_le hAv (hqz.trans (mul_le_mul_of_nonneg_left hzN hs))
  have he : ⟪A v', S z⟫_ℝ + ⟪A v, S z'⟫_ℝ =
      (⟪p, S z⟫_ℝ + ⟪A v, q⟫_ℝ) - ⟪p - A v', S z⟫_ℝ - ⟪A v, q - S z'⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right]
    ring
  rw [he]
  calc
    _ ≤ |⟪p, S z⟫_ℝ + ⟪A v, q⟫_ℝ| + |⟪p - A v', S z⟫_ℝ| + |⟪A v, q - S z'⟫_ℝ| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ κ * (δ * P) * N ^ 2 + (a * N) * (P * N) + (δ * N) * (s * N) :=
      add_le_add (add_le_add (h₁.trans h₂) h₃) h₄
    _ = _ := by ring

/-- The antisymmetry behind (5.38): for a symmetric coefficient `A` and a symmetric test operator
`S`, the forms `(A u_j, S Y u_i)` and `(A u_i, S Y u_j)` cancel up to `[Y, A]`, `[Y, S]` and `[S, A]
Y`. -/
theorem abs_inner_small_antisymm_le {R : H → H → Prop} {κ δ P a s g N : ℝ}
    (hR : SmallSkew R κ) (hκ : 0 ≤ κ) {A S : H →L[ℝ] H} (hA : ‖A‖ ≤ δ)
    (hAs : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (hAR : SmallComm R A a) (ha : 0 ≤ a)
    (hS : ‖S‖ ≤ P) (hSs : ∀ x y, ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ) (hSR : SmallComm R S s) (hs : 0 ≤ s)
    (hg : SmallGain R S A g) (hg₀ : 0 ≤ g) {v v' z z' : H}
    (hv : R v v') (hz : R z z') (hvN : ‖v‖ ≤ N) (hzN : ‖z‖ ≤ N) :
    |⟪A v, S z'⟫_ℝ + ⟪A z, S v'⟫_ℝ| ≤ (a * P + δ * s + κ * (δ * P) + g) * N ^ 2 := by
  have hN : 0 ≤ N := (norm_nonneg _).trans hvN
  have h₁ := abs_inner_small_parts_le hR hκ hA hAR ha hS hSR hs hv hz hvN hzN
  have h₂ : |⟪S (A v') - A (S v'), z⟫_ℝ| ≤ (g * N) * N :=
    abs_inner_le ((hg hv).trans (mul_le_mul_of_nonneg_left hvN hg₀)) hzN
  have he : ⟪A v, S z'⟫_ℝ + ⟪A z, S v'⟫_ℝ =
      (⟪A v', S z⟫_ℝ + ⟪A v, S z'⟫_ℝ) - ⟪S (A v') - A (S v'), z⟫_ℝ := by
    rw [inner_sub_left, hSs (A v') z, hAs (S v') z, real_inner_comm (S v') (A z)]
    ring
  rw [he]
  calc
    _ ≤ _ := abs_sub _ _
    _ ≤ (a * P + δ * s + κ * (δ * P)) * N ^ 2 + (g * N) * N := add_le_add h₁ h₂
    _ = _ := by ring

/-- The small coefficients of an operator of second order: a symmetric array of
symmetric operators `e i j` of size `δ` whose commutators with the derivatives
are of size `δ`, and lower-order coefficients of size `δ`. -/
structure SmallArray {ι : Type*} (R : ι → H → H → Prop) (e : ι → ι → H →L[ℝ] H)
    (b : ι → H →L[ℝ] H) (c : H →L[ℝ] H) (δ : ℝ) : Prop where
  /-- The array is symmetric. -/
  array_symm : ∀ i j, e i j = e j i
  /-- Every coefficient is a symmetric operator. -/
  symm : ∀ i j x y, ⟪e i j x, y⟫_ℝ = ⟪x, e i j y⟫_ℝ
  /-- The size of the principal coefficients. -/
  norm_principal : ∀ i j, ‖e i j‖ ≤ δ
  /-- The first derivatives of the principal coefficients. -/
  comm : ∀ k i j, SmallComm (R k) (e i j) δ
  /-- The size of the first-order coefficients. -/
  norm_first : ∀ i, ‖b i‖ ≤ δ
  /-- The size of the zeroth-order coefficient. -/
  norm_zeroth : ‖c‖ ≤ δ

/-- A symmetric test operator `S` of size `P` whose commutators with the
derivatives are of size `P`. -/
structure SmallTest {ι : Type*} (R : ι → H → H → Prop) (S : H →L[ℝ] H) (P : ℝ) : Prop where
  /-- The size of the test operator. -/
  norm_le : ‖S‖ ≤ P
  /-- The test operator is symmetric. -/
  symm : ∀ x y, ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ
  /-- The commutators with the derivatives. -/
  comm : ∀ i, SmallComm (R i) S P

section Pairing

variable {ι : Type*} [Fintype ι] {R : ι → H → H → Prop} {e : ι → ι → H →L[ℝ] H}
  {b : ι → H →L[ℝ] H} {c : H →L[ℝ] H} {S : H →L[ℝ] H} {κ δ P N : ℝ}
  {F : H} {u : ι → H} {w : ι → ι → H}

/-- A double sum with a uniform bound for the terms. -/
theorem abs_smallOperator_sum_le {f : ι → ι → ℝ} {B : ℝ} (h : ∀ i j, |f i j| ≤ B) :
    |∑ i, ∑ j, f i j| ≤ (Fintype.card ι : ℝ) ^ 2 * B := by
  calc
    _ ≤ ∑ i, |∑ j, f i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, (Fintype.card ι : ℝ) * B := Finset.sum_le_sum fun i _ => by
      calc
        _ ≤ ∑ j, |f i j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : ι, B := Finset.sum_le_sum fun j _ => h i j
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- The lower-order terms of the pairing. -/
theorem abs_inner_smallOperator_lower_le (he : SmallArray R e b c δ) {z : H}
    (hF : ‖F‖ ≤ N) (hu : ∀ i, ‖u i‖ ≤ N) (hz : ‖z‖ ≤ P * N) :
    |⟪(∑ i, b i (u i)) + c F, z⟫_ℝ| ≤ (Fintype.card ι + 1) * (δ * P * N ^ 2) := by
  have h : ‖(∑ i, b i (u i)) + c F‖ ≤ (Fintype.card ι + 1) * (δ * N) := by
    calc
      _ ≤ (∑ i, ‖b i (u i)‖) + ‖c F‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_sum_le _ _) _)
      _ ≤ (∑ _i : ι, δ * N) + δ * N :=
        add_le_add (Finset.sum_le_sum fun i _ => norm_apply_le (he.norm_first i) (hu i))
          (norm_apply_le he.norm_zeroth hF)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  exact (abs_inner_le h hz).trans_eq (by ring)

/-- The pairing of the operator with a test, term by term. -/
theorem inner_smallOperator (z : H) :
    ⟪smallOperator e b c F u w, z⟫_ℝ =
      (∑ i, ∑ j, ⟪e i j (w i j), z⟫_ℝ) + ⟪(∑ i, b i (u i)) + c F, z⟫_ℝ := by
  rw [smallOperator, add_assoc, inner_add_left, sum_inner]
  simp only [sum_inner]

/-- Lemma 5.6, (5.38), for a test without a derivative: the pairing of `E F` with `S F`. -/
theorem abs_inner_smallOperator_zeroth_le (hR : ∀ i, SmallSkew (R i) κ) (hκ : 0 ≤ κ)
    (he : SmallArray R e b c δ) (hS : SmallTest R S P) (hj : SmallJet R F u w)
    (hF : ‖F‖ ≤ N) (hu : ∀ i, ‖u i‖ ≤ N) :
    |⟪smallOperator e b c F u w, S F⟫_ℝ| ≤
      ((Fintype.card ι : ℝ) ^ 2 * (3 + κ) + Fintype.card ι + 1) * (δ * P * N ^ 2) := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans he.norm_zeroth
  have hP : 0 ≤ P := (norm_nonneg _).trans hS.norm_le
  have hij (i j : ι) : |⟪e i j (w i j), S F⟫_ℝ| ≤ (3 + κ) * (δ * P * N ^ 2) := by
    have h₁ := abs_inner_small_parts_le (hR i) hκ (he.norm_principal i j) (he.comm i i j) hδ
      hS.norm_le (hS.comm i) hP (hj.second i j) (hj.first i) (hu j) hF
    have h₂ := abs_inner_le (norm_apply_le (he.norm_principal i j) (hu j))
      (norm_apply_le hS.norm_le (hu i))
    calc
      _ = |(⟪e i j (w i j), S F⟫_ℝ + ⟪e i j (u j), S (u i)⟫_ℝ) -
          ⟪e i j (u j), S (u i)⟫_ℝ| := by rw [add_sub_cancel_right]
      _ ≤ _ := abs_sub _ _
      _ ≤ (δ * P + δ * P + κ * (δ * P)) * N ^ 2 + (δ * N) * (P * N) := add_le_add h₁ h₂
      _ = _ := by ring
  rw [inner_smallOperator]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ (Fintype.card ι : ℝ) ^ 2 * ((3 + κ) * (δ * P * N ^ 2)) +
        (Fintype.card ι + 1) * (δ * P * N ^ 2) :=
      add_le_add (abs_smallOperator_sum_le hij)
        (abs_inner_smallOperator_lower_le he hF hu (norm_apply_le hS.norm_le hF))
    _ = _ := by ring

/-- Lemma 5.6, (5.38), for a test with one derivative `Y_k`: the pairing of `E F` with `S (Y_k F)`
is at most a constant times `δ P N ^ 2`, where `N` bounds the field and its first derivatives. The
assumptions on the coefficients are the size `δ` of the coefficients and of the first derivatives of
the principal ones; on the test operator, the size `P` of `S` and of its commutators with the
derivatives, and the bound `P δ` for `[S, e i j] Y_k`. The commutators `[Y_i, Y_k] F` are at most `g
N`. No bound for the second derivatives `w i j` enters the estimate. -/
theorem abs_inner_smallOperator_first_le (hR : ∀ i, SmallSkew (R i) κ) (hκ : 0 ≤ κ)
    (he : SmallArray R e b c δ) (hS : SmallTest R S P) (hj : SmallJet R F u w) {k : ι}
    (hgain : ∀ i j, SmallGain (R k) S (e i j) (δ * P)) {g : ℝ}
    (hw : ∀ i, ‖w i k - w k i‖ ≤ g * N) (hF : ‖F‖ ≤ N) (hu : ∀ i, ‖u i‖ ≤ N) :
    |⟪smallOperator e b c F u w, S (u k)⟫_ℝ| ≤
      ((Fintype.card ι : ℝ) ^ 2 * (4 + 2 * κ + g) + Fintype.card ι + 1) * (δ * P * N ^ 2) := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans he.norm_zeroth
  have hP : 0 ≤ P := (norm_nonneg _).trans hS.norm_le
  have hX : 0 ≤ δ * P * N ^ 2 := by positivity
  let a : ι → ι → ℝ := fun i j => ⟪e i j (u j), S (w k i)⟫_ℝ
  have h₁ (i j : ι) : |⟪e i j (w i j), S (u k)⟫_ℝ + a i j| ≤ (2 + κ + g) * (δ * P * N ^ 2) := by
    have h := abs_inner_small_parts_le (hR i) hκ (he.norm_principal i j) (he.comm i i j) hδ
      hS.norm_le (hS.comm i) hP (hj.second i j) (hj.second i k) (hu j) (hu k)
    have h' := abs_inner_le (norm_apply_le (he.norm_principal i j) (hu j))
      (norm_apply_le hS.norm_le (hw i))
    have hs : ⟪e i j (w i j), S (u k)⟫_ℝ + a i j =
        (⟪e i j (w i j), S (u k)⟫_ℝ + ⟪e i j (u j), S (w i k)⟫_ℝ) -
          ⟪e i j (u j), S (w i k - w k i)⟫_ℝ := by
      rw [map_sub, inner_sub_right]
      ring
    rw [hs]
    calc
      _ ≤ _ := abs_sub _ _
      _ ≤ (δ * P + δ * P + κ * (δ * P)) * N ^ 2 + (δ * N) * (P * (g * N)) := add_le_add h h'
      _ = _ := by ring
  have h₂ (i j : ι) : |a i j + a j i| ≤ (3 + κ) * (δ * P * N ^ 2) := by
    have h := abs_inner_small_antisymm_le (hR k) hκ (he.norm_principal i j) (he.symm i j)
      (he.comm k i j) hδ hS.norm_le hS.symm (hS.comm k) hP (hgain i j) (by positivity)
      (hj.second k j) (hj.second k i) (hu j) (hu i)
    rw [show a j i = ⟪e i j (u i), S (w k j)⟫_ℝ by simp only [a, he.array_symm i j]]
    exact h.trans_eq (by ring)
  have h₃ : 2 * |∑ i, ∑ j, a i j| ≤
      (Fintype.card ι : ℝ) ^ 2 * ((3 + κ) * (δ * P * N ^ 2)) := by
    have hs : 2 * ∑ i, ∑ j, a i j = ∑ i, ∑ j, (a i j + a j i) := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => a j i)]
      ring
    have h := abs_smallOperator_sum_le h₂
    rwa [← hs, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h
  have hs : ∑ i, ∑ j, ⟪e i j (w i j), S (u k)⟫_ℝ =
      (∑ i, ∑ j, (⟪e i j (w i j), S (u k)⟫_ℝ + a i j)) - ∑ i, ∑ j, a i j := by
    simp only [Finset.sum_add_distrib]
    ring
  have hlow := abs_inner_smallOperator_lower_le he hF hu (norm_apply_le hS.norm_le (hu k))
  have hmain := abs_smallOperator_sum_le h₁
  rw [inner_smallOperator, hs]
  have hc : 0 ≤ (Fintype.card ι : ℝ) ^ 2 * (δ * P * N ^ 2) * (1 + κ) := by positivity
  calc
    _ ≤ |∑ i, ∑ j, (⟪e i j (w i j), S (u k)⟫_ℝ + a i j)| + |∑ i, ∑ j, a i j| +
        |⟪(∑ i, b i (u i)) + c F, S (u k)⟫_ℝ| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ _ := by linarith only [hlow, hmain, h₃, hc]

end Pairing

end NLW
