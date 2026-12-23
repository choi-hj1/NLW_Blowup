module

public import NLW.Radial.JoinedHighOrderCloseModel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Second order operators in a finite family of derivations

Proposition 5.3(ii). The extended interior operator is written in one physical representation, in
the direction of the time and in space, and in the two representations of Section 5.1. This file
contains the algebra of these changes. An operator of order at most two is given by its coefficients
in a finite family of derivations of a commutative algebra. The file computes the coefficients after
a change of the family, after a homomorphism of algebras which intertwines two families, and after
conjugation with a function. The intertwining relations may hold modulo an ideal which the
derivations preserve; on the outer interval this is the ideal of the functions vanishing on the unit
sphere.
-/

public section

open Finset

namespace NLW

/-- The coefficients of an operator of order at most two in a family of derivations with
index `I`. -/
structure LineCoefficients (I A : Type*) where
  /-- The coefficients of the second order terms. -/
  two : I → I → A
  /-- The coefficients of the first order terms. -/
  one : I → A
  /-- The coefficient of order zero. -/
  zero : A

namespace LineCoefficients

variable {I K A B : Type*} [Fintype I] [Fintype K] [CommRing A] [Algebra ℝ A] [CommRing B]
  [Algebra ℝ B]

/-- The operator with given coefficients in a family of derivations. -/
@[expose] def apply (e : LineCoefficients I A) (X : I → Derivation ℝ A A) (f : A) : A :=
  ∑ i, ∑ j, e.two i j * X i (X j f) + ∑ i, e.one i * X i f + e.zero * f

/-- The sum of two families of coefficients. -/
@[expose] def add (e e' : LineCoefficients I A) : LineCoefficients I A :=
  ⟨fun i j => e.two i j + e'.two i j, fun i => e.one i + e'.one i, e.zero + e'.zero⟩

theorem add_apply (e e' : LineCoefficients I A) (X : I → Derivation ℝ A A) (f : A) :
    (e.add e').apply X f = e.apply X f + e'.apply X f := by
  simp only [apply, add, add_mul, sum_add_distrib]
  abel

/-- The coefficients multiplied by a function. -/
@[expose] def scale (a : A) (e : LineCoefficients I A) : LineCoefficients I A :=
  ⟨fun i j => a * e.two i j, fun i => a * e.one i, a * e.zero⟩

theorem scale_apply (a : A) (e : LineCoefficients I A) (X : I → Derivation ℝ A A) (f : A) :
    (e.scale a).apply X f = a * e.apply X f := by
  simp only [apply, scale, mul_add, mul_sum, mul_assoc]

/-- The composition of the first order operators `∑ aᵢ Xᵢ` and `∑ bⱼ Xⱼ`. -/
@[expose] def comp (X : I → Derivation ℝ A A) (a b : I → A) : LineCoefficients I A :=
  ⟨fun i j => a i * b j, fun j => ∑ i, a i * X i (b j), 0⟩

theorem comp_apply (X : I → Derivation ℝ A A) (a b : I → A) (f : A) :
    (comp X a b).apply X f = ∑ i, a i * X i (∑ j, b j * X j f) := by
  have h : ∑ j, (∑ i, a i * X i (b j)) * X j f = ∑ i, ∑ j, a i * (X j f * X i (b j)) := by
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [apply, comp, map_sum, Derivation.leibniz, smul_eq_mul, zero_mul, add_zero, h,
    mul_sum, mul_add, sum_add_distrib, mul_assoc]

/-- The derivation `∑ᵢ mₖᵢ Xᵢ`. -/
@[expose] def field (m : K → I → A) (X : I → Derivation ℝ A A) (k : K) : Derivation ℝ A A :=
  ∑ i, m k i • X i

omit [Fintype K] in
theorem field_apply (m : K → I → A) (X : I → Derivation ℝ A A) (k : K) (f : A) :
    field m X k f = ∑ i, m k i * X i f := by
  have h := congrFun (map_sum (FunLike.coeAddMonoidHom (Derivation ℝ A A) A fun _ => A)
    (fun i => m k i • X i) univ) f
  rw [Finset.sum_apply] at h
  exact h

omit [Fintype K] in
private theorem comp_apply_aux (m : K → I → A) (X : I → Derivation ℝ A A) (k l : K) (f : A) :
    ∑ i, ∑ j, m k i * m l j * X i (X j f) + ∑ j, field m X k (m l j) * X j f =
      field m X k (∑ j, m l j * X j f) := by
  have h := comp_apply X (m k) (m l) f
  simp only [apply, comp, zero_mul, add_zero, ← field_apply] at h
  rw [← field_apply m X l]
  exact h

/-- The coefficients in the family `X` of an operator given in the family `∑ᵢ mₖᵢ Xᵢ`. -/
@[expose] def push (m : K → I → A) (X : I → Derivation ℝ A A) (e : LineCoefficients K A) :
    LineCoefficients I A :=
  ⟨fun i j => ∑ k, ∑ l, e.two k l * (m k i * m l j),
    fun j => ∑ k, ∑ l, e.two k l * field m X k (m l j) + ∑ k, e.one k * m k j, e.zero⟩

theorem push_apply (m : K → I → A) (X : I → Derivation ℝ A A) (e : LineCoefficients K A) (f : A) :
    (e.push m X).apply X f = e.apply (field m X) f := by
  have h₁ (k l : K) : field m X k (field m X l f) =
      ∑ i, ∑ j, m k i * m l j * X i (X j f) + ∑ j, field m X k (m l j) * X j f := by
    rw [field_apply m X l]
    exact (comp_apply_aux m X k l f).symm
  have h₂ : ∑ k, ∑ l, e.two k l * ∑ i, ∑ j, m k i * m l j * X i (X j f) =
      ∑ i, ∑ j, (∑ k, ∑ l, e.two k l * (m k i * m l j)) * X i (X j f) := by
    simp only [sum_mul, mul_sum]
    calc _ = ∑ k, ∑ i, ∑ l, ∑ j, e.two k l * (m k i * m l j * X i (X j f)) :=
          sum_congr rfl fun k _ => sum_comm
      _ = ∑ i, ∑ k, ∑ j, ∑ l, e.two k l * (m k i * m l j * X i (X j f)) := by
          rw [sum_comm]
          exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => sum_comm
      _ = _ := sum_congr rfl fun i _ => by
          rw [sum_comm]
          exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  have h₃ : ∑ k, ∑ l, e.two k l * ∑ j, field m X k (m l j) * X j f =
      ∑ j, (∑ k, ∑ l, e.two k l * field m X k (m l j)) * X j f := by
    simp only [sum_mul, mul_sum]
    calc _ = ∑ k, ∑ j, ∑ l, e.two k l * (field m X k (m l j) * X j f) :=
          sum_congr rfl fun k _ => sum_comm
      _ = _ := by
          rw [sum_comm]
          exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  have h₄ : ∑ k, e.one k * field m X k f = ∑ j, (∑ k, e.one k * m k j) * X j f := by
    simp only [field_apply, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  simp only [apply, push, h₁, mul_add, sum_add_distrib, h₂, h₃, h₄, add_mul]
  ring

/-- The coefficients of `f ↦ L (a f)`, where `L` has the coefficients `e`. -/
@[expose] def conj (X : I → Derivation ℝ A A) (a : A) (e : LineCoefficients I A) :
    LineCoefficients I A :=
  ⟨fun i j => a * e.two i j, fun j => a * e.one j + ∑ i, (e.two i j + e.two j i) * X i a,
    e.apply X a⟩

theorem conj_apply (X : I → Derivation ℝ A A) (a : A) (e : LineCoefficients I A) (f : A) :
    (e.conj X a).apply X f = e.apply X (a * f) := by
  have h₁ (i j : I) : X i (X j (a * f)) = a * X i (X j f) + X i a * X j f + X j a * X i f +
      f * X i (X j a) := by
    simp only [Derivation.leibniz, smul_eq_mul, map_add]
    ring
  have h₂ : ∑ j, (∑ i, (e.two i j + e.two j i) * X i a) * X j f =
      ∑ i, ∑ j, e.two i j * (X i a * X j f) + ∑ i, ∑ j, e.two i j * (X j a * X i f) := by
    have h : ∑ i, ∑ j, e.two i j * (X i a * X j f) = ∑ j, ∑ i, e.two i j * (X i a * X j f) :=
      sum_comm
    rw [h, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_add_distrib, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have h₃ (i j : I) : e.two i j * X i (X j (a * f)) = a * e.two i j * X i (X j f) +
      e.two i j * (X i a * X j f) + e.two i j * (X j a * X i f) +
        e.two i j * X i (X j a) * f := by
    rw [h₁]
    ring
  have h₄ (i : I) : e.one i * X i (a * f) = a * e.one i * X i f + e.one i * X i a * f := by
    simp only [Derivation.leibniz, smul_eq_mul]
    ring
  have h₅ : ∑ j, (a * e.one j + ∑ i, (e.two i j + e.two j i) * X i a) * X j f =
      ∑ j, a * e.one j * X j f + ∑ j, (∑ i, (e.two i j + e.two j i) * X i a) * X j f := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => add_mul _ _ _
  change ∑ i, ∑ j, a * e.two i j * X i (X j f) +
    ∑ j, (a * e.one j + ∑ i, (e.two i j + e.two j i) * X i a) * X j f + e.apply X a * f = _
  rw [h₅, h₂]
  simp only [apply, h₃, h₄, sum_add_distrib, sum_mul, add_mul]
  ring

section Pull

variable {S : B →ₗ[ℝ] A} {X : I → Derivation ℝ A A} {Y : K → Derivation ℝ B B}

/-- The coefficients in the family `Y` of an operator given in the family `X`, when
`Xᵢ (S g) = ∑ₖ nᵢₖ S (Yₖ g)`. They are elements of the algebra of the operator. -/
@[expose] def pull (n : I → K → A) (X : I → Derivation ℝ A A) (e : LineCoefficients I A) :
    LineCoefficients K A :=
  ⟨fun k l => ∑ i, ∑ j, e.two i j * (n i k * n j l),
    fun l => ∑ i, ∑ j, e.two i j * X i (n j l) + ∑ i, e.one i * n i l, e.zero⟩

/-- The operator with coefficients `e` in the algebra `A` applied to an element of `B`, whose
derivatives are taken in `B`. -/
@[expose] def applyTo (e : LineCoefficients K A) (S : B →ₗ[ℝ] A) (Y : K → Derivation ℝ B B)
    (g : B) : A :=
  ∑ k, ∑ l, e.two k l * S (Y k (Y l g)) + ∑ k, e.one k * S (Y k g) + e.zero * S g

theorem pull_applyTo {n : I → K → A} (h : ∀ i g, X i (S g) = ∑ k, n i k * S (Y k g))
    (e : LineCoefficients I A) (g : B) : (e.pull n X).applyTo S Y g = e.apply X (S g) := by
  have h₁ (i j : I) : X i (X j (S g)) = ∑ k, ∑ l, n i k * n j l * S (Y k (Y l g)) +
      ∑ l, X i (n j l) * S (Y l g) := by
    rw [h j]
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, h, sum_add_distrib, mul_sum]
    congr 1
    · rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
    · exact sum_congr rfl fun l _ => mul_comm _ _
  have h₂ : ∑ i, ∑ j, e.two i j * ∑ k, ∑ l, n i k * n j l * S (Y k (Y l g)) =
      ∑ k, ∑ l, (∑ i, ∑ j, e.two i j * (n i k * n j l)) * S (Y k (Y l g)) := by
    simp only [sum_mul, mul_sum]
    calc _ = ∑ i, ∑ k, ∑ j, ∑ l, e.two i j * (n i k * n j l * S (Y k (Y l g))) :=
          sum_congr rfl fun i _ => sum_comm
      _ = ∑ k, ∑ i, ∑ l, ∑ j, e.two i j * (n i k * n j l * S (Y k (Y l g))) := by
          rw [sum_comm]
          exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_comm
      _ = _ := sum_congr rfl fun k _ => by
          rw [sum_comm]
          exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h₃ : ∑ i, ∑ j, e.two i j * ∑ l, X i (n j l) * S (Y l g) =
      ∑ l, (∑ i, ∑ j, e.two i j * X i (n j l)) * S (Y l g) := by
    simp only [sum_mul, mul_sum]
    calc _ = ∑ i, ∑ l, ∑ j, e.two i j * (X i (n j l) * S (Y l g)) :=
          sum_congr rfl fun i _ => sum_comm
      _ = _ := by
          rw [sum_comm]
          exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h₄ : ∑ i, e.one i * X i (S g) = ∑ l, (∑ i, e.one i * n i l) * S (Y l g) := by
    simp only [h, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring
  simp only [applyTo, apply, pull, h₁, h₄, mul_add, sum_add_distrib, h₂, h₃, add_mul]
  ring

end Pull

section Ideal

variable {S : B →ₐ[ℝ] A} {X : I → Derivation ℝ A A} {Y : K → Derivation ℝ B B} {N : Ideal A}
  {m : K → I → A}

omit [Fintype K] in
/-- The field `∑ᵢ mₖᵢ Xᵢ` preserves an ideal which every `Xᵢ` preserves. -/
theorem field_mem (hN : ∀ i, ∀ a ∈ N, X i a ∈ N) (k : K) {a : A} (ha : a ∈ N) :
    field m X k a ∈ N := by
  rw [field_apply]
  exact sum_mem fun i _ => N.mul_mem_left _ (hN i a ha)

omit [Fintype K] in
/-- Two derivatives in the new family, modulo the ideal. -/
theorem field_field_sub_mem (hN : ∀ i, ∀ a ∈ N, X i a ∈ N)
    (h : ∀ k g, S (Y k g) - field m X k (S g) ∈ N) (k l : K) (g : B) :
    S (Y k (Y l g)) - field m X k (field m X l (S g)) ∈ N := by
  have h₁ := field_mem (m := m) hN k (h l g)
  rw [map_sub] at h₁
  have h₂ := add_mem (h k (Y l g)) h₁
  rwa [sub_add_sub_cancel] at h₂

/-- The image of an operator given in the family `Y`: modulo the ideal it has the coefficients
`S e` in the family `∑ᵢ mₖᵢ Xᵢ`. -/
theorem map_apply_sub_mem (hN : ∀ i, ∀ a ∈ N, X i a ∈ N)
    (h : ∀ k g, S (Y k g) - field m X k (S g) ∈ N) (e : LineCoefficients K B) (g : B) :
    S (e.apply Y g) - (⟨fun k l => S (e.two k l), fun k => S (e.one k), S e.zero⟩ :
      LineCoefficients K A).apply (field m X) (S g) ∈ N := by
  have h₀ : S (e.apply Y g) - (⟨fun k l => S (e.two k l), fun k => S (e.one k), S e.zero⟩ :
      LineCoefficients K A).apply (field m X) (S g) =
        ∑ k, ∑ l, S (e.two k l) * (S (Y k (Y l g)) - field m X k (field m X l (S g))) +
          ∑ k, S (e.one k) * (S (Y k g) - field m X k (S g)) := by
    simp only [apply, map_add, map_sum, map_mul, mul_sub, sum_sub_distrib]
    ring
  rw [h₀]
  exact add_mem (sum_mem fun k _ => sum_mem fun l _ =>
    N.mul_mem_left _ (field_field_sub_mem hN h k l g)) (sum_mem fun k _ =>
      N.mul_mem_left _ (h k g))

end Ideal

end LineCoefficients

end NLW
