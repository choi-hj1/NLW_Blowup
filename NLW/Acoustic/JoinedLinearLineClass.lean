module

public import NLW.Acoustic.JoinedLinearLinePerturb
public import NLW.Radial.JoinedLinearDefsTame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Properties of coefficients under a change of representation

Proposition 5.3(ii). The coefficients of a second order operator after a change of the fields, a
conjugation or a multiplication are sums of products of the given coefficients with fixed smooth
functions. Hence symmetry, membership in a subalgebra which the fields preserve (periodicity in the
angles), and bounds of the derivatives at the points of a compact set are inherited.
-/

public section

open Finset
open scoped ContDiff

namespace NLW

namespace LineCoefficients

variable {I K A : Type*}

/-- A property of all the coefficients. -/
@[expose] def All (e : LineCoefficients I A) (P : A → Prop) : Prop :=
  (∀ i j, P (e.two i j)) ∧ (∀ i, P (e.one i)) ∧ P e.zero

/-- The second order part is symmetric. -/
@[expose] def Symm (e : LineCoefficients I A) : Prop := ∀ i j, e.two i j = e.two j i

section Subalgebra

variable [Fintype I] [Fintype K] [CommRing A] [Algebra ℝ A] {X : I → Derivation ℝ A A}
  {P : Subalgebra ℝ A}

omit [Fintype K] in
theorem field_mem_subalgebra (hX : ∀ i, ∀ a ∈ P, X i a ∈ P) {m : K → I → A} (hm : ∀ k i, m k i ∈ P)
    (k : K) {a : A} (ha : a ∈ P) : field m X k a ∈ P := by
  rw [field_apply]
  exact sum_mem fun i _ => mul_mem (hm k i) (hX i a ha)

theorem All.push {e : LineCoefficients K A} (he : e.All (· ∈ P)) (hX : ∀ i, ∀ a ∈ P, X i a ∈ P)
    {m : K → I → A} (hm : ∀ k i, m k i ∈ P) : (e.push m X).All (· ∈ P) :=
  ⟨fun i j => sum_mem fun k _ => sum_mem fun l _ =>
      mul_mem (he.1 k l) (mul_mem (hm k i) (hm l j)),
    fun j => add_mem (sum_mem fun k _ => sum_mem fun l _ =>
      mul_mem (he.1 k l) (field_mem_subalgebra hX hm k (hm l j)))
        (sum_mem fun k _ => mul_mem (he.2.1 k) (hm k j)), he.2.2⟩

theorem All.apply_mem {e : LineCoefficients I A} (he : e.All (· ∈ P))
    (hX : ∀ i, ∀ a ∈ P, X i a ∈ P) {a : A} (ha : a ∈ P) : e.apply X a ∈ P :=
  add_mem (add_mem (sum_mem fun i _ => sum_mem fun j _ =>
    mul_mem (he.1 i j) (hX i _ (hX j a ha))) (sum_mem fun i _ => mul_mem (he.2.1 i) (hX i a ha)))
      (mul_mem he.2.2 ha)

theorem All.conj {e : LineCoefficients I A} (he : e.All (· ∈ P)) (hX : ∀ i, ∀ a ∈ P, X i a ∈ P)
    {a : A} (ha : a ∈ P) : (e.conj X a).All (· ∈ P) :=
  ⟨fun i j => mul_mem ha (he.1 i j), fun j => add_mem (mul_mem ha (he.2.1 j))
    (sum_mem fun i _ => mul_mem (add_mem (he.1 i j) (he.1 j i)) (hX i a ha)), he.apply_mem hX ha⟩

omit [Fintype I] in
theorem All.scale {e : LineCoefficients I A} (he : e.All (· ∈ P)) {a : A} (ha : a ∈ P) :
    (e.scale a).All (· ∈ P) :=
  ⟨fun i j => mul_mem ha (he.1 i j), fun i => mul_mem ha (he.2.1 i), mul_mem ha he.2.2⟩

theorem Symm.push {e : LineCoefficients K A} (he : e.Symm) (m : K → I → A) :
    (e.push m X).Symm := fun i j => by
  change ∑ k, ∑ l, e.two k l * (m k i * m l j) = ∑ k, ∑ l, e.two k l * (m k j * m l i)
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by
    rw [he l k]
    ring

end Subalgebra

section Ideal

variable [Fintype I] [Fintype K] [CommRing A] [Algebra ℝ A] {X : I → Derivation ℝ A A} {J : Ideal A}

/-- Coefficients in an ideal stay in the ideal. -/
theorem All.push_ideal {e : LineCoefficients K A} (he : e.All (· ∈ J)) (m : K → I → A) :
    (e.push m X).All (· ∈ J) :=
  ⟨fun _ _ => sum_mem fun k _ => sum_mem fun l _ => J.mul_mem_right _ (he.1 k l),
    fun _ => add_mem (sum_mem fun k _ => sum_mem fun l _ => J.mul_mem_right _ (he.1 k l))
      (sum_mem fun k _ => J.mul_mem_right _ (he.2.1 k)), he.2.2⟩

theorem All.conj_ideal {e : LineCoefficients I A} (he : e.All (· ∈ J)) (a : A) :
    (e.conj X a).All (· ∈ J) :=
  ⟨fun i j => J.mul_mem_left _ (he.1 i j), fun j => add_mem (J.mul_mem_left _ (he.2.1 j))
    (sum_mem fun i _ => J.mul_mem_right _ (add_mem (he.1 i j) (he.1 j i))),
    add_mem (add_mem (sum_mem fun i _ => sum_mem fun j _ => J.mul_mem_right _ (he.1 i j))
      (sum_mem fun i _ => J.mul_mem_right _ (he.2.1 i))) (J.mul_mem_right _ he.2.2)⟩

omit [Fintype I] [Algebra ℝ A] in
theorem All.scale_ideal {e : LineCoefficients I A} (he : e.All (· ∈ J)) (a : A) :
    (e.scale a).All (· ∈ J) :=
  ⟨fun i j => J.mul_mem_left _ (he.1 i j), fun i => J.mul_mem_left _ (he.2.1 i),
    J.mul_mem_left _ he.2.2⟩

end Ideal

section Bounds

variable [Fintype I] [Fintype K] {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : I → Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)} {Q : Set E} {n : ℕ}
  {N : E → Z → ℝ}

/-- The bound `JoinedLinearBoundAt` for all coefficients of a family of operators. -/
@[expose] def BoundAt (Q : Set E)
    (X : I → Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)) (n : ℕ) (N : E → Z → ℝ)
    (T : Z → LineCoefficients K (joinedSmoothAlgebra E)) : Prop :=
  (∀ i j, JoinedLinearBoundAt Q X n N fun D => (T D).two i j) ∧
    (∀ i, JoinedLinearBoundAt Q X n N fun D => (T D).one i) ∧
      JoinedLinearBoundAt Q X n N fun D => (T D).zero

theorem BoundAt.push (hQ : IsCompact Q) {T : Z → LineCoefficients K (joinedSmoothAlgebra E)}
    (h : BoundAt Q X n N T) (m : K → I → joinedSmoothAlgebra E) :
    BoundAt Q X n N fun D => (T D).push m X := by
  refine ⟨fun i j => ?_, fun j => ?_, h.2.2⟩
  · refine .sum _ fun k _ => .sum _ fun l _ => ?_
    simp only [mul_comm _ (m k i * m l j)]
    exact (h.1 k l).mul_left hQ _
  · refine .add (.sum _ fun k _ => .sum _ fun l _ => ?_) (.sum _ fun k _ => ?_)
    · simp only [mul_comm _ (field m X k (m l j))]
      exact (h.1 k l).mul_left hQ _
    · simp only [mul_comm _ (m k j)]
      exact (h.2.1 k).mul_left hQ _

theorem BoundAt.conj (hQ : IsCompact Q) {T : Z → LineCoefficients I (joinedSmoothAlgebra E)}
    (h : BoundAt Q X n N T) (a : joinedSmoothAlgebra E) :
    BoundAt Q X n N fun D => (T D).conj X a := by
  refine ⟨fun i j => (h.1 i j).mul_left hQ a, fun j => ?_, ?_⟩
  · refine .add ((h.2.1 j).mul_left hQ a) (.sum _ fun i _ => ?_)
    simp only [mul_comm _ (X i a)]
    exact ((h.1 i j).add (h.1 j i)).mul_left hQ _
  · refine .add (.add (.sum _ fun i _ => .sum _ fun j _ => ?_) (.sum _ fun i _ => ?_)) ?_
    · simp only [mul_comm _ (X i (X j a))]
      exact (h.1 i j).mul_left hQ _
    · simp only [mul_comm _ (X i a)]
      exact (h.2.1 i).mul_left hQ _
    · simp only [mul_comm _ a]
      exact h.2.2.mul_left hQ _

theorem BoundAt.scale (hQ : IsCompact Q) {T : Z → LineCoefficients I (joinedSmoothAlgebra E)}
    (h : BoundAt Q X n N T) (a : joinedSmoothAlgebra E) :
    BoundAt Q X n N fun D => (T D).scale a :=
  ⟨fun i j => (h.1 i j).mul_left hQ a, fun i => (h.2.1 i).mul_left hQ a, h.2.2.mul_left hQ a⟩

/-- One constant for all the coefficients. -/
theorem BoundAt.exists_const {T : Z → LineCoefficients K (joinedSmoothAlgebra E)}
    (h : BoundAt Q X n N T) (hN : ∀ z ∈ Q, ∀ D, 0 ≤ N z D) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Q, ∀ D,
      (T D).All fun e => smallJet (joinedLinearPoint z) X n e ≤ C * N z D := by
  obtain ⟨h₁, h₂, C₀, hC₀, h₀⟩ := h
  choose C₁ hC₁ h₁ using h₁
  choose C₂ hC₂ h₂ using h₂
  have hs₁ : 0 ≤ ∑ i, ∑ j, C₁ i j := sum_nonneg fun i _ => sum_nonneg fun j _ => hC₁ i j
  have hs₂ : 0 ≤ ∑ i, C₂ i := sum_nonneg fun i _ => hC₂ i
  refine ⟨∑ i, ∑ j, C₁ i j + ∑ i, C₂ i + C₀, by linarith, fun z hz D => ⟨fun i j => ?_, fun i => ?_,
    ?_⟩⟩
  · refine (h₁ i j z hz D).trans (mul_le_mul_of_nonneg_right ?_ (hN z hz D))
    have h₃ := (single_le_sum (f := C₁ i) (fun j _ => hC₁ i j) (mem_univ j)).trans
      (single_le_sum (f := fun i => ∑ j, C₁ i j) (fun i _ => sum_nonneg fun j _ => hC₁ i j)
        (mem_univ i))
    linarith
  · refine (h₂ i z hz D).trans (mul_le_mul_of_nonneg_right ?_ (hN z hz D))
    linarith [single_le_sum (f := C₂) (fun i _ => hC₂ i) (mem_univ i)]
  · exact (h₀ z hz D).trans (mul_le_mul_of_nonneg_right (by linarith) (hN z hz D))

end Bounds

end LineCoefficients

end NLW
