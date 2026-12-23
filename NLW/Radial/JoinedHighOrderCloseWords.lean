module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Words of derivations and the product rule

Section 5.5. The fields `∂_x^l Y^b F` of (5.42) are obtained by applying powers of one derivation
and words in a finite family of derivations. This module records the product rules for them on an
algebra of smooth functions, with the terms ordered by the number of derivatives on the coefficient.
The letters of a word need not commute, as is the case for the rotations.
-/

public section

open Finset

namespace NLW

variable {J A : Type*} [CommRing A] [Algebra ℝ A]

/-- The word `Y^b` of derivations, with the head acting last. -/
@[expose] noncomputable def derivationWord (Y : J → Derivation ℝ A A) : List J → A →ₗ[ℝ] A
  | [] => LinearMap.id
  | j :: b => (Y j).toLinearMap ∘ₗ derivationWord Y b

@[simp] theorem derivationWord_nil (Y : J → Derivation ℝ A A) (a : A) :
    derivationWord Y [] a = a := rfl

theorem derivationWord_cons (Y : J → Derivation ℝ A A) (j : J) (b : List J) (a : A) :
    derivationWord Y (j :: b) a = Y j (derivationWord Y b a) := rfl

/-- The power `∂^n` of one derivation. -/
@[expose] noncomputable def derivationPower (D : Derivation ℝ A A) : ℕ → A →ₗ[ℝ] A
  | 0 => LinearMap.id
  | n + 1 => D.toLinearMap ∘ₗ derivationPower D n

@[simp] theorem derivationPower_zero (D : Derivation ℝ A A) (a : A) :
    derivationPower D 0 a = a := rfl

theorem derivationPower_succ (D : Derivation ℝ A A) (n : ℕ) (a : A) :
    derivationPower D (n + 1) a = D (derivationPower D n a) := rfl

theorem derivationPower_one (D : Derivation ℝ A A) (a : A) :
    derivationPower D 1 a = D a := rfl

theorem derivationPower_succ' (D : Derivation ℝ A A) (n : ℕ) (a : A) :
    derivationPower D (n + 1) a = derivationPower D n (D a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [derivationPower_succ, ih, derivationPower_succ]

/-- A linear map commuting with a derivation commutes with its powers. -/
theorem derivationPower_comm {D : Derivation ℝ A A} {f : A →ₗ[ℝ] A}
    (h : ∀ a, D (f a) = f (D a)) (n : ℕ) (a : A) :
    derivationPower D n (f a) = f (derivationPower D n a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [derivationPower_succ, ih, h, derivationPower_succ]

/-- A linear map commuting with the letters commutes with the words. -/
theorem derivationWord_comm {Y : J → Derivation ℝ A A} {f : A →ₗ[ℝ] A}
    (h : ∀ j a, Y j (f a) = f (Y j a)) (b : List J) (a : A) :
    derivationWord Y b (f a) = f (derivationWord Y b a) := by
  induction b with
  | nil => rfl
  | cons j b ih => rw [derivationWord_cons, ih, h, derivationWord_cons]

/-- A coefficient annihilated by the letters passes through the words. -/
theorem derivationWord_const_mul {Y : J → Derivation ℝ A A} {p : A} (hp : ∀ j, Y j p = 0)
    (b : List J) (v : A) : derivationWord Y b (p * v) = p * derivationWord Y b v := by
  induction b with
  | nil => rfl
  | cons j b ih =>
    rw [derivationWord_cons, ih, Derivation.leibniz, hp, smul_zero, add_zero, smul_eq_mul,
      derivationWord_cons]

/-- The product rule for powers of one derivation. -/
theorem derivationPower_mul (D : Derivation ℝ A A) (n : ℕ) (p v : A) :
    derivationPower D n (p * v) = ∑ z ∈ antidiagonal n,
      n.choose z.1 • (derivationPower D z.1 p * derivationPower D z.2 v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [derivationPower_succ, ih, map_sum,
      sum_antidiagonal_choose_succ_nsmul
        (fun i j => derivationPower D i p * derivationPower D j v), ← sum_add_distrib]
    refine sum_congr rfl fun z hz => ?_
    have hc : n.choose z.2 = n.choose z.1 := by
      rw [← mem_antidiagonal.1 hz, Nat.choose_symm_add]
    rw [map_nsmul, Derivation.leibniz, derivationPower_succ, derivationPower_succ, hc,
      ← nsmul_add, smul_eq_mul, smul_eq_mul, mul_comm (derivationPower D z.2 v)]

/-- The product rule with the undifferentiated coefficient separated. -/
theorem derivationPower_mul_succ (D : Derivation ℝ A A) (n : ℕ) (p v : A) :
    derivationPower D (n + 1) (p * v) = p * derivationPower D (n + 1) v +
      ∑ z ∈ antidiagonal n, (n + 1).choose (z.1 + 1) •
        (derivationPower D (z.1 + 1) p * derivationPower D z.2 v) := by
  rw [derivationPower_mul, Nat.sum_antidiagonal_succ]
  simp

/-- The product rule with the terms carrying at most one derivative of the coefficient separated.
The second has the factor `n + 2`, which gives the additional term with `j₀` in (5.39). -/
theorem derivationPower_mul_succ_succ (D : Derivation ℝ A A) (n : ℕ) (p v : A) :
    derivationPower D (n + 2) (p * v) = p * derivationPower D (n + 2) v +
      (n + 2) • (D p * derivationPower D (n + 1) v) +
      ∑ z ∈ antidiagonal n, (n + 2).choose (z.1 + 2) •
        (derivationPower D (z.1 + 2) p * derivationPower D z.2 v) := by
  rw [derivationPower_mul_succ, Nat.sum_antidiagonal_succ, ← add_assoc]
  simp only [zero_add, Nat.choose_one_right, derivationPower_one, add_assoc, Nat.reduceAdd]

/-- The ordered ways to distribute the letters of a word on two factors, with
at least one letter on the first factor. -/
@[expose] def derivationSplits : List J → List (List J × List J)
  | [] => []
  | j :: b => ([j], b) :: ((derivationSplits b).map (fun z => (j :: z.1, z.2)) ++
      (derivationSplits b).map (fun z => (z.1, j :: z.2)))

/-- Each distribution keeps the total number of letters and puts at least one
letter on the coefficient. -/
theorem length_of_mem_derivationSplits {b : List J} {z : List J × List J}
    (hz : z ∈ derivationSplits b) : 1 ≤ z.1.length ∧ z.1.length + z.2.length = b.length := by
  induction b generalizing z with
  | nil => simp [derivationSplits] at hz
  | cons j b ih =>
    simp only [derivationSplits, List.mem_cons, List.mem_append, List.mem_map] at hz
    rcases hz with rfl | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · simp [Nat.add_comm]
    · have := ih hw
      simp only [List.length_cons]
      omega
    · have := ih hw
      simp only [List.length_cons]
      omega

theorem length_derivationSplits_le (b : List J) :
    (derivationSplits b).length ≤ 2 ^ b.length := by
  have h : (derivationSplits b).length + 1 = 2 ^ b.length := by
    induction b with
    | nil => rfl
    | cons j b ih =>
      simp only [derivationSplits, List.length_cons, List.length_append, List.length_map, pow_succ]
      omega
  omega

private theorem joinedHighOrderWords_map_sum (Y : J → Derivation ℝ A A) (p v : A) (j : J)
    (l : List (List J × List J)) :
    Y j (l.map fun z => derivationWord Y z.1 p * derivationWord Y z.2 v).sum =
      (l.map fun z => derivationWord Y (j :: z.1) p * derivationWord Y z.2 v).sum +
        (l.map fun z => derivationWord Y z.1 p * derivationWord Y (j :: z.2) v).sum := by
  induction l with
  | nil => simp
  | cons z l ih =>
    simp only [List.map_cons, List.sum_cons, map_add, ih, Derivation.leibniz, smul_eq_mul,
      derivationWord_cons]
    ring

/-- The product rule for words, with the undifferentiated coefficient
separated. -/
theorem derivationWord_mul (Y : J → Derivation ℝ A A) (b : List J) (p v : A) :
    derivationWord Y b (p * v) = p * derivationWord Y b v +
      ((derivationSplits b).map fun z =>
        derivationWord Y z.1 p * derivationWord Y z.2 v).sum := by
  induction b with
  | nil => simp [derivationSplits]
  | cons j b ih =>
    rw [derivationWord_cons, ih, map_add, joinedHighOrderWords_map_sum]
    simp only [derivationSplits, List.map_cons, List.map_append, List.map_map, List.sum_cons,
      List.sum_append, Function.comp_def, Derivation.leibniz, smul_eq_mul, derivationWord_cons,
      derivationWord_nil]
    ring

end NLW
