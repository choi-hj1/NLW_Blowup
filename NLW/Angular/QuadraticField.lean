module

public import NLW.Angular.QuadraticHeight
public import Mathlib.Data.Fintype.Defs
import NLW.Angular.QuadraticLower
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quadratic fractions and common denominators

Real values in the basis `1, √2` with integer numerators and positive natural
denominators are closed under field operations. A finite family of such
values can be represented with a single positive denominator.
-/

public section

open scoped BigOperators

namespace NLW

/-- A real quadratic integer value divided by a positive natural number. -/
@[expose] def QuadFraction (x : ℝ) : Prop :=
  ∃ (z : ℤ × ℤ) (d : ℕ), 0 < d ∧ x = quadValue z / (d : ℝ)

/-- Real evaluation sends integer scaling to multiplication by the corresponding real. -/
theorem quad_value_zsmul (n : ℤ) (z : ℤ × ℤ) :
    quadValue (n • z) = (n : ℝ) * quadValue z := by
  change ((n * z.1 : ℤ) : ℝ) + Real.sqrt 2 * ((n * z.2 : ℤ) : ℝ) = _
  simp only [quadValue, Int.cast_mul]
  ring

/-- Multiplying a quadratic integer value by its conjugate gives its integer norm. -/
theorem quad_value_mul_conj (z : ℤ × ℤ) :
    quadValue z * quadValue (z.1, -z.2) = ((z.1 ^ 2 - 2 * z.2 ^ 2 : ℤ) : ℝ) := by
  rw [← quad_value_mul]
  simp only [quadValue, quadMul, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_ofNat]
  ring

namespace QuadFraction

/-- Every integer is a quadratic fraction with denominator one. -/
theorem intCast (n : ℤ) : QuadFraction (n : ℝ) := by
  refine ⟨(n, 0), 1, Nat.one_pos, ?_⟩
  simp only [quadValue, Int.cast_zero, mul_zero, add_zero, Nat.cast_one, div_one]

/-- Every natural number is a quadratic fraction. -/
theorem natCast (n : ℕ) : QuadFraction (n : ℝ) := by
  simpa only [Int.cast_natCast] using intCast (n : ℤ)

/-- Zero is a quadratic fraction. -/
theorem zero : QuadFraction 0 := by
  simpa only [Nat.cast_zero] using natCast 0

/-- One is a quadratic fraction. -/
theorem one : QuadFraction 1 := by
  simpa only [Nat.cast_one] using natCast 1

/-- The positive square root of two is a quadratic fraction. -/
theorem sqrt_two : QuadFraction (Real.sqrt 2) := by
  refine ⟨(0, 1), 1, Nat.one_pos, ?_⟩
  simp only [quadValue, Int.cast_zero, Int.cast_one, zero_add, mul_one, Nat.cast_one, div_one]

/-- Negating a quadratic fraction negates both coefficients of its numerator. -/
theorem neg {x : ℝ} (hx : QuadFraction x) : QuadFraction (-x) := by
  obtain ⟨z, d, hd, rfl⟩ := hx
  exact ⟨-z, d, hd, by rw [quad_value_neg, neg_div]⟩

/-- Two quadratic fractions can be added over the product of their denominators. -/
theorem add {x y : ℝ} (hx : QuadFraction x) (hy : QuadFraction y) :
    QuadFraction (x + y) := by
  obtain ⟨z, d, hd, rfl⟩ := hx
  obtain ⟨w, e, he, rfl⟩ := hy
  refine ⟨(e : ℤ) • z + (d : ℤ) • w, d * e, Nat.mul_pos hd he, ?_⟩
  rw [div_add_div _ _ (Nat.cast_ne_zero.mpr hd.ne') (Nat.cast_ne_zero.mpr he.ne'),
    quad_value_add, quad_value_zsmul, quad_value_zsmul, Int.cast_natCast, Int.cast_natCast,
    Nat.cast_mul]
  ring

/-- Quadratic fractions are closed under subtraction. -/
theorem sub {x y : ℝ} (hx : QuadFraction x) (hy : QuadFraction y) :
    QuadFraction (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

/-- Multiplication uses the quadratic product of the numerators. -/
theorem mul {x y : ℝ} (hx : QuadFraction x) (hy : QuadFraction y) :
    QuadFraction (x * y) := by
  obtain ⟨z, d, hd, rfl⟩ := hx
  obtain ⟨w, e, he, rfl⟩ := hy
  exact ⟨quadMul z w, d * e, Nat.mul_pos hd he,
    by rw [quad_value_mul, Nat.cast_mul, div_mul_div_comm]⟩

private theorem inv_quad_value (z : ℤ × ℤ) (hz : quadValue z ≠ 0) :
    QuadFraction (quadValue z)⁻¹ := by
  have hcoeff : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
    by_contra! h
    exact hz (by simp only [quadValue, h.1, h.2, Int.cast_zero, mul_zero, add_zero])
  let n : ℤ := z.1 ^ 2 - 2 * z.2 ^ 2
  have hn : n ≠ 0 := int_sq_sub_two_mul_sq_ne_zero z.1 z.2 hcoeff
  have hcast : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hinv : (quadValue z)⁻¹ = quadValue (z.1, -z.2) / (n : ℝ) := by
    apply (eq_div_iff hcast).2
    rw [show (n : ℝ) = quadValue z * quadValue (z.1, -z.2) from (quad_value_mul_conj z).symm,
      ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
  have hd : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  rw [hinv]
  by_cases hp : 0 ≤ n
  · exact ⟨(z.1, -z.2), n.natAbs, hd,
      by rw [Nat.cast_natAbs, abs_of_nonneg hp]⟩
  · refine ⟨-(z.1, -z.2), n.natAbs, hd, ?_⟩
    rw [quad_value_neg, Nat.cast_natAbs, abs_of_neg (lt_of_not_ge hp), Int.cast_neg, neg_div_neg_eq]

/-- Quadratic fractions are closed under the real inverse, including at zero. -/
theorem inv {x : ℝ} (hx : QuadFraction x) : QuadFraction x⁻¹ := by
  by_cases hzero : x = 0
  · simpa only [hzero, inv_zero] using zero
  · obtain ⟨z, d, _, rfl⟩ := hx
    have hz : quadValue z ≠ 0 := fun h => hzero (by rw [h, zero_div])
    rw [inv_div, div_eq_mul_inv]
    exact (natCast d).mul (inv_quad_value z hz)

/-- Quadratic fractions are closed under real division. -/
theorem div {x y : ℝ} (hx : QuadFraction x) (hy : QuadFraction y) :
    QuadFraction (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

/-- Every natural power of a quadratic fraction is a quadratic fraction. -/
theorem pow {x : ℝ} (hx : QuadFraction x) (n : ℕ) : QuadFraction (x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using one
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hx

/-- Every integer power of a quadratic fraction is a quadratic fraction. -/
theorem zpow {x : ℝ} (hx : QuadFraction x) (n : ℤ) : QuadFraction (x ^ n) := by
  cases n with
  | ofNat n =>
    change QuadFraction (x ^ (n : ℤ))
    rw [zpow_natCast]
    exact hx.pow n
  | negSucc n => simpa only [zpow_negSucc] using (hx.pow (n + 1)).inv

/-- A finite family of quadratic fractions admits a single positive natural denominator. -/
theorem common_denominator {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, QuadFraction (f i)) :
    ∃ (d : ℕ) (z : ι → ℤ × ℤ), 0 < d ∧ ∀ i, f i = quadValue (z i) / (d : ℝ) := by
  classical
  choose z d hd heq using hf
  refine ⟨∏ i, d i, fun i => ((∏ j ∈ Finset.univ.erase i, d j : ℕ) : ℤ) • z i,
    Finset.prod_pos (fun i _ => hd i), ?_⟩
  intro i
  have hprod : 0 < ∏ j ∈ Finset.univ.erase i, d j := Finset.prod_pos (fun j _ => hd j)
  rw [heq i, quad_value_zsmul, Int.cast_natCast,
    ← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i), Nat.cast_mul, mul_comm _ (quadValue _),
    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hprod.ne')]

end QuadFraction

end NLW
