module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Finite logarithmic coefficients for the inward velocity expansion

The velocity perturbation in Section 3.5 has zero constant coefficient. The coefficient identities
below use finite Cauchy products of its coefficient sequence over a commutative rational algebra.
-/

public section

open Finset
open scoped BigOperators

namespace NLW

variable {A : Type*}

/-- The degree-`n` coefficient of the `l`th Cauchy power of `R`. -/
@[expose] def cauchyPowCoeff [Semiring A] (R : ℕ → A) (l n : ℕ) : A :=
  match l with
  | 0 => if n = 0 then 1 else 0
  | l + 1 => ∑ j ∈ range (n + 1), R j * cauchyPowCoeff R l (n - j)

/-- The zeroth Cauchy power is the constant unit sequence. -/
@[simp] theorem cauchyPowCoeff_zero [Semiring A] (R : ℕ → A) (n : ℕ) :
    cauchyPowCoeff R 0 n = if n = 0 then 1 else 0 := rfl

/-- Multiply a Cauchy power by one further copy of the sequence. -/
theorem cauchyPowCoeff_succ [Semiring A] (R : ℕ → A) (l n : ℕ) :
    cauchyPowCoeff R (l + 1) n = ∑ j ∈ range (n + 1), R j * cauchyPowCoeff R l (n - j) :=
  rfl

/-- The first Cauchy power recovers the original sequence. -/
@[simp] theorem cauchyPowCoeff_one [Semiring A] (R : ℕ → A) (n : ℕ) :
    cauchyPowCoeff R 1 n = R n := by
  rw [cauchyPowCoeff_succ, sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_self n))]
  · simp only [Nat.sub_self, cauchyPowCoeff_zero, ite_true, mul_one]
  · intro j hj hjn
    have h : n - j ≠ 0 := by
      have := mem_range.mp hj
      omega
    simp only [cauchyPowCoeff_zero, ite_eq_right h, mul_zero]

/-- A sequence with zero constant coefficient has no coefficients below the power. -/
theorem cauchyPowCoeff_eq_zero_of_lt [Semiring A] {R : ℕ → A} (hR : R 0 = 0)
    {l n : ℕ} (hn : n < l) : cauchyPowCoeff R l n = 0 := by
  induction l generalizing n with
  | zero => omega
  | succ l ih =>
    rw [cauchyPowCoeff_succ]
    apply sum_eq_zero
    intro j hj
    by_cases hj0 : j = 0
    · simp only [hj0, hR, zero_mul]
    · have hjn := mem_range.mp hj
      rw [ih (n := n - j) (by omega), mul_zero]

/-- In degree `n`, a Cauchy power uses only sequence indices strictly below
`cutoff` when `n + 1 < cutoff + l` and both constant coefficients vanish. -/
theorem cauchyPowCoeff_eq_of_agree_below [Semiring A] {R R' : ℕ → A}
    (hR : R 0 = 0) (hR' : R' 0 = 0) {cutoff : ℕ}
    (h : ∀ j < cutoff, R j = R' j) {l n : ℕ} (hn : n + 1 < cutoff + l) :
    cauchyPowCoeff R l n = cauchyPowCoeff R' l n := by
  induction l generalizing n with
  | zero => simp only [cauchyPowCoeff_zero]
  | succ l ih =>
    rw [cauchyPowCoeff_succ, cauchyPowCoeff_succ]
    apply sum_congr rfl
    intro j hj
    by_cases hj0 : j = 0
    · simp only [hj0, hR, hR', zero_mul]
    · by_cases hj' : j < cutoff
      · rw [h j hj', ih (n := n - j) (by omega)]
      · have hdeg : n - j < l := by
          have := mem_range.mp hj
          omega
        rw [cauchyPowCoeff_eq_zero_of_lt hR hdeg, cauchyPowCoeff_eq_zero_of_lt hR' hdeg,
          mul_zero, mul_zero]

/-- In degree `i + 1`, the quadratic power has two endpoint contributions
involving index `i`. The remaining indices on both sides lie between `2` and `i - 1`. -/
theorem cauchyPowCoeff_two_succ [CommSemiring A] {R : ℕ → A} (hR : R 0 = 0)
    {i : ℕ} (hi : 2 ≤ i) :
    cauchyPowCoeff R 2 (i + 1) =
      R 1 * R i + R 1 * R i + ∑ j ∈ Ico 2 i, R j * R (i + 1 - j) := by
  rw [cauchyPowCoeff_succ]
  simp only [cauchyPowCoeff_one]
  rw [sum_range_succ _ (i + 1), Nat.sub_self, hR, mul_zero, add_zero,
    ← Nat.Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot (by omega : 0 < i + 1),
    hR, zero_mul, zero_add,
    sum_eq_sum_Ico_succ_bot (by omega), sum_Ico_succ_top hi]
  rw [show i + 1 - 1 = i by omega, show i + 1 - i = 1 by omega]
  ac_rfl

/-- The degree-`n` logarithmic coefficient of Section 3.5, summing the powers `2 ≤ l ≤ n` with
rational weight `(-1)^l / l` and input sequence `κR`. -/
@[expose] def logCoeff [CommRing A] [Algebra ℚ A] (κ : A) (R : ℕ → A) (n : ℕ) : A :=
  ∑ l ∈ Ico 2 (n + 1),
    algebraMap ℚ A ((-1 : ℚ) ^ l / (l : ℚ)) * cauchyPowCoeff (fun j => κ * R j) l n

variable [CommRing A] [Algebra ℚ A]

/-- The coefficient `T_i` agrees for two perturbations agreeing below index `i`. -/
theorem logCoeff_eq_of_agree_below (κ : A) {R R' : ℕ → A}
    (hR : R 0 = 0) (hR' : R' 0 = 0) {i : ℕ} (h : ∀ j < i, R j = R' j) :
    logCoeff κ R i = logCoeff κ R' i := by
  unfold logCoeff
  apply sum_congr rfl
  intro l hl
  have hl₂ := (mem_Ico.mp hl).1
  rw [cauchyPowCoeff_eq_of_agree_below (by rw [hR, mul_zero]) (by rw [hR', mul_zero])
    (fun j hj => congrArg (κ * ·) (h j hj)) (by omega)]

/-- The change in `T_{i+1}` is exactly `κ² R₁ (Rᵢ - Rᵢ')` when the input
sequences agree below `i`, for `i ≥ 2`. -/
theorem logCoeff_succ_sub_of_agree_below (κ : A) {R R' : ℕ → A}
    (hR : R 0 = 0) (hR' : R' 0 = 0) {i : ℕ} (hi : 2 ≤ i)
    (h : ∀ j < i, R j = R' j) :
    logCoeff κ R (i + 1) - logCoeff κ R' (i + 1) = κ ^ 2 * R 1 * (R i - R' i) := by
  have hκR : κ * R 0 = 0 := by rw [hR, mul_zero]
  have hκR' : κ * R' 0 = 0 := by rw [hR', mul_zero]
  have hhigher :
      (∑ l ∈ Ico 3 (i + 1 + 1),
        algebraMap ℚ A ((-1 : ℚ) ^ l / (l : ℚ)) *
          cauchyPowCoeff (fun j => κ * R j) l (i + 1)) =
      ∑ l ∈ Ico 3 (i + 1 + 1),
        algebraMap ℚ A ((-1 : ℚ) ^ l / (l : ℚ)) *
          cauchyPowCoeff (fun j => κ * R' j) l (i + 1) := by
    apply sum_congr rfl
    intro l hl
    have hl₃ := (mem_Ico.mp hl).1
    rw [cauchyPowCoeff_eq_of_agree_below hκR hκR'
      (fun j hj => congrArg (κ * ·) (h j hj)) (by omega)]
  have hmiddle :
      (∑ j ∈ Ico 2 i, (κ * R j) * (κ * R (i + 1 - j))) =
      ∑ j ∈ Ico 2 i, (κ * R' j) * (κ * R' (i + 1 - j)) := by
    apply sum_congr rfl
    intro j hj
    obtain ⟨hj₂, hji⟩ := mem_Ico.mp hj
    rw [h j hji, h (i + 1 - j) (by omega)]
  have hfirst : R' 1 = R 1 := (h 1 (by omega)).symm
  have hweight : algebraMap ℚ A ((-1 : ℚ) ^ (2 : ℕ) / ((2 : ℕ) : ℚ)) =
      algebraMap ℚ A (1 / 2 : ℚ) := by norm_num
  have hhalf : algebraMap ℚ A (1 / 2 : ℚ) + algebraMap ℚ A (1 / 2 : ℚ) = 1 := by
    rw [← map_add, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num, map_one]
  unfold logCoeff
  rw [sum_eq_sum_Ico_succ_bot (by omega : 2 < i + 1 + 1),
    sum_eq_sum_Ico_succ_bot (by omega : 2 < i + 1 + 1), hhigher, hweight,
    cauchyPowCoeff_two_succ (R := fun j => κ * R j) hκR hi,
    cauchyPowCoeff_two_succ (R := fun j => κ * R' j) hκR' hi]
  rw [hmiddle, hfirst]
  calc
    _ = (algebraMap ℚ A (1 / 2 : ℚ) + algebraMap ℚ A (1 / 2 : ℚ)) *
        (κ ^ 2 * R 1 * (R i - R' i)) := by ring
    _ = _ := by rw [hhalf, one_mul]

end NLW
