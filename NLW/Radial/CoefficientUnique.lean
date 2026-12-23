module

public import NLW.Radial.SeriesJet

import Mathlib.Analysis.Real.Sqrt

/-! # Uniqueness of the coefficients in the radial expansion -/

public section

open Filter Set
open scoped BigOperators Topology

namespace NLW

private theorem radialTaylorValue_succ_eq (c : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    radialTaylorValue c (n + 1) t = radialTaylorValue (fun i => c (i + 1)) n t * t + c 0 := by
  unfold radialTaylorValue
  rw [Finset.sum_range_succ', pow_zero, mul_one, Finset.sum_mul]
  simp only [pow_succ, mul_assoc]

private theorem radialTaylorValue_at_zero (c : ℕ → ℝ) (n : ℕ) :
    radialTaylorValue c n 0 = c 0 := by
  cases n with
  | zero => simp only [radialTaylorValue, Nat.zero_add, Finset.sum_range_one, pow_zero, mul_one]
  | succ n => rw [radialTaylorValue_succ_eq, mul_zero, zero_add]

private theorem continuous_radialTaylorValue (c : ℕ → ℝ) (n : ℕ) :
    Continuous (radialTaylorValue c n) := by
  unfold radialTaylorValue
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_pow i)

private theorem radialTaylorValue_const_eq {c d : ℕ → ℝ} {n : ℕ} {C : ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0,
      |radialTaylorValue c n t - radialTaylorValue d n t| ≤ C * t ^ (n + 1)) :
    c 0 = d 0 := by
  have hleft := ((continuous_radialTaylorValue c n).sub
    (continuous_radialTaylorValue d n)).abs.continuousAt.continuousWithinAt
      (x := (0 : ℝ)) (s := Ioi 0)
  have hright : ContinuousWithinAt (fun t : ℝ => C * t ^ (n + 1)) (Ioi 0) 0 :=
    (continuous_const.mul (continuous_pow (n + 1))).continuousAt.continuousWithinAt
  have hzero := le_of_tendsto_of_tendsto hleft.tendsto hright.tendsto h
  change |radialTaylorValue c n 0 - radialTaylorValue d n 0| ≤ C * 0 ^ (n + 1) at hzero
  simp only [radialTaylorValue_at_zero, zero_pow (Nat.succ_ne_zero n), mul_zero] at hzero
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)

/-- If the difference of two degree-`n` radial Taylor polynomials is bounded by
`C * t ^ (n + 1)` near zero from the right, their coefficients agree through degree `n`. -/
theorem radialTaylorValue_coeff_eq_of_eventually_abs_sub_le {c d : ℕ → ℝ} {n : ℕ} {C : ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0,
      |radialTaylorValue c n t - radialTaylorValue d n t| ≤ C * t ^ (n + 1)) :
    ∀ i ≤ n, c i = d i := by
  induction n generalizing c d with
  | zero =>
    intro i hi
    simpa only [Nat.eq_zero_of_le_zero hi] using radialTaylorValue_const_eq h
  | succ n ih =>
    have hconst := radialTaylorValue_const_eq h
    intro i hi
    cases i with
    | zero => exact hconst
    | succ i =>
      have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
      have htail : ∀ᶠ t : ℝ in 𝓝[>] 0,
          |radialTaylorValue (fun j => c (j + 1)) n t -
            radialTaylorValue (fun j => d (j + 1)) n t| ≤ C * t ^ (n + 1) := by
        filter_upwards [h, hpos] with t ht htpos
        rw [radialTaylorValue_succ_eq, radialTaylorValue_succ_eq, hconst, add_sub_add_right_eq_sub,
          ← sub_mul, abs_mul, abs_of_pos htpos, pow_succ, ← mul_assoc] at ht
        exact le_of_mul_le_mul_right ht htpos
      exact ih htail i (Nat.le_of_succ_le_succ hi)

/-- The same coefficient uniqueness holds when the expansion variable is `ε ^ 2`
and the remainder bound holds for sufficiently small positive `ε`. -/
theorem radialTaylorValue_coeff_eq_of_eventually_abs_sub_le_sq {c d : ℕ → ℝ} {n : ℕ} {C : ℝ}
    (h : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      |radialTaylorValue c n (ε ^ 2) - radialTaylorValue d n (ε ^ 2)| ≤ C * (ε ^ 2) ^ (n + 1)) :
    ∀ i ≤ n, c i = d i := by
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hpos.mono fun t ht => Real.sqrt_pos.mpr ht⟩
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  apply radialTaylorValue_coeff_eq_of_eventually_abs_sub_le (C := C)
  filter_upwards [hsqrt.eventually h, hpos] with t ht htpos
  simpa only [Real.sq_sqrt htpos.le] using ht

end NLW
