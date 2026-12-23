module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Order.Compact

/-! # Power differences and reaction terms on compact sets -/

public section

namespace NLW

/-- On the interval `[-M, M]`, the `p`th natural power has difference bound
`p * M ^ (p - 1)` with respect to the absolute difference of its inputs, including `p = 0`. -/
theorem abs_pow_sub_pow_le_of_abs_le (p : ℕ) {a b M : ℝ}
    (_hM : 0 ≤ M) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |a ^ p - b ^ p| ≤ (p : ℝ) * M ^ (p - 1) * |a - b| := by
  have hmax : 0 ≤ max |a| |b| := (abs_nonneg a).trans (le_max_left _ _)
  have hpow := pow_le_pow_left₀ hmax (max_le ha hb) (p - 1)
  calc
    |a ^ p - b ^ p| ≤ |a - b| * (p : ℝ) * max |a| |b| ^ (p - 1) :=
      abs_pow_sub_pow_le a b p
    _ ≤ |a - b| * (p : ℝ) * M ^ (p - 1) :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
    _ = (p : ℝ) * M ^ (p - 1) * |a - b| := mul_rotate _ _ _

/-- The reaction term admits a quadratic bound for every multiplier `d`, with
coefficient `(1 + p * M ^ (p - 1)) / 2`. -/
theorem reaction_mul_le_of_abs_le (p : ℕ) {a b M : ℝ}
    (hM : 0 ≤ M) (ha : |a| ≤ M) (hb : |b| ≤ M) (d : ℝ) :
    (a - b - (a ^ p - b ^ p)) * d ≤
      ((1 + (p : ℝ) * M ^ (p - 1)) / 2) * ((a - b) ^ 2 + d ^ 2) := by
  let L : ℝ := (p : ℝ) * M ^ (p - 1)
  have hL : 0 ≤ 1 + L := add_nonneg zero_le_one
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM _))
  have hreaction : |a - b - (a ^ p - b ^ p)| ≤ (1 + L) * |a - b| := by
    calc
      _ ≤ |a - b| + |a ^ p - b ^ p| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (a - b) (-(a ^ p - b ^ p))
      _ ≤ |a - b| + L * |a - b| :=
        add_le_add_right (abs_pow_sub_pow_le_of_abs_le p hM ha hb) _
      _ = (1 + L) * |a - b| := by rw [add_mul, one_mul]
  have hyoung : |a - b| * |d| ≤ ((a - b) ^ 2 + d ^ 2) / 2 := by
    apply (le_div_iff₀ zero_lt_two).2
    simpa only [mul_comm _ (2 : ℝ), ← mul_assoc, sq_abs] using
      two_mul_le_add_sq |a - b| |d|
  calc
    _ ≤ |(a - b - (a ^ p - b ^ p)) * d| := le_abs_self _
    _ = |a - b - (a ^ p - b ^ p)| * |d| := abs_mul _ _
    _ ≤ ((1 + L) * |a - b|) * |d| := mul_le_mul_of_nonneg_right hreaction (abs_nonneg _)
    _ = (1 + L) * (|a - b| * |d|) := mul_assoc _ _ _
    _ ≤ (1 + L) * (((a - b) ^ 2 + d ^ 2) / 2) := mul_le_mul_of_nonneg_left hyoung hL
    _ = _ := by rw [← mul_div_assoc, div_mul_eq_mul_div₀]

variable {X : Type*} [TopologicalSpace X] {K : Set X} {u v : X → ℝ}

/-- Two continuous real functions on a compact set have a common nonnegative
bound for their absolute values. -/
theorem exists_common_abs_bound_of_isCompact (hK : IsCompact K)
    (hu : ContinuousOn u K) (hv : ContinuousOn v K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, |u x| ≤ M ∧ |v x| ≤ M := by
  have hcont : ContinuousOn (fun x => max |u x| |v x|) K :=
    continuous_max.comp_continuousOn' (hu.abs.prodMk hv.abs)
  obtain ⟨B, hB⟩ := hK.bddAbove_image hcont
  refine ⟨max 0 B, le_max_left _ _, fun x hx => ?_⟩
  have hxB : max |u x| |v x| ≤ B := hB ⟨x, hx, rfl⟩
  have hxM := hxB.trans (le_max_right 0 B)
  exact ⟨(le_max_left _ _).trans hxM, (le_max_right _ _).trans hxM⟩

/-- On a compact set, one absolute-value bound `M` for both functions gives the
same power difference bound at every point. -/
theorem exists_uniform_abs_pow_sub_pow_le_of_isCompact (p : ℕ) (hK : IsCompact K)
    (hu : ContinuousOn u K) (hv : ContinuousOn v K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K,
      |u x ^ p - v x ^ p| ≤ (p : ℝ) * M ^ (p - 1) * |u x - v x| := by
  obtain ⟨M, hM, hbound⟩ := exists_common_abs_bound_of_isCompact hK hu hv
  exact ⟨M, hM, fun x hx => abs_pow_sub_pow_le_of_abs_le p hM (hbound x hx).1 (hbound x hx).2⟩

/-- The reaction bound on a compact set holds for all points and all real
multipliers with one constant `C = (1 + p * M ^ (p - 1)) / 2`, where `M`
is a common absolute-value bound for the two functions. -/
theorem exists_uniform_reaction_mul_le_of_isCompact (p : ℕ) (hK : IsCompact K)
    (hu : ContinuousOn u K) (hv : ContinuousOn v K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ d : ℝ,
      (u x - v x - (u x ^ p - v x ^ p)) * d ≤ C * ((u x - v x) ^ 2 + d ^ 2) := by
  obtain ⟨M, hM, hbound⟩ := exists_common_abs_bound_of_isCompact hK hu hv
  refine ⟨(1 + (p : ℝ) * M ^ (p - 1)) / 2, ?_, fun x hx d => ?_⟩
  · exact div_nonneg
      (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM _))) zero_le_two
  · exact reaction_mul_le_of_abs_le p hM (hbound x hx).1 (hbound x hx).2 d

end NLW
