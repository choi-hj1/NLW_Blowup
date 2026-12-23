module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Seeley weights at negative dyadic nodes

Finite interpolation at one gives coefficients whose prefix product decays quadratically in
the dyadic exponent. A uniformly bounded tail product converges for each coefficient, and
dominated convergence preserves every interpolation moment.
-/

public section

open Filter Finset
open scoped BigOperators Topology

namespace NLW

private def seeleyNode (j : ℕ) : ℝ := -(2 : ℝ) ^ j

private noncomputable def seeleyFactor (j k : ℕ) : ℝ :=
  if j = k then 1 else (1 - seeleyNode k) / (seeleyNode j - seeleyNode k)

/-- Evaluation weights at one for Lagrange interpolation on the first `n`
negative dyadic nodes, extended by zero outside these nodes. -/
noncomputable def seeleyFiniteWeight (n j : ℕ) : ℝ :=
  if j < n then ∏ k ∈ range n, seeleyFactor j k else 0

private theorem seeleyNode_injective : Function.Injective seeleyNode := by
  intro j k h
  exact (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective (neg_injective h)

open Polynomial in
private theorem eval_seeley_basis (n j : ℕ) (x : ℝ) :
    eval x (∏ k ∈ (range n).erase j,
      C (seeleyNode j - seeleyNode k)⁻¹ * (X - C (seeleyNode k))) =
    ∏ k ∈ (range n).erase j, (x - seeleyNode k) / (seeleyNode j - seeleyNode k) := by
  simp only [eval_prod, eval_mul, eval_C, eval_sub, eval_X, div_eq_mul_inv, mul_comm]

/-- Finite Seeley weights reproduce evaluation at one on every monomial of degree below
the number of interpolation nodes. -/
theorem sum_seeleyFiniteWeight_mul_pow {n m : ℕ} (hm : m < n) :
    ∑ j ∈ range n, seeleyFiniteWeight n j * (-(2 : ℝ) ^ j) ^ m = 1 := by
  let basis (j : ℕ) : Polynomial ℝ := ∏ k ∈ (range n).erase j,
    Polynomial.C (seeleyNode j - seeleyNode k)⁻¹ * (Polynomial.X - Polynomial.C (seeleyNode k))
  let p : Polynomial ℝ := ∑ j ∈ range n, Polynomial.C (seeleyNode j ^ m) * basis j
  have hdegree (j : ℕ) (hj : j ∈ range n) : (basis j).natDegree ≤ n - 1 := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _k ∈ (range n).erase j, (1 : ℕ) := by
        apply sum_le_sum
        intro k _
        exact (Polynomial.natDegree_mul_le).trans (by simp)
      _ = n - 1 := by simp [card_erase_of_mem hj]
  have hp : p = Polynomial.X ^ m := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _
      (f := fun j : Fin n ↦ seeleyNode j) (seeleyNode_injective.comp Fin.val_injective)
    · intro j
      have hj : (j : ℕ) ∈ range n := mem_range.mpr j.isLt
      simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [sum_eq_single (j : ℕ)]
      · change seeleyNode j ^ m * Polynomial.eval (seeleyNode j) (basis j) = _
        dsimp only [basis]
        rw [eval_seeley_basis n j, prod_eq_one]
        · exact mul_one _
        · intro k hk
          exact div_self (sub_ne_zero.mpr (fun h ↦ (mem_erase.mp hk).1
            (seeleyNode_injective h).symm))
      · intro k hk hkj
        have he : Polynomial.eval (seeleyNode j) (basis k) = 0 := by
          dsimp only [basis]
          rw [eval_seeley_basis n k]
          exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm hkj, hj⟩) (by simp)
        rw [he, mul_zero]
      · exact fun h ↦ (h hj).elim
    · rw [Fintype.card_fin, Polynomial.natDegree_X_pow]
      have hpdegree : p.natDegree ≤ n - 1 := by
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro j hj
        exact Polynomial.natDegree_mul_le.trans (by simpa using hdegree j hj)
      exact max_lt (hpdegree.trans_lt (by omega)) hm
  have he := congrArg (Polynomial.eval (1 : ℝ)) hp
  simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow] at he
  refine Eq.trans (sum_congr rfl fun j hj ↦ ?_) he
  dsimp only [basis]
  rw [seeleyFiniteWeight, ite_eq_left (mem_range.mp hj), mul_comm, eval_seeley_basis n j]
  change seeleyNode j ^ m * _ = _
  congr 1
  rw [← mul_prod_erase (range n) (seeleyFactor j) hj, seeleyFactor, ite_eq_left rfl, one_mul]
  apply prod_congr rfl
  intro k hk
  exact ite_eq_right (Ne.symm (mem_erase.mp hk).1)

private theorem one_le_dyadic (j : ℕ) : (1 : ℝ) ≤ 2 ^ j :=
  one_le_pow₀ (by norm_num)

private theorem dyadic_gap (k d : ℕ) :
    (2 : ℝ) ^ k * 2 ^ d ≤ 2 ^ (k + 1 + d) - 2 ^ k := by
  rw [pow_add, pow_succ]
  have hy := mul_le_mul_of_nonneg_left (one_le_dyadic d)
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k)
  linarith only [hy]

private theorem seeley_prefix_factor (k d : ℕ) :
    |seeleyFactor (k + 1 + d) k| ≤ 2 / (2 : ℝ) ^ d := by
  rw [seeleyFactor, ite_eq_right (by omega), seeleyNode, seeleyNode, abs_div, sub_neg_eq_add,
    abs_of_nonneg (by positivity), neg_sub_neg, abs_sub_comm]
  have hgap := dyadic_gap k d
  have hpos : 0 < (2 : ℝ) ^ (k + 1 + d) - 2 ^ k :=
    lt_of_lt_of_le (by positivity) hgap
  rw [abs_of_pos hpos]
  calc
    _ ≤ (2 * (2 : ℝ) ^ k) / (2 ^ k * 2 ^ d) := by
      apply div_le_div₀
      · positivity
      · linarith only [one_le_dyadic k]
      · positivity
      · exact hgap
    _ = _ := by field_simp

private theorem seeley_tail_factor (j d : ℕ) :
    1 ≤ seeleyFactor j (j + 1 + d) ∧ seeleyFactor j (j + 1 + d) ≤
      Real.exp (2 / (2 : ℝ) ^ d) := by
  rw [seeleyFactor, ite_eq_right (by omega), seeleyNode, seeleyNode, sub_neg_eq_add, neg_sub_neg]
  have hgap := dyadic_gap j d
  have hpos : 0 < (2 : ℝ) ^ (j + 1 + d) - 2 ^ j :=
    lt_of_lt_of_le (by positivity) hgap
  have heq : (1 + (2 : ℝ) ^ (j + 1 + d)) / (2 ^ (j + 1 + d) - 2 ^ j) =
      1 + (1 + 2 ^ j) / (2 ^ (j + 1 + d) - 2 ^ j) := by
    field_simp [hpos.ne']
    ring
  rw [heq]
  constructor
  · have hn : 0 ≤ (1 + (2 : ℝ) ^ j) / (2 ^ (j + 1 + d) - 2 ^ j) :=
      div_nonneg (by positivity) hpos.le
    linarith only [hn]
  · have hb : (1 + (2 : ℝ) ^ j) / (2 ^ (j + 1 + d) - 2 ^ j) ≤ 2 / 2 ^ d := by
      calc
        _ ≤ (2 * (2 : ℝ) ^ j) / (2 ^ j * 2 ^ d) := by
          apply div_le_div₀
          · positivity
          · linarith only [one_le_dyadic j]
          · positivity
          · exact hgap
        _ = _ := by field_simp
    linarith only [hb, Real.add_one_le_exp (2 / (2 : ℝ) ^ d)]

private noncomputable def seeleyPrefix (j : ℕ) : ℝ :=
  ∏ k ∈ range j, seeleyFactor j k

private noncomputable def seeleyTail (j r : ℕ) : ℝ :=
  ∏ d ∈ range r, seeleyFactor j (j + 1 + d)

private noncomputable def seeleyDecay (j : ℕ) : ℝ :=
  ∏ d ∈ range j, 2 / (2 : ℝ) ^ d

private theorem seeleyDecay_nonneg (j : ℕ) : 0 ≤ seeleyDecay j :=
  prod_nonneg fun _ _ ↦ by positivity

private theorem abs_seeleyPrefix_le (j : ℕ) : |seeleyPrefix j| ≤ seeleyDecay j := by
  rw [seeleyPrefix, abs_prod, ← prod_range_reflect (fun k ↦ |seeleyFactor j k|) j]
  apply prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
  intro d hd
  have hj : j - 1 - d + 1 + d = j := by have := mem_range.mp hd; omega
  simpa only [hj] using seeley_prefix_factor (j - 1 - d) d

private theorem sum_dyadic_tail_bound (r : ℕ) :
    (∑ d ∈ range r, 2 / (2 : ℝ) ^ d) + 4 / (2 : ℝ) ^ r = 4 := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [sum_range_succ, pow_succ]
    have hhalf : (4 : ℝ) / (2 ^ r * 2) = 2 / 2 ^ r := by
      field_simp
      norm_num
    rw [hhalf, add_assoc, ← add_div, (by norm_num : (2 : ℝ) + 2 = 4)]
    exact ih

private theorem seeleyTail_nonneg (j r : ℕ) : 0 ≤ seeleyTail j r :=
  prod_nonneg fun d _ ↦ zero_le_one.trans (seeley_tail_factor j d).1

private theorem seeleyTail_le (j r : ℕ) : seeleyTail j r ≤ Real.exp 4 := by
  calc
    seeleyTail j r ≤ ∏ d ∈ range r, Real.exp (2 / (2 : ℝ) ^ d) :=
      prod_le_prod₀ (fun d _ ↦ zero_le_one.trans (seeley_tail_factor j d).1)
        (fun d _ ↦ (seeley_tail_factor j d).2)
    _ = Real.exp (∑ d ∈ range r, 2 / (2 : ℝ) ^ d) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp 4 := Real.exp_le_exp.mpr (by
      have hp : 0 ≤ 4 / (2 : ℝ) ^ r := by positivity
      linarith only [sum_dyadic_tail_bound r, hp])

private theorem seeleyTail_monotone (j : ℕ) : Monotone (seeleyTail j) := by
  apply monotone_nat_of_le_succ
  intro r
  rw [show seeleyTail j (r + 1) = seeleyTail j r * seeleyFactor j (j + 1 + r) from
    prod_range_succ _ r]
  exact le_mul_of_one_le_right (seeleyTail_nonneg j r) (seeley_tail_factor j r).1

private theorem seeleyFiniteWeight_split (j r : ℕ) :
    seeleyFiniteWeight (j + 1 + r) j = seeleyPrefix j * seeleyTail j r := by
  rw [seeleyFiniteWeight, ite_eq_left (by omega), prod_range_add, prod_range_succ]
  simp [seeleyPrefix, seeleyTail, seeleyFactor]

private theorem abs_seeleyFiniteWeight_le (n j : ℕ) :
    |seeleyFiniteWeight n j| ≤ Real.exp 4 * seeleyDecay j := by
  by_cases hj : j < n
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ n by omega)
    rw [seeleyFiniteWeight_split, abs_mul, abs_of_nonneg (seeleyTail_nonneg j r), mul_comm]
    exact mul_le_mul (seeleyTail_le j r) (abs_seeleyPrefix_le j)
      (abs_nonneg _) (Real.exp_pos _).le
  · rw [seeleyFiniteWeight, ite_eq_right hj, abs_zero]
    exact mul_nonneg (Real.exp_pos _).le (seeleyDecay_nonneg j)

/-- The limiting Lagrange evaluation weight at each negative dyadic node. -/
noncomputable def seeleyWeight (j : ℕ) : ℝ :=
  seeleyPrefix j * ⨆ r, seeleyTail j r

/-- Finite Lagrange evaluation weights converge coefficientwise to the Seeley weights. -/
theorem tendsto_seeleyFiniteWeight (j : ℕ) :
    Tendsto (fun n ↦ seeleyFiniteWeight n j) atTop (𝓝 (seeleyWeight j)) := by
  have htail := tendsto_atTop_ciSup (seeleyTail_monotone j)
    (show BddAbove (Set.range (seeleyTail j)) from
      ⟨Real.exp 4, by rintro _ ⟨r, rfl⟩; exact seeleyTail_le j r⟩)
  have hshift : Tendsto (fun n : ℕ ↦ n - (j + 1)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun r ↦
      ⟨j + 1 + r, fun n hn ↦ by omega⟩
  refine (tendsto_const_nhds.mul (htail.comp hshift)).congr' ?_
  filter_upwards [eventually_ge_atTop (j + 1)] with n hn
  change seeleyPrefix j * seeleyTail j (n - (j + 1)) = seeleyFiniteWeight n j
  rw [← seeleyFiniteWeight_split, Nat.add_sub_of_le hn]

private theorem abs_seeleyWeight_le_decay (j : ℕ) :
    |seeleyWeight j| ≤ Real.exp 4 * seeleyDecay j :=
  le_of_tendsto ((tendsto_seeleyFiniteWeight j).abs)
    (Eventually.of_forall fun n ↦ abs_seeleyFiniteWeight_le n j)

/-- The Seeley weights have quadratic-exponential decay. -/
theorem abs_seeleyWeight_le (j : ℕ) :
    |seeleyWeight j| ≤ Real.exp 4 * ((2 : ℝ) ^ j / 2 ^ (j * (j - 1) / 2)) := by
  have hdecay : seeleyDecay j = (2 : ℝ) ^ j / 2 ^ (j * (j - 1) / 2) := by
    rw [seeleyDecay, prod_div_distrib, prod_const, card_range, prod_pow_eq_pow_sum, sum_range_id]
  rw [← hdecay]
  exact abs_seeleyWeight_le_decay j

private theorem summable_seeley_majorant (m : ℕ) :
    Summable (fun j ↦ Real.exp 4 * seeleyDecay j * (2 : ℝ) ^ (j * m)) := by
  apply summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num)
  filter_upwards [eventually_ge_atTop (m + 2)] with j hj
  have hratio : (2 : ℝ) ^ m * (2 / 2 ^ j) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hp : (2 : ℝ) ^ (m + 2) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
    rw [pow_add] at hp
    linarith only [hp]
  have hnonneg (k : ℕ) :
      0 ≤ Real.exp 4 * seeleyDecay k * (2 : ℝ) ^ (k * m) :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (seeleyDecay_nonneg k)) (by positivity)
  rw [Real.norm_of_nonneg (hnonneg _), Real.norm_of_nonneg (hnonneg _),
    show seeleyDecay (j + 1) = seeleyDecay j * (2 / (2 : ℝ) ^ j) from prod_range_succ _ j,
    Nat.add_mul, one_mul, pow_add]
  calc
    _ = (Real.exp 4 * seeleyDecay j * (2 : ℝ) ^ (j * m)) * (2 ^ m * (2 / 2 ^ j)) := by ring
    _ ≤ _ := by
      rw [mul_comm (1 / 2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hratio (hnonneg j)

/-- The absolute Seeley weights are summable against every dyadic power. -/
theorem summable_abs_seeleyWeight_mul_pow (m : ℕ) :
    Summable (fun j ↦ |seeleyWeight j| * (2 : ℝ) ^ (j * m)) := by
  refine (summable_seeley_majorant m).of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
  exact mul_le_mul_of_nonneg_right (abs_seeleyWeight_le_decay j) (by positivity)

private theorem norm_seeley_moment_term (a : ℝ) (j m : ℕ) :
    ‖a * (-(2 : ℝ) ^ j) ^ m‖ = |a| * (2 : ℝ) ^ (j * m) := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
    abs_of_nonneg (show (0 : ℝ) ≤ 2 ^ j by positivity), pow_mul]

/-- Every signed dyadic moment of the Seeley weights equals one. -/
theorem hasSum_seeleyWeight_mul_pow (m : ℕ) :
    HasSum (fun j ↦ seeleyWeight j * (-(2 : ℝ) ^ j) ^ m) 1 := by
  have hlimit := tendsto_tsum_of_dominated_convergence (summable_seeley_majorant m)
    (fun j ↦ (tendsto_seeleyFiniteWeight j).mul_const ((-(2 : ℝ) ^ j) ^ m))
    (Eventually.of_forall fun n j ↦ by
      rw [norm_seeley_moment_term]
      exact mul_le_mul_of_nonneg_right (abs_seeleyFiniteWeight_le n j) (by positivity))
  have hfinite : ∀ᶠ n : ℕ in atTop,
      (∑' j, seeleyFiniteWeight n j * (-(2 : ℝ) ^ j) ^ m) = 1 := by
    filter_upwards [eventually_ge_atTop (m + 1)] with n hn
    rw [tsum_eq_sum (s := range n), sum_seeleyFiniteWeight_mul_pow (by omega : m < n)]
    intro j hj
    rw [seeleyFiniteWeight, ite_eq_right (fun h ↦ hj (mem_range.mpr h)), zero_mul]
  have hsum : Summable (fun j ↦ seeleyWeight j * (-(2 : ℝ) ^ j) ^ m) := by
    apply Summable.of_norm
    simpa only [norm_seeley_moment_term] using summable_abs_seeleyWeight_mul_pow m
  exact (tendsto_nhds_unique (hlimit.congr' hfinite) tendsto_const_nhds) ▸ hsum.hasSum

/-- A single sequence of Seeley weights reproduces all monomial moments and is
absolutely summable with every dyadic power weight. -/
theorem exists_seeley_weights :
    ∃ c : ℕ → ℝ, ∀ m : ℕ, HasSum (fun j : ℕ ↦ c j * (-(2 : ℝ) ^ j) ^ m) 1 ∧
      Summable (fun j ↦ |c j| * (2 : ℝ) ^ (j * m)) :=
  ⟨seeleyWeight, fun m ↦ ⟨hasSum_seeleyWeight_mul_pow m, summable_abs_seeleyWeight_mul_pow m⟩⟩

end NLW
