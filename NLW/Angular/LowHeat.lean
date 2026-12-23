module

public import NLW.Angular.ZonalOperator
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum

/-! # Compact low-frequency heat symbols -/

public section

open Filter
open scoped BigOperators ContDiff Topology

namespace NLW

/-- Multiplication by a real exponential preserves the differentiability order of a symbol. -/
theorem contDiff_exp_mul_symbol {n : WithTop ℕ∞} {g : ℝ → ℝ} (hg : ContDiff ℝ n g)
    (t : ℝ) : ContDiff ℝ n (fun x => Real.exp (t * x) * g x) :=
  ((contDiff_const.mul contDiff_id).exp).mul hg

/-- Beyond the cutoff all derivatives of the exponentially weighted symbol vanish.
This uses only the local vanishing of the symbol. -/
theorem iteratedDeriv_exp_mul_symbol_eq_zero {g : ℝ → ℝ} (hzero : ∀ x ≥ 2, g x = 0)
    (t : ℝ) (n : ℕ) {x : ℝ} (hx : 2 < x) :
    iteratedDeriv n (fun y => Real.exp (t * y) * g y) x = 0 := by
  have heq : (fun y => Real.exp (t * y) * g y) =ᶠ[𝓝 x] (0 : ℝ → ℝ) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    change Real.exp (t * y) * g y = 0
    rw [hzero y (show 2 < y from hy).le, mul_zero]
  rw [heq.iteratedDeriv_eq n, iteratedDeriv_const_zero]

/-- The Leibniz sum costs at most `2 ^ n` when the exponential rate has magnitude
at most one and every symbol derivative through order `n` is bounded by `B`. -/
theorem abs_iteratedDeriv_exp_mul_symbol_le {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ n g) (hzero : ∀ x ≥ 2, g x = 0) {B t : ℝ}
    (hB : ∀ x ≥ 0, ∀ k ≤ n, |iteratedDeriv k g x| ≤ B)
    (ht : |t| ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    |iteratedDeriv n (fun y => Real.exp (t * y) * g y) x| ≤ (2 : ℝ) ^ n * B * Real.exp 2 := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB x hx n le_rfl)
  by_cases hx₂ : x ≤ 2
  · have he : ContDiff ℝ n (fun y : ℝ => Real.exp (t * y)) :=
      (contDiff_const.mul contDiff_id).exp
    have hexp : Real.exp (t * x) ≤ Real.exp 2 :=
      Real.exp_le_exp.mpr ((mul_le_of_le_one_left hx (abs_le.mp ht).2).trans hx₂)
    have hterm (i : ℕ) :
        |(n.choose i : ℝ) * iteratedDeriv i (fun y => Real.exp (t * y)) x *
            iteratedDeriv (n - i) g x| ≤ (n.choose i : ℝ) * (B * Real.exp 2) := by
      rw [iteratedDeriv_exp_const_mul]
      simp only [abs_mul, abs_pow, Nat.abs_cast, abs_of_pos (Real.exp_pos _), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        |t| ^ i * (Real.exp (t * x) * |iteratedDeriv (n - i) g x|)
            ≤ 1 * (Real.exp 2 * B) :=
          mul_le_mul (pow_le_one₀ (abs_nonneg _) ht)
            (mul_le_mul hexp (hB x hx (n - i) (Nat.sub_le _ _))
              (abs_nonneg _) (Real.exp_pos _).le)
            (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) zero_le_one
        _ = B * Real.exp 2 := by rw [one_mul, mul_comm]
    rw [iteratedDeriv_fun_mul he.contDiffAt hg.contDiffAt]
    calc
      _ ≤ ∑ i ∈ Finset.range (n + 1),
          |(n.choose i : ℝ) * iteratedDeriv i (fun y => Real.exp (t * y)) x *
            iteratedDeriv (n - i) g x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (B * Real.exp 2) :=
        Finset.sum_le_sum fun i _ => hterm i
      _ = (2 : ℝ) ^ n * B * Real.exp 2 := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat,
          mul_assoc]
  · rw [iteratedDeriv_exp_mul_symbol_eq_zero hzero t n (lt_of_not_ge hx₂), abs_zero]
    exact mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hB₀) (Real.exp_pos _).le

/-- The exponentially weighted symbol satisfies the hypotheses of the compact
zonal symbol estimate with bound `16 * B * Real.exp 2`. -/
theorem exp_mul_compact_symbol_bounds {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g)
    (hzero : ∀ x ≥ 2, g x = 0) {B t : ℝ}
    (hB : ∀ x ≥ 0, |g x| ≤ B ∧ |deriv g x| ≤ B ∧ |deriv (deriv g) x| ≤ B ∧
      |deriv (deriv (deriv g)) x| ≤ B ∧ |deriv (deriv (deriv (deriv g))) x| ≤ B)
    (ht : |t| ≤ 1) :
    let m := fun x => Real.exp (t * x) * g x
    ContDiff ℝ 4 m ∧ (∀ x ≥ 2, m x = 0) ∧
      ∀ x ≥ 0, |m x| ≤ 16 * B * Real.exp 2 ∧ |deriv (deriv m) x| ≤ 16 * B * Real.exp 2 ∧
        |deriv (deriv (deriv m)) x| ≤ 16 * B * Real.exp 2 ∧
        |deriv (deriv (deriv (deriv m))) x| ≤ 16 * B * Real.exp 2 := by
  intro m
  refine ⟨contDiff_exp_mul_symbol hg t, fun x hx => ?_, ?_⟩
  · change Real.exp (t * x) * g x = 0
    rw [hzero x hx, mul_zero]
  have hiter (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (hk : k ≤ 4) : |iteratedDeriv k g x| ≤ B := by
    obtain ⟨h0, h1, h2, h3, h4⟩ := hB x hx
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk' with rfl | rfl | rfl | rfl | rfl
    · simpa only [iteratedDeriv_zero] using h0
    · simpa only [iteratedDeriv_one] using h1
    · simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using h2
    · simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using h3
    · simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using h4
  intro x hx
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB x hx).1
  have hbound (n : ℕ) (hn : n ≤ 4) : |iteratedDeriv n m x| ≤ 16 * B * Real.exp 2 := by
    have hgn : ContDiff ℝ n g := hg.of_le (by exact_mod_cast hn)
    refine (abs_iteratedDeriv_exp_mul_symbol_le hgn hzero
      (fun z hz k hk => hiter z hz k (hk.trans hn)) ht hx).trans ?_
    have hpow : (2 : ℝ) ^ n ≤ 16 :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn).trans_eq (by norm_num)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hB₀) (Real.exp_pos _).le
  exact ⟨by simpa only [iteratedDeriv_zero] using hbound 0 (by decide),
    by simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hbound 2 (by decide),
    by simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hbound 3 (by decide),
    by simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hbound 4 (by decide)⟩

/-- The finite zonal operator for the exponentially weighted cutoff is uniformly
bounded on continuous test functions for every rate of magnitude at most one. -/
theorem abs_zonalApply_exp_mul_compact_symbol_le {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g)
    (hzero : ∀ x ≥ 2, g x = 0) {B t : ℝ}
    (hB : ∀ x ≥ 0, |g x| ≤ B ∧ |deriv g x| ≤ B ∧ |deriv (deriv g) x| ≤ B ∧
      |deriv (deriv (deriv g)) x| ≤ B ∧ |deriv (deriv (deriv (deriv g))) x| ≤ B)
    (ht : |t| ≤ 1) {h : ℝ} (hh : 0 < h) (hh₂ : h ≤ 1 / 2) {L : ℕ}
    (hLlo : 2 ≤ (L : ℝ) * h) (hLhi : (L : ℝ) * h ≤ 3)
    {f : UnitSphere → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ z, |f z| ≤ M)
    (y : UnitSphere) :
    |zonalApply L (fun j => Real.exp (t * zonalEigen h j) * g (zonalEigen h j)) f y| ≤
      30618000000 * (16 * B * Real.exp 2) * M := by
  obtain ⟨hm, hmzero, hmB⟩ := exp_mul_compact_symbol_bounds hg hzero hB ht
  exact abs_zonalApply_compact_symbol_le hm hmzero hmB hh hh₂ hLlo hLhi hf hM y

end NLW
