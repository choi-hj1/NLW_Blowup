module

public import NLW.Radial.LogBasic
public import NLW.Radial.LogProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith

/-! # Quantitative bounds for logarithmic derivatives -/

public section

open Filter
open scoped BigOperators ContDiff Topology

namespace NLW

private theorem sum_cast_choose (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) = 2 ^ n := by
  exact_mod_cast Nat.sum_range_choose n

private theorem abs_choose_mul_le {n i : ℕ} {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |(n.choose i : ℝ) * a * b| ≤ n.choose i * (A * B) := by
  rw [mul_assoc, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)) (Nat.cast_nonneg _)

/-- Bounds on the logarithmic derivatives through order `n` of two smooth
functions control the derivative of order `n` of their product. -/
theorem abs_radialLogDeriv_mul_le (n : ℕ) {f g : ℝ → ℝ} {x A B : ℝ}
    (hx : 0 < x) (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (hA : ∀ i ≤ n, |radialLogDeriv i f x| ≤ A)
    (hB : ∀ i ≤ n, |radialLogDeriv i g x| ≤ B) :
    |radialLogDeriv n (fun k => f k * g k) x| ≤ 2 ^ n * A * B := by
  rw [radial_log_deriv_mul_of_contDiffAt n hx (hf.of_le (by simp)) (hg.of_le (by simp))]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A * B) := by
      refine Finset.sum_le_sum fun i hi => ?_
      exact abs_choose_mul_le (hA i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
        (hB (n - i) (Nat.sub_le n i))
    _ = _ := by rw [← Finset.sum_mul, sum_cast_choose, mul_assoc]

/-- A smooth denominator bounded below by one in absolute value and with logarithmic
derivatives bounded through order `n` has bounded reciprocal derivatives through order
`n` for the same logarithmic operator. -/
theorem exists_bound_radialLogDeriv_reciprocal (n : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℝ → ℝ) (x : ℝ), 0 < x → ContDiffAt ℝ ∞ f x →
      1 ≤ |f x| → (∀ i ≤ n, |radialLogDeriv i f x| ≤ A) →
      ∀ i ≤ n, |radialLogDeriv i (fun k => 1 / f k) x| ≤ C := by
  induction n with
  | zero =>
    refine ⟨1, zero_le_one, fun f x _ _ hf _ i hi => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hi
    rw [radial_log_deriv_zero, abs_div, abs_one]
    exact div_le_one_of_le₀ hf (zero_lt_one.trans_le hf).le
  | succ n ih =>
    obtain ⟨C, hC, hprev⟩ := ih
    let C' := (2 : ℝ) ^ (n + 1) * (A * C)
    refine ⟨max C C', hC.trans (le_max_left _ _), ?_⟩
    intro f x hx hf hfx hbound i hi
    let g := fun k => 1 / f k
    have hrec (j : ℕ) (hj : j ≤ n) : |radialLogDeriv j g x| ≤ C :=
      hprev f x hx hf hfx (fun k hk => hbound k (Nat.le_succ_of_le hk)) j hj
    rcases lt_or_eq_of_le hi with hi | rfl
    · exact (hrec i (Nat.le_of_lt_succ hi)).trans (le_max_left _ _)
    have hne : f x ≠ 0 := abs_pos.mp (zero_lt_one.trans_le hfx)
    have hg : ContDiffAt ℝ ∞ g x := contDiffAt_const.div hf hne
    have hlocal : (fun k => f k * g k) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [hf.continuousAt.eventually (eventually_ne_nhds hne)] with k hk
      have hfk : f k ≠ 0 := hk
      simp only [g, one_div, mul_inv_cancel₀ hfk]
    have hzero : radialLogDeriv (n + 1) (fun k => f k * g k) x = 0 := by
      rw [radial_log_deriv_congr_of_eventually_eq (n + 1) hlocal]
      exact radial_log_deriv_const_succ_at n 1 x
    let S : ℝ := ∑ k ∈ Finset.range (n + 1),
      ((n + 1).choose (k + 1) : ℝ) * radialLogDeriv (k + 1) f x *
        radialLogDeriv (n + 1 - (k + 1)) g x
    rw [radial_log_deriv_mul_of_contDiffAt (n + 1) hx (hf.of_le (by simp))
      (hg.of_le (by simp)), Finset.sum_range_succ'] at hzero
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      radial_log_deriv_zero] at hzero
    have hsum : f x * radialLogDeriv (n + 1) g x = -S := by
      change S + f x * radialLogDeriv (n + 1) g x = 0 at hzero
      linarith only [hzero]
    have hchoose : ∑ k ∈ Finset.range (n + 1), ((n + 1).choose (k + 1) : ℝ) ≤
        2 ^ (n + 1) := by
      have hcount := sum_cast_choose (n + 1)
      rw [Finset.sum_range_succ'] at hcount
      rw [← hcount]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hS : |S| ≤ C' := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ k ∈ Finset.range (n + 1), ((n + 1).choose (k + 1) : ℝ) * (A * C) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' : k < n + 1 := Finset.mem_range.mp hk
          exact abs_choose_mul_le (hbound (k + 1) (by omega))
            (hrec (n + 1 - (k + 1)) (by omega))
        _ ≤ C' := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right hchoose (mul_nonneg hA hC)
    have habs : |f x| * |radialLogDeriv (n + 1) g x| = |S| := by
      rw [← abs_mul, hsum, abs_neg]
    calc
      _ ≤ |f x| * |radialLogDeriv (n + 1) g x| := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hfx (abs_nonneg (radialLogDeriv (n + 1) g x))
      _ = |S| := habs
      _ ≤ C' := hS
      _ ≤ max C C' := le_max_right _ _

end NLW
