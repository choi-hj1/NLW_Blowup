module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Taylor

/-! # Local Taylor bounds at zero -/

public section

open scoped BigOperators ContDiff
open Set

namespace NLW

/-- Finite differentiability at zero gives a uniform Taylor remainder bound on a right-hand
interval, with coefficients from the ordinary iterated derivatives at zero. -/
theorem exists_taylor_bound_of_contDiffAt {f : ℝ → ℝ} (n : ℕ)
    (hf : ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞ω) f 0) :
    ∃ A d : ℝ, 0 < A ∧ 0 < d ∧ ∀ t ∈ Icc (0 : ℝ) d,
      |f t - ∑ i ∈ Finset.range (n + 1), ((i.factorial : ℝ)⁻¹ * iteratedDeriv i f 0) * t ^ i| ≤
        A * t ^ (n + 1) := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  have hd : 0 < r / 2 := half_pos hr
  have hsub : Icc (0 : ℝ) (r / 2) ⊆ s := by
    intro t ht
    apply hrs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt (half_lt_self hr)
  have hinterval : ContDiffOn ℝ ((n : ℕ∞ω) + 1) f (Icc (0 : ℝ) (r / 2)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hfs.mono hsub
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound hinterval
  refine ⟨max C 1, r / 2, zero_lt_one.trans_le (le_max_right C 1), hd, ?_⟩
  intro t ht
  have heval : taylorWithinEval f n (Icc (0 : ℝ) (r / 2)) 0 t =
      ∑ i ∈ Finset.range (n + 1), ((i.factorial : ℝ)⁻¹ * iteratedDeriv i f 0) * t ^ i := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : ContDiffAt ℝ i f 0 := hf.of_le (Nat.cast_le.mpr (Finset.mem_range.mp hi).le)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hd) hi' ⟨le_rfl, hd.le⟩,
      sub_zero]
    change ((i.factorial : ℝ)⁻¹ * t ^ i) * iteratedDeriv i f 0 = _
    exact mul_right_comm _ _ _
  have hbound := hC t ht
  rw [heval, Real.norm_eq_abs, sub_zero] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (pow_nonneg ht.1 _))

/-- A function smooth at zero with value one admits a normalized finite Taylor expansion with
a remainder bounded by the next power on a sufficiently small positive interval. -/
theorem exists_normalized_taylor_bound {f : ℝ → ℝ} (hf0 : f 0 = 1)
    (hf : ContDiffAt ℝ ∞ f 0) (n : ℕ) :
    ∃ (c : ℕ → ℝ) (A d : ℝ), c 0 = 1 ∧ 0 < A ∧ 0 < d ∧
      ∀ t : ℝ, 0 < t → t < d →
        |f t - ∑ i ∈ Finset.range (n + 1), c i * t ^ i| ≤ A * t ^ (n + 1) := by
  obtain ⟨A, d, hA, hd, hbound⟩ :=
    exists_taylor_bound_of_contDiffAt n (contDiffAt_infty.mp hf (n + 1))
  refine ⟨fun i => (i.factorial : ℝ)⁻¹ * iteratedDeriv i f 0, A, d, ?_, hA, hd, ?_⟩
  · simpa only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero] using hf0
  · exact fun t ht htd => hbound t ⟨ht.le, htd.le⟩

end NLW
