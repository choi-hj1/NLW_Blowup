module

public import NLW.Angular.ZonalDifference
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summable majorants for zonal heat coefficients -/

public section

namespace NLW

/-- On the positive time half-line the zonal heat weights are summable after
multiplication by any fixed power of the degree plus one. -/
theorem summable_pow_mul_zonalHeat {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (k : ℕ) :
    Summable (fun l : ℕ => ((l : ℝ) + 1) ^ k * Real.exp (-(zonalEigen r l) * s)) := by
  let c := r ^ 2 * s
  have hc : 0 < c := mul_pos (pow_pos hr _) hs
  have hg := Real.summable_pow_mul_exp_neg_nat_mul k hc
  have hg' : Summable (fun l : ℕ => ((l : ℝ) + 1) ^ k * Real.exp (-c * ((l : ℝ) + 1))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hg
  refine (hg'.mul_left (Real.exp c)).of_nonneg_of_le (fun _ => by positivity) fun l => ?_
  have harg : -(zonalEigen r l) * s ≤ c + -c * ((l : ℝ) + 1) := by
    unfold zonalEigen
    dsimp only [c]
    nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg r) hs.le) (sq_nonneg (l : ℝ))]
  have he := Real.exp_le_exp.mpr harg
  rw [Real.exp_add] at he
  calc
    _ ≤ ((l : ℝ) + 1) ^ k * (Real.exp c * Real.exp (-c * ((l : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := mul_left_comm _ _ _

/-- The Legendre multiplicity and any fixed powers of the eigenvalue and
degree retain summability for each positive time. -/
theorem summable_zonalHeat_weighted {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (j k : ℕ) :
    Summable (fun l : ℕ => (2 * (l : ℝ) + 1) * zonalEigen r l ^ j *
      ((l : ℝ) + 1) ^ k * Real.exp (-(zonalEigen r l) * s)) := by
  have hdom := (summable_pow_mul_zonalHeat hr hs (2 * j + k + 1)).mul_left (2 * (r ^ 2) ^ j)
  refine hdom.of_nonneg_of_le (fun l => ?_) (fun l => ?_)
  · unfold zonalEigen
    positivity
  · let d := (l : ℝ) + 1
    have hd : 0 ≤ d := by dsimp only [d]; positivity
    have hEig : 0 ≤ zonalEigen r l := by unfold zonalEigen; positivity
    have hEigupper : zonalEigen r l ≤ r ^ 2 * d ^ 2 := by
      unfold zonalEigen
      rw [mul_assoc, pow_two d]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd) (sq_nonneg r)
    have hpow : zonalEigen r l ^ j ≤ (r ^ 2) ^ j * d ^ (2 * j) := by
      simpa only [mul_pow, ← pow_mul] using pow_le_pow_left₀ hEig hEigupper j
    have hmul : 2 * (l : ℝ) + 1 ≤ 2 * d := by dsimp only [d]; linarith
    calc
      _ ≤ (2 * d) * ((r ^ 2) ^ j * d ^ (2 * j)) * d ^ k *
          Real.exp (-(zonalEigen r l) * s) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul hmul hpow (pow_nonneg hEig _) (mul_nonneg zero_le_two hd))
            (pow_nonneg hd _))
          (Real.exp_nonneg _)
      _ = _ := by
        change _ = 2 * (r ^ 2) ^ j * (d ^ (2 * j + k + 1) * Real.exp (-(zonalEigen r l) * s))
        rw [pow_add d (2 * j + k), pow_add d (2 * j) k, pow_one]
        ring

/-- The weighted heat coefficient at time `s` dominates the same coefficient
at every later time. -/
theorem abs_zonalHeat_weighted_le_at_start {r s t : ℝ} (hst : s ≤ t) (j k l : ℕ) :
    |(2 * (l : ℝ) + 1) * zonalEigen r l ^ j *
      ((l : ℝ) + 1) ^ k * Real.exp (-(zonalEigen r l) * t)| ≤
      (2 * (l : ℝ) + 1) * zonalEigen r l ^ j *
        ((l : ℝ) + 1) ^ k * Real.exp (-(zonalEigen r l) * s) := by
  have hEig : 0 ≤ zonalEigen r l := by unfold zonalEigen; positivity
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hst (neg_nonpos.mpr hEig))) (by positivity)

/-- A single summable sequence dominates the weighted coefficients at all
times at least the prescribed positive starting time. -/
theorem exists_summable_zonalHeat_majorant {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (j k : ℕ) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ (l : ℕ) (t : ℝ), s ≤ t →
      |(2 * (l : ℝ) + 1) * zonalEigen r l ^ j *
        ((l : ℝ) + 1) ^ k * Real.exp (-(zonalEigen r l) * t)| ≤ M l :=
  ⟨_, summable_zonalHeat_weighted hr hs j k,
    fun l _ ht => abs_zonalHeat_weighted_le_at_start ht j k l⟩

end NLW
