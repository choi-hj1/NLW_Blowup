module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Quartic remainders for pointwise limits of even functions -/

public section

open Filter Set
open scoped Topology

namespace NLW

/-- Every odd-order iterated derivative of an even real function vanishes at zero. -/
theorem iteratedDeriv_eq_zero_of_even_of_odd {g : ℝ → ℝ} (hg : Function.Even g)
    {n : ℕ} (hn : Odd n) : iteratedDeriv n g 0 = 0 := by
  have he : (fun x => g (-x)) = g := funext hg
  have h := iteratedDeriv_comp_neg n g 0
  rw [he, neg_zero, hn.neg_one_pow, neg_one_smul] at h
  exact CharZero.eq_neg_self_iff.mp h

/-- For an even `C⁴` real function, a bound on the fourth derivative controls
the error after subtracting the constant and quadratic Taylor terms. -/
theorem abs_sub_quadratic_le_of_even {g : ℝ → ℝ} {M x : ℝ}
    (hg : Function.Even g) (hC : ContDiff ℝ 4 g)
    (hbound : ∀ z : ℝ, |z| ≤ 1 → |iteratedDeriv 4 g z| ≤ M)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    |g x - g 0 - (iteratedDeriv 2 g 0 / 2) * x ^ 2| ≤ (M / 24) * x ^ 4 := by
  rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · simp
  have hne : (0 : ℝ) ≠ x := ne_of_lt hxpos
  obtain ⟨z, hz, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hne hC.contDiffOn
  have hz' : z ∈ Ioo (0 : ℝ) x := by
    simpa only [uIoo_of_le hxpos.le] using hz
  have hwithin (k : ℕ) (hk : k ≤ 3) :
      iteratedDerivWithin k g (uIcc 0 x) 0 = iteratedDeriv k g 0 := by
    apply iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne) _ left_mem_uIcc
    apply hC.contDiffAt.of_le
    exact_mod_cast hk.trans (by decide : (3 : ℕ) ≤ 4)
  have hone := iteratedDeriv_eq_zero_of_even_of_odd hg (n := 1) (by decide)
  have hthree := iteratedDeriv_eq_zero_of_even_of_odd hg (n := 3) (by decide)
  have hpoly : taylorWithinEval g 3 (uIcc 0 x) 0 x =
      g 0 + (iteratedDeriv 2 g 0 / 2) * x ^ 2 := by
    rw [taylor_within_apply]
    norm_num [Finset.sum_range_succ, hwithin, hone, hthree, Nat.factorial, smul_eq_mul]
    ring
  rw [hpoly] at hrem
  have heq : g x - g 0 - (iteratedDeriv 2 g 0 / 2) * x ^ 2 =
      iteratedDeriv 4 g z * x ^ 4 / 24 := by
    rw [sub_sub]
    simpa [Nat.factorial] using hrem
  have hx4 : 0 ≤ x ^ 4 := pow_nonneg hxpos.le _
  rw [heq, abs_div, abs_mul, abs_of_nonneg hx4, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 24)]
  calc
    |iteratedDeriv 4 g z| * x ^ 4 / 24 ≤ M * x ^ 4 / 24 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (hbound z (by rw [abs_of_pos hz'.1]; exact hz'.2.le.trans hx.2)) hx4)
        (by norm_num)
    _ = (M / 24) * x ^ 4 := by ring

/-- An eventual bound on the fourth derivatives of even approximants passes to a
quartic remainder for their pointwise limit, with the quadratic coefficient
specified by the right-hand limit of the normalized function at zero. -/
theorem abs_sub_quadratic_le_of_tendsto_even {g : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {M A : ℝ}
    (heven : ∀ᶠ T in atTop, Function.Even (g T))
    (hC : ∀ᶠ T in atTop, ContDiff ℝ 4 (g T))
    (hbound : ∀ᶠ T in atTop, ∀ z : ℝ, |z| ≤ 1 → |iteratedDeriv 4 (g T) z| ≤ M)
    (hlim : ∀ z ∈ Icc (0 : ℝ) 1, Tendsto (fun T => g T z) atTop (𝓝 (f z)))
    (hf0 : f 0 = 0)
    (hA : Tendsto (fun y => f y / y ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 A))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |f x - A * x ^ 2| ≤ (M / 24) * x ^ 4 := by
  rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · simp [hf0]
  have hz0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hquot (z : ℝ) (hz : z ∈ Ioc (0 : ℝ) 1) :
      Tendsto (fun T => (g T z - g T 0) / z ^ 2) atTop (𝓝 (f z / z ^ 2)) := by
    simpa only [hf0, sub_zero] using
      ((hlim z ⟨hz.1.le, hz.2⟩).sub (hlim 0 hz0)).div_const (z ^ 2)
  -- Comparing the two quotients cancels the quadratic Taylor coefficient at each T.
  have hcompare (y : ℝ) (hy : y ∈ Ioc (0 : ℝ) 1) :
      |f x / x ^ 2 - f y / y ^ 2| ≤ (M / 24) * (x ^ 2 + y ^ 2) := by
    apply le_of_tendsto ((hquot x ⟨hxpos, hx.2⟩).sub (hquot y hy)).abs
    filter_upwards [heven, hC, hbound] with T hevenT hCT hT
    have hnormalized (z : ℝ) (hz : z ∈ Ioc (0 : ℝ) 1) :
        |(g T z - g T 0) / z ^ 2 - iteratedDeriv 2 (g T) 0 / 2| ≤ (M / 24) * z ^ 2 := by
      have hz2 : 0 < z ^ 2 := pow_pos hz.1 _
      have h := abs_sub_quadratic_le_of_even hevenT hCT hT ⟨hz.1.le, hz.2⟩
      have heq : (g T z - g T 0) / z ^ 2 - iteratedDeriv 2 (g T) 0 / 2 =
          (g T z - g T 0 - (iteratedDeriv 2 (g T) 0 / 2) * z ^ 2) / z ^ 2 := by
        rw [div_sub' (ne_of_gt hz2), mul_comm (z ^ 2)]
      rw [heq, abs_div, abs_of_pos hz2, div_le_iff₀ hz2]
      convert h using 1
      ring
    calc
      _ ≤ |(g T x - g T 0) / x ^ 2 - iteratedDeriv 2 (g T) 0 / 2| +
          |(g T y - g T 0) / y ^ 2 - iteratedDeriv 2 (g T) 0 / 2| :=
        by
          rw [abs_sub_comm ((g T y - g T 0) / y ^ 2)]
          exact abs_sub_le _ _ _
      _ ≤ (M / 24) * x ^ 2 + (M / 24) * y ^ 2 :=
        add_le_add (hnormalized x ⟨hxpos, hx.2⟩) (hnormalized y hy)
      _ = (M / 24) * (x ^ 2 + y ^ 2) := (mul_add _ _ _).symm
  have hright : Tendsto (fun y : ℝ => (M / 24) * (x ^ 2 + y ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 ((M / 24) * x ^ 2)) := by
    have hy : Tendsto (fun y : ℝ => y) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_pow (by decide : 2 ≠ 0), add_zero] using
      tendsto_const_nhds.mul (tendsto_const_nhds.add (hy.pow 2))
  have hy : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  have h := le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hA).abs hright
    (hy.mono hcompare)
  have hx2 : 0 < x ^ 2 := pow_pos hxpos _
  calc
    |f x - A * x ^ 2| = |(f x / x ^ 2 - A) * x ^ 2| := by
      rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hx2)]
    _ = |f x / x ^ 2 - A| * x ^ 2 := by rw [abs_mul, abs_of_pos hx2]
    _ ≤ ((M / 24) * x ^ 2) * x ^ 2 := mul_le_mul_of_nonneg_right h hx2.le
    _ = (M / 24) * x ^ 4 := by ring

end NLW
