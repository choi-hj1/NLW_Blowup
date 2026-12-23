module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted differences of zonal spectral multipliers -/

public section

namespace NLW

/-- The degree-`l` zonal eigenvalue with spectral scale `h`. -/
@[expose] def zonalEigen (h : ℝ) (l : ℕ) : ℝ :=
  h ^ 2 * (l : ℝ) * ((l : ℝ) + 1)

/-- First-order Taylor error for a real `C²` function with a globally bounded
second derivative. The bound follows from two applications of the mean value theorem. -/
theorem abs_taylor_first_order_le_of_abs_deriv_deriv_le {m : ℝ → ℝ} {B : ℝ}
    (hm : ContDiff ℝ 2 m) (hB : ∀ x, |deriv (deriv m) x| ≤ B) (x y : ℝ) :
    |m y - m x - deriv m x * (y - x)| ≤ B * (y - x) ^ 2 := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB x)
  have hderiv (z : ℝ) : |deriv m z - deriv m x| ≤ B * |z - x| := by
    simpa only [Real.norm_eq_abs] using
      (Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv m) (s := Set.univ)
        (fun w _ => hm.differentiable_deriv_two w)
        (fun w _ => (Real.norm_eq_abs _).trans_le (hB w))
        (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ x) (Set.mem_univ z))
  have hd : Differentiable ℝ m := hm.differentiable (by decide)
  have hrem :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z => m z - deriv m x * (z - x)) (f' := fun z => deriv m z - deriv m x)
      (s := Set.uIcc x y) (C := B * |y - x|)
      (fun z _ => ((hd z).hasDerivAt.sub
        (by simpa only [mul_one] using
          (((hasDerivAt_id' z).sub_const x).const_mul (deriv m x)))).hasDerivWithinAt)
      (fun z hz => (Real.norm_eq_abs _).trans_le
        ((hderiv z).trans (mul_le_mul_of_nonneg_left (Set.abs_sub_left_of_mem_uIcc hz) hB₀)))
      (convex_uIcc x y) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_self x, mul_zero, sub_zero,
    mul_assoc, ← sq, sq_abs] at hrem
  convert hrem using 2
  ring

/-- The Legendre-weighted difference of a zonal spectral multiplier is controlled
by its first two derivative bounds. The two signed linear Taylor terms combine
to a single term of size at most `2 * h ^ 2 * A`. At degree zero the predecessor
has weight zero. -/
theorem abs_zonal_weighted_diff_le {m : ℝ → ℝ} {A B : ℝ}
    (hm : ContDiff ℝ 2 m) (hA : ∀ x, |deriv m x| ≤ A)
    (hB : ∀ x, |deriv (deriv m) x| ≤ B) (h : ℝ) (l : ℕ) :
    |m (zonalEigen h l) -
      ((l : ℝ) * m (zonalEigen h (l - 1)) + ((l : ℝ) + 1) * m (zonalEigen h (l + 1))) /
        (2 * (l : ℝ) + 1)| ≤ 2 * h ^ 2 * A + 4 * h ^ 4 * ((l : ℝ) + 1) ^ 2 * B := by
  let x := zonalEigen h l
  let y := zonalEigen h (l - 1)
  let z := zonalEigen h (l + 1)
  let D : ℝ := 2 * (l : ℝ) + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hl : 0 ≤ (l : ℝ) := Nat.cast_nonneg l
  have hl₁ : 0 ≤ (l : ℝ) + 1 := by positivity
  have hp : y - x = -(2 * h ^ 2 * (l : ℝ)) := by
    dsimp [x, y]
    cases l with
    | zero => simp [zonalEigen]
    | succ l => simp only [Nat.succ_sub_one, zonalEigen, Nat.cast_succ]; ring
  have hn : z - x = 2 * h ^ 2 * ((l : ℝ) + 1) := by
    simp only [z, x, zonalEigen, Nat.cast_add, Nat.cast_one]
    ring
  have hlinear : (l : ℝ) * (y - x) + ((l : ℝ) + 1) * (z - x) = D * (2 * h ^ 2) := by
    rw [hp, hn]
    dsimp [D]
    ring
  let R (w : ℝ) := m w - m x - deriv m x * (w - x)
  let E := 4 * h ^ 4 * ((l : ℝ) + 1) ^ 2 * B
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB x)
  have hy : |R y| ≤ E := by
    refine (abs_taylor_first_order_le_of_abs_deriv_deriv_le hm hB x y).trans ?_
    rw [hp, neg_sq]
    have hsq : (2 * h ^ 2 * (l : ℝ)) ^ 2 ≤ (2 * h ^ 2 * ((l : ℝ) + 1)) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
    exact (mul_le_mul_of_nonneg_left hsq hB₀).trans_eq (by dsimp [E]; ring)
  have hz : |R z| ≤ E := by
    refine (abs_taylor_first_order_le_of_abs_deriv_deriv_le hm hB x z).trans_eq ?_
    rw [hn]
    dsimp [E]
    ring
  have hnum :
      (l : ℝ) * m y + ((l : ℝ) + 1) * m z - D * m x =
        D * (2 * h ^ 2 * deriv m x) + ((l : ℝ) * R y + ((l : ℝ) + 1) * R z) := by
    calc
      _ = deriv m x * ((l : ℝ) * (y - x) + ((l : ℝ) + 1) * (z - x)) +
          ((l : ℝ) * R y + ((l : ℝ) + 1) * R z) := by
        dsimp [D, R]
        ring
      _ = _ := by rw [hlinear]; ring
  have hrem : |(l : ℝ) * R y + ((l : ℝ) + 1) * R z| ≤ D * E := by
    calc
      _ ≤ |(l : ℝ) * R y| + |((l : ℝ) + 1) * R z| := abs_add_le _ _
      _ ≤ (l : ℝ) * E + ((l : ℝ) + 1) * E := by
        rw [abs_mul, abs_mul, abs_of_nonneg hl, abs_of_nonneg hl₁]
        exact add_le_add (mul_le_mul_of_nonneg_left hy hl) (mul_le_mul_of_nonneg_left hz hl₁)
      _ = D * E := by dsimp [D]; ring
  have hfirst : |D * (2 * h ^ 2 * deriv m x)| ≤ D * (2 * h ^ 2 * A) := by
    rw [abs_mul, abs_mul, abs_of_pos hD, abs_of_nonneg (show 0 ≤ 2 * h ^ 2 by positivity)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hA x) (by positivity)) hD.le
  change |m x - ((l : ℝ) * m y + ((l : ℝ) + 1) * m z) / D| ≤ 2 * h ^ 2 * A + E
  rw [abs_sub_comm]
  have hdiv :
      ((l : ℝ) * m y + ((l : ℝ) + 1) * m z) / D - m x =
        ((l : ℝ) * m y + ((l : ℝ) + 1) * m z - D * m x) / D := by
    field_simp [hD.ne']
  rw [hdiv, abs_div, abs_of_pos hD, div_le_iff₀ hD, hnum]
  calc
    _ ≤ |D * (2 * h ^ 2 * deriv m x)| + |(l : ℝ) * R y + ((l : ℝ) + 1) * R z| :=
      abs_add_le _ _
    _ ≤ D * (2 * h ^ 2 * A) + D * E := add_le_add hfirst hrem
    _ = (2 * h ^ 2 * A + E) * D := by ring

end NLW
