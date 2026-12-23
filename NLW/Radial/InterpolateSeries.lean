module

public import NLW.Radial.InterpolateOrder
public import NLW.Radial.SeriesJet
import NLW.Radial.Range
import NLW.Radial.SmoothRatio
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Interpolating derivatives of the radial series remainder -/

public section

open Set
open scoped BigOperators ContDiff

namespace NLW

/-- A sufficiently high-order approximation and rough radial derivative bounds
control each derivative of the remainder at any prescribed lower order. -/
theorem exists_interpolated_radial_series_bound (m j : ℕ) :
    ∃ N : ℕ, j + 1 ≤ N ∧
      ∀ (c : ℕ → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ {α L : ℝ} {v : ℝ → ℝ}, 0 < α → 0 < L → ContDiff ℝ ∞ v → ∀ ξ : ℝ,
            let κ := radialKappa α L
            let y := fun s => κ s * radialRatio α L v s
            let t := L * κ ξ
            0 < t → t ≤ 1 →
            (∀ s ∈ Icc ξ (ξ + m), |y s - radialTaylorValue c N (L * κ s)| ≤ A * t ^ N) →
            (∀ i ≤ m + 1, ∀ s ∈ Icc ξ (ξ + m), |iteratedDeriv i y s| ≤ B / t ^ i) →
            |iteratedDeriv m (fun s => y s - radialTaylorValue c j (L * κ s)) ξ| ≤
              C * t ^ (j + 1) := by
  obtain ⟨N, hN, hinterp⟩ := exists_interpolated_iteratedDeriv_bound m (j + 1)
  refine ⟨N, hN, ?_⟩
  intro c A B hA hB
  let P (i : ℕ) := ∑ k ∈ Finset.range (N + 1), |c k * (-2 * (k : ℝ)) ^ i|
  let D := ∑ i ∈ Finset.range (m + 2), P i
  have hP i : 0 ≤ P i := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => hP i
  obtain ⟨C, hC, hbound⟩ := hinterp A (B + D) hA (add_nonneg hB hD)
  refine ⟨C + P m, add_nonneg hC (hP m), ?_⟩
  intro α L v hα hL hv ξ κ y t ht ht₁ hsmall hrough
  let p (d : ℕ) := fun s => radialTaylorValue c d (L * κ s)
  have hy : ContDiff ℝ ∞ y := contDiff_radial_kappa_mul_ratio hα hL hv
  have hp (d : ℕ) : ContDiff ℝ ∞ (p d) := contDiff_radial_taylor_sum α L c d
  have hsub (i d : ℕ) (s : ℝ) :
      iteratedDeriv i (fun r => y r - p d r) s =
        iteratedDeriv i y s - iteratedDeriv i (p d) s :=
    iteratedDeriv_fun_sub ((hy.of_le (by simp)).contDiffAt)
      (((hp d).of_le (by simp)).contDiffAt)
  have hdiff (i : ℕ) (hi : i ≤ m + 1) (s : ℝ) (hs : s ∈ Icc ξ (ξ + m)) :
      |iteratedDeriv i (fun r => y r - p N r) s| ≤ (B + D) / t ^ i := by
    have hsτ : L * κ s ∈ Icc (0 : ℝ) 1 :=
      ⟨(mul_pos hL (radial_kappa_pos hα hL)).le,
        (mul_le_mul_of_nonneg_left (antitone_radial_kappa hα hL hs.1) hL.le).trans ht₁⟩
    have hPN : |iteratedDeriv i (p N) s| ≤ P i :=
      abs_iteratedDeriv_radialTaylorValue_le c N i hsτ
    have hPi : P i ≤ D :=
      Finset.single_le_sum (fun k _ => hP k)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    have hDdiv : D ≤ D / t ^ i :=
      (le_div_iff₀ (pow_pos ht i)).mpr (mul_le_of_le_one_right hD (pow_le_one₀ ht.le ht₁))
    rw [hsub]
    calc
      _ ≤ |iteratedDeriv i y s| + |iteratedDeriv i (p N) s| := abs_sub _ _
      _ ≤ B / t ^ i + D / t ^ i :=
        add_le_add (hrough i hi s hs) ((hPN.trans hPi).trans hDdiv)
      _ = (B + D) / t ^ i := (add_div _ _ _).symm
  have hhigh := hbound _ ξ t (hy.sub (hp N)) ht ht₁ hsmall hdiff
  have htail : |iteratedDeriv m (p N) ξ - iteratedDeriv m (p j) ξ| ≤
      P m * t ^ (j + 1) :=
    abs_iteratedDeriv_radialTaylorValue_sub_le c m (Nat.le_of_succ_le hN) ⟨ht.le, ht₁⟩
  rw [hsub] at hhigh ⊢
  exact ((abs_sub_le _ _ _).trans (add_le_add hhigh htail)).trans_eq (add_mul _ _ _).symm

end NLW
