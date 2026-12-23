module

public import NLW.Radial.Interpolation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Iterated one-sided interpolation with power bounds -/

public section

open Set
open scoped ContDiff

namespace NLW

/-- For each derivative order and target power, a sufficiently small bound on the
function implies the target bound on its derivative, given rough bounds on the
derivatives on the interval to the right. -/
theorem exists_interpolated_iteratedDeriv_bound (m q : ℕ) :
    ∃ N : ℕ, q ≤ N ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℝ → ℝ) (x t : ℝ),
        ContDiff ℝ ∞ f → 0 < t → t ≤ 1 →
        (∀ s ∈ Icc x (x + m), |f s| ≤ A * t ^ N) →
        (∀ i ≤ m + 1, ∀ s ∈ Icc x (x + m), |iteratedDeriv i f s| ≤ B / t ^ i) →
        |iteratedDeriv m f x| ≤ C * t ^ q := by
  induction m generalizing q with
  | zero =>
    refine ⟨q, le_rfl, fun A _ hA _ => ⟨A, hA, fun f x t _ _ _ hf _ => ?_⟩⟩
    simpa only [iteratedDeriv_zero] using hf x ⟨le_rfl, by simp⟩
  | succ m ih =>
    obtain ⟨N, hN, hPrev⟩ := ih (2 * q + m + 2)
    refine ⟨N, by omega, fun A B hA hB => ?_⟩
    obtain ⟨C, hC, hPrevBound⟩ := hPrev A B hA hB
    refine ⟨2 * C + B, add_nonneg (mul_nonneg zero_le_two hC) hB, ?_⟩
    intro f x t hf ht ht₁ hsmall hrough
    let h := t ^ (q + m + 2)
    have hh : 0 < h := pow_pos ht _
    have hh₁ : h ≤ 1 := pow_le_one₀ ht.le ht₁
    have hsubset {y : ℝ} (hy : y ∈ Icc x (x + h)) :
        Icc y (y + m) ⊆ Icc x (x + (m + 1 : ℕ)) := by
      intro s hs
      refine ⟨hy.1.trans hs.1, hs.2.trans ?_⟩
      push_cast
      linarith only [hy.2, hh₁]
    have hnext {s : ℝ} (hs : s ∈ Icc x (x + h)) :
        s ∈ Icc x (x + (m + 1 : ℕ)) :=
      hsubset hs ⟨le_rfl, le_add_of_nonneg_right (Nat.cast_nonneg m)⟩
    have hlo (y : ℝ) (hy : y ∈ Icc x (x + h)) :
        |iteratedDeriv m f y| ≤ C * t ^ (2 * q + m + 2) :=
      hPrevBound f y t hf ht ht₁ (fun s hs => hsmall s (hsubset hy hs))
        (fun i hi s hs => hrough i (by omega) s (hsubset hy hs))
    have hhi (y : ℝ) (hy : y ∈ Icc x (x + h)) :
        |iteratedDeriv (m + 2) f y| ≤ B / t ^ (m + 2) :=
      hrough (m + 2) le_rfl y (hnext hy)
    have hfd : ContDiffOn ℝ (↑(m + 2 : ℕ) : ℕ∞ω) f univ :=
      (hf.of_le (by simp)).contDiffOn
    have hinterp := abs_iteratedDeriv_succ_le_of_bounds hh isOpen_univ
      (subset_univ _) hfd hlo hhi
    have hlow : 2 * (C * t ^ (2 * q + m + 2)) / h = 2 * C * t ^ q := by
      rw [show 2 * q + m + 2 = q + (q + m + 2) by omega, pow_add]
      change 2 * (C * (t ^ q * h)) / h = 2 * C * t ^ q
      field_simp [hh.ne']
    have hupp : h * (B / t ^ (m + 2)) = B * t ^ q := by
      dsimp only [h]
      rw [show q + m + 2 = q + (m + 2) by omega, pow_add]
      field_simp [pow_ne_zero (m + 2) ht.ne']
    rw [hlow, hupp, ← add_mul] at hinterp
    exact hinterp

end NLW
