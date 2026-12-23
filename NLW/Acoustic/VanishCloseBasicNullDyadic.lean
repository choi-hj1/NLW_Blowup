module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Dyadic averages of a multiplier

(8.15): the commutators with a frequency cutoff are supported on its transition. Here the transition
is spread over `N` dyadic scales. For a function `φ` with two moments on its derivative, the average
`N⁻¹ ∑ j < N, φ (2⁻ʲ x)` has a derivative of size `(C / N) (1 + ‖x‖)⁻¹`: the dyadic sum telescopes.

* `norm_fderiv_dyadicAverage_le`: the bound of the derivative.
* `norm_sub_le_of_fderiv_decay`: differences of a function with such a derivative.
-/

public section

noncomputable section

open Finset Metric Set
open scoped ContDiff SchwartzMap

namespace NLW

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The average of a function over the first `N` dyadic scales. -/
@[expose] def basicNullAverage (φ : E → G) (N : ℕ) (x : E) : G :=
  (N : ℝ)⁻¹ • ∑ j ∈ range N, φ (((2 : ℝ) ^ j)⁻¹ • x)

theorem contDiff_basicNullAverage {φ : E → G} {n : ℕ∞ω} (hφ : ContDiff ℝ n φ) (N : ℕ) :
    ContDiff ℝ n (basicNullAverage φ N) :=
  ContDiff.const_smul _ (ContDiff.sum fun _ _ ↦ hφ.comp (ContDiff.const_smul _ contDiff_id))

theorem basicNullAverage_zero {φ : E → G} {N : ℕ} (hN : 0 < N) : basicNullAverage φ N 0 = φ 0 := by
  have h : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [basicNullAverage, smul_zero, sum_const, card_range]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ h, one_smul]

theorem norm_basicNullAverage_le {φ : E → G} {A : ℝ} (hA : ∀ x, ‖φ x‖ ≤ A) (N : ℕ) (x : E) :
    ‖basicNullAverage φ N x‖ ≤ A := by
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  rw [basicNullAverage, norm_smul, norm_inv, Real.norm_of_nonneg (Nat.cast_nonneg N)]
  have h : ‖∑ j ∈ range N, φ (((2 : ℝ) ^ j)⁻¹ • x)‖ ≤ N * A :=
    (norm_sum_le _ _).trans ((sum_le_sum fun j _ ↦ hA _).trans_eq (by simp))
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using hA₀
  · rw [inv_mul_le_iff₀ (by exact_mod_cast hN)]
    exact h

/-- One dyadic scale is bounded by a telescoping difference. -/
theorem dyadic_scale_le {s ρ : ℝ} (hs : 0 < s) (hρ : 0 ≤ ρ) :
    s / (1 + (s * ρ) ^ 2) ≤ 4 * (s / (1 + s * ρ) - s / 2 / (1 + s / 2 * ρ)) := by
  have h₀ : 0 ≤ s * ρ := mul_nonneg hs.le hρ
  have h₁ : 0 < 1 + s * ρ := by linarith only [h₀]
  have h₂ : 0 < 2 + s * ρ := by linarith only [h₀]
  have h₃ : 0 < 1 + (s * ρ) ^ 2 := by positivity
  have he : s / (1 + s * ρ) - s / 2 / (1 + s / 2 * ρ) = s / ((1 + s * ρ) * (2 + s * ρ)) := by
    have : 1 + s / 2 * ρ = (2 + s * ρ) / 2 := by ring
    rw [this]
    field_simp
    ring
  rw [he, ← mul_div_assoc, div_le_div_iff₀ h₃ (mul_pos h₁ h₂)]
  have h : (1 + s * ρ) * (2 + s * ρ) ≤ 4 * (1 + (s * ρ) ^ 2) := by
    nlinarith only [sq_nonneg (s * ρ - 1), sq_nonneg (s * ρ)]
  calc s * ((1 + s * ρ) * (2 + s * ρ)) ≤ s * (4 * (1 + (s * ρ) ^ 2)) := mul_le_mul_of_nonneg_left h hs.le
    _ = 4 * s * (1 + (s * ρ) ^ 2) := by ring

/-- The dyadic sum of the decaying weights. -/
theorem sum_dyadic_scale_le {ρ : ℝ} (hρ : 0 ≤ ρ) (N : ℕ) :
    ∑ j ∈ range N, ((2 : ℝ) ^ j)⁻¹ / (1 + (((2 : ℝ) ^ j)⁻¹ * ρ) ^ 2) ≤ 4 / (1 + ρ) := by
  let g (j : ℕ) : ℝ := ((2 : ℝ) ^ j)⁻¹ / (1 + ((2 : ℝ) ^ j)⁻¹ * ρ)
  have hg (j : ℕ) : 0 ≤ g j := by positivity
  have h (j : ℕ) : ((2 : ℝ) ^ j)⁻¹ / (1 + (((2 : ℝ) ^ j)⁻¹ * ρ) ^ 2) ≤ 4 * (g j - g (j + 1)) := by
    have he : ((2 : ℝ) ^ (j + 1))⁻¹ = ((2 : ℝ) ^ j)⁻¹ / 2 := by rw [pow_succ, mul_inv, div_eq_mul_inv]
    have h := dyadic_scale_le (s := ((2 : ℝ) ^ j)⁻¹) (by positivity) hρ
    simpa only [g, he] using h
  calc _ ≤ ∑ j ∈ range N, 4 * (g j - g (j + 1)) := sum_le_sum fun j _ ↦ h j
    _ = 4 * (g 0 - g N) := by rw [← mul_sum, sum_range_sub']
    _ ≤ 4 * g 0 := by linarith only [hg N]
    _ = _ := by simp only [g, pow_zero, inv_one, one_mul, mul_one_div]

/-- The derivative of the dyadic average is of size `(C / N) (1 + ‖x‖)⁻¹`. -/
theorem norm_fderiv_dyadicAverage_le {φ : E → G} (hφ : Differentiable ℝ φ) {A : ℝ}
    (hA : ∀ x, ‖fderiv ℝ φ x‖ ≤ A) (hA₂ : ∀ x, ‖x‖ ^ 2 * ‖fderiv ℝ φ x‖ ≤ A) (N : ℕ) (x : E) :
    ‖fderiv ℝ (basicNullAverage φ N) x‖ ≤ 8 * A / N / (1 + ‖x‖) := by
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hd (j : ℕ) : HasFDerivAt (fun y : E ↦ φ (((2 : ℝ) ^ j)⁻¹ • y))
      (((2 : ℝ) ^ j)⁻¹ • fderiv ℝ φ (((2 : ℝ) ^ j)⁻¹ • x)) x := by
    have h := (hφ (((2 : ℝ) ^ j)⁻¹ • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (((2 : ℝ) ^ j)⁻¹))
    refine h.congr_fderiv ?_
    ext v
    simp
  have hs : HasFDerivAt (basicNullAverage φ N)
      ((N : ℝ)⁻¹ • ∑ j ∈ range N, ((2 : ℝ) ^ j)⁻¹ • fderiv ℝ φ (((2 : ℝ) ^ j)⁻¹ • x)) x :=
    (HasFDerivAt.fun_sum fun j _ ↦ hd j).const_smul _
  have hb (j : ℕ) : ‖((2 : ℝ) ^ j)⁻¹ • fderiv ℝ φ (((2 : ℝ) ^ j)⁻¹ • x)‖ ≤
      2 * A * (((2 : ℝ) ^ j)⁻¹ / (1 + (((2 : ℝ) ^ j)⁻¹ * ‖x‖) ^ 2)) := by
    have hj : (0 : ℝ) < ((2 : ℝ) ^ j)⁻¹ := by positivity
    have hn : ‖((2 : ℝ) ^ j)⁻¹ • x‖ = ((2 : ℝ) ^ j)⁻¹ * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hj.le]
    have h₁ := hA (((2 : ℝ) ^ j)⁻¹ • x)
    have h₂ := hA₂ (((2 : ℝ) ^ j)⁻¹ • x)
    rw [hn] at h₂
    rw [norm_smul, Real.norm_of_nonneg hj.le, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc _ = ((2 : ℝ) ^ j)⁻¹ * (‖fderiv ℝ φ (((2 : ℝ) ^ j)⁻¹ • x)‖ +
          (((2 : ℝ) ^ j)⁻¹ * ‖x‖) ^ 2 * ‖fderiv ℝ φ (((2 : ℝ) ^ j)⁻¹ • x)‖) := by ring
      _ ≤ ((2 : ℝ) ^ j)⁻¹ * (A + A) := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hj.le
      _ = _ := by ring
  rw [hs.fderiv, norm_smul, norm_inv, Real.norm_of_nonneg (Nat.cast_nonneg N)]
  calc _ ≤ (N : ℝ)⁻¹ * (2 * A * (4 / (1 + ‖x‖))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ ↦ hb j).trans ?_)
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_dyadic_scale_le (norm_nonneg x) N) (by positivity)
    _ = _ := by
        rw [div_div, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
        ring

/-- Differences of a function whose derivative has size `B (1 + ‖x‖)⁻¹`. -/
theorem norm_sub_le_of_fderiv_decay {m : E → G} (hm : Differentiable ℝ m) {B : ℝ}
    (hB : ∀ x, ‖fderiv ℝ m x‖ ≤ B / (1 + ‖x‖)) (x y : E) :
    ‖m y - m x‖ ≤ B * (‖y - x‖ * (1 + ‖y - x‖)) / (1 + ‖x‖) := by
  have hB₀ : 0 ≤ B := by
    have h := (norm_nonneg _).trans (hB 0)
    simpa using h
  have h := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := m)
    (C := B * (1 + ‖y - x‖) / (1 + ‖x‖)) (fun z _ ↦ hm z) (fun z hz ↦ ?_)
    (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_iff_norm.mpr le_rfl)
  · refine h.trans_eq ?_
    ring
  · refine (hB z).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hB₀
    have hz' : ‖z - x‖ ≤ ‖y - x‖ := mem_closedBall_iff_norm.mp hz
    have ht : ‖x‖ ≤ ‖z‖ + ‖z - x‖ := by
      have := norm_sub_le z (z - x)
      rwa [sub_sub_cancel] at this
    nlinarith only [hz', ht, mul_nonneg (norm_nonneg (y - x)) (norm_nonneg z)]

end NLW
