module

public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Interpolation of the first derivative on an interval

Let `D 0, D 1, …` be the successive derivatives of a function on `[0, 1]`. The first derivative is
bounded by the size of the function divided by a step `h ≤ 1/2`, plus a power of `h` times the size
of a derivative of high order. The constant depends on the order only.
-/

public section

open Set

namespace NLW

/-- The interpolation of the first derivative between a function and its second derivative. -/
theorem outerChart_landau_two {f f' f'' : ℝ → ℝ} {η L t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1 / 2)
    (h₁ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' s) (Icc 0 1) s)
    (h₂ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' s) (Icc 0 1) s)
    (hη : ∀ s ∈ Icc (0 : ℝ) 1, |f s| ≤ η) (hL : ∀ s ∈ Icc (0 : ℝ) 1, |f'' s| ≤ L)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : |f' s| ≤ 2 * η / t + t * L := by
  obtain ⟨s', hs', hst⟩ : ∃ s' ∈ Icc (0 : ℝ) 1, |s' - s| = t := by
    rcases le_total s (1 / 2) with h | h
    · exact ⟨s + t, ⟨by linarith [hs.1], by linarith⟩, by
        rw [add_sub_cancel_left, abs_of_pos ht]⟩
    · refine ⟨s - t, ⟨by linarith, by linarith [hs.2]⟩, ?_⟩
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos ht]
  have hL₀ : 0 ≤ L := (abs_nonneg _).trans (hL s hs)
  have hsub : uIcc s s' ⊆ Icc (0 : ℝ) 1 := (convex_Icc (0 : ℝ) 1).ordConnected.uIcc_subset hs hs'
  have hd (x : ℝ) (hx : x ∈ uIcc s s') : |x - s| ≤ t := by
    rw [← hst]
    exact abs_sub_left_of_mem_uIcc hx
  have hb (x : ℝ) (hx : x ∈ uIcc s s') : ‖f' x - f' s‖ ≤ L * t := by
    have h₃ := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le h₂ hL hs
      (hsub hx)
    exact h₃.trans (mul_le_mul_of_nonneg_left (hd x hx) hL₀)
  have hg (x : ℝ) (hx : x ∈ uIcc s s') :
      HasDerivWithinAt (fun x ↦ f x - f' s * x) (f' x - f' s) (uIcc s s') x := by
    have h₃ := ((h₁ x (hsub hx)).mono hsub).sub
      ((hasDerivWithinAt_id x (uIcc s s')).const_mul (f' s))
    rwa [mul_one] at h₃
  have h₄ := (convex_uIcc s s').norm_image_sub_le_of_norm_hasDerivWithin_le hg hb
    left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hst] at h₄
  have h₅ : f' s * (s' - s) = f s' - f s - (f s' - f' s * s' - (f s - f' s * s)) := by ring
  have h₆ : |f' s| * t ≤ η + η + L * t * t := by
    rw [← hst, ← abs_mul, h₅, hst]
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hη _ hs') (hη _ hs)))
      h₄)
  have h₇ : 2 * η / t + t * L = (η + η + L * t * t) / t := by
    field_simp
    ring
  rw [h₇, le_div_iff₀ ht]
  exact h₆

/-- The interpolation of the first derivative with a derivative of any order. -/
theorem exists_outerChart_landau (M : ℕ) : ∃ C ≥ (1 : ℝ), ∀ (D : ℕ → ℝ → ℝ) {η K h : ℝ},
    0 < h → h ≤ 1 / 2 →
    (∀ j ≤ M, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (D j) (D (j + 1) s) (Icc 0 1) s) →
    (∀ s ∈ Icc (0 : ℝ) 1, |D 0 s| ≤ η) → (∀ s ∈ Icc (0 : ℝ) 1, |D (M + 1) s| ≤ K) →
    ∀ s ∈ Icc (0 : ℝ) 1, |D 1 s| ≤ C * (η / h + h ^ M * K) := by
  induction M with
  | zero =>
    refine ⟨1, le_rfl, fun D η K h hh _ _ hη hK s hs ↦ ?_⟩
    have h₁ : 0 ≤ η := (abs_nonneg _).trans (hη s hs)
    rw [pow_zero, one_mul, one_mul]
    exact (hK s hs).trans (le_add_of_nonneg_left (div_nonneg h₁ hh.le))
  | succ M ih =>
    obtain ⟨C, hC, hih⟩ := ih
    have hC₀ : 0 < C := zero_lt_one.trans_le hC
    refine ⟨8 * C, by linarith, fun D η K h hh hh₁ hD hη hK ↦ ?_⟩
    have hcont : ContinuousOn (fun s ↦ |D 1 s|) (Icc 0 1) := fun s hs ↦
      (hD 1 (Nat.le_add_left 1 M) s hs).continuousWithinAt.abs
    obtain ⟨s₁, hs₁, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hcont
    have hS : ∀ s ∈ Icc (0 : ℝ) 1, |D 1 s| ≤ |D 1 s₁| := fun s hs ↦ hmax hs
    have h₂ := hih (fun j ↦ D (j + 1)) hh hh₁ (fun j hj ↦ hD (j + 1) (Nat.succ_le_succ hj)) hS hK
    have hη₀ : 0 ≤ η := (abs_nonneg _).trans (hη s₁ hs₁)
    have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK s₁ hs₁)
    have ht : 0 < h / (2 * C) := by positivity
    have ht₁ : h / (2 * C) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h₃ := outerChart_landau_two ht ht₁ (hD 0 (Nat.zero_le _)) (hD 1 (Nat.le_add_left 1 M)) hη
      h₂ hs₁
    have h₄ : 2 * η / (h / (2 * C)) + h / (2 * C) * (C * (|D 1 s₁| / h + h ^ M * K)) =
        4 * C * (η / h) + |D 1 s₁| / 2 + h ^ (M + 1) * K / 2 := by
      rw [pow_succ]
      field_simp
      ring
    rw [zero_add, h₄] at h₃
    have h₅ : 0 ≤ η / h := div_nonneg hη₀ hh.le
    have h₆ : 0 ≤ h ^ (M + 1) * K := mul_nonneg (pow_nonneg hh.le _) hK₀
    have h₇ : h ^ (M + 1) * K ≤ 8 * C * (h ^ (M + 1) * K) :=
      le_mul_of_one_le_left h₆ (by linarith)
    intro s hs
    refine (hS s hs).trans ?_
    rw [mul_add]
    linarith

end NLW
