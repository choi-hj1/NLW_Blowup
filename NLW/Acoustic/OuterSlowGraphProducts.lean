module

public import NLW.Acoustic.OuterSlowWordLe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Products with one small factor

Section 6.3, for the proof of (6.9). The words of the sums of products which give the entries of the
connection of a moving graph: every product has one factor whose words are at most `η ≤ 1` and at
most seven factors whose words are at most `P ≥ 1`.
-/

public section

open Set
open scoped ContDiff

namespace NLW

local notation "E" => (ℝ × ℝ) × Space

namespace OuterSlowWordLe

variable {J P η : ℝ} {M : ℕ} {e : ℝ × E} {u : ℝ × E → ℝ} {s : Fin 4 → ℝ × E → ℝ}
  {X : Fin 4 → ℝ × E → ℝ}

private theorem one_le_two_pow (M : ℕ) : (1 : ℝ) ≤ 2 ^ M := one_le_pow₀ one_le_two

/-- The time component of a direction corrected by the shear. -/
theorem shear_sub (hP : 1 ≤ P) (hη : η ≤ 1) (hs : ∀ k, OuterSlowWordLe J M e η (s k))
    (hX : ∀ k, OuterSlowWordLe J M e P (X k)) {c : ℝ} (hc : |c| ≤ 1) :
    OuterSlowWordLe J M e (5 * 2 ^ M * P) (fun z ↦ c - ∑ k, s k z * X k z) := by
  have hB := one_le_two_pow M
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have h₁ : OuterSlowWordLe J M e (2 ^ M * P) (fun _ ↦ c) := const c (by
    rw [Real.norm_eq_abs]
    exact hc.trans (one_le_mul_of_one_le_of_one_le hB hP))
  have h₂ := OuterSlowWordLe.sum fun k ↦ (hs k).mul (hX k)
  refine (h₁.sub h₂).mono ?_
  have h₃ : (2 : ℝ) ^ M * (η * P) ≤ 2 ^ M * P :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hP₀ hη) (by positivity)
  rw [Fintype.card_fin]
  push_cast
  linarith only [h₃]

/-- The first signed column at a direction. -/
theorem first_column (hP : 1 ≤ P) (hη : η ≤ 1) (hu : OuterSlowWordLe J M e P u)
    (hs : ∀ k, OuterSlowWordLe J M e η (s k)) (hX : ∀ k, OuterSlowWordLe J M e P (X k)) {c : ℝ}
    (hc : |c| ≤ 1) :
    OuterSlowWordLe J M e (5 * (2 ^ M) ^ 2 * P ^ 2) (fun z ↦ -(u z * (c - ∑ k, s k z * X k z))) :=
  ((hu.mul (shear_sub hP hη hs hX hc)).neg).mono (by ring_nf; exact le_rfl)

/-- A sum over the section vectors with one small factor in every term. -/
theorem column_sum {A T : Fin 5 → ℝ × E → ℝ}
    (hA : ∀ a, OuterSlowWordLe J M e (5 * (2 ^ M) ^ 2 * P ^ 2) (A a))
    (hT : ∀ a, OuterSlowWordLe J M e (13 * (2 ^ M) ^ 4 * P ^ 3 * η) (T a)) :
    OuterSlowWordLe J M e (325 * (2 ^ M) ^ 7 * P ^ 5 * η) (fun z ↦ ∑ a, A a z * T a z) := by
  refine (OuterSlowWordLe.sum fun a ↦ (hA a).mul (hT a)).mono (le_of_eq ?_)
  rw [Fintype.card_fin]
  push_cast
  ring

/-- The derivative of the first column along one section vector. -/
theorem first_column_derivative (hP : 1 ≤ P) (hη : η ≤ 1) (hu : OuterSlowWordLe J M e P u)
    (hs : ∀ k, OuterSlowWordLe J M e η (s k)) (hX : ∀ k, OuterSlowWordLe J M e P (X k))
    {σ : ℝ × E → ℝ} {τ T : Fin 4 → ℝ × E → ℝ} (hσ : OuterSlowWordLe J M e η σ)
    (hτ : ∀ k, OuterSlowWordLe J M e η (τ k)) (hT : ∀ k, OuterSlowWordLe J M e η (T k)) {c : ℝ}
    (hc : |c| ≤ 1) :
    OuterSlowWordLe J M e (13 * (2 ^ M) ^ 4 * P ^ 3 * η) (fun z ↦
      u z * u z * σ z * (c - ∑ k, s k z * X k z) + u z * ∑ k, (τ k z * X k z + s k z * T k z)) := by
  have hB := one_le_two_pow M
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hη₀ : 0 ≤ η := hσ.nonneg
  have h₁ := ((hu.mul hu).mul hσ).mul (shear_sub hP hη hs hX hc)
  have h₂ := hu.mul (OuterSlowWordLe.sum fun k ↦ ((hτ k).mul (hX k)).add ((hs k).mul (hT k)))
  refine (h₁.add h₂).mono ?_
  rw [Fintype.card_fin]
  push_cast
  set B : ℝ := 2 ^ M
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have h₃ : B * (η * η) ≤ B * (η * P) := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hη.trans hP) hη₀) hB₀
  have h₄ : B * (P * (4 * (B * (η * P) + B * (η * η)))) ≤ 8 * (B ^ 2 * (P ^ 2 * η)) := by
    calc _ ≤ B * (P * (4 * (B * (η * P) + B * (η * P)))) := by gcongr
      _ = _ := by ring
  have h₅ : B ^ 2 * (P ^ 2 * η) ≤ B ^ 4 * (P ^ 3 * η) :=
    mul_le_mul (pow_le_pow_right₀ hB (by norm_num))
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP (by norm_num)) hη₀) (by positivity)
      (by positivity)
  calc _ = 5 * (B ^ 4 * (P ^ 3 * η)) + B * (P * (4 * (B * (η * P) + B * (η * η)))) := by ring
    _ ≤ 5 * (B ^ 4 * (P ^ 3 * η)) + 8 * (B ^ 4 * (P ^ 3 * η)) := by linarith only [h₄, h₅]
    _ = _ := by ring

end OuterSlowWordLe

end NLW
