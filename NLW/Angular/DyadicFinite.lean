module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import NLW.Angular.DyadicExponents
import NLW.Angular.DyadicSchur
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite weighted dyadic commutator estimates -/

public section

open Finset

namespace NLW

/-- Pointwise domination by a dyadic matrix yields a finite Euclidean norm bound
uniform in the row and column sets. -/
theorem sqrt_sum_sq_le_dyadic_of_le_sum (s t : Finset ℕ) (K : ℕ → ℕ → ℝ)
    (a b : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ m ∈ s, 0 ≤ a m)
    (hdom : ∀ m ∈ s, a m ≤ C * ∑ l ∈ t, K m l * b l)
    (hnear : ∀ m ∈ s, ∀ l ∈ t, m ≤ l + 1 ∧ l ≤ m + 1 → |K m l| ≤ 32)
    (hfar : ∀ m ∈ s, ∀ l ∈ t, ¬ (m ≤ l + 1 ∧ l ≤ m + 1) →
      |K m l| ≤ (2 : ℝ) ^ (-(2 * (↑(max m l) : ℤ)))) :
    Real.sqrt (∑ m ∈ s, a m ^ 2) ≤
      (292 / 3 : ℝ) * C * Real.sqrt (∑ l ∈ t, b l ^ 2) := by
  have henergy : (0 : ℝ) ≤ ∑ m ∈ s, a m ^ 2 :=
    Finset.sum_nonneg fun m _ => sq_nonneg (a m)
  have hsq : ∑ m ∈ s, a m ^ 2 ≤
      C * ∑ m ∈ s, ∑ l ∈ t, K m l * a m * b l := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    calc
      a m ^ 2 ≤ (C * ∑ l ∈ t, K m l * b l) * a m := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hdom m hm) (ha m hm)
      _ = _ := by
        rw [mul_assoc, Finset.sum_mul]
        simp only [mul_right_comm (K m _) (b _) (a m)]
  have hbilinear := abs_sum_mul_mul_le_dyadic s t K a b hnear hfar
  have hbound : ∑ m ∈ s, a m ^ 2 ≤
      ((292 / 3 : ℝ) * C * Real.sqrt (∑ l ∈ t, b l ^ 2)) *
        Real.sqrt (∑ m ∈ s, a m ^ 2) := by
    calc
      _ ≤ C * |∑ m ∈ s, ∑ l ∈ t, K m l * a m * b l| :=
        hsq.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC)
      _ ≤ C * ((292 / 3 : ℝ) * Real.sqrt (∑ m ∈ s, a m ^ 2) *
          Real.sqrt (∑ l ∈ t, b l ^ 2)) := mul_le_mul_of_nonneg_left hbilinear hC
      _ = _ := by ring
  rcases eq_or_lt_of_le henergy with hz | hp
  · rw [← hz, Real.sqrt_zero]
    positivity
  · exact (mul_le_mul_iff_of_pos_right (Real.sqrt_pos.2 hp)).mp
      ((Real.mul_self_sqrt henergy).le.trans hbound)

private theorem dyadic_near_weight_mul_le {m l : ℕ} {u : ℤ} (d : ℝ)
    (hnear : m ≤ l + 1 ∧ l ≤ m + 1) (hu₁ : -5 ≤ u) (hu₂ : u ≤ 5) :
    (2 : ℝ) ^ ((m : ℝ) * ((u : ℝ) - d + 1)) * (2 : ℝ) ^ ((m : ℝ) * (d - 1)) ≤
      32 * (2 : ℝ) ^ ((l : ℤ) * u) := by
  have hnear' : |(m : ℤ) - (l : ℤ)| ≤ 1 := by
    obtain ⟨hml, hlm⟩ := hnear
    rw [abs_le]
    omega
  have htwo : (0 : ℝ) < 2 := by norm_num
  calc
    _ = (2 : ℝ) ^ (((m : ℤ) - (l : ℤ)) * u) * (2 : ℝ) ^ ((l : ℤ) * u) := by
      rw [← Real.rpow_add htwo, ← zpow_add₀ htwo.ne', ← Real.rpow_intCast]
      congr 1
      push_cast
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← dyadic_near_exponent_eq (m : ℤ) (l : ℤ) u 0]
      exact dyadic_near_zpow_le hnear' hu₁ hu₂

private theorem dyadic_far_weight_mul_le {m l : ℕ} {u : ℤ} {d : ℝ}
    (hu₁ : -5 ≤ u) (hu₂ : u ≤ 5) (hd : -2 ≤ d) :
    (2 : ℝ) ^ ((m : ℝ) * ((u : ℝ) - d + 1)) *
        (2 : ℝ) ^ (-(10 * (↑(max m l) : ℤ))) ≤
      (2 : ℝ) ^ (-(2 * (↑(max m l) : ℤ))) * (2 : ℝ) ^ ((l : ℤ) * u) := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hweight : (2 : ℝ) ^ ((m : ℝ) * ((u : ℝ) - d + 1)) ≤
      (2 : ℝ) ^ ((m : ℤ) * (u + 1 - (-2))) := by
    rw [← Real.rpow_intCast]
    push_cast
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (by linarith only [hd]) (Nat.cast_nonneg m))
  have hexponent := dyadic_far_exponent_le
    (m := (m : ℤ)) (l := (l : ℤ)) (Int.natCast_nonneg m) (Int.natCast_nonneg l)
    hu₁ hu₂ (Or.inr rfl)
  rw [← Nat.cast_max] at hexponent
  refine (mul_le_mul_of_nonneg_right hweight (by positivity)).trans ?_
  rw [← zpow_add₀ htwo.ne', ← zpow_add₀ htwo.ne']
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- The finite block summation in the proof of Lemma B.2. Near blocks have the commutator gain of
one order at the output scale. Far blocks decay by ten powers of the larger scale. The estimate
applies to any finite sets of input and output shells. Once the block estimates hold, the summation
uses only the lower bound on `d`. -/
theorem dyadic_commutator_finite_l2_le {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (s t : Finset ℕ) (v : ℕ → E) (B : ℕ → ℕ → F)
    {u : ℤ} {d C : ℝ} (hu₁ : -5 ≤ u) (hu₂ : u ≤ 5)
    (hd₁ : -2 ≤ d) (_hd₂ : d ≤ 0) (hC : 0 ≤ C)
    (hnear : ∀ m ∈ s, ∀ l ∈ t, m ≤ l + 1 ∧ l ≤ m + 1 →
      ‖B m l‖ ≤ C * (2 : ℝ) ^ ((m : ℝ) * (d - 1)) * ‖v l‖)
    (hfar : ∀ m ∈ s, ∀ l ∈ t, l + 2 ≤ m ∨ m + 2 ≤ l →
      ‖B m l‖ ≤ C * (2 : ℝ) ^ (-(10 * (↑(max m l) : ℤ))) * ‖v l‖) :
    Real.sqrt (∑ m ∈ s, ((2 : ℝ) ^ ((m : ℝ) * ((u : ℝ) - d + 1)) *
      ‖∑ l ∈ t, B m l‖) ^ 2) ≤
      (292 / 3 : ℝ) * C * Real.sqrt (∑ l ∈ t, ((2 : ℝ) ^ ((l : ℤ) * u) * ‖v l‖) ^ 2) := by
  let K (m l : ℕ) : ℝ :=
    if m ≤ l + 1 ∧ l ≤ m + 1 then 32 else (2 : ℝ) ^ (-(2 * (↑(max m l) : ℤ)))
  refine sqrt_sum_sq_le_dyadic_of_le_sum s t K _ _ hC (fun _ _ => by positivity) ?_ ?_ ?_
  · intro m hm
    let w : ℝ := (2 : ℝ) ^ ((m : ℝ) * ((u : ℝ) - d + 1))
    have hw : 0 ≤ w := by dsimp only [w]; positivity
    change w * ‖∑ l ∈ t, B m l‖ ≤ C * ∑ l ∈ t, K m l * ((2 : ℝ) ^ ((l : ℤ) * u) * ‖v l‖)
    calc
      _ ≤ w * ∑ l ∈ t, ‖B m l‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw
      _ ≤ _ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun l hl => ?_
        by_cases h : m ≤ l + 1 ∧ l ≤ m + 1
        · simp only [K, ite_eq_left h]
          calc
            _ ≤ w * (C * (2 : ℝ) ^ ((m : ℝ) * (d - 1)) * ‖v l‖) :=
              mul_le_mul_of_nonneg_left (hnear m hm l hl h) hw
            _ = C * (w * (2 : ℝ) ^ ((m : ℝ) * (d - 1))) * ‖v l‖ := by ring
            _ ≤ C * (32 * (2 : ℝ) ^ ((l : ℤ) * u)) * ‖v l‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (dyadic_near_weight_mul_le d h hu₁ hu₂) hC)
                (norm_nonneg _)
            _ = _ := by ring
        · simp only [K, ite_eq_right h]
          calc
            _ ≤ w * (C * (2 : ℝ) ^ (-(10 * (↑(max m l) : ℤ))) * ‖v l‖) :=
              mul_le_mul_of_nonneg_left (hfar m hm l hl (by omega)) hw
            _ = C * (w * (2 : ℝ) ^ (-(10 * (↑(max m l) : ℤ)))) * ‖v l‖ := by ring
            _ ≤ C * ((2 : ℝ) ^ (-(2 * (↑(max m l) : ℤ))) *
                (2 : ℝ) ^ ((l : ℤ) * u)) * ‖v l‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (dyadic_far_weight_mul_le hu₁ hu₂ hd₁) hC)
                (norm_nonneg _)
            _ = _ := by ring
  · intro m _ l _ h
    simp only [K, ite_eq_left h]
    norm_num
  · intro m _ l _ h
    have hnonneg : 0 ≤ (2 : ℝ) ^ (-(2 * (↑(max m l) : ℤ))) := by positivity
    simp only [K, ite_eq_right h, abs_of_nonneg hnonneg, le_refl]

end NLW
