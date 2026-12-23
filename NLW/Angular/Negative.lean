module

public import NLW.Angular.Weights

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the quadratic and cubic angular interactions -/

public section

open scoped BigOperators

namespace NLW

/-- The quadratic and cubic contributions from the angular modes and their sum triples. -/
@[expose] noncomputable def angularInteraction (N : ℕ) (Λ a : ℝ) : ℝ :=
  a ^ 2 / 2 * (∑ i : AngularIndex N, angularDamping N Λ i) +
    ∑ i : Fin N, ∑ j : Fin N,
      threeWaveCoefficient a Λ (angularWaveVector N Λ (.inl i))
        (angularWaveVector N Λ (.inr (.inl j)))

private theorem sum_bounds_by_card {ι : Type*} [Fintype ι] (f : ι → ℝ) {lo hi : ℝ}
    (hf : ∀ i, lo ≤ f i ∧ f i ≤ hi) :
    (Fintype.card ι : ℝ) * lo ≤ (∑ i, f i) ∧
      (∑ i, f i) ≤ (Fintype.card ι : ℝ) * hi := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    And.intro (Finset.sum_le_sum (s := Finset.univ) fun i _ => (hf i).1)
      (Finset.sum_le_sum (s := Finset.univ) fun i _ => (hf i).2)

private theorem angular_cubic_sum_bounds {N : ℕ} (hN : 1 ≤ N) {Λ : ℝ} (hΛ : 4 ≤ Λ) :
    let S := ∑ i : Fin N, ∑ j : Fin N,
      threeWaveCoefficient 1 Λ (angularWaveVector N Λ (.inl i))
        (angularWaveVector N Λ (.inr (.inl j)))
    (-(Λ ^ 4 * (N : ℝ) ^ 2 / 2) ≤ S ∧ S ≤ -(Λ ^ 4 * (N : ℝ) ^ 2 / 12288)) := by
  let f := fun i j : Fin N =>
    threeWaveCoefficient 1 Λ (angularWaveVector N Λ (.inl i))
      (angularWaveVector N Λ (.inr (.inl j)))
  have hinner (i : Fin N) : (N : ℝ) * (-(Λ ^ 4 / 2)) ≤ (∑ j, f i j) ∧
      (∑ j, f i j) ≤ (N : ℝ) * (-(Λ ^ 4 / 12288)) := by
    simpa only [Fintype.card_fin, one_pow, one_mul] using
      sum_bounds_by_card (f i) (fun j => angular_three_wave_coefficient_bounds hN zero_le_one hΛ i j)
  obtain ⟨hlo, hhi⟩ := sum_bounds_by_card (fun i => ∑ j, f i j) hinner
  simp only [Fintype.card_fin] at hlo hhi
  exact ⟨(by linear_combination hlo), (by linear_combination hhi)⟩

/-- The interaction factors into its quadratic and cubic amplitude powers,
with positive coefficients bounded by absolute numerical constants. -/
theorem angular_interaction_normalized {N : ℕ} (hN : 1 ≤ N) {Λ : ℝ} (hΛ : 4 ≤ Λ) :
    ∃ c₂ c₃ : ℝ, 1 / 512 ≤ c₂ ∧ c₂ ≤ 10 ∧ 1 / 12288 ≤ c₃ ∧ c₃ ≤ 1 / 2 ∧
      ∀ D η : ℝ, 0 ≤ D → 0 ≤ η →
        angularInteraction N Λ (D * η / (Λ ^ 2 * (N : ℝ))) =
          (c₂ * D ^ 2 * η ^ 2 - c₃ * D ^ 3 * η ^ 3) / (Λ ^ 2 * (N : ℝ)) := by
  let Q := ∑ i : AngularIndex N, angularDamping N Λ i
  let S := ∑ i : Fin N, ∑ j : Fin N,
    threeWaveCoefficient 1 Λ (angularWaveVector N Λ (.inl i))
      (angularWaveVector N Λ (.inr (.inl j)))
  let c₂ := Q / (2 * Λ ^ 2 * (N : ℝ))
  let c₃ := -S / (Λ ^ 4 * (N : ℝ) ^ 2)
  have hΛpos : 0 < Λ := (by norm_num : (0 : ℝ) < 4).trans_le hΛ
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hd₂ : 0 < 2 * Λ ^ 2 * (N : ℝ) := by positivity
  have hd₃ : 0 < Λ ^ 4 * (N : ℝ) ^ 2 := by positivity
  have hCardLo : (N : ℝ) ≤ (Fintype.card (AngularIndex N) : ℝ) := by
    exact_mod_cast (show N ≤ Fintype.card (AngularIndex N) by rw [card_angular_index hN]; omega)
  have hCardHi : (Fintype.card (AngularIndex N) : ℝ) ≤ 4 * (N : ℝ) := by
    exact_mod_cast (show Fintype.card (AngularIndex N) ≤ 4 * N by rw [card_angular_index hN]; omega)
  obtain ⟨hQlo, hQhi⟩ := sum_bounds_by_card (fun i => angularDamping N Λ i)
    (angular_damping_bounds hN Λ)
  obtain ⟨hSlo, hShi⟩ := angular_cubic_sum_bounds hN hΛ
  refine ⟨c₂, c₃, ?_, ?_, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ hd₂).mpr
    calc
      _ = (N : ℝ) * (Λ ^ 2 / 256) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hCardLo (by positivity)).trans hQlo
  · apply (div_le_iff₀ hd₂).mpr
    calc
      Q ≤ _ := hQhi
      _ ≤ (4 * (N : ℝ)) * (5 * Λ ^ 2) := mul_le_mul_of_nonneg_right hCardHi (by positivity)
      _ = _ := by ring
  · apply (le_div_iff₀ hd₃).mpr
    change S ≤ -(Λ ^ 4 * (N : ℝ) ^ 2 / 12288) at hShi
    linarith only [hShi]
  · apply (div_le_iff₀ hd₃).mpr
    change -(Λ ^ 4 * (N : ℝ) ^ 2 / 2) ≤ S at hSlo
    linear_combination hSlo
  · intro D η _ _
    let a := D * η / (Λ ^ 2 * (N : ℝ))
    have hscale (u v : ℝ × ℝ) :
        threeWaveCoefficient a Λ u v = a ^ 3 * threeWaveCoefficient 1 Λ u v := by
      unfold threeWaveCoefficient
      ring
    change angularInteraction N Λ a = _
    simp only [angularInteraction, hscale, ← Finset.mul_sum]
    change a ^ 2 / 2 * Q + a ^ 3 * S = _
    dsimp only [a, c₂, c₃]
    field_simp [hΛpos.ne', hNpos.ne']
    ring

/-- A fixed numerical amplitude gives the required negative interaction at full envelope. -/
theorem angular_interaction_negative {N : ℕ} (hN : 1 ≤ N) {Λ : ℝ} (hΛ : 4 ≤ Λ) :
    angularInteraction N Λ (245760 / (Λ ^ 2 * (N : ℝ))) ≤
      -(1 / (Λ ^ 2 * (N : ℝ))) := by
  obtain ⟨c₂, c₃, _, h₂, h₃, _, hnorm⟩ := angular_interaction_normalized hN hΛ
  have hΛpos : 0 < Λ := (by norm_num : (0 : ℝ) < 4).trans_le hΛ
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden : 0 < Λ ^ 2 * (N : ℝ) := by positivity
  have hvalue := hnorm 245760 1 (by norm_num) zero_le_one
  simp only [mul_one, one_pow] at hvalue
  rw [hvalue, ← neg_div]
  refine div_le_div_of_nonneg_right ?_ hden.le
  calc
    _ ≤ 10 * 245760 ^ 2 - (1 / 12288) * 245760 ^ 3 :=
      sub_le_sub (mul_le_mul_of_nonneg_right h₂ (by norm_num))
        (mul_le_mul_of_nonneg_right h₃ (by norm_num))
    _ ≤ _ := by norm_num

/-- A bounded envelope keeps each amplitude times its radial frequency of order `D / N`. -/
theorem angular_amplitude_mul_radial_le {N : ℕ} (hN : 1 ≤ N) {Λ D η : ℝ}
    (hΛ : 0 < Λ) (hD : 0 ≤ D) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) (i : AngularIndex N) :
    (D * η / (Λ ^ 2 * (N : ℝ))) * angularRadial N Λ i ≤ 5 * D / (N : ℝ) := by
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  calc
    _ ≤ (D * η / (Λ ^ 2 * (N : ℝ))) * (5 * Λ ^ 2) :=
      mul_le_mul_of_nonneg_left (angular_radial_bounds hN Λ i).2 (by positivity)
    _ = (5 * D * η) / (N : ℝ) := by
      field_simp [hΛ.ne', hNpos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (mul_nonneg (by norm_num) hD) hη₁) hNpos.le

end NLW
