module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Localized integral balance and pointwise damping -/

public section

open MeasureTheory Set

namespace NLW

/-- On a measurable cell, a sufficiently large nonnegative balancing integral permits
a coefficient in `[0, 1/2]` that makes the total correction integrate to zero. -/
theorem exists_cell_balance {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {V : Set X} (hV : MeasurableSet V) {χ η : X → ℝ}
    (hχ : IntegrableOn χ V μ) (hη : IntegrableOn η V μ)
    (hχ_nonneg : ∀ x ∈ V, 0 ≤ χ x) (hη_nonneg : ∀ x ∈ V, 0 ≤ η x)
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (h : 2 * a * μ.real V + 2 * (C + 1) * (∫ x in V, χ x ∂μ) ≤
      (1 / 2) * (∫ x in V, η x ∂μ)) :
    ∃ b ∈ Icc (0 : ℝ) (1 / 2),
      (∫ x in V, (-2 * a - 2 * (C + 1) * χ x + b * η x) ∂μ) = 0 := by
  let cost := 2 * a * μ.real V + 2 * (C + 1) * (∫ x in V, χ x ∂μ)
  let capacity := ∫ x in V, η x ∂μ
  change cost ≤ (1 / 2) * capacity at h
  have hcost : 0 ≤ cost :=
    add_nonneg (mul_nonneg (mul_nonneg zero_le_two ha.le) measureReal_nonneg)
      (mul_nonneg (mul_nonneg zero_le_two (add_nonneg hC zero_le_one))
        (setIntegral_nonneg hV hχ_nonneg))
  have hcapacity : 0 ≤ capacity := setIntegral_nonneg hV hη_nonneg
  have integral_eq (b : ℝ) :
      (∫ x in V, (-2 * a - 2 * (C + 1) * χ x + b * η x) ∂μ) =
        -cost + b * capacity := by
    have hconst : Integrable (fun _ : X => -2 * a) (μ.restrict V) := integrable_const _
    have hχmul := hχ.const_mul (2 * (C + 1))
    have hsub : Integrable (fun x => -2 * a - 2 * (C + 1) * χ x) (μ.restrict V) :=
      hconst.sub hχmul
    rw [integral_add hsub (hη.const_mul b), integral_sub hconst hχmul,
      setIntegral_const, integral_const_mul, integral_const_mul, smul_eq_mul]
    dsimp only [cost, capacity]
    ring
  rcases hcapacity.eq_or_lt with hzero | hpos
  · have hcost_zero : cost = 0 := by
      rw [← hzero, mul_zero] at h
      exact le_antisymm h hcost
    refine ⟨0, ⟨le_rfl, by linarith⟩, ?_⟩
    rw [integral_eq, hcost_zero, neg_zero, zero_mul, add_zero]
  · refine ⟨cost / capacity, ⟨div_nonneg hcost hcapacity, (div_le_iff₀ hpos).2 h⟩, ?_⟩
    rw [integral_eq, div_mul_cancel₀ _ hpos.ne', neg_add_cancel]

/-- The cell correction gives the pointwise damping bound at both cutoff endpoints
and throughout the transition region. -/
theorem cell_balance_damping {a C lam χ η J b ℓ : ℝ}
    (hC : 0 ≤ C) (hlam_nonneg : 0 ≤ lam) (hlam_le : lam ≤ 1)
    (hχ : 0 ≤ χ) (_hη_nonneg : 0 ≤ η) (hη_le : η ≤ 1)
    (hη_off : lam < 1 → η = 0) (hχ_on : 0 < lam → lam < 1 → χ = 1)
    (hJ : J ≤ C) (hJ_zero : lam = 0 → J = 0) (hJ_one : lam = 1 → J ≤ -1)
    (hb : b ∈ Icc (0 : ℝ) (1 / 2)) (hℓ : 2 * ℓ ≤ a / 4) :
    2 * ℓ + J + (-2 * a - 2 * (C + 1) * χ + b * η) / 2 ≤ -3 * a / 4 := by
  have hχ_term : 0 ≤ 2 * (C + 1) * χ :=
    mul_nonneg (mul_nonneg zero_le_two (add_nonneg hC zero_le_one)) hχ
  rcases hlam_le.lt_or_eq with hlam_lt | hlam_one
  · rw [hη_off hlam_lt, mul_zero, add_zero]
    rcases hlam_nonneg.eq_or_lt with hlam_zero | hlam_pos
    · rw [hJ_zero hlam_zero.symm]
      linarith only [hℓ, hχ_term]
    · rw [hχ_on hlam_pos hlam_lt, mul_one]
      linarith only [hℓ, hJ]
  · have hbη : b * η ≤ 1 / 2 :=
      calc
        b * η ≤ b * 1 := mul_le_mul_of_nonneg_left hη_le hb.1
        _ = b := mul_one b
        _ ≤ 1 / 2 := hb.2
    linarith only [hℓ, hJ_one hlam_one, hχ_term, hbη]

end NLW
