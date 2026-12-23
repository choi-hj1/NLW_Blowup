module

public import NLW.Angular.Potential

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The velocity of the time torus

Section 3.3: the time angles of the construction with `N` directions move with the velocity
`angularTime N`. In the units in which the torus has period one the velocity is `(2 π)⁻¹ •
angularTime N`. Its components are at most one, and the first one is not zero for `N ≥ 1`.

* `raySeed_velocity`: these facts.
-/

public section

namespace NLW

local notation "Angles" => ℝ × ℝ

/-- The velocity `(2 π)⁻¹ • angularTime N` of the torus of period one: its components have absolute
values with sum at most two, and the first one is not zero if `N ≥ 1`. -/
theorem raySeed_velocity {N : ℕ} (hN : 0 < N) {Ω : Angles}
    (hΩ : Ω = (2 * Real.pi)⁻¹ • angularTime N) :
    |Ω.1| + |Ω.2| ≤ 2 ∧ ‖Ω‖ ≤ 1 ∧ Ω.1 ≠ 0 := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpi : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  have hpi₁ : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [Real.two_le_pi])
  have h₂ : √2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have h₃ : (1 : ℝ) / (10 * N) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith only [hN']
  have h₄ : √2 / (10 * (N : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith only [hN', h₂]
  have h₅ : 0 ≤ (1 : ℝ) / (10 * N) := by positivity
  have h₆ : 0 ≤ √2 / (10 * (N : ℝ)) := by positivity
  have e₁ : |Ω.1| ≤ 1 := by
    rw [hΩ]
    change |(2 * Real.pi)⁻¹ * (1 / (10 * (N : ℝ)))| ≤ 1
    rw [abs_of_nonneg (mul_nonneg hpi h₅)]
    exact (mul_le_mul hpi₁ h₃ h₅ zero_le_one).trans_eq (one_mul 1)
  have e₂ : |Ω.2| ≤ 1 := by
    rw [hΩ]
    change |(2 * Real.pi)⁻¹ * (√2 / (10 * (N : ℝ)))| ≤ 1
    rw [abs_of_nonneg (mul_nonneg hpi h₆)]
    exact (mul_le_mul hpi₁ h₄ h₆ zero_le_one).trans_eq (one_mul 1)
  refine ⟨by linarith only [e₁, e₂], max_le e₁ e₂, ?_⟩
  rw [hΩ]
  have h₇ : 0 < (2 * Real.pi)⁻¹ * (1 / (10 * (N : ℝ))) := by positivity
  exact h₇.ne'

end NLW
