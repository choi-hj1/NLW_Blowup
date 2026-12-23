module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The choice of the start of the slow solution

Section 4.5, Lemma 4.7. The start `s = ε² R` of the slow solution is chosen so late that the time
coefficient of the leading equation is positive. The lower bound of `R` which is used in
`eventually_exists_outerSlow_region` holds for all large `R`. -/

public section

open Filter Asymptotics
open scoped Topology

namespace NLW

/-- The condition on the start of the slow solution holds for all large `R`. -/
theorem eventually_outerSlowStart_mass (c₀ Γ : ℝ) : ∀ᶠ R : ℝ in atTop,
    4 * (4 * (|c₀| + Γ * (1 + Real.log R)) + 15 * Γ + 1) * (1 + Real.log R) ≤ R - 1 := by
  let k := 4 * (4 * |c₀| + 15 * Γ + 1)
  have h₀ : (fun _ : ℝ ↦ k + 16 * Γ) =o[atTop] (fun R : ℝ ↦ R) := isLittleO_const_id_atTop _
  have h₁ : (fun R : ℝ ↦ (k + 32 * Γ) * Real.log R) =o[atTop] (fun R : ℝ ↦ R) := Real.isLittleO_log_id_atTop.const_mul_left _
  have h₂ : (fun R : ℝ ↦ 16 * Γ * Real.log R ^ 2) =o[atTop] (fun R : ℝ ↦ R) :=
    (Real.isLittleO_pow_log_id_atTop (n := 2)).const_mul_left _
  filter_upwards [((h₀.add h₁).add h₂).bound (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop 2] with R hR hR₂
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hR₂] : 0 ≤ R)] at hR
  have h₃ : 4 * (4 * (|c₀| + Γ * (1 + Real.log R)) + 15 * Γ + 1) * (1 + Real.log R) =
      k + 16 * Γ + (k + 32 * Γ) * Real.log R + 16 * Γ * Real.log R ^ 2 := by
    simp only [k]
    ring
  rw [h₃]
  linarith only [(abs_le.mp hR).2, hR₂]

end NLW
