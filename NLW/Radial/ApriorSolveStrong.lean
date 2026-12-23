module

public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Strong convergence of the operators does not pass to the limit equation

A remark on the limit passage of Section 5.6 (`τ → 0`). The equation `T n (S n y) = κ y` with
bounded solution operators `S n` passes to weak limits if the adjoints of `T n` converge strongly on
a separating set of tests (`NLW.exists_limit_solve_of_adjoint_tendsto`). It does not pass to the
limit if one only knows that the operators `T n` are uniformly bounded and converge strongly at
every point. The example is the sequence of coordinate functionals on square summable sequences.
-/

public section

open Filter
open scoped ENNReal Topology

namespace NLW

/-- The coordinate functionals on square summable sequences converge strongly to zero. -/
theorem tendsto_evalCLM_zero (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Tendsto (fun n ↦ lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n x) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n ↦ ‖x n‖ ^ (2 : ℝ≥0∞).toReal) atTop (𝓝 0) :=
    ((lp.memℓp x).summable (by norm_num)).tendsto_atTop_zero
  have h₂ := h₁.rpow_const (p := (2 : ℝ≥0∞).toReal⁻¹) (Or.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num)] at h₂
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (h₂.congr fun n ↦ ?_)
  exact Real.rpow_rpow_inv (norm_nonneg _) (by norm_num)

/-- Contractions `T n` which converge strongly to zero, with contractions `S n` such that
`T n (S n y) = y` for every `n`. The limit equation `0 (S₀ y) = y` has no solution operator. So in
`exists_limit_solve_of_adjoint_tendsto` the convergence of the adjoints cannot be replaced by
strong convergence of uniformly bounded operators. -/
theorem exists_strong_tendsto_zero_with_rightInverses :
    ∃ (T : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ) (S : ℕ → ℝ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2),
      (∀ n x, ‖T n x‖ ≤ ‖x‖) ∧ (∀ x, Tendsto (fun n ↦ T n x) atTop (𝓝 0)) ∧
      (∀ n y, ‖S n y‖ ≤ ‖y‖) ∧ (∀ n y, T n (S n y) = y) ∧
      ¬ ∃ S₀ : ℝ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2,
        ∀ y, (0 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ) (S₀ y) = y := by
  refine ⟨fun n ↦ lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n,
    fun n ↦ lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 n, fun n x ↦ ?_,
    tendsto_evalCLM_zero, fun n y ↦ ?_, fun n y ↦ ?_, ?_⟩
  · exact lp.norm_apply_le_norm two_ne_zero x n
  · rw [lp.singleContinuousLinearMap_apply]
    exact (lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := 2) two_pos n y).le
  · rw [lp.singleContinuousLinearMap_apply]
    exact lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 2 n y
  · rintro ⟨S₀, h⟩
    exact zero_ne_one (h 1)

end NLW
