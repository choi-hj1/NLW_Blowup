module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! # Solving a perturbed equation from an a priori bound

Section 5.6, step 2 of the proof of Proposition 5.3. The inverse `G` of the unperturbed operator and
a bounded perturbation `T` lead to the equation `y + T (G y) = f` for the source `y`. The a priori
bound is assumed along the whole segment `s T`, `0 ≤ s ≤ 1`, for a dense set of sources. The
equation is then solved by continuation in `s` with a uniform step. No compactness is assumed, but
the bound is needed for every `s` in the segment and not only for `s = 1`.
-/

public section

open Set

namespace NLW

section Continuation

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- One step of the continuation. If `1 + s A` is invertible and bounded below by `M⁻¹`, then
`1 + t A` is invertible for `|s - t| ‖A‖ M < 1`. -/
theorem isUnit_one_add_smul_of_isUnit {A : Y →L[ℝ] Y} {M s t : ℝ} (hM : 0 ≤ M)
    (hs : ∀ y, ‖y‖ ≤ M * ‖y + s • A y‖) (hu : IsUnit (1 + s • A))
    (hst : |s - t| * (‖A‖ * M) < 1) : IsUnit (1 + t • A) := by
  obtain ⟨u, hu⟩ := hu
  have hinv : ‖(↑u⁻¹ : Y →L[ℝ] Y)‖ ≤ M := by
    refine ContinuousLinearMap.opNorm_le_bound _ hM fun y ↦ ?_
    have h₁ : (u : Y →L[ℝ] Y) ((↑u⁻¹ : Y →L[ℝ] Y) y) = y :=
      congrArg (fun B : Y →L[ℝ] Y ↦ B y) u.mul_inv
    rw [hu] at h₁
    exact (hs _).trans_eq (congrArg (fun z ↦ M * ‖z‖) h₁)
  have hsmall : ‖(s - t) • ((↑u⁻¹ : Y →L[ℝ] Y) * A)‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hst
    rw [mul_comm ‖A‖ M]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hinv (norm_nonneg _))
  have hfactor : 1 + t • A = u * (1 - (s - t) • ((↑u⁻¹ : Y →L[ℝ] Y) * A)) := by
    rw [mul_sub, mul_one, mul_smul_comm, ← mul_assoc, u.mul_inv, one_mul, hu]
    module
  rw [hfactor]
  exact u.isUnit.mul (isUnit_one_sub_of_norm_lt_one hsmall)

/-- Continuation from the identity: a lower bound for `1 + s A`, uniform for `0 ≤ s ≤ 1`, makes
`1 + A` invertible on a Banach space. -/
theorem isUnit_one_add_of_norm_le {A : Y →L[ℝ] Y} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, ‖y‖ ≤ M * ‖y + s • A y‖) : IsUnit (1 + A) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (‖A‖ * M)
  have hn₀ : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hk (k : ℕ) (hkn : k ≤ n) : IsUnit (1 + ((k : ℝ) / n) • A) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hkn' : (k : ℝ) ≤ n := by exact_mod_cast (Nat.le_succ k).trans hkn
      refine isUnit_one_add_smul_of_isUnit hM
        (h _ ⟨by positivity, div_le_one_of_le₀ hkn' hn₀.le⟩) (ih ((Nat.le_succ k).trans hkn)) ?_
      have hstep : (k : ℝ) / n - ((k + 1 : ℕ) : ℝ) / n = -(1 / n) := by
        push_cast
        ring
      rw [hstep, abs_neg, abs_of_pos (by positivity), one_div, inv_mul_lt_iff₀ hn₀, mul_one]
      exact hn
  simpa only [div_self hn₀.ne', one_smul] using hk n le_rfl

end Continuation

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The a priori bound passes from a dense set of sources to all sources. -/
theorem norm_apply_le_of_apriori_dense (G : Y →L[ℝ] X) (T : X →L[ℝ] Y) {K s : ℝ} {D : Set Y}
    (hD : Dense D) (h : ∀ y ∈ D, ‖G y‖ ≤ K * ‖y + s • T (G y)‖) (y : Y) :
    ‖G y‖ ≤ K * ‖y + s • T (G y)‖ := by
  have hcl : IsClosed {y : Y | ‖G y‖ ≤ K * ‖y + s • T (G y)‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  exact closure_minimal (fun z hz ↦ h z hz) hcl (hD y)

/-- **Existence for the regularized problem without compactness** (Section 5.6, `τ > 0`). Let `G : Y
→ X` be the inverse at zero perturbation and `T : X → Y` a bounded perturbation. Assume the a priori
bound `‖G y‖ ≤ K ‖y + s T (G y)‖` for all `0 ≤ s ≤ 1` and all `y` in a dense set. Then `S y + T (G
(S y)) = y` has a bounded linear solution operator `S`, and the field `G (S y)` has norm at most `K
‖y‖`. The space `Y` is complete, and may be trivial. -/
theorem exists_solve_of_apriori [CompleteSpace Y]
    (G : Y →L[ℝ] X) (T : X →L[ℝ] Y) {K : ℝ} (hK : 0 ≤ K) {D : Set Y} (hD : Dense D)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ D, ‖G y‖ ≤ K * ‖y + s • T (G y)‖) :
    ∃ S : Y →L[ℝ] Y, (∀ y, S y + T (G (S y)) = y) ∧ ∀ y, ‖G (S y)‖ ≤ K * ‖y‖ := by
  have hG (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (y : Y) : ‖G y‖ ≤ K * ‖y + s • T (G y)‖ :=
    norm_apply_le_of_apriori_dense G T hD (h s hs) y
  have hlower (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (y : Y) :
      ‖y‖ ≤ (1 + ‖T‖ * K) * ‖y + s • (T.comp G) y‖ := by
    have hT : ‖s • T (G y)‖ ≤ ‖T‖ * (K * ‖y + s • T (G y)‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans
        ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hG s hs y) (norm_nonneg _)))
    have hy : ‖y‖ ≤ ‖y + s • T (G y)‖ + ‖s • T (G y)‖ := by
      simpa only [add_sub_cancel_right] using norm_sub_le (y + s • T (G y)) (s • T (G y))
    change ‖y‖ ≤ (1 + ‖T‖ * K) * ‖y + s • T (G y)‖
    linarith
  obtain ⟨u, hu⟩ := isUnit_one_add_of_norm_le (by positivity) hlower
  have hsolve (y : Y) : (↑u⁻¹ : Y →L[ℝ] Y) y + T (G ((↑u⁻¹ : Y →L[ℝ] Y) y)) = y := by
    have h₁ : (u : Y →L[ℝ] Y) ((↑u⁻¹ : Y →L[ℝ] Y) y) = y :=
      congrArg (fun B : Y →L[ℝ] Y ↦ B y) u.mul_inv
    rwa [hu] at h₁
  refine ⟨↑u⁻¹, hsolve, fun y ↦ ?_⟩
  have h₁ := hG 1 ⟨zero_le_one, le_rfl⟩ ((↑u⁻¹ : Y →L[ℝ] Y) y)
  rwa [one_smul, hsolve] at h₁

end NLW
