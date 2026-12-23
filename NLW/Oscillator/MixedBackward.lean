module

public import NLW.Oscillator.HillMixed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import NLW.Oscillator.HillPeriod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.FinCases

/-! # Mixed derivatives of backward normalized Hill evolution

Reversing the endpoints of a normalized transfer applies the two-by-two
adjugate. This fixed linear map preserves the entrywise supremum norm,
so the forward estimates control the angle derivatives of the backward jets.
-/

public section

open Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

private noncomputable def adjugateTwoLinear : Mat →ₗ[ℝ] Mat where
  toFun A := !![A 1 1, -A 0 1; -A 1 0, A 0 0]
  map_add' A B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.add_apply, add_comm]
  map_smul' c A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply]

private theorem norm_adjugateTwoLinear_le (A : Mat) : ‖adjugateTwoLinear A‖ ≤ ‖A‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg A)).mpr
  intro i j
  fin_cases i <;> fin_cases j <;>
    simpa [adjugateTwoLinear] using (Matrix.norm_apply_le_norm A)

private noncomputable def adjugateTwoCLM : Mat →L[ℝ] Mat :=
  adjugateTwoLinear.mkContinuous 1 fun A => by
    rw [one_mul]
    exact norm_adjugateTwoLinear_le A

private theorem adjugateTwoCLM_apply (A : Mat) :
    adjugateTwoCLM A = !![A 1 1, -A 0 1; -A 1 0, A 0 0] :=
  rfl

private theorem iteratedDeriv_adjugateTwoCLM {F : ℝ → Mat} {x : ℝ} {n : ℕ}
    (hF : ContDiffAt ℝ n F x) :
    iteratedDeriv n (fun y => adjugateTwoCLM (F y)) x =
      adjugateTwoCLM (iteratedDeriv n F x) := by
  change (iteratedFDeriv ℝ n (adjugateTwoCLM ∘ F) x) (fun _ => 1) = _
  exact congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ) Mat =>
    L (fun _ => 1)) (adjugateTwoCLM.iteratedFDeriv_comp_left hF (i := n) le_rfl)

variable {V : ℝ → ℝ} {κ k a b s t : ℝ}

/-- Reversal of a normalized Hill transfer swaps its diagonal entries and negates its
off-diagonal entries, since the forward transfer has determinant one. -/
theorem normalized_hill_transfer_eq_entries_backward (hV : Continuous V) (hk : k ≠ 0) :
    let A := normalizedHillTransfer k hV s t
    normalizedHillTransfer k hV t s = !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
  dsimp only
  rw [← inv_normalized_hill_transfer hV hk, Matrix.inv_def,
    det_normalized_hill_transfer hV hk, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]

private theorem iteratedDeriv_normalizedHillTransfer_backward_eq (hV : Continuous V)
    (hk : 0 < k) (n : ℕ) :
    (fun t => iteratedDeriv n (fun v => normalizedHillTransfer v hV t s) k) =
      fun t => adjugateTwoCLM (iteratedDeriv n (fun v => normalizedHillTransfer v hV s t) k) := by
  funext t
  have heq : (fun v => normalizedHillTransfer v hV t s) =ᶠ[𝓝 k]
      (fun v => adjugateTwoCLM (normalizedHillTransfer v hV s t)) := by
    filter_upwards [Ioi_mem_nhds hk] with v hv
    rw [adjugateTwoCLM_apply]
    exact normalized_hill_transfer_eq_entries_backward hV (mem_Ioi.mp hv).ne'
  exact (heq.iteratedDeriv_eq n).trans
    (iteratedDeriv_adjugateTwoCLM ((contDiffAt_normalizedHillTransfer hV hk.ne').of_le (by simp)))

/-- At each positive frequency, every frequency jet of the backward transfer
is smooth in the starting angle, with the terminal angle fixed. -/
theorem contDiff_iteratedDeriv_normalizedHillTransfer_backward (hV : ContDiff ℝ ∞ V)
    (hk : 0 < k) (s : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (fun t =>
      iteratedDeriv n (fun v => normalizedHillTransfer v hV.continuous t s) k) := by
  rw [iteratedDeriv_normalizedHillTransfer_backward_eq hV.continuous hk]
  exact adjugateTwoCLM.contDiff.comp (contDiff_iteratedDeriv_normalizedHillTransfer hV hk s n)

/-- The same signed permutation of entries relates the backward and forward
mixed derivatives, with the frequency derivatives taken first. -/
theorem iteratedDeriv_iteratedDeriv_normalizedHillTransfer_eq_entries_backward
    (hV : ContDiff ℝ ∞ V) (hk : 0 < k) (m n : ℕ) :
    let A := iteratedDeriv m (fun r =>
      iteratedDeriv n (fun v => normalizedHillTransfer v hV.continuous s r) k) t
    iteratedDeriv m (fun r =>
      iteratedDeriv n (fun v => normalizedHillTransfer v hV.continuous r s) k) t =
      !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
  dsimp only
  rw [iteratedDeriv_normalizedHillTransfer_backward_eq hV.continuous hk,
    iteratedDeriv_adjugateTwoCLM, adjugateTwoCLM_apply]
  exact ((contDiff_iteratedDeriv_normalizedHillTransfer hV hk s n).of_le (by simp)).contDiffAt

/-- The backward mixed derivatives obey the forward polynomial bound uniformly
over both endpoints in a compact interval and over frequencies at least `κ`. -/
theorem norm_iteratedDeriv_iteratedDeriv_normalizedHillTransfer_le_backward
    (hV : ContDiff ℝ ∞ V) (hκ : 0 < κ) (m n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≥ κ, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖iteratedDeriv m (fun r =>
        iteratedDeriv n (fun v => normalizedHillTransfer v hV.continuous r s) k) t‖ ≤
        C * (1 + k) ^ m := by
  obtain ⟨C, hC, hbound⟩ :=
    norm_iteratedDeriv_iteratedDeriv_normalizedHillTransfer_le (a := a) (b := b) hV hκ m n
  refine ⟨C, hC, fun k hk s hs t ht => ?_⟩
  rw [iteratedDeriv_iteratedDeriv_normalizedHillTransfer_eq_entries_backward hV
    (hκ.trans_le hk) m n]
  exact (norm_adjugateTwoLinear_le _).trans (hbound k hk s hs t ht)

/-- On `[0, π]`, all angular derivatives of the frequency jets of the
transfer back to zero grow at most as `(1 + k)^m`, where `m` is the angular order. -/
theorem norm_iteratedDeriv_iteratedDeriv_normalizedHillTransfer_zero_le_backward
    (hV : ContDiff ℝ ∞ V) (hκ : 0 < κ) (m n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≥ κ, ∀ t ∈ Icc 0 Real.pi,
      ‖iteratedDeriv m (fun r =>
        iteratedDeriv n (fun v => normalizedHillTransfer v hV.continuous r 0) k) t‖ ≤
        C * (1 + k) ^ m := by
  obtain ⟨C, hC, hbound⟩ :=
    norm_iteratedDeriv_iteratedDeriv_normalizedHillTransfer_le_backward
      (a := 0) (b := Real.pi) hV hκ m n
  exact ⟨C, hC, fun k hk => hbound k hk 0 ⟨le_rfl, Real.pi_pos.le⟩⟩

end NLW
