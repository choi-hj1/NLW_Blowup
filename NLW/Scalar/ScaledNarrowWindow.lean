module

public import NLW.Scalar.NarrowWindow

import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.NormNum

/-! # Active indices at the scaled logarithmic cutoff

Scaling the centers by the positive strip width gives the cutoff `n j ≤ narrowWindowB * (Real.log (1
/ H) / a)` used in the paper.
-/

public section

open Filter

namespace NLW

/-- The active indices for the sequence of centers scaled by the positive width `a`. -/
noncomputable def scaledNarrowWindowActive (n : ℕ → ℝ) (hn : Tendsto n atTop atTop)
    {a : ℝ} (ha : 0 < a) (J₀ : ℕ) (H : ℝ) : Finset ℕ :=
  narrowWindowActive (fun j => a * n j)
    ((tendsto_const_mul_atTop_of_pos ha).2 hn) J₀ H

/-- Membership imposes the lower index bound and the closed cutoff on the original center. -/
@[simp] theorem mem_scaledNarrowWindowActive {n : ℕ → ℝ} {hn : Tendsto n atTop atTop}
    {a H : ℝ} {ha : 0 < a} {J₀ j : ℕ} :
    j ∈ scaledNarrowWindowActive n hn ha J₀ H ↔
      J₀ ≤ j ∧ n j ≤ narrowWindowB * (Real.log (1 / H) / a) := by
  rw [scaledNarrowWindowActive, mem_narrowWindowActive, ← mul_div_assoc, le_div_iff₀' ha]

/-- The exponential lower bound on an active width gives the reciprocal power bound. -/
theorem inv_width_le_rpow_of_mem_scaledNarrowWindowActive
    {n w : ℕ → ℝ} {hn : Tendsto n atTop atTop} {J₀ j : ℕ} {a H c : ℝ}
    {ha : 0 < a} (hH : 0 < H) (hc : 0 < c)
    (hw : c * Real.exp (-(2 * a * n j)) ≤ w j)
    (hj : j ∈ scaledNarrowWindowActive n hn ha J₀ H) :
    (w j)⁻¹ ≤ c⁻¹ * H ^ (-(2 * narrowWindowB)) := by
  rw [scaledNarrowWindowActive, mem_narrowWindowActive] at hj
  exact inv_width_le_rpow_of_mul_le_log_cutoff hH hc hw hj.2

/-- The active set at a positive lower endpoint contains every active set above it. -/
theorem scaledNarrowWindowActive_subset_of_le {n : ℕ → ℝ} {hn : Tendsto n atTop atTop}
    {a Hmin H : ℝ} {ha : 0 < a} {J₀ : ℕ} (hmin : 0 < Hmin) (hH : Hmin ≤ H) :
    scaledNarrowWindowActive n hn ha J₀ H ⊆ scaledNarrowWindowActive n hn ha J₀ Hmin := by
  have hlog : Real.log (1 / H) ≤ Real.log (1 / Hmin) :=
    Real.log_le_log (one_div_pos.mpr (hmin.trans_le hH)) (one_div_le_one_div_of_le hmin hH)
  have hB : 0 ≤ narrowWindowB := by
    norm_num [narrowWindowB]
  intro j hj
  rw [mem_scaledNarrowWindowActive] at hj ⊢
  exact ⟨hj.1, hj.2.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog ha.le) hB)⟩

end NLW
