module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Range
public import Mathlib.Order.Filter.AtTopBot.Tendsto

import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Finite active indices in the logarithmic window

The logarithmic cutoff selects finitely many centers. An exponential lower
bound on their widths gives a real-power upper bound on the reciprocal widths.
-/

public section

open Filter
open scoped Topology

namespace NLW

/-- The numerical logarithmic cutoff coefficient `10 l₀` in Section 8.9. -/
@[expose] noncomputable def narrowWindowB : ℝ := 1 / 1000000

private theorem exists_narrowWindow_index_bound {n : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) (H : ℝ) :
    ∃ N : ℕ, ∀ j ≥ N, narrowWindowB * Real.log (1 / H) < n j :=
  eventually_atTop.mp (hn.eventually_gt_atTop _)

/-- The finite set of indices at or above `J₀` whose centers lie at or below
the logarithmic cutoff. -/
noncomputable def narrowWindowActive (n : ℕ → ℝ) (hn : Tendsto n atTop atTop)
    (J₀ : ℕ) (H : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (exists_narrowWindow_index_bound hn H).choose).filter
    (fun j => J₀ ≤ j ∧ n j ≤ narrowWindowB * Real.log (1 / H))

/-- Membership is exactly the lower index constraint and the closed upper
cutoff on the center. -/
@[simp] theorem mem_narrowWindowActive {n : ℕ → ℝ} {hn : Tendsto n atTop atTop}
    {J₀ j : ℕ} {H : ℝ} :
    j ∈ narrowWindowActive n hn J₀ H ↔
      J₀ ≤ j ∧ n j ≤ narrowWindowB * Real.log (1 / H) := by
  rw [narrowWindowActive, Finset.mem_filter, Finset.mem_range]
  refine ⟨And.right, fun hj => ⟨?_, hj⟩⟩
  exact lt_of_not_ge fun hN =>
    (not_lt_of_ge hj.2) ((exists_narrowWindow_index_bound hn H).choose_spec j hN)

/-- An exponential width bound yields a reciprocal power bound when the
scaled center is below the logarithmic cutoff. -/
theorem inv_width_le_rpow_of_mul_le_log_cutoff {w c a x b H : ℝ}
    (hH : 0 < H) (hc : 0 < c)
    (hw : c * Real.exp (-(2 * a * x)) ≤ w)
    (hx : a * x ≤ b * Real.log (1 / H)) :
    w⁻¹ ≤ c⁻¹ * H ^ (-(2 * b)) := by
  have hbase := mul_pos hc (Real.exp_pos (-(2 * a * x)))
  have hexponent : 2 * a * x ≤ Real.log H * (-(2 * b)) := by
    rw [one_div, Real.log_inv] at hx
    calc
      2 * a * x = 2 * (a * x) := by ring
      _ ≤ 2 * (b * -Real.log H) := mul_le_mul_of_nonneg_left hx (by norm_num)
      _ = _ := by ring
  calc
    w⁻¹ ≤ (c * Real.exp (-(2 * a * x)))⁻¹ :=
      (inv_le_inv₀ (hbase.trans_le hw) hbase).2 hw
    _ = c⁻¹ * Real.exp (2 * a * x) := by rw [mul_inv, ← Real.exp_neg, neg_neg]
    _ ≤ c⁻¹ * H ^ (-(2 * b)) := by
      rw [Real.rpow_def_of_pos hH]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) (inv_nonneg.mpr hc.le)

/-- For a strictly increasing sequence with initial center at least `2/3`
and `0 < a ≤ 1`, every active width satisfies the reciprocal power bound. -/
theorem inv_width_le_rpow_of_mem_narrowWindowActive
    {n w : ℕ → ℝ} {hn : Tendsto n atTop atTop} {J₀ j : ℕ} {H c a : ℝ}
    (hmono : StrictMono n) (hzero : (2 / 3 : ℝ) ≤ n 0)
    (hH : 0 < H) (hc : 0 < c) (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hw : ∀ i, c * Real.exp (-(2 * a * n i)) ≤ w i)
    (hj : j ∈ narrowWindowActive n hn J₀ H) :
    (w j)⁻¹ ≤ c⁻¹ * H ^ (-(2 * narrowWindowB)) := by
  have hnj : 0 ≤ n j :=
    ((by norm_num : (0 : ℝ) ≤ 2 / 3).trans hzero).trans (hmono.monotone (Nat.zero_le j))
  exact inv_width_le_rpow_of_mul_le_log_cutoff hH hc (hw j)
    ((mul_le_of_le_one_left hnj ha.2).trans (mem_narrowWindowActive.mp hj).2)

/-- Convergence of the consecutive ratios to one gives a tail on which all
of them are at most two. -/
theorem eventually_succ_ratio_le_two {n : ℕ → ℝ}
    (hratio : Tendsto (fun j : ℕ => n (j + 1) / n j) atTop (𝓝 (1 : ℝ))) :
    ∀ᶠ j in atTop, n (j + 1) / n j ≤ 2 :=
  ((tendsto_order.mp hratio).2 2 (by norm_num)).mono fun _ hj => hj.le

end NLW
