module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Logarithmic envelopes along Lipschitz paths

An upper envelope on signed integer times excludes a positive limsup of the normalized
path at either end. The Lipschitz estimate also bounds the normalized path from below.
-/

public section

namespace NLW

open Filter
open scoped NNReal Topology

/-- On the interval from `-t` to `t`, the path divided by `t` is bounded in absolute
value by the Lipschitz constant plus the absolute value at the origin, for `t ≥ 1`. -/
theorem abs_path_ratio_le {K : ℝ≥0} {I : ℝ → ℝ} (hI : LipschitzWith K I)
    {s t : ℝ} (hs : |s| ≤ t) (ht : 1 ≤ t) :
    |I s / t| ≤ (K : ℝ) + |I 0| := by
  have hdist : dist (I s) (I 0) ≤ (K : ℝ) * t :=
    hI.dist_le_mul_of_le (show dist s 0 ≤ t by simpa only [Real.dist_eq, sub_zero] using hs)
  have hval : |I s| ≤ (K : ℝ) * t + |I 0| := by
    simpa only [Real.dist_eq, sub_zero] using
      (dist_triangle (I s) (I 0) (0 : ℝ)).trans
        (add_le_add_left hdist (dist (I 0) 0))
  have htpos : 0 < t := zero_lt_one.trans_le ht
  rw [abs_div, abs_of_pos htpos, div_le_iff₀ htpos, add_mul]
  exact hval.trans (add_le_add_right (le_mul_of_one_le_right (abs_nonneg _) ht) _)

/-- The signed integer envelope extends to every nonnegative real time with an additive
error bounded by one unit of Lipschitz variation. -/
theorem path_le_log_envelope {K : ℝ≥0} {I : ℝ → ℝ} (hI : LipschitzWith K I)
    (hInt : ∀ n : ℤ, I (n : ℝ) ≤ Real.log (16 * (1 + |(n : ℝ)|) ^ 2))
    {t : ℝ} (ht : 0 ≤ t) :
    I t ≤ (K : ℝ) + Real.log (16 * (1 + t) ^ 2) := by
  let n : ℤ := ⌊t⌋
  have hn : (0 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Int.floor_nonneg.mpr ht)
  have hnt : (n : ℝ) ≤ t := Int.floor_le t
  have htn : t < (n : ℝ) + 1 := Int.lt_floor_add_one t
  have hd : dist t (n : ℝ) ≤ 1 := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hnt)]
    exact (sub_lt_iff_lt_add'.mpr htn).le
  have hlog : Real.log (16 * (1 + |(n : ℝ)|) ^ 2) ≤ Real.log (16 * (1 + t) ^ 2) := by
    rw [abs_of_nonneg hn]
    have hbase : 0 < 1 + (n : ℝ) := add_pos_of_pos_of_nonneg zero_lt_one hn
    exact Real.log_le_log (mul_pos (by norm_num) (pow_pos hbase 2))
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hbase.le (add_le_add_right hnt 1) 2) (by norm_num))
  calc
    I t ≤ I (n : ℝ) + (K : ℝ) * dist t (n : ℝ) := hI.le_add_mul _ _
    _ ≤ Real.log (16 * (1 + t) ^ 2) + (K : ℝ) * 1 :=
      add_le_add ((hInt n).trans hlog) (mul_le_mul_of_nonneg_left hd K.coe_nonneg)
    _ = _ := by rw [mul_one, add_comm]

private theorem tendsto_log_envelope_ratio (A : ℝ) :
    Tendsto (fun t : ℝ ↦ (A + Real.log (16 * (1 + t) ^ 2)) / t) atTop (𝓝 0) := by
  have hshift : Tendsto (fun t : ℝ ↦ 1 + t) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ le_add_of_nonneg_left (a := t) zero_le_one) tendsto_id
  have hlog : Tendsto (fun t : ℝ ↦ Real.log (1 + t) / t) atTop (𝓝 0) := by
    have hden (t : ℝ) : 1 * (1 + t) + -1 = t := by
      rw [one_mul, add_right_comm, add_neg_cancel, zero_add]
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hshift
    change Tendsto (fun t : ℝ ↦ Real.log (1 + t) ^ 1 / (1 * (1 + t) + -1)) atTop (𝓝 0) at h
    simpa only [pow_one, hden] using h
  have hconst : Tendsto (fun t : ℝ ↦ (A + Real.log 16) / t) atTop (𝓝 0) :=
    tendsto_id.const_div_atTop _
  have hsum : Tendsto (fun t : ℝ ↦ (A + Real.log 16) / t + 2 * (Real.log (1 + t) / t))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hconst.add (hlog.const_mul 2)
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hbase : 0 < 1 + t := add_pos_of_pos_of_nonneg zero_lt_one ht
  rw [Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) (pow_ne_zero 2 hbase.ne'), Real.log_pow,
    Nat.cast_ofNat, ← add_assoc]
  rw [add_div (A + Real.log 16), mul_div_assoc]

private theorem limsup_path_ratio_le_zero {K : ℝ≥0} {I : ℝ → ℝ}
    (hI : LipschitzWith K I)
    (hInt : ∀ n : ℤ, I (n : ℝ) ≤ Real.log (16 * (1 + |(n : ℝ)|) ^ 2)) :
    limsup (fun t : ℝ ↦ I t / t) atTop ≤ 0 := by
  have hnorm : ∀ᶠ t : ℝ in atTop, |I t / t| ≤ (K : ℝ) + |I 0| := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    exact abs_path_ratio_le hI (abs_of_nonneg ht0).le ht
  have hlower : IsCoboundedUnder (· ≤ ·) atTop (fun t : ℝ ↦ I t / t) :=
    isCoboundedUnder_le_of_eventually_le atTop (hnorm.mono fun _ ht ↦ (abs_le.mp ht).1)
  have hupper : IsBoundedUnder (· ≤ ·) atTop (fun t : ℝ ↦ I t / t) :=
    ⟨_, hnorm.mono fun _ ht ↦ (abs_le.mp ht).2⟩
  refine (limsup_le_iff hlower hupper).2 fun ε hε ↦ ?_
  filter_upwards [(tendsto_log_envelope_ratio (K : ℝ)).eventually (eventually_lt_nhds hε),
    eventually_gt_atTop (0 : ℝ)] with t hlog ht
  exact (div_le_div_of_nonneg_right (path_le_log_envelope hI hInt ht.le) ht.le).trans_lt hlog

/-- A Lipschitz path bounded by the logarithmic envelope at every signed integer time
has nonpositive normalized limsup at both ends, with positive time in each denominator. -/
theorem limsup_path_ratios_le_zero {K : ℝ≥0} {I : ℝ → ℝ} (hI : LipschitzWith K I)
    (hInt : ∀ n : ℤ, I (n : ℝ) ≤ Real.log (16 * (1 + |(n : ℝ)|) ^ 2)) :
    limsup (fun t : ℝ ↦ I t / t) atTop ≤ 0 ∧
      limsup (fun t : ℝ ↦ I (-t) / t) atTop ≤ 0 := by
  refine ⟨limsup_path_ratio_le_zero hI hInt, limsup_path_ratio_le_zero (K := K) ?_ ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, neg_sub_neg, abs_sub_comm y x] using hI.dist_le_mul (-x) (-y)
  · intro n
    simpa only [Int.cast_neg, abs_neg] using hInt (-n)

/-- Either strictly positive normalized limsup contradicts the signed integer envelope. -/
theorem not_pos_limsup_path_ratio_or {K : ℝ≥0} {I : ℝ → ℝ} (hI : LipschitzWith K I)
    (hInt : ∀ n : ℤ, I (n : ℝ) ≤ Real.log (16 * (1 + |(n : ℝ)|) ^ 2)) :
    ¬ (0 < limsup (fun t : ℝ ↦ I t / t) atTop ∨
      0 < limsup (fun t : ℝ ↦ I (-t) / t) atTop) := by
  obtain ⟨hforward, hbackward⟩ := limsup_path_ratios_le_zero hI hInt
  intro hpos
  exact hpos.elim (not_lt_of_ge hforward) (not_lt_of_ge hbackward)

end NLW
