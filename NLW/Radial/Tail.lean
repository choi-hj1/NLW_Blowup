module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exponential tails at the radial cutoff

An inverse-power exponential absorbs every fixed polynomial prefactor as
the small parameter tends to zero through positive values.
-/

public section

open Filter
open scoped Topology

namespace NLW

/-- For positive `c` and `q`, the exponential `exp (-c / ε ^ q)` absorbs
the polynomial prefactor and gives any prescribed power of `ε`. -/
theorem eventually_inv_pow_mul_exp_neg_div_rpow_le_pow (n m : ℕ) (C : ℝ)
    {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, |C| * (1 / ε) ^ m * Real.exp (-c / ε ^ q) ≤ ε ^ n := by
  have hInfinity := tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hq)
  have hDecay :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((↑(m + n) : ℝ) / q) c hc).comp
      hInfinity
  have hScaled := hDecay.const_mul |C|
  rw [mul_zero] at hScaled
  have hSmall := hScaled.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  filter_upwards [hSmall, eventually_mem_nhdsWithin] with ε hεSmall hε
  have hpos : 0 < ε := hε
  change |C| * ((ε ^ (-q)) ^ ((↑(m + n) : ℝ) / q) *
    Real.exp (-c * ε ^ (-q))) < 1 at hεSmall
  have hExponent : -q * ((↑(m + n) : ℝ) / q) = -(↑(m + n) : ℝ) := by
    rw [neg_mul, mul_comm q, div_mul_cancel₀ _ hq.ne']
  rw [← Real.rpow_mul hpos.le, hExponent,
    Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast,
    Real.rpow_neg hpos.le, ← div_eq_mul_inv] at hεSmall
  rw [← one_mul (ε ^ n), ← div_le_iff₀ (pow_pos hpos n)]
  calc
    (|C| * (1 / ε) ^ m * Real.exp (-c / ε ^ q)) / ε ^ n =
        |C| * (ε⁻¹ ^ (m + n) * Real.exp (-c / ε ^ q)) := by
      rw [div_eq_mul_inv, ← inv_pow, one_div, pow_add]
      ring
    _ ≤ 1 := hεSmall.le

/-- At `L = ε ^ 2 * ℓ`, the tail `exp (-r / (4 * L))` absorbs any
polynomial prefactor uniformly for radii `r ≥ 1 / (16 * ε ^ (-1 / 32))`. -/
theorem eventually_radial_tail_le_pow (n m : ℕ) (C : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ r : ℝ, 1 / (16 * ε ^ (-(1 / 32 : ℝ))) ≤ r →
      |C| * (1 / ε) ^ m * Real.exp (-r / (4 * (ε ^ 2 * ℓ))) ≤ ε ^ n := by
  have hc : 0 < 1 / (64 * ℓ) := one_div_pos.mpr (mul_pos (by norm_num) hℓ)
  have hTail := eventually_inv_pow_mul_exp_neg_div_rpow_le_pow n m C hc
    (show 0 < (63 / 32 : ℝ) by norm_num)
  filter_upwards [hTail, eventually_mem_nhdsWithin] with ε hεTail hε
  intro r hr
  have hpos : 0 < ε := hε
  have hL : 0 < 4 * (ε ^ 2 * ℓ) := mul_pos (by norm_num) (mul_pos (pow_pos hpos _) hℓ)
  have hScale :
      (1 / (16 * ε ^ (-(1 / 32 : ℝ)))) / (4 * (ε ^ 2 * ℓ)) =
        (1 / (64 * ℓ)) / ε ^ (63 / 32 : ℝ) := by
    rw [div_div, div_div, ← Real.rpow_natCast ε 2]
    change 1 / (16 * ε ^ (-(1 / 32 : ℝ)) * (4 * (ε ^ (2 : ℝ) * ℓ))) =
      1 / ((64 * ℓ) * ε ^ (63 / 32 : ℝ))
    congr 1
    calc
      _ = (64 * ℓ) * (ε ^ (-(1 / 32 : ℝ)) * ε ^ (2 : ℝ)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hpos]
        norm_num
  have hExponent :
      -r / (4 * (ε ^ 2 * ℓ)) ≤ -(1 / (64 * ℓ)) / ε ^ (63 / 32 : ℝ) := by
    rw [neg_div, neg_div, ← hScale]
    exact neg_le_neg (div_le_div_of_nonneg_right hr hL.le)
  calc
    _ ≤ |C| * (1 / ε) ^ m * Real.exp (-(1 / (64 * ℓ)) / ε ^ (63 / 32 : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExponent)
        (mul_nonneg (abs_nonneg _) (pow_nonneg (one_div_nonneg.mpr hpos.le) _))
    _ ≤ ε ^ n := hεTail

end NLW
