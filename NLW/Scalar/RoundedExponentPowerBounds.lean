module

public import NLW.Acoustic.OddExponentParameter

import all NLW.Acoustic.OddExponentParameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Power bounds for the rounded odd exponent

The radial scaling bounds `2 / (p - 1)` by any fixed power of the positive
scale, uniformly over the allowed roundings.
-/

public section

open Filter Set
open scoped Topology

namespace NLW

/-- Section 2.1, (2.5): the parameter `2 / (p - 1)` is eventually at most `ε ^ k / 100` for every
odd exponent within one of the prescribed real exponent. -/
theorem eventually_roundedOddExponent_le_pow_div_hundred {ℓ : ℝ}
    (hℓ : 0 < ℓ) (k : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
        2 / ((p : ℝ) - 1) ≤ ε ^ k / 100 := by
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 / 100 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))
  filter_upwards [hpos, hsmall, eventually_three_lt_radial_scale hℓ,
    eventually_rounded_radial_scale_le_pow hℓ (k + 1)]
    with ε hε hεsmall hlarge hpow
  intro p _hpOdd hround
  unfold oddExponentParameter at hround
  obtain ⟨hlo, hhi⟩ := abs_le.mp hround
  have hp : (5 : ℝ) < p := by linarith only [hlo, hlarge]
  have hden : 0 < (p : ℝ) - 1 := by linarith only [hp]
  have hrecip :
      |1 / (2 / ((p : ℝ) - 1)) - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 := by
    rw [one_div_div, abs_le]
    constructor <;> linarith only [hlo, hhi]
  calc
    2 / ((p : ℝ) - 1) ≤ ε ^ (k + 1) := hpow _ (div_pos two_pos hden) hrecip
    _ = ε ^ k * ε := pow_succ ε k
    _ ≤ ε ^ k / 100 := by
      simpa only [mul_one_div] using
        mul_le_mul_of_nonneg_left hεsmall.le (pow_nonneg hε.le k)

/-- A positive cutoff for the uniform rounded-exponent bound in (2.5). -/
theorem exists_threshold_roundedOddExponent_le_pow_div_hundred {ℓ : ℝ}
    (hℓ : 0 < ℓ) (k : ℕ) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀,
      ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
        2 / ((p : ℝ) - 1) ≤ ε ^ k / 100 := by
  exact (nhdsGT_basis (0 : ℝ)).eventually_iff.mp
    (eventually_roundedOddExponent_le_pow_div_hundred hℓ k)

/-- The fifth-power smallness condition for the joined physical core inverse. -/
theorem exists_threshold_roundedOddExponent_alpha_le_pow_five_div_hundred {ℓ : ℝ}
    (hℓ : 0 < ℓ) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀,
      ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
        let α : ℝ := 2 / ((p : ℝ) - 1)
        α ≤ ε ^ 5 / 100 :=
  exists_threshold_roundedOddExponent_le_pow_div_hundred hℓ 5

end NLW
