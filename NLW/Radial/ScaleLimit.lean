module

public import NLW.Radial.OddScale
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Quantitative rounding and the radial scale as epsilon tends to zero -/

public section

open Filter Set
open scoped Topology

namespace NLW

/-- Exponential growth at the reciprocal scale dominates every fixed
nonnegative power of the small positive parameter. -/
theorem tendsto_pow_mul_exp_inv_at_zero_right {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ) :
    Tendsto (fun ε : ℝ ↦ ε ^ n * ℓ * Real.exp (1 / ε))
      (𝓝[>] (0 : ℝ)) atTop := by
  have h := ((Real.tendsto_exp_div_pow_atTop n).comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))).const_mul_atTop hℓ
  refine h.congr fun ε ↦ ?_
  simp only [Function.comp_apply, inv_pow, div_inv_eq_mul, one_div]
  ring

/-- The radial scale exceeds three for every sufficiently small positive epsilon. -/
theorem eventually_three_lt_radial_scale {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 3 < ε ^ 2 * ℓ * Real.exp (1 / ε) :=
  (tendsto_pow_mul_exp_inv_at_zero_right hℓ 2).eventually_gt_atTop 3

/-- Reciprocal rounding within one half gives the logarithmic error bound
with constant one in front of the small parameter alpha. -/
theorem abs_log_rounded_radial_scale_sub_inv_le {α L ε : ℝ}
    (hα : 0 < α) (hαhalf : α < 1 / 2) (hL : 0 < L)
    (hround : |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2) :
    |Real.log (1 / (α * L)) - 1 / ε| ≤ α := by
  let z := α * L * Real.exp (1 / ε)
  have hz : 0 < z := mul_pos (mul_pos hα hL) (Real.exp_pos _)
  have hid : α * (1 / α - L * Real.exp (1 / ε)) = 1 - z := by
    rw [mul_sub, mul_one_div_cancel hα.ne']
    simp only [z, mul_assoc]
  have hclose : |z - 1| ≤ α / 2 := by
    calc
      |z - 1| = |1 - z| := abs_sub_comm _ _
      _ = |α * (1 / α - L * Real.exp (1 / ε))| := by rw [hid]
      _ = α * |1 / α - L * Real.exp (1 / ε)| := by rw [abs_mul, abs_of_pos hα]
      _ ≤ α / 2 := by
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hround hα.le
  have hzhalf : (1 : ℝ) / 2 ≤ z := by
    linarith only [(abs_le.mp hclose).1, hαhalf]
  have hhi : Real.log z ≤ α := by
    have hlog := Real.log_le_sub_one_of_pos hz
    linarith only [hlog, (abs_le.mp hclose).2, hα]
  have hrecip : z⁻¹ - 1 ≤ α := by
    have heq : z⁻¹ - 1 = (1 - z) / z := by
      rw [sub_div, div_self hz.ne', one_div]
    rw [heq]
    apply (div_le_iff₀ hz).2
    have hαz : α / 2 ≤ α * z := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hzhalf hα.le
    linarith only [(abs_le.mp hclose).1, hαz]
  have hlo : -α ≤ Real.log z := by
    have hlog := (Real.log_le_sub_one_of_pos (inv_pos.mpr hz)).trans hrecip
    rw [Real.log_inv] at hlog
    linarith only [hlog]
  have hlogEq : Real.log (1 / (α * L)) - 1 / ε = -Real.log z := by
    rw [Real.log_div one_ne_zero (mul_pos hα hL).ne', Real.log_one]
    dsimp only [z]
    rw [Real.log_mul (mul_pos hα hL).ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [hlogEq, abs_neg]
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- At sufficiently small positive epsilon there is a rounded odd exponent
greater than five with the reciprocal, product, and logarithmic scale bounds. -/
theorem eventually_exists_odd_radial_scale_exponent {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      let L := ε ^ 2 * ℓ
      ∃ p : ℕ, Odd p ∧ 5 < p ∧ |(p : ℝ) - (1 + 2 * L * Real.exp (1 / ε))| ≤ 1 ∧
        let α : ℝ := 2 / ((p : ℝ) - 1)
        0 < α ∧ α < 1 / 2 ∧ |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 ∧
          0 < α * L ∧ α * L < 1 ∧ |Real.log (1 / (α * L)) - 1 / ε| ≤ α := by
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [hpos, hsmall, eventually_three_lt_radial_scale hℓ] with ε hε hεsmall hlarge
  dsimp only
  have hL : 0 < ε ^ 2 * ℓ := mul_pos (pow_pos hε _) hℓ
  obtain ⟨p, hodd, hp, hpow, hα, hαhalf, hround, hprod⟩ :=
    exists_odd_scale_exponent hL hε hlarge
  obtain ⟨hprod₀, hprod₁⟩ := hprod hεsmall
  exact ⟨p, hodd, hp, hpow, hα, hαhalf, hround, hprod₀, hprod₁,
    abs_log_rounded_radial_scale_sub_inv_le hα hαhalf hL hround⟩

/-- For each fixed order, every positive alpha satisfying the same reciprocal
rounding bound is at most that power of epsilon when epsilon is small. -/
theorem eventually_rounded_radial_scale_le_pow {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ α : ℝ, 0 < α →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 → α ≤ ε ^ n := by
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [hpos, hsmall,
    (tendsto_pow_mul_exp_inv_at_zero_right hℓ (n + 2)).eventually_gt_atTop 2]
    with ε hε hεsmall hlarge
  intro α hα hround
  let X := ε ^ 2 * ℓ * Real.exp (1 / ε)
  have hX : 2 < ε ^ n * X := by
    simpa only [X, pow_add, mul_assoc] using hlarge
  have hrecip : X - 1 / 2 ≤ 1 / α := by
    linarith only [(abs_le.mp hround).1]
  have hmul := mul_le_mul_of_nonneg_left hrecip (pow_nonneg hε.le n)
  rw [mul_sub, mul_one_div, mul_one_div] at hmul
  have hp : ε ^ n ≤ 1 := pow_le_one₀ hε.le hεsmall.le
  have hdiv : (1 : ℝ) ≤ ε ^ n / α := by
    linarith only [hX, hmul, hp]
  simpa only [one_mul] using (le_div_iff₀ hα).mp hdiv

end NLW
