module

public import NLW.Acoustic.NullCoordinates
public import NLW.Acoustic.OddExponentParameter
import NLW.Scalar.RoundedExponentPowerBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The generator radius exceeds every power of `1 / ε`

Section 2.1, (2.5), and Section 6.2. The slope parameter `α = 2 / (p - 1)` is smaller than every
power of `ε`, so the generator radius `R_* = J_phys / ε`, where `J_phys = nullSphereRadius (α * L)`,
is larger than every power of `ε⁻¹`. The Lean `J` of the theorem is `R_*`. Signals of polynomial
speed therefore cross only a small part of the sphere.
-/

public section

open Filter Set
open scoped Topology

namespace NLW

/-- Section 2.1, (2.5): for every `q` and all small `ε` the generator radius `R_* = J_phys / ε`,
which is the Lean `J` with `J_phys = nullSphereRadius (α L) = ε J`, with `α = 2 / (p
- 1)` and `L = ε² ℓ`, is at least `ε ^ (-q)`, for every odd `p` in the rounding interval. -/
theorem eventually_pow_inv_le_dampingRadius {ℓ : ℝ} (hℓ : 0 < ℓ) (q : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ J : ℝ, nullSphereRadius (2 / ((p : ℝ) - 1) * (ε ^ 2 * ℓ)) = ε * J →
        0 < 2 / ((p : ℝ) - 1) → (ε ^ q)⁻¹ ≤ J := by
  have hlim : Tendsto (fun ε : ℝ ↦ ε ^ 2 * ℓ) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ ↦ ε ^ 2 * ℓ) (𝓝 0) (𝓝 (0 ^ 2 * ℓ)) :=
      ((continuous_pow 2).mul continuous_const).tendsto 0
    rw [zero_pow two_ne_zero, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, eventually_roundedOddExponent_le_pow_div_hundred hℓ (2 * q),
    hlim.eventually (Iic_mem_nhds one_pos), nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num :
      (0 : ℝ) < 1 / 4))] with ε hε hpow hL hε₄
  intro p hp hround J hJ hα
  have hε : 0 < ε := hε
  have hε₄ : ε ≤ 1 / 4 := hε₄
  have hε₁ : ε ≤ 1 := hε₄.trans (by norm_num)
  have hL : ε ^ 2 * ℓ ≤ 1 := hL
  have hL₀ : 0 < ε ^ 2 * ℓ := by positivity
  let α := 2 / ((p : ℝ) - 1)
  let lam := α * (ε ^ 2 * ℓ)
  have hlam₀ : 0 < lam := mul_pos hα hL₀
  have hq : 0 < ε ^ q := pow_pos hε q
  have hq₁ : ε ^ q ≤ 1 := pow_le_one₀ hε.le hε₁
  have hα₁ : α ≤ (ε ^ q) ^ 2 / 100 := by
    have h := hpow p hp hround
    rwa [show ε ^ (2 * q) = (ε ^ q) ^ 2 by rw [mul_comm, pow_mul]] at h
  have hlam : lam ≤ (ε ^ q) ^ 2 / 100 := (mul_le_of_le_one_right hα.le hL).trans hα₁
  have hsq : √lam ≤ ε ^ q / 10 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, hlam.trans (le_of_eq (by ring))⟩
  have hsq₀ : 0 < √lam := Real.sqrt_pos.mpr hlam₀
  have hhalf : lam ≤ 1 / 2 := hlam.trans (by nlinarith only [hq, hq₁])
  have hrad : (1 - lam) / (2 * √lam) = ε * J := hJ
  have h₁ : (ε ^ q)⁻¹ ≤ (1 - lam) / (2 * √lam) := by
    rw [le_div_iff₀ (by positivity)]
    have h₂ : (ε ^ q)⁻¹ * (2 * √lam) ≤ (ε ^ q)⁻¹ * (2 * (ε ^ q / 10)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hsq]) (by positivity)
    have h₃ : (ε ^ q)⁻¹ * (2 * (ε ^ q / 10)) = 1 / 5 := by
      field_simp
      norm_num
    linarith only [h₂, h₃, hhalf]
  rw [hrad] at h₁
  have hJ₀ : 0 < J := by
    have h₂ : 0 < ε * J := (inv_pos.mpr hq).trans_le h₁
    exact (mul_pos_iff_of_pos_left hε).mp h₂
  exact h₁.trans (mul_le_of_le_one_left hJ₀.le hε₁)

end NLW
