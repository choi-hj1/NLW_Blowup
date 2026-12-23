module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Single frequency shift in the angular multiplier

This file proves the scalar algebra of (5.33) and (5.34) in Section 5.3. All transverse frequencies
have two real components. The symbols of the operators `𝒞(e_{i,l})` of (5.32) and the individual
term of `W_i` use their real coefficients after factoring out the common factor `-i`. The scope is
one shift at fixed frequencies and amplitude.
-/

public section

namespace NLW

/-- The squared length of the transverse combination `q + ξ • (k / s)`. -/
@[expose] noncomputable def shiftTransverseSq (s k₁ k₂ ξ q₁ q₂ : ℝ) : ℝ :=
  (q₁ + ξ * (k₁ / s)) ^ 2 + (q₂ + ξ * (k₂ / s)) ^ 2

/-- The real coefficient of the pure shift symbol after factoring out `-i`. -/
@[expose] noncomputable def waveShiftSymbol (l n ξ ξShift q₁ q₂ q₁Shift q₂Shift : ℝ) : ℝ :=
  l * n * ξ * ξShift +
    (ξ * (q₁Shift ^ 2 + q₂Shift ^ 2) - ξShift * (q₁ ^ 2 + q₂ ^ 2)) / 4

/-- Both transverse components are invariant under the simultaneous radial and angular shift. -/
theorem transverse_components_eq_of_shift
    {l s k₁ k₂ ξ ξShift q₁ q₂ q₁Shift q₂Shift : ℝ}
    (hs : s ≠ 0) (hξ : ξShift = ξ - l * s)
    (hq₁ : q₁Shift = q₁ + l * k₁) (hq₂ : q₂Shift = q₂ + l * k₂) :
    q₁Shift + ξShift * (k₁ / s) = q₁ + ξ * (k₁ / s) ∧
    q₂Shift + ξShift * (k₂ / s) = q₂ + ξ * (k₂ / s) := by
  rw [hξ, hq₁, hq₂]
  constructor <;> field_simp [hs] <;> ring

/-- The common denominator in the two multiplier orders is unchanged by the shift. -/
theorem shift_transverse_sq_eq_of_shift
    {l s k₁ k₂ ξ ξShift q₁ q₂ q₁Shift q₂Shift : ℝ}
    (hs : s ≠ 0) (hξ : ξShift = ξ - l * s)
    (hq₁ : q₁Shift = q₁ + l * k₁) (hq₂ : q₂Shift = q₂ + l * k₂) :
    shiftTransverseSq s k₁ k₂ ξShift q₁Shift q₂Shift =
      shiftTransverseSq s k₁ k₂ ξ q₁ q₂ := by
  obtain ⟨h₁, h₂⟩ := transverse_components_eq_of_shift hs hξ hq₁ hq₂
  simp only [shiftTransverseSq, h₁, h₂]

/-- The denominator-cleared polynomial identity underlying (5.33). -/
theorem wave_shift_polynomial
    {l n s k₁ k₂ ξ ξShift q₁ q₂ q₁Shift q₂Shift : ℝ}
    (hξ : ξShift = ξ - l * s)
    (hq₁ : q₁Shift = q₁ + l * k₁) (hq₂ : q₂Shift = q₂ + l * k₂)
    (hdisp : 4 * n * s = k₁ ^ 2 + k₂ ^ 2) :
    s ^ 2 * (4 * (l * n * ξ * ξShift) + ξ * (q₁Shift ^ 2 + q₂Shift ^ 2)
      - ξShift * (q₁ ^ 2 + q₂ ^ 2)) =
      l * s * ((s * q₁ + ξ * k₁) ^ 2 + (s * q₂ + ξ * k₂) ^ 2) := by
  rw [hξ, hq₁, hq₂]
  calc
    _ = l * s * ((s * q₁ + ξ * k₁) ^ 2 + (s * q₂ + ξ * k₂) ^ 2) +
        l * s * ξ * (ξ - l * s) * (4 * n * s - (k₁ ^ 2 + k₂ ^ 2)) := by ring
    _ = _ := by rw [hdisp, sub_self, mul_zero, add_zero]

/-- The real symbol identity in (5.33), with the paper's factor of four. -/
theorem wave_shift_symbol_eq
    {l n s k₁ k₂ ξ ξShift q₁ q₂ q₁Shift q₂Shift : ℝ}
    (hs : s ≠ 0) (hξ : ξShift = ξ - l * s)
    (hq₁ : q₁Shift = q₁ + l * k₁) (hq₂ : q₂Shift = q₂ + l * k₂)
    (hdisp : 4 * n * s = k₁ ^ 2 + k₂ ^ 2) :
    waveShiftSymbol l n ξ ξShift q₁ q₂ q₁Shift q₂Shift =
      l * s / 4 * shiftTransverseSq s k₁ k₂ ξ q₁ q₂ := by
  have hscaled : s ^ 2 * shiftTransverseSq s k₁ k₂ ξ q₁ q₂ =
      (s * q₁ + ξ * k₁) ^ 2 + (s * q₂ + ξ * k₂) ^ 2 := by
    unfold shiftTransverseSq
    field_simp [hs]
  apply mul_left_cancel₀ (pow_ne_zero 2 hs)
  calc
    _ = (s ^ 2 * (4 * (l * n * ξ * ξShift) + ξ * (q₁Shift ^ 2 + q₂Shift ^ 2)
        - ξShift * (q₁ ^ 2 + q₂ ^ 2))) / 4 := by unfold waveShiftSymbol; ring
    _ = (l * s * ((s * q₁ + ξ * k₁) ^ 2 + (s * q₂ + ξ * k₂) ^ 2)) / 4 := by
      rw [wave_shift_polynomial hξ hq₁ hq₂ hdisp]
    _ = _ := by rw [← hscaled]; ring

/-- Adding the two multiplier orders leaves twice the complement of the product of cutoffs. -/
theorem shift_cutoff_factor (j jShift : ℝ) :
    (1 + jShift) * (1 - j) + (1 - jShift) * (1 + j) = 2 * (1 - jShift * j) := by
  ring

/-- Single-shift cancellation for the two multiplier orders in (5.34). The input and shifted
quotients are the symbols of `L_i`. On the line both cutoffs are one, and the quotients have the
paper's zero value there. -/
theorem wave_shift_cancellation
    {l n s k₁ k₂ ξ ξShift q₁ q₂ q₁Shift q₂Shift : ℝ}
    (σ a j jShift : ℝ)
    (hs : s ≠ 0) (hξ : ξShift = ξ - l * s)
    (hq₁ : q₁Shift = q₁ + l * k₁) (hq₂ : q₂Shift = q₂ + l * k₂)
    (hdisp : 4 * n * s = k₁ ^ 2 + k₂ ^ 2)
    (hline : shiftTransverseSq s k₁ k₂ ξ q₁ q₂ = 0 → j = 1 ∧ jShift = 1) :
    (-4 * σ) * a * waveShiftSymbol l n ξ ξShift q₁ q₂ q₁Shift q₂Shift *
        ((1 + jShift) * ((1 - j) / shiftTransverseSq s k₁ k₂ ξ q₁ q₂) +
          ((1 - jShift) / shiftTransverseSq s k₁ k₂ ξShift q₁Shift q₂Shift) * (1 + j)) =
      (-2 * σ) * ((l * s * a) - jShift * (l * s * a) * j) := by
  rw [wave_shift_symbol_eq hs hξ hq₁ hq₂ hdisp, shift_transverse_sq_eq_of_shift hs hξ hq₁ hq₂]
  generalize hd : shiftTransverseSq s k₁ k₂ ξ q₁ q₂ = d
  by_cases hz : d = 0
  · obtain ⟨hj, hjShift⟩ := hline (hd.trans hz)
    simp only [hz, hj, hjShift, div_zero, mul_zero, zero_mul, add_zero, mul_one, one_mul,
      sub_self]
  · calc
      _ = (-σ) * (l * s * a) *
          ((1 + jShift) * (1 - j) + (1 - jShift) * (1 + j)) := by
        field_simp [hz]
      _ = _ := by rw [shift_cutoff_factor]; ring

end NLW
