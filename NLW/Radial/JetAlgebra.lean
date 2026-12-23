module

public import NLW.Radial.Coefficients

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Radial coefficient identities in the variables for derivative estimates -/

public section

namespace NLW

/-- The radial coefficients factor out the scale `t = L * κ` in the
variables used for differentiating the scaled equation. -/
theorem radial_jet_coefficients {α L κ R : ℝ} (hL : 0 < L) (hκ : 0 < κ) (hR : 0 < R) :
    let t := L * κ
    let b := α / t
    let y := κ * R
    let z := (y - 1) / t
    let u := b * t * y
    let f := (3 - 2 * u) / (2 - u)
    radialP α κ R / κ = t * (z / y + b * f) ∧
      κ * radialC α L κ R = t * (2 * (1 - u) / (1 - b * t ^ 2) + b * y * f) := by
  intro t b y z u f
  have ht : 0 < t := mul_pos hL hκ
  have hbt : b * t = α := div_mul_cancel₀ α ht.ne'
  have hu : u = α * κ * R := by
    change b * t * (κ * R) = α * κ * R
    rw [hbt, mul_assoc]
  have hbtt : b * t ^ 2 = α * L * κ := by
    rw [pow_two, ← mul_assoc, hbt]
    change α * (L * κ) = α * L * κ
    rw [mul_assoc]
  have hgap : (κ - 1 / R) / κ = t * (z / y) := by
    change (κ - 1 / R) / κ = t * (((κ * R - 1) / t) / (κ * R))
    field_simp [hκ.ne', hR.ne', ht.ne']
  constructor
  · rw [radialP, ← hu, add_div, hgap, mul_add]
    change t * (z / y) + α * κ * f / κ = t * (z / y) + t * (b * f)
    rw [mul_comm (α * κ) f, ← mul_assoc, mul_div_cancel_right₀ _ hκ.ne',
      ← mul_assoc t, mul_comm t b, hbt, mul_comm α f]
  · rw [radialC, ← hu, ← hbtt, mul_add, mul_add]
    change κ * (2 * L * (1 - u) / (1 - b * t ^ 2)) +
      κ * (α * R * f) = t * (2 * (1 - u) / (1 - b * t ^ 2)) + t * (b * y * f)
    congr 1
    · rw [← mul_div_assoc, ← mul_div_assoc]
      congr 1
      change κ * (2 * L * (1 - u)) = L * κ * (2 * (1 - u))
      ring
    · have htb : t * b = α := (mul_comm t b).trans hbt
      rw [← mul_assoc t (b * y), ← mul_assoc t b, htb]
      change κ * (α * R * f) = α * (κ * R) * f
      ring

/-- The scaled equation determines the derivative of `y = κ * R` in the
original radius. Positivity of the scaled coefficient permits division by its
normalized factor. -/
theorem radial_jet_derivative {α L κ R d : ℝ} (hL : 0 < L) (hκ : 0 < κ) (hR : 0 < R)
    (hP : 0 < radialP α κ R)
    (hbalance : radialP α κ R * d = 2 * κ * radialC α L κ R) :
    let t := L * κ
    let b := α / t
    let y := κ * R
    let z := (y - 1) / t
    let u := b * t * y
    let f := (3 - 2 * u) / (2 - u)
    (-2 * y + κ * d = -2 * y + 2 * (2 * (1 - u) / (1 - b * t ^ 2) + b * y * f) /
      (z / y + b * f)) := by
  intro t b y z u f
  obtain ⟨hp, hc⟩ := radial_jet_coefficients (α := α) hL hκ hR
  change radialP α κ R / κ = t * (z / y + b * f) at hp
  change κ * radialC α L κ R = t * (2 * (1 - u) / (1 - b * t ^ 2) + b * y * f) at hc
  have ht : 0 < t := mul_pos hL hκ
  have hn : 0 < z / y + b * f :=
    pos_of_mul_pos_right (hp ▸ div_pos hP hκ) ht.le
  congr 1
  apply (eq_div_iff hn.ne').mpr
  apply mul_left_cancel₀ ht.ne'
  calc
    t * (κ * d * (z / y + b * f)) = (t * (z / y + b * f)) * (κ * d) := by ring
    _ = radialP α κ R * d := by rw [← hp, ← mul_assoc, div_mul_cancel₀ _ hκ.ne']
    _ = 2 * (κ * radialC α L κ R) := by rw [hbalance, mul_assoc]
    _ = t * (2 * (2 * (1 - u) / (1 - b * t ^ 2) + b * y * f)) := by
      rw [hc, mul_left_comm]

end NLW
