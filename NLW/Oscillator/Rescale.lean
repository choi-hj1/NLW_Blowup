module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# Rescaling the power oscillator

Rescaling time by a positive factor preserves the oscillator system when the
position and velocity are multiplied by the corresponding amplitude factors.
-/

public section

namespace NLW

/-- The position after scaling time by `c` in the oscillator with force `-P^p`. -/
@[expose] noncomputable def oscillatorRescale (p : ℕ) (c : ℝ) (P : ℝ → ℝ) (t : ℝ) : ℝ :=
  c ^ (2 / ((p : ℝ) - 1)) * P (c * t)

/-- The rescaled velocity, with an extra factor of `c` from the time derivative. -/
@[expose] noncomputable def oscillatorRescaleVelocity (p : ℕ) (c : ℝ) (v : ℝ → ℝ)
    (t : ℝ) : ℝ :=
  c ^ (2 / ((p : ℝ) - 1)) * c * v (c * t)

private theorem oscillator_rescale_amplitude_pow {p : ℕ} (hp : 1 < p) {c : ℝ} (hc : 0 < c) :
    (c ^ (2 / ((p : ℝ) - 1))) ^ p = c ^ (2 / ((p : ℝ) - 1)) * c ^ (2 : ℕ) := by
  let α : ℝ := 2 / ((p : ℝ) - 1)
  change (c ^ α) ^ p = c ^ α * c ^ (2 : ℕ)
  have hp' : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hα : α * ((p : ℝ) - 1) = 2 := div_mul_cancel₀ _ (sub_ne_zero.mpr hp'.ne')
  rw [mul_sub, mul_one] at hα
  have hexponent : α * (p : ℝ) = α + 2 := by
    rw [add_comm α, ← sub_eq_iff_eq_add]
    exact hα
  rw [← Real.rpow_natCast (c ^ α) p, ← Real.rpow_mul hc.le, hexponent,
    Real.rpow_add hc, Real.rpow_two]

/-- The rescaled position and velocity satisfy the same two derivative equations. -/
theorem oscillator_rescale_system {p : ℕ} {c : ℝ} {P v : ℝ → ℝ}
    (hp : 1 < p) (hc : 0 < c)
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t) :
    (∀ t, HasDerivAt (oscillatorRescale p c P) (oscillatorRescaleVelocity p c v t) t) ∧
    (∀ t, HasDerivAt (oscillatorRescaleVelocity p c v) (-(oscillatorRescale p c P t ^ p)) t) := by
  let A : ℝ := c ^ (2 / ((p : ℝ) - 1))
  have htime (t : ℝ) : HasDerivAt (fun s : ℝ => c * s) c t := hasDerivAt_const_mul c
  constructor
  · intro t
    change HasDerivAt (fun s => A * P (c * s)) (A * c * v (c * t)) t
    rw [mul_assoc A c, mul_comm c (v (c * t))]
    exact ((hP (c * t)).comp t (htime t)).const_mul A
  · intro t
    change HasDerivAt (fun s => A * c * v (c * s)) (-((A * P (c * t)) ^ p)) t
    have hA : A ^ p = A * c ^ (2 : ℕ) := oscillator_rescale_amplitude_pow hp hc
    have hforce : (A * c) * (-(P (c * t) ^ p) * c) = -((A * P (c * t)) ^ p) := by
      rw [mul_pow, hA]
      ring
    rw [← hforce]
    exact ((hv (c * t)).comp t (htime t)).const_mul (A * c)

/-- A period `T` of the original position becomes a period `T / c` after rescaling. -/
theorem oscillator_rescale_periodic {p : ℕ} {c T : ℝ} {P : ℝ → ℝ}
    (hc : c ≠ 0) (hT : Function.Periodic P T) :
    Function.Periodic (oscillatorRescale p c P) (T / c) := by
  intro t
  simp only [oscillatorRescale, mul_add, mul_div_cancel₀ _ hc, hT (c * t)]

/-- An antiperiod `T` of the original position becomes an antiperiod `T / c` after rescaling. -/
theorem oscillator_rescale_antiperiodic {p : ℕ} {c T : ℝ} {P : ℝ → ℝ}
    (hc : c ≠ 0) (hT : Function.Antiperiodic P T) :
    Function.Antiperiodic (oscillatorRescale p c P) (T / c) := by
  intro t
  simp only [oscillatorRescale, mul_add, mul_div_cancel₀ _ hc, hT (c * t), mul_neg]

end NLW
