module

public import NLW.Angular.Potential

import Mathlib.Tactic.Ring

/-! # Periodicity in the two angular variables -/

public section

namespace NLW

private theorem angularPhase_add_two_pi_mul_int (u k : ℤ × ℤ) (φ : ℝ) (θ : ℝ × ℝ) :
    angularPhase u φ (θ + ((2 * Real.pi) * (k.1 : ℝ), (2 * Real.pi) * (k.2 : ℝ))) =
      angularPhase u φ θ + ((u.1 * k.1 + u.2 * k.2 : ℤ) : ℝ) * (2 * Real.pi) := by
  simp only [angularPhase, Prod.fst_add, Prod.snd_add, Int.cast_add, Int.cast_mul]
  ring

/-- Each angular sine mode is invariant under independent integer turns in the two angles. -/
theorem angularSin_add_two_pi_mul_int (N : ℕ) (i : AngularIndex N) (θ : ℝ × ℝ) (k : ℤ × ℤ) :
    angularSin N i (θ + ((2 * Real.pi) * (k.1 : ℝ), (2 * Real.pi) * (k.2 : ℝ))) =
      angularSin N i θ := by
  simp only [angularSin, angularPhase_add_two_pi_mul_int, Real.sin_add_int_mul_two_pi]

/-- Each angular cosine mode is invariant under independent integer turns in the two angles. -/
theorem angularCos_add_two_pi_mul_int (N : ℕ) (i : AngularIndex N) (θ : ℝ × ℝ) (k : ℤ × ℤ) :
    angularCos N i (θ + ((2 * Real.pi) * (k.1 : ℝ), (2 * Real.pi) * (k.2 : ℝ))) =
      angularCos N i θ := by
  simp only [angularCos, angularPhase_add_two_pi_mul_int, Real.cos_add_int_mul_two_pi]

/-- The angular potential is invariant under independent integer turns in the two angles. -/
theorem angularPotential_add_two_pi_mul_int (N : ℕ) (a : ℝ) (θ : ℝ × ℝ) (k : ℤ × ℤ) :
    angularPotential N a (θ + ((2 * Real.pi) * (k.1 : ℝ), (2 * Real.pi) * (k.2 : ℝ))) =
      angularPotential N a θ := by
  simp only [angularPotential, angularSin_add_two_pi_mul_int]

end NLW
