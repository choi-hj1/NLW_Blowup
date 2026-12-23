module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.Constructions

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Energy conservation for the cutoff power oscillator

A common scalar multiplier in the two phase equations preserves the scaled oscillator energy.
For an odd power and initial phase `(1, 0)`, the energy bounds the trajectory in the closed
unit ball for the product max norm.
-/

public section

namespace NLW

variable {p : ℕ} {χ : ℝ × ℝ → ℝ} {P v : ℝ → ℝ}

/-- The derivative of the scaled energy vanishes wherever the cutoff equations hold. -/
theorem hasDerivAt_cutoff_oscillator_energy {t : ℝ}
    (hP : HasDerivAt P (χ (P t, v t) * v t) t)
    (hv : HasDerivAt v (χ (P t, v t) * -(P t ^ p)) t) :
    HasDerivAt (fun s => ((p : ℝ) + 1) * v s ^ 2 + 2 * P s ^ (p + 1)) 0 t := by
  convert ((hv.fun_pow 2).const_mul ((p : ℝ) + 1)).add
    ((hP.fun_pow (p + 1)).const_mul 2) using 1
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_one]
  ring

/-- With an arbitrary common cutoff multiplier, the scaled energy agrees at any two times. -/
theorem cutoff_oscillator_energy_conserved
    (hP : ∀ t, HasDerivAt P (χ (P t, v t) * v t) t)
    (hv : ∀ t, HasDerivAt v (χ (P t, v t) * -(P t ^ p)) t) (s t : ℝ) :
    ((p : ℝ) + 1) * v t ^ 2 + 2 * P t ^ (p + 1) =
      ((p : ℝ) + 1) * v s ^ 2 + 2 * P s ^ (p + 1) := by
  have hderiv := fun x => hasDerivAt_cutoff_oscillator_energy (hP x) (hv x)
  have hmono := monotone_of_hasDerivAt_nonneg hderiv le_rfl
  have hanti := antitone_of_hasDerivAt_nonpos hderiv le_rfl
  rcases le_total s t with hst | hts
  · exact le_antisymm (hanti hst) (hmono hst)
  · exact le_antisymm (hmono hts) (hanti hts)

/-- Starting at `(1, 0)`, the cutoff oscillator for an odd power stays in the closed unit ball. -/
theorem cutoff_oscillator_norm_le_one (hp : Odd p)
    (hP : ∀ t, HasDerivAt P (χ (P t, v t) * v t) t)
    (hv : ∀ t, HasDerivAt v (χ (P t, v t) * -(P t ^ p)) t)
    (hP0 : P 0 = 1) (hv0 : v 0 = 0) (t : ℝ) : ‖(P t, v t)‖ ≤ 1 := by
  have henergy : ((p : ℝ) + 1) * v t ^ 2 + 2 * P t ^ (p + 1) = 2 := by
    simpa only [hP0, hv0, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, one_pow,
      mul_one, zero_add] using cutoff_oscillator_energy_conserved hP hv 0 t
  have hp₁ : (1 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hp.pos)
  have hcoeff : (2 : ℝ) ≤ (p : ℝ) + 1 := by linarith only [hp₁]
  have hkin : 0 ≤ ((p : ℝ) + 1) * v t ^ 2 :=
    mul_nonneg (by linarith only [hcoeff]) (sq_nonneg _)
  have hpot : 0 ≤ P t ^ (p + 1) := hp.add_one.pow_nonneg _
  have hpos_pow : P t ^ (p + 1) ≤ 1 := by linarith only [henergy, hkin]
  have hvel_scaled : 2 * v t ^ 2 ≤ 2 := calc
    2 * v t ^ 2 ≤ ((p : ℝ) + 1) * v t ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    _ ≤ 2 := by linarith only [henergy, hpot]
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  constructor
  · apply (pow_le_one_iff_of_nonneg (n := p + 1) (abs_nonneg (P t)) (Nat.succ_ne_zero p)).mp
    rwa [hp.add_one.pow_abs]
  · exact (sq_le_one_iff_abs_le_one (v t)).mp (by linarith only [hvel_scaled])

/-- A cutoff equal to one on the closed unit ball leaves both phase equations untruncated
along the solution starting at `(1, 0)`. -/
theorem oscillator_hasDerivAt_of_cutoff (hp : Odd p)
    (hχ : ∀ z : ℝ × ℝ, ‖z‖ ≤ 1 → χ z = 1)
    (hP : ∀ t, HasDerivAt P (χ (P t, v t) * v t) t)
    (hv : ∀ t, HasDerivAt v (χ (P t, v t) * -(P t ^ p)) t)
    (hP0 : P 0 = 1) (hv0 : v 0 = 0) (t : ℝ) :
    HasDerivAt P (v t) t ∧ HasDerivAt v (-(P t ^ p)) t := by
  have hχt := hχ (P t, v t) (cutoff_oscillator_norm_le_one hp hP hv hP0 hv0 t)
  exact ⟨by simpa only [hχt, one_mul] using hP t, by simpa only [hχt, one_mul] using hv t⟩

end NLW
