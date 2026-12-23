module

public import NLW.Angular.RealSeries

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Radial primitives of wave lattice reconstructions -/

public section

open scoped ComplexConjugate

namespace NLW

/-- The Fourier coefficients of the normalized primitive for twice the radial derivative.
The quotient is zero at every mode with zero radial label. -/
@[expose] noncomputable def latticeRadialPrimitive (d : ℕ) (f : WaveLattice → ℂ)
    (q : WaveLattice) : ℂ :=
  f q / (-(2 : ℂ) * Complex.I * ((quadValue q.2 / (d : ℝ) : ℝ) : ℂ))

/-- The primitive has zero coefficients on the zero radial labels. -/
theorem lattice_radial_primitive_eq_zero_of_radial_label_eq_zero (d : ℕ)
    (f : WaveLattice → ℂ) {q : WaveLattice} (hq : quadValue q.2 = 0) :
    latticeRadialPrimitive d f q = 0 := by
  simp only [latticeRadialPrimitive, hq, zero_div, Complex.ofReal_zero, mul_zero, div_zero]

/-- The radial primitive preserves rapid decay. -/
theorem RapidLattice.radial_primitive {f : WaveLattice → ℂ} (hf : RapidLattice f) (d : ℕ) :
    RapidLattice (latticeRadialPrimitive d f) := by
  have h := (hf.div_radial_label d).smul (-(2 : ℂ) * Complex.I)⁻¹
  convert h using 1
  funext q
  simp only [latticeRadialPrimitive, Pi.smul_apply, smul_eq_mul,
    div_mul_eq_div_div_swap, div_eq_inv_mul _ (-(2 : ℂ) * Complex.I)]

private theorem two_mul_radial_derivative_multiplier (d : ℕ) (q : WaveLattice) :
    2 * latticeCharDerivativeMultiplier d 0 1 q =
      -(2 : ℂ) * Complex.I * ((quadValue q.2 / (d : ℝ) : ℝ) : ℂ) := by
  simp only [latticeCharDerivativeMultiplier, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero,
    mul_one, zero_sub, Complex.ofReal_neg]
  ring

/-- The normalized radial primitive preserves conjugate symmetry. -/
theorem LatticeConjSymmetric.radial_primitive {f : WaveLattice → ℂ}
    (hf : LatticeConjSymmetric f) (d : ℕ) :
    LatticeConjSymmetric (latticeRadialPrimitive d f) := by
  intro q
  simp only [latticeRadialPrimitive, ← two_mul_radial_derivative_multiplier,
    hf q, lattice_char_derivative_multiplier_neg, map_div₀, map_mul, map_ofNat]

/-- Twice the radial derivative multiplier recovers the forcing coefficientwise when the
forcing vanishes at zero radial labels. -/
theorem two_mul_radial_derivative_multiplier_lattice_radial_primitive
    {d : ℕ} (hd : 0 < d) {f : WaveLattice → ℂ}
    (hf : ∀ q, quadValue q.2 = 0 → f q = 0) :
    (2 : ℂ) • (fun q ↦ latticeCharDerivativeMultiplier d 0 1 q *
      latticeRadialPrimitive d f q) = f := by
  funext q
  rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, two_mul_radial_derivative_multiplier]
  by_cases hq : quadValue q.2 = 0
  · rw [lattice_radial_primitive_eq_zero_of_radial_label_eq_zero d f hq, mul_zero, hf q hq]
  · have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
    exact mul_div_cancel₀ (f q)
      (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
        (fun h ↦ div_ne_zero hq hd' (Complex.ofReal_eq_zero.mp h)))

/-- The reconstructed primitive has radial derivative equal to half the reconstructed forcing. -/
theorem hasDerivAt_lattice_reconstruct_radial_primitive {d : ℕ} (hd : 0 < d)
    {f : WaveLattice → ℂ} (hf : RapidLattice f)
    (hzero : ∀ q, quadValue q.2 = 0 → f q = 0) (θ : ℝ × ℝ) (x : ℝ) :
    HasDerivAt (latticeReconstruct d (latticeRadialPrimitive d f) θ)
      (latticeReconstruct d f θ x / 2) x := by
  have h := hasDerivAt_lattice_series_along d θ 0 0 1 x (hf.radial_primitive d)
  simp only [smul_zero, add_zero, mul_one, zero_add] at h
  have hscale := lattice_series_smul (χ := latticeChar d θ x)
    (f := fun q ↦ latticeCharDerivativeMultiplier d 0 1 q * latticeRadialPrimitive d f q)
    (2 : ℂ)
  rw [two_mul_radial_derivative_multiplier_lattice_radial_primitive hd hzero] at hscale
  have heq := (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).2
    ((mul_comm _ (2 : ℂ)).trans hscale.symm)
  rw [heq] at h
  exact h

/-- Twice the ordinary derivative in the radial variable recovers the reconstructed forcing. -/
theorem two_mul_deriv_lattice_reconstruct_radial_primitive {d : ℕ} (hd : 0 < d)
    {f : WaveLattice → ℂ} (hf : RapidLattice f)
    (hzero : ∀ q, quadValue q.2 = 0 → f q = 0) (θ : ℝ × ℝ) (x : ℝ) :
    2 * deriv (latticeReconstruct d (latticeRadialPrimitive d f) θ) x =
      latticeReconstruct d f θ x := by
  rw [(hasDerivAt_lattice_reconstruct_radial_primitive hd hf hzero θ x).deriv]
  exact mul_div_cancel₀ _ (by norm_num)

end NLW
