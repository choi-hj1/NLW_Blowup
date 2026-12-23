module

public import NLW.Oscillator.HillTransfer

import NLW.Oscillator.PulseContinuity
import NLW.Oscillator.ZeroSlopeLimit
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Frequency symmetry of the Hill transfer

Frequency reversal conjugates the traveling coefficients of the regular real
transfer. For centered even potentials the reflected coefficient is odd. The
free phase across the pulse converts the transmitted coefficient to the physical
monodromy trace.
-/

public section

open Set
open scoped Matrix ComplexConjugate

namespace NLW

variable {W : ℝ → ℝ} {u a b T : ℝ}

/-- Reversing the frequency conjugates the transmitted coefficient on any interval. -/
theorem hill_transfer_a_neg (hW : Continuous W) :
    transferA (-u) (hillTransfer (-u) hW a b) =
      conj (transferA u (hillTransfer u hW a b)) := by
  have heven := hill_transfer_even (a := a) (b := b) hW u
  change hillTransfer (-u) hW a b = hillTransfer u hW a b at heven
  rw [heven]
  simp [transferA, map_div₀, map_ofNat, neg_mul, mul_neg]

/-- Reversing the frequency conjugates the reflected coefficient on any interval. -/
theorem hill_transfer_b_neg (hW : Continuous W) :
    transferB (-u) (hillTransfer (-u) hW a b) =
      conj (transferB u (hillTransfer u hW a b)) := by
  have heven := hill_transfer_even (a := a) (b := b) hW u
  change hillTransfer (-u) hW a b = hillTransfer u hW a b at heven
  rw [heven]
  simp [transferB, map_div₀, map_ofNat, neg_mul, mul_neg]

/-- The reflected coefficient is odd in frequency for a centered even potential. -/
theorem hill_transfer_b_odd (hW : Continuous W) (hT : 0 ≤ T)
    (heven : ∀ t ∈ Icc (-T) T, W (-t) = W t) :
    Function.Odd (fun u => transferB u (hillTransfer u hW (-T) T)) := by
  intro u
  change transferB (-u) (hillTransfer (-u) hW (-T) T) =
    -transferB u (hillTransfer u hW (-T) T)
  rw [hill_transfer_b_neg hW]
  obtain ⟨r, hr⟩ := transfer_b_mem_imaginary_of_reflection u
    (det_hill_transfer hW) (hill_transfer_reflection hW hT heven)
  rw [hr]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

/-- The actual normalized oscillator pulse has transmitted coefficient minus one
and reflected coefficient zero at zero frequency. -/
theorem oscillator_pulse_transfer_coeffs_zero
    {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
    (hp : Odd p) (hp₁ : 1 < p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
    (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)) :
    let L := Real.pi * η / 2
    let hW := continuous_truncatedScaledPotential hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
    let M := hillTransfer 0 hW (-L) L
    (transferA 0 M, transferB 0 M) = (-1, 0) := by
  dsimp only
  refine Prod.ext
    (pulse_transferA_zero_and_differentiable hp hp₁ hη hscale hP hv hP₀ hv₀ hleast).1 ?_
  let L := Real.pi * η / 2
  let hW := continuous_truncatedScaledPotential hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  have hdiag : hillTransfer 0 hW (-L) L 0 0 = hillTransfer 0 hW (-L) L 1 1 := by
    apply hill_transfer_diagonal_eq hW (div_nonneg (mul_nonneg Real.pi_pos.le hη.le) zero_le_two)
    intro t _
    exact even_truncatedScaledPotential_of_oscillator hP hv hv₀ t
  change transferB 0 (hillTransfer 0 hW (-L) L) = 0
  simp [transferB, hdiag]

private noncomputable def freePhaseMatrix (u t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![regularCos u t, regularSin u t; -(u ^ 2) * regularSin u t, regularCos u t]

private noncomputable def freeCoordsMatrix (u t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![regularCos u t, -regularSin u t; u ^ 2 * regularSin u t, regularCos u t]

private theorem free_phase_matrix_mulVec (u t : ℝ) (z : ℝ × ℝ) :
    freePhaseMatrix u t *ᵥ ![z.1, z.2] =
      ![(realTransferPhase u t z).1, (realTransferPhase u t z).2] := by
  ext i
  fin_cases i <;> simp [freePhaseMatrix, realTransferPhase, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, mul_comm]

private theorem free_phase_mul_free_coords (u t : ℝ) :
    freePhaseMatrix u t * freeCoordsMatrix u t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [freePhaseMatrix, freeCoordsMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | (ring; done) | linear_combination regular_free_basis_det u t

private theorem hill_fundamental_mul_free_phase (hW : Continuous W) :
    hillFundamentalMatrix u hW a b * freePhaseMatrix u a =
      freePhaseMatrix u b * hillTransfer u hW a b := by
  apply Matrix.ext_iff_mulVec.mpr
  intro z
  have hz : ![z 0, z 1] = z := by
    funext i
    fin_cases i <;> rfl
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [← hz, free_phase_matrix_mulVec u a (z 0, z 1), hill_fundamental_matrix_mulVec]
  have ht := hill_transfer_mulVec_hillSolution (u := u) (a := a) (b := b) hW (z 0, z 1)
  dsimp only at ht
  rw [ht, free_phase_matrix_mulVec, real_transfer_phase_coords]

private theorem free_coords_mul_free_phase (u a b : ℝ) :
    freeCoordsMatrix u a * freePhaseMatrix u b = freePhaseMatrix u (b - a) := by
  by_cases hu : u = 0
  · subst u
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [freeCoordsMatrix, freePhaseMatrix, Matrix.mul_apply, Fin.sum_univ_two,
        sub_eq_add_neg, add_comm]
  · apply Matrix.ext
    simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [freeCoordsMatrix, freePhaseMatrix, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, regularCos,
        regularSin_eq_sin_div hu, mul_sub, Real.cos_sub, Real.sin_sub] <;>
      field_simp [hu] <;> ring

/-- In phase coordinates, the Hill trace is the trace of the regular transfer
followed by the free phase evolution for the elapsed time. This formula also holds at zero. -/
theorem trace_hill_fundamental_matrix (hW : Continuous W) :
    let M := hillTransfer u hW a b
    (hillFundamentalMatrix u hW a b).trace =
      regularCos u (b - a) * (M 0 0 + M 1 1) +
        regularSin u (b - a) * (M 1 0 - u ^ 2 * M 0 1) := by
  dsimp only
  have hphase := congrArg (fun M => M * freeCoordsMatrix u a)
    (hill_fundamental_mul_free_phase (u := u) (a := a) (b := b) hW)
  rw [Matrix.mul_assoc (hillFundamentalMatrix u hW a b), free_phase_mul_free_coords,
    Matrix.mul_one] at hphase
  rw [hphase, Matrix.trace_mul_comm, ← Matrix.mul_assoc, free_coords_mul_free_phase,
    Matrix.trace_fin_two]
  simp only [freePhaseMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- At nonzero frequency, the physical Hill trace is twice the real part of the
transmitted coefficient with the free phase across the interval restored. -/
theorem trace_hill_fundamental_matrix_eq_two_re (hW : Continuous W) (hu : u ≠ 0) :
    (hillFundamentalMatrix u hW a b).trace =
      2 * (Complex.exp (((u * (b - a) : ℝ) : ℂ) * Complex.I) *
        transferA u (hillTransfer u hW a b)).re := by
  let M := hillTransfer u hW a b
  rw [trace_hill_fundamental_matrix, regularCos, regularSin_eq_sin_div hu]
  change _ = 2 * (Complex.exp (((u * (b - a) : ℝ) : ℂ) * Complex.I) *
    transferA u M).re
  have hre (z : ℂ) : 2 * z.re = ((2 : ℂ) * z).re := by
    norm_num [Complex.mul_re]
  rw [hre, ← mul_assoc, mul_comm (2 : ℂ), mul_assoc,
    two_mul_transfer_a, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, ← Complex.ofReal_div]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.sub_im,
    Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_add]
  field_simp [hu]
  ring

/-- The physical monodromy of the actual normalized oscillator pulse has trace
twice the real part of the phase-corrected transmitted coefficient at every real frequency. -/
theorem trace_oscillator_pulse_hill_fundamental_matrix_eq_two_re
    {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
    (hp : Odd p) (hp₁ : 1 < p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
    (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)) :
    let L := Real.pi * η / 2
    let hW := continuous_truncatedScaledPotential hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
    (hillFundamentalMatrix u hW (-L) L).trace =
      2 * (Complex.exp (((Real.pi * η * u : ℝ) : ℂ) * Complex.I) *
        transferA u (hillTransfer u hW (-L) L)).re := by
  dsimp only
  let L := Real.pi * η / 2
  let hW := continuous_truncatedScaledPotential hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  by_cases hu : u = 0
  · subst u
    have hA : transferA 0 (hillTransfer 0 hW (-L) L) = -1 :=
      congrArg Prod.fst
        (oscillator_pulse_transfer_coeffs_zero hp hp₁ hη hscale hP hv hP₀ hv₀ hleast)
    change (hillFundamentalMatrix 0 hW (-L) L).trace = _
    rw [hA]
    have hfirst : hillFundamentalFirst 0 hW (-L) L = (-1, 0) :=
      (hillSolution_zero_truncatedScaledPotential_endpoints
        hp hp₁ hη hscale hP hv hP₀ hv₀ hleast).2
    have hdet := det_hill_fundamental_matrix (u := 0) (a := -L) hW L
    rw [hillFundamentalMatrix, Matrix.det_fin_two_of, hfirst] at hdet
    simp only [mul_zero, sub_zero, neg_mul, one_mul] at hdet
    have hsecond : (hillFundamentalSecond 0 hW (-L) L).2 = -1 :=
      neg_eq_iff_eq_neg.mp hdet
    rw [hillFundamentalMatrix, Matrix.trace_fin_two_of, hfirst, hsecond]
    norm_num
  · rw [trace_hill_fundamental_matrix_eq_two_re _ hu]
    rw [show u * (Real.pi * η / 2 - -(Real.pi * η / 2)) = Real.pi * η * u by ring]

end NLW
