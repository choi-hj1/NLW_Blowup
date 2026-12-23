module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The real and complex transfer bases

The real modes are `cos (u * t)` and `sin (u * t) / u`. For nonzero frequency,
the two exponential modes give a conjugate-paired transfer matrix.
Unit determinant and reflection give the signed norm identity and the
purely imaginary reflected coefficient, respectively.
-/

public section

open scoped Matrix ComplexConjugate

namespace NLW

/-- Time reflection fixes the cosine mode and negates the normalized sine mode. -/
@[expose] def transferReflection : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, -1]

/-- A determinant-one transfer inverted by time reflection has equal diagonal entries. -/
theorem transfer_diagonal_eq_of_reflection {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : M.det = 1) (href : transferReflection * M * transferReflection = M⁻¹) :
    M 0 0 = M 1 1 := by
  have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) href
  simpa [transferReflection, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.inv_def,
    hdet, Ring.inverse_one, Matrix.adjugate_fin_two] using h

/-- Columns express the positive and negative exponential modes in the real mode basis. -/
@[expose] noncomputable def exponentialToTrig (u : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 1; (u : ℂ) * Complex.I, -((u : ℂ) * Complex.I)]

private theorem transfer_frequency_ne_zero {u : ℝ} (hu : u ≠ 0) :
    (u : ℂ) * Complex.I ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr hu) Complex.I_ne_zero

/-- The exponential-to-trigonometric basis matrix is invertible at nonzero frequency. -/
theorem exponential_to_trig_det_ne_zero {u : ℝ} (hu : u ≠ 0) :
    (exponentialToTrig u).det ≠ 0 := by
  simp only [exponentialToTrig, Matrix.det_fin_two_of, one_mul, sub_eq_add_neg]
  rw [← two_mul]
  exact mul_ne_zero (by norm_num) (neg_ne_zero.mpr (transfer_frequency_ne_zero hu))

/-- The basis matrix converts arbitrary exponential coefficients into coefficients of
the same function in the trigonometric basis. -/
theorem exponential_to_trig_eval {u : ℝ} (hu : u ≠ 0) (t : ℝ) (v : Fin 2 → ℂ) :
    (Real.cos (u * t) : ℂ) * (exponentialToTrig u *ᵥ v) 0 +
        (Real.sin (u * t) / u : ℝ) * (exponentialToTrig u *ᵥ v) 1 =
      Complex.exp (((u * t : ℝ) : ℂ) * Complex.I) * v 0 +
        Complex.exp (-(((u * t : ℝ) : ℂ) * Complex.I)) * v 1 := by
  rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Complex.ofReal_div]
  simp only [exponentialToTrig, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  field_simp [Complex.ofReal_ne_zero.mpr hu]
  ring

/-- A real transfer matrix, complexified and conjugated into the exponential basis. -/
@[expose] noncomputable def complexTransfer (u : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (exponentialToTrig u)⁻¹ * Complex.ofRealHom.mapMatrix M * exponentialToTrig u

/-- Changing basis after the complex transfer agrees with applying the real transfer
to the changed coefficients. -/
theorem exponential_to_trig_mul_complex_transfer {u : ℝ} (hu : u ≠ 0)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    exponentialToTrig u * complexTransfer u M =
      Complex.ofRealHom.mapMatrix M * exponentialToTrig u := by
  rw [complexTransfer, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (exponential_to_trig_det_ne_zero hu)),
    Matrix.one_mul]

/-- The transmitted coefficient in the positive-frequency column of the transfer. -/
@[expose] noncomputable def transferA (u : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  ((M 0 0 : ℂ) + M 1 1 + (u : ℂ) * Complex.I * M 0 1 +
    (M 1 0 : ℂ) / ((u : ℂ) * Complex.I)) / 2

/-- The reflected coefficient in the positive-frequency column of the transfer. -/
@[expose] noncomputable def transferB (u : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  ((M 0 0 : ℂ) - M 1 1 + (u : ℂ) * Complex.I * M 0 1 -
    (M 1 0 : ℂ) / ((u : ℂ) * Complex.I)) / 2

/-- The complex transfer has conjugate-paired columns for every real matrix. -/
theorem complex_transfer_eq {u : ℝ} (hu : u ≠ 0) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    complexTransfer u M =
      !![transferA u M, conj (transferB u M); transferB u M, conj (transferA u M)] := by
  have hunit := isUnit_iff_ne_zero.mpr (exponential_to_trig_det_ne_zero hu)
  have hmul : exponentialToTrig u *
      !![transferA u M, conj (transferB u M); transferB u M, conj (transferA u M)] =
        Complex.ofRealHom.mapMatrix M * exponentialToTrig u := by
    apply Matrix.ext
    simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [exponentialToTrig, transferA, transferB, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, RingHom.mapMatrix_apply,
        Matrix.map_apply, Complex.ofRealHom_eq_coe, map_add, map_sub, map_mul, map_div₀,
        Complex.conj_ofReal, Complex.conj_I, map_ofNat, one_mul, mul_one, mul_neg, div_neg] <;>
      field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.I_ne_zero] <;> ring
  calc
    complexTransfer u M =
        (exponentialToTrig u)⁻¹ * (Complex.ofRealHom.mapMatrix M * exponentialToTrig u) := by
      rw [complexTransfer, Matrix.mul_assoc]
    _ = _ := by
      rw [← hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]

private theorem div_transfer_frequency (u x : ℝ) :
    (x : ℂ) / ((u : ℂ) * Complex.I) = -Complex.I * ((x : ℂ) / u) := by
  rw [div_mul_eq_div_div, Complex.div_I]
  ring

/-- The doubled transmitted coefficient in paper coordinates. -/
theorem two_mul_transfer_a (u : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    2 * transferA u M =
      (M 0 0 : ℂ) + M 1 1 + Complex.I * u * M 0 1 - Complex.I * ((M 1 0 : ℂ) / u) := by
  rw [transferA, div_transfer_frequency]
  ring

/-- Equal diagonal entries give the paper formula for the doubled reflected coefficient. -/
theorem two_mul_transfer_b (u : ℝ) {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdiag : M 0 0 = M 1 1) :
    2 * transferB u M = Complex.I * u * M 0 1 + Complex.I * ((M 1 0 : ℂ) / u) := by
  rw [transferB, hdiag, div_transfer_frequency]
  ring

/-- The complex transfer preserves the determinant of the real transfer. -/
theorem det_complex_transfer {u : ℝ} (hu : u ≠ 0) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (complexTransfer u M).det = (M.det : ℂ) := by
  have h := congrArg Matrix.det (exponential_to_trig_mul_complex_transfer hu M)
  rw [Matrix.det_mul, Matrix.det_mul, ← Complex.ofRealHom.map_det, mul_comm
    (Complex.ofRealHom M.det)] at h
  exact mul_left_cancel₀ (exponential_to_trig_det_ne_zero hu) h

/-- Unit real determinant gives the signed squared norm identity for the two coefficients. -/
theorem transfer_norm_sq_sub {u : ℝ} (hu : u ≠ 0) {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : M.det = 1) :
    ‖transferA u M‖ ^ 2 - ‖transferB u M‖ ^ 2 = 1 := by
  have h := det_complex_transfer hu M
  rw [complex_transfer_eq hu, Matrix.det_fin_two_of, mul_comm (conj (transferB u M)),
    Complex.mul_conj', Complex.mul_conj', hdet, Complex.ofReal_one] at h
  exact Complex.ofReal_inj.mp (by
    simpa only [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one] using h)

/-- For a determinant-one reflection-symmetric real transfer the reflected coefficient
belongs to the imaginary axis. -/
theorem transfer_b_mem_imaginary_of_reflection (u : ℝ)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1)
    (href : transferReflection * M * transferReflection = M⁻¹) :
    ∃ b : ℝ, transferB u M = Complex.I * (b : ℂ) := by
  refine ⟨(u * M 0 1 + M 1 0 / u) / 2, ?_⟩
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  rw [two_mul_transfer_b u (transfer_diagonal_eq_of_reflection hdet href)]
  push_cast
  ring

end NLW
