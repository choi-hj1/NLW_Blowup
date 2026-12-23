module

public import NLW.Oscillator.GapBasis
public import NLW.Oscillator.HillFundamental
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Scaled Hill evolution over a period

The phase transfer in position and velocity divided by frequency satisfies
the scaled Hill system. Periodicity of the potential gives the shift laws
for the forward and inverse transfers.
-/

public section

namespace NLW

open scoped Matrix Matrix.Norms.Elementwise

variable {V : ℝ → ℝ} {k a b L : ℝ}

/-- The first-order Hill generator in position and velocity divided by frequency. -/
@[expose] noncomputable def scaledHillGenerator (k v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, k; -k - v / k, 0]

private theorem phase_scale_cancel (hk : k ≠ 0) :
    (!![1, 0; 0, k] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; 0, k⁻¹] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hk]

/-- The scaled transfer is the identity at coincident endpoints. -/
@[simp] theorem normalized_hill_transfer_initial (hV : Continuous V) (hk : k ≠ 0) :
    normalizedHillTransfer k hV a a = 1 := by
  rw [normalizedHillTransfer, hill_fundamental_matrix_initial, Matrix.mul_one,
    mul_eq_one_comm]
  exact phase_scale_cancel hk

/-- The scaled transfer has determinant one at every pair of endpoints. -/
@[simp] theorem det_normalized_hill_transfer (hV : Continuous V) (hk : k ≠ 0) :
    (normalizedHillTransfer k hV a b).det = 1 := by
  rw [normalizedHillTransfer, Matrix.det_mul, Matrix.det_mul, det_hill_fundamental_matrix,
    mul_one, ← Matrix.det_mul, mul_eq_one_comm.mp (phase_scale_cancel hk), Matrix.det_one]

/-- Scaled transfers compose in chronological order, with the later factor on the left. -/
theorem normalized_hill_transfer_mul (hV : Continuous V) (hk : k ≠ 0) (a b c : ℝ) :
    normalizedHillTransfer k hV b c * normalizedHillTransfer k hV a b =
      normalizedHillTransfer k hV a c := by
  simp only [normalizedHillTransfer, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (!![1, 0; 0, k] : Matrix (Fin 2) (Fin 2) ℝ),
    phase_scale_cancel hk, Matrix.one_mul, ← Matrix.mul_assoc (hillFundamentalMatrix k hV b c),
    hill_fundamental_matrix_mul]

/-- Reversing the endpoints gives the actual matrix inverse of the scaled transfer. -/
theorem inv_normalized_hill_transfer (hV : Continuous V) (hk : k ≠ 0) :
    (normalizedHillTransfer k hV a b)⁻¹ = normalizedHillTransfer k hV b a := by
  apply Matrix.inv_eq_left_inv
  rw [normalized_hill_transfer_mul hV hk, normalized_hill_transfer_initial hV hk]

private theorem hasDerivAt_scaled_matrix_iff {F : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {D : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ} :
    HasDerivAt F D t ↔ ∀ i j, HasDerivAt (fun s => F s i j) (D i j) t := by
  change HasDerivAt (fun s i j => F s i j) (fun i j => D i j) t ↔ _
  rw [hasDerivAt_pi]
  exact forall_congr' fun _ => hasDerivAt_pi

private theorem normalized_hill_transfer_eq_entries (hV : Continuous V) (hk : k ≠ 0) (t : ℝ) :
    normalizedHillTransfer k hV a t =
      !![(hillFundamentalFirst k hV a t).1, k * (hillFundamentalSecond k hV a t).1;
        (hillFundamentalFirst k hV a t).2 / k, (hillFundamentalSecond k hV a t).2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normalizedHillTransfer, hillFundamentalMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      div_eq_inv_mul]
  · exact mul_comm _ _
  · rw [mul_comm k⁻¹ _, mul_assoc, inv_mul_cancel₀ hk, mul_one]

/-- The forward scaled fundamental matrix solves `Φ' = A Φ` in the final time. -/
theorem hasDerivAt_normalizedHillTransfer (hV : Continuous V) (hk : k ≠ 0) (t : ℝ) :
    HasDerivAt (normalizedHillTransfer k hV a)
      (scaledHillGenerator k (V t) * normalizedHillTransfer k hV a t) t := by
  have h₁ := hasDerivAt_hillPosition (u := k) (a := a) hV (1, 0) t
  have h₂ := (hasDerivAt_hillPosition (u := k) (a := a) hV (0, 1) t).const_mul k
  have h₃ := (hasDerivAt_hillVelocity (u := k) (a := a) hV (1, 0) t).div_const k
  have h₄ := hasDerivAt_hillVelocity (u := k) (a := a) hV (0, 1) t
  apply hasDerivAt_scaled_matrix_iff.mpr
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [normalized_hill_transfer_eq_entries hV hk, scaledHillGenerator, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, zero_add, add_zero,
      hillFundamentalFirst, hillFundamentalSecond]
  · exact h₁.congr_deriv (by
      change _ = k * (hillVelocity k hV a (1, 0) t / k)
      field_simp [hk])
  · exact h₂
  · exact h₃.congr_deriv (by
      change -((k ^ 2 + V t) * hillPosition k hV a (1, 0) t) / k =
        (-k - V t / k) * hillPosition k hV a (1, 0) t
      field_simp [hk]
      ring)
  · exact h₄.congr_deriv (by
      change -((k ^ 2 + V t) * hillPosition k hV a (0, 1) t) =
        (-k - V t / k) * (k * hillPosition k hV a (0, 1) t)
      field_simp [hk]
      ring)

/-- The inverse scaled fundamental matrix solves `Ψ' = -(Ψ A)` in the final time. -/
theorem hasDerivAt_inv_normalizedHillTransfer (hV : Continuous V) (hk : k ≠ 0) (t : ℝ) :
    HasDerivAt (fun s => (normalizedHillTransfer k hV a s)⁻¹)
      (-((normalizedHillTransfer k hV a t)⁻¹ * scaledHillGenerator k (V t))) t := by
  have hinv (s : ℝ) : (normalizedHillTransfer k hV a s)⁻¹ =
      (normalizedHillTransfer k hV a s).adjugate := by
    rw [Matrix.inv_def, det_normalized_hill_transfer hV hk, Ring.inverse_one, one_smul]
  have hF := hasDerivAt_scaled_matrix_iff.mp (hasDerivAt_normalizedHillTransfer (a := a) hV hk t)
  simp only [hinv]
  apply hasDerivAt_scaled_matrix_iff.mpr
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [Matrix.adjugate_fin_two, scaledHillGenerator, Matrix.neg_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero]
  · refine (hF 1 1).congr_deriv ?_
    simp [scaledHillGenerator, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · refine (hF 0 1).neg.congr_deriv ?_
    simp [scaledHillGenerator, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · refine (hF 1 0).neg.congr_deriv ?_
    simp [scaledHillGenerator, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · refine (hF 0 0).congr_deriv ?_
    simp [scaledHillGenerator, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- Translating both endpoints by a period leaves the physical Hill transfer unchanged. -/
theorem hill_fundamental_matrix_add_period (hV : Continuous V) (hL : Function.Periodic V L) :
    hillFundamentalMatrix k hV (a + L) (b + L) = hillFundamentalMatrix k hV a b := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  let p : ℝ × ℝ := (v 0, v 1)
  have hv : ![p.1, p.2] = v := by
    funext i
    fin_cases i <;> rfl
  rw [← hv, hill_fundamental_matrix_mulVec, hill_fundamental_matrix_mulVec]
  have hd (t : ℝ) :
      HasDerivAt (fun s => hillSolution k hV (a + L) p (s + L))
        (hillGenerator k (V t) (hillSolution k hV (a + L) p (t + L))) t := by
    simpa only [Function.comp_def, one_smul, hL t] using
      (hasDerivAt_hillSolution (u := k) (a := a + L) hV p (t + L)).scomp t ((hasDerivAt_id' t).add_const L)
  have heq := eq_hill_solution (a := a) hV hd
  rw [hill_solution_initial] at heq
  change ![(hillSolution k hV (a + L) p (b + L)).1,
    (hillSolution k hV (a + L) p (b + L)).2] = _
  rw [show hillSolution k hV (a + L) p (b + L) = hillSolution k hV a p b
    from congrFun heq b]

/-- Translating both endpoints by a period leaves the scaled Hill transfer unchanged. -/
theorem normalized_hill_transfer_add_period (hV : Continuous V) (hL : Function.Periodic V L) :
    normalizedHillTransfer k hV (a + L) (b + L) = normalizedHillTransfer k hV a b := by
  rw [normalizedHillTransfer, hill_fundamental_matrix_add_period hV hL, ← normalizedHillTransfer]

/-- Shifting the final time by a period multiplies the scaled transfer on the right
by the one-period transfer from the same initial time. -/
theorem normalized_hill_transfer_period_shift (hV : Continuous V) (hk : k ≠ 0)
    (hL : Function.Periodic V L) (t : ℝ) :
    normalizedHillTransfer k hV a (t + L) =
      normalizedHillTransfer k hV a t * normalizedHillTransfer k hV a (a + L) := by
  rw [← normalized_hill_transfer_add_period (k := k) (a := a) (b := t) hV hL,
    normalized_hill_transfer_mul hV hk]

/-- Shifting the final time by a period multiplies the inverse scaled transfer
on the left by the inverse one-period transfer. -/
theorem inv_normalized_hill_transfer_period_shift (hV : Continuous V) (hk : k ≠ 0)
    (hL : Function.Periodic V L) (t : ℝ) :
    (normalizedHillTransfer k hV a (t + L))⁻¹ =
      (normalizedHillTransfer k hV a (a + L))⁻¹ * (normalizedHillTransfer k hV a t)⁻¹ := by
  rw [normalized_hill_transfer_period_shift hV hk hL, Matrix.mul_inv_rev]

/-- From time zero, the shifted fundamental matrix is the product `Φ(t) Φ(L)`. -/
theorem normalized_hill_transfer_zero_period_shift (hV : Continuous V) (hk : k ≠ 0)
    (hL : Function.Periodic V L) (t : ℝ) :
    normalizedHillTransfer k hV 0 (t + L) =
      normalizedHillTransfer k hV 0 t * normalizedHillTransfer k hV 0 L := by
  simpa only [zero_add] using normalized_hill_transfer_period_shift (a := 0) hV hk hL t

/-- From time zero, the shifted inverse is the product `Φ(L)⁻¹ Φ(t)⁻¹`. -/
theorem inv_normalized_hill_transfer_zero_period_shift (hV : Continuous V) (hk : k ≠ 0)
    (hL : Function.Periodic V L) (t : ℝ) :
    (normalizedHillTransfer k hV 0 (t + L))⁻¹ =
      (normalizedHillTransfer k hV 0 L)⁻¹ * (normalizedHillTransfer k hV 0 t)⁻¹ := by
  simpa only [zero_add] using inv_normalized_hill_transfer_period_shift (a := 0) hV hk hL t

end NLW
