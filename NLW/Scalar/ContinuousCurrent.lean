module

public import NLW.Scalar.CovarianceCurrent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The covariance current on continuous matrix fields

The cutoff virial estimate lifts to real linear functionals that are positive
on pointwise nonnegative continuous matrix fields. This applies in particular
to the continuous tests on a compact Hausdorff space.
-/

public section

namespace NLW

open scoped ComplexConjugate Matrix

variable {X : Type*} [TopologicalSpace X]

/-- The cutoff virial matrix as a continuous field at nonzero frequency. -/
@[expose] noncomputable def continuousCovarianceVirialMatrix (k V χ d : C(X, ℝ))
    (hk : ∀ x, k x ≠ 0) : C(X, Matrix (Fin 2) (Fin 2) ℂ) where
  toFun x := covarianceVirialMatrix (k x) (V x) (χ x) (d x)
  continuous_toFun := by
    have hχsq := χ.continuous.pow 2
    have hdiag := (hχsq.mul ((continuous_const : Continuous fun _ : X => (1 : ℝ)).add
      (V.continuous.div (k.continuous.pow 2) fun x => pow_ne_zero 2 (hk x)))).neg
    have hoff := (χ.continuous.mul d.continuous).div k.continuous hk
    apply continuous_matrix
    simp only [Fin.forall_fin_two, covarianceVirialMatrix, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨Complex.continuous_ofReal.comp hdiag, Complex.continuous_ofReal.comp hoff⟩,
      ⟨Complex.continuous_ofReal.comp hoff, Complex.continuous_ofReal.comp hχsq⟩⟩

/-- Evaluation of the continuous cutoff virial field. -/
@[simp] theorem continuousCovarianceVirialMatrix_apply (k V χ d : C(X, ℝ))
    (hk : ∀ x, k x ≠ 0) (x : X) :
    continuousCovarianceVirialMatrix k V χ d hk x =
      covarianceVirialMatrix (k x) (V x) (χ x) (d x) :=
  rfl

/-- The continuous Hill current field scaled by the square of the cutoff. -/
@[expose] noncomputable def continuousScaledCurrentField (χ : C(X, ℝ)) :
    C(X, Matrix (Fin 2) (Fin 2) ℂ) :=
  χ ^ 2 • ContinuousMap.const X hillCurrentMatrix

/-- Evaluation of the squared-cutoff current field. -/
@[simp] theorem continuousScaledCurrentField_apply (χ : C(X, ℝ)) (x : X) :
    continuousScaledCurrentField χ x = (χ x) ^ 2 • hillCurrentMatrix :=
  rfl

private def currentQuad (A : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) : ℝ :=
  ((fun i => conj (z i)) ⬝ᵥ (A *ᵥ z)).re

private theorem currentQuad_add (A B : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) :
    currentQuad (A + B) z = currentQuad A z + currentQuad B z := by
  simp only [currentQuad, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

private theorem currentQuad_sub (A B : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) :
    currentQuad (A - B) z = currentQuad A z - currentQuad B z := by
  simp only [currentQuad, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]

private theorem currentQuad_smul (r : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) :
    currentQuad (r • A) z = r * currentQuad A z := by
  simp only [currentQuad, Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul]

/-- When `1 / 16 ≤ k x` for every `x`, a positive real linear functional on continuous matrix
fields satisfying the cutoff virial and current moments has its uncut current bounded by
`c * ((1539 / 2) * D ^ 2)` times its position moment. -/
theorem abs_continuous_covariance_current_le
    (Λ : C(X, Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] ℝ)
    (hΛ : ∀ A : C(X, Matrix (Fin 2) (Fin 2) ℂ),
      (∀ x (z : Fin 2 → ℂ), 0 ≤ ((fun i => conj (z i)) ⬝ᵥ (A x *ᵥ z)).re) → 0 ≤ Λ A)
    {k V χ d φ : C(X, ℝ)} {c D : ℝ} (hc : 0 < c)
    (hk : ∀ x, 1 / 16 ≤ k x) (hV : ∀ x, χ x ≠ 0 → |V x| ≤ 1)
    (hχ : ∀ x, |χ x| ≤ D) (hd : ∀ x, |d x| ≤ D) (hφ : ∀ x, 0 ≤ φ x)
    (hvirial : Λ (φ • continuousCovarianceVirialMatrix k V χ d
      (fun x => ne_of_gt (lt_of_lt_of_le (by norm_num) (hk x)))) = 0)
    (hcurrent : Λ (φ • ContinuousMap.const X hillCurrentMatrix) =
      c * Λ (φ • continuousScaledCurrentField χ)) :
    |Λ (φ • ContinuousMap.const X hillCurrentMatrix)| ≤
      (c * ((1539 / 2) * D ^ 2)) * Λ (φ • ContinuousMap.const X (Matrix.diagonal ![(1 : ℂ), 0])) := by
  let P := φ • ContinuousMap.const X (Matrix.diagonal ![(1 : ℂ), 0])
  let A := φ • continuousCovarianceVirialMatrix k V χ d
    (fun x => ne_of_gt (lt_of_lt_of_le (by norm_num) (hk x)))
  let J := φ • continuousScaledCurrentField χ
  let B := ((1539 / 2) * D ^ 2) • P + A
  have hpoint (x : X) (z : Fin 2 → ℂ) : |currentQuad (J x) z| ≤ currentQuad (B x) z := by
    have h : |currentQuad ((χ x) ^ 2 • hillCurrentMatrix) z| ≤
        currentQuad (((1539 / 2) * D ^ 2) • Matrix.diagonal ![(1 : ℂ), 0] +
          covarianceVirialMatrix (k x) (V x) (χ x) (d x)) z :=
      abs_covariance_cutoff_current_le (hk x) (hV x) (hχ x) (hd x) z
    rw [show J x = (φ • continuousScaledCurrentField χ) x from rfl,
      ContinuousMap.smul_apply', continuousScaledCurrentField_apply,
      currentQuad_smul, abs_mul, abs_of_nonneg (hφ x)]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left h (hφ x)
      _ = _ := by
        simp only [B, P, A, add_apply, smul_apply,
          ContinuousMap.smul_apply', ContinuousMap.const_apply,
          continuousCovarianceVirialMatrix_apply, currentQuad_add, currentQuad_smul]
        ring
  have hplus : 0 ≤ Λ (B + J) := hΛ _ fun x z => by
    change 0 ≤ currentQuad (B x + J x) z
    rw [currentQuad_add]
    linarith only [(abs_le.mp (hpoint x z)).1]
  have hminus : 0 ≤ Λ (B - J) := hΛ _ fun x z => by
    change 0 ≤ currentQuad (B x - J x) z
    rw [currentQuad_sub]
    exact sub_nonneg.mpr (abs_le.mp (hpoint x z)).2
  have hB : Λ B = ((1539 / 2) * D ^ 2) * Λ P := by
    change Λ (((1539 / 2) * D ^ 2) • P + A) = _
    rw [map_add, map_smul, smul_eq_mul, show Λ A = 0 from hvirial, add_zero]
  rw [map_add, hB] at hplus
  rw [map_sub, hB] at hminus
  have hbound : |Λ J| ≤ ((1539 / 2) * D ^ 2) * Λ P :=
    abs_le.mpr ⟨by linarith only [hplus], sub_nonneg.mp hminus⟩
  rw [hcurrent, abs_mul, abs_of_pos hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hbound hc.le

end NLW
