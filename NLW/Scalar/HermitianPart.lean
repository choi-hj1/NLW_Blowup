module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.ContinuousMap.Star
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Tactic.NormNum

/-! # Positivity via the Hermitian part of continuous matrix fields

Taking the Hermitian part preserves the real quadratic form. A real linear functional
invariant under the pointwise adjoint therefore tests the same positivity cone as in
`NLW.abs_continuous_covariance_current_le`.
-/

public section

namespace NLW

open scoped ComplexConjugate Matrix ComplexOrder

variable {X ι : Type*} [TopologicalSpace X]

/-- The pointwise average of a continuous complex matrix field and its adjoint. -/
@[expose] noncomputable def continuousHermitianPart (A : C(X, Matrix ι ι ℂ)) :
    C(X, Matrix ι ι ℂ) :=
  (1 / 2 : ℝ) • (A + star A)

/-- The Hermitian part is given pointwise by the matrix average. -/
@[simp] theorem continuousHermitianPart_apply (A : C(X, Matrix ι ι ℂ)) (x : X) :
    continuousHermitianPart A x = (1 / 2 : ℝ) • (A x + (A x)ᴴ) :=
  rfl

/-- The Hermitian part is pointwise Hermitian. -/
theorem isHermitian_continuousHermitianPart (A : C(X, Matrix ι ι ℂ)) (x : X) :
    (continuousHermitianPart A x).IsHermitian := by
  rw [continuousHermitianPart_apply, Matrix.IsHermitian, Matrix.conjTranspose_smul,
    star_trivial, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

variable [Fintype ι]

/-- Taking the adjoint conjugates a matrix's quadratic form. -/
theorem star_dotProduct_mulVec_conjTranspose (A : Matrix ι ι ℂ) (z : ι → ℂ) :
    star z ⬝ᵥ (Aᴴ *ᵥ z) = star (star z ⬝ᵥ (A *ᵥ z)) := by
  rw [← Matrix.star_dotProduct, Matrix.star_mulVec, Matrix.dotProduct_mulVec]

/-- Taking the Hermitian part preserves the real quadratic form pointwise. -/
theorem re_dotProduct_mulVec_continuousHermitianPart (A : C(X, Matrix ι ι ℂ))
    (x : X) (z : ι → ℂ) :
    (star z ⬝ᵥ (continuousHermitianPart A x *ᵥ z)).re =
      (star z ⬝ᵥ (A x *ᵥ z)).re := by
  rw [continuousHermitianPart_apply, Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re,
    Matrix.add_mulVec, dotProduct_add, Complex.add_re, star_dotProduct_mulVec_conjTranspose]
  change (1 / 2 : ℝ) * ((star z ⬝ᵥ (A x *ᵥ z)).re +
    (conj (star z ⬝ᵥ (A x *ᵥ z))).re) = _
  rw [Complex.conj_re, ← two_mul, ← mul_assoc]
  norm_num

/-- The Hermitian part is positive semidefinite wherever the original real quadratic form
is nonnegative. -/
theorem posSemidef_continuousHermitianPart (A : C(X, Matrix ι ι ℂ)) (x : X)
    (hA : ∀ z : ι → ℂ, 0 ≤ (star z ⬝ᵥ (A x *ᵥ z)).re) :
    (continuousHermitianPart A x).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_continuousHermitianPart A x)
  intro z
  exact Complex.nonneg_iff.mpr
    ⟨(re_dotProduct_mulVec_continuousHermitianPart A x z).symm ▸ hA z,
      (Matrix.isHermitian_iff_im_dotProduct_mulVec_eq_zero_of_complex.mp
        (isHermitian_continuousHermitianPart A x) z).symm⟩

omit [Fintype ι] in
/-- Adjoint invariance of a real linear functional is equivalent to its vanishing on
pointwise skew-Hermitian fields. -/
theorem linearMap_star_invariant_iff (Λ : C(X, Matrix ι ι ℂ) →ₗ[ℝ] ℝ) :
    (∀ A, Λ (star A) = Λ A) ↔
      (∀ A : C(X, Matrix ι ι ℂ), (∀ x, (A x)ᴴ = -(A x)) → Λ A = 0) := by
  constructor
  · intro hinv A hA
    have hstar : star A = -A := ContinuousMap.ext hA
    have h : -Λ A = Λ A := by simpa only [hstar, map_neg] using hinv A
    exact neg_eq_self.mp h
  · intro hskew A
    have h := hskew (A - star A) fun x => by
      change (A x - (A x)ᴴ)ᴴ = -(A x - (A x)ᴴ)
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, neg_sub]
    rw [map_sub, sub_eq_zero] at h
    exact h.symm

/-- An adjoint-invariant real linear functional positive on continuous positive semidefinite
tests is positive on every continuous test with pointwise nonnegative real quadratic form. -/
theorem linearMap_nonneg_of_posSemidef_of_star_invariant
    (Λ : C(X, Matrix ι ι ℂ) →ₗ[ℝ] ℝ)
    (hinv : ∀ A, Λ (star A) = Λ A)
    (hpos : ∀ A : C(X, Matrix ι ι ℂ), (∀ x, (A x).PosSemidef) → 0 ≤ Λ A)
    (A : C(X, Matrix ι ι ℂ))
    (hA : ∀ x (z : ι → ℂ), 0 ≤ ((fun i => conj (z i)) ⬝ᵥ (A x *ᵥ z)).re) :
    0 ≤ Λ A := by
  have h := hpos (continuousHermitianPart A) fun x =>
    posSemidef_continuousHermitianPart A x (hA x)
  have heq : Λ (continuousHermitianPart A) = Λ A := by
    rw [continuousHermitianPart, map_smul, map_add, hinv, smul_eq_mul, ← two_mul, ← mul_assoc]
    norm_num
  exact heq ▸ h

/-- The same extension of positivity holds for a real linear functional that vanishes on
pointwise skew-Hermitian fields. -/
theorem linearMap_nonneg_of_posSemidef_of_vanishes_on_skewHermitian
    (Λ : C(X, Matrix ι ι ℂ) →ₗ[ℝ] ℝ)
    (hskew : ∀ A : C(X, Matrix ι ι ℂ), (∀ x, (A x)ᴴ = -(A x)) → Λ A = 0)
    (hpos : ∀ A : C(X, Matrix ι ι ℂ), (∀ x, (A x).PosSemidef) → 0 ≤ Λ A)
    (A : C(X, Matrix ι ι ℂ))
    (hA : ∀ x (z : ι → ℂ), 0 ≤ ((fun i => conj (z i)) ⬝ᵥ (A x *ᵥ z)).re) :
    0 ≤ Λ A :=
  linearMap_nonneg_of_posSemidef_of_star_invariant Λ
    ((linearMap_star_invariant_iff Λ).mpr hskew) hpos A hA

/-- The real trace pairing with a Hermitian matrix is invariant under taking the
adjoint of the test matrix. -/
theorem re_trace_conjTranspose_mul_of_isHermitian (A H : Matrix ι ι ℂ) (hH : H.IsHermitian) :
    (Matrix.trace (Aᴴ * H)).re = (Matrix.trace (A * H)).re := by
  calc
    _ = (Matrix.trace ((A * H)ᴴ)).re := by
      rw [Matrix.conjTranspose_mul, hH.eq, Matrix.trace_mul_comm]
    _ = _ := by rw [Matrix.trace_conjTranspose]; exact Complex.conj_re _

end NLW
