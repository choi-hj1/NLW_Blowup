module

public import NLW.Acoustic.AcousticEndpointLinearization
public import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases

/-! # Angular frame invariance of the finite acoustic residual -/

public section

open scoped Matrix

namespace NLW

namespace ScaledAcousticJet

/-- Change the two angular coordinates of a scaled jet, keeping radial and phase
scalars fixed. The angular Hessian is stored by its upper triangular entries. -/
@[expose] def changeAngularFrame (j : ScaledAcousticJet) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    ScaledAcousticJet :=
  let g := Q *ᵥ ![j.G₁, j.G₂]
  let r := Q *ᵥ ![j.Gκ₁, j.Gκ₂]
  let a := Q *ᵥ ![j.Ga₁, j.Ga₂]
  let S := Q * Matrix.of ![![j.G₁₁, j.G₁₂], ![j.G₁₂, j.G₂₂]] * Qᵀ
  { j with
    G₁ := g 0
    G₂ := g 1
    Gκ₁ := r 0
    Gκ₂ := r 1
    Ga₁ := a 0
    Ga₂ := a 1
    G₁₁ := S 0 0
    G₁₂ := S 0 1
    G₂₂ := S 1 1 }

variable {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Qᵀ * Q = 1) (j : ScaledAcousticJet)

include hQ in
private theorem dotProduct_changeAngularFrame (u v : Fin 2 → ℝ) :
    (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ v := by
  calc
    (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ u)) := by
      rw [← Matrix.transpose_transpose Q, Matrix.dotProduct_transpose_mulVec,
        Matrix.transpose_transpose]
    _ = u ⬝ᵥ v := by rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec, dotProduct_comm]

include hQ in
/-- Orthogonal frame changes preserve the squared angular gradient. -/
theorem gradSq_changeAngularFrame : (j.changeAngularFrame Q).gradSq = j.gradSq := by
  simpa only [gradSq, changeAngularFrame, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] using
    dotProduct_changeAngularFrame hQ ![j.G₁, j.G₂] ![j.G₁, j.G₂]

include hQ in
/-- Orthogonal frame changes preserve the radial-angular gradient pairing. -/
theorem gradGκ_changeAngularFrame : (j.changeAngularFrame Q).gradGκ = j.gradGκ := by
  simpa only [gradGκ, changeAngularFrame, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] using
    dotProduct_changeAngularFrame hQ ![j.G₁, j.G₂] ![j.Gκ₁, j.Gκ₂]

include hQ in
/-- Orthogonal frame changes preserve the phase-angular gradient pairing. -/
theorem gradGa_changeAngularFrame : (j.changeAngularFrame Q).gradGa = j.gradGa := by
  simpa only [gradGa, changeAngularFrame, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] using
    dotProduct_changeAngularFrame hQ ![j.G₁, j.G₂] ![j.Ga₁, j.Ga₂]

private theorem angularHessian_eq_of_entries {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : Sᵀ = S) :
    Matrix.of ![![S 0 0, S 0 1], ![S 0 1, S 1 1]] = S := by
  have h := congrArg (fun T : Matrix (Fin 2) (Fin 2) ℝ => T 0 1) hS
  change S 1 0 = S 0 1 at h
  ext i k
  fin_cases i <;> fin_cases k
  · rfl
  · rfl
  · exact h.symm
  · rfl

private theorem hessGG_eq_dotProduct (k : ScaledAcousticJet) :
    k.hessGG = ![k.G₁, k.G₂] ⬝ᵥ
      (Matrix.of ![![k.G₁₁, k.G₁₂], ![k.G₁₂, k.G₂₂]] *ᵥ ![k.G₁, k.G₂]) := by
  simp only [hessGG, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

include hQ in
/-- Orthogonal frame changes preserve the angular Hessian evaluated twice on the gradient. -/
theorem hessGG_changeAngularFrame : (j.changeAngularFrame Q).hessGG = j.hessGG := by
  let g : Fin 2 → ℝ := ![j.G₁, j.G₂]
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![j.G₁₁, j.G₁₂], ![j.G₁₂, j.G₂₂]]
  let T := Q * S * Qᵀ
  have hS : Sᵀ = S := by
    ext i k
    fin_cases i <;> fin_cases k <;> rfl
  have hT : Tᵀ = T := by
    simp only [T, Matrix.transpose_mul, Matrix.transpose_transpose, hS, Matrix.mul_assoc]
  have hg : ![(Q *ᵥ g) 0, (Q *ᵥ g) 1] = Q *ᵥ g := by
    funext i
    fin_cases i <;> rfl
  rw [hessGG_eq_dotProduct, hessGG_eq_dotProduct]
  change ![(Q *ᵥ g) 0, (Q *ᵥ g) 1] ⬝ᵥ
      (Matrix.of ![![T 0 0, T 0 1], ![T 0 1, T 1 1]] *ᵥ ![(Q *ᵥ g) 0, (Q *ᵥ g) 1]) =
    g ⬝ᵥ (S *ᵥ g)
  rw [hg, angularHessian_eq_of_entries hT]
  have hmul : T *ᵥ (Q *ᵥ g) = Q *ᵥ (S *ᵥ g) := by
    calc
      T *ᵥ (Q *ᵥ g) = Q *ᵥ (S *ᵥ ((Qᵀ * Q) *ᵥ g)) := by
        simp only [T, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      Q *ᵥ (S *ᵥ ((Qᵀ * Q) *ᵥ g)) = Q *ᵥ (S *ᵥ g) := by rw [hQ, Matrix.one_mulVec]
  rw [hmul, dotProduct_changeAngularFrame hQ]

include hQ in
/-- Orthogonal frame changes preserve the angular Laplacian by cyclicity of trace. -/
theorem lapG_changeAngularFrame : (j.changeAngularFrame Q).lapG = j.lapG := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![j.G₁₁, j.G₁₂], ![j.G₁₂, j.G₂₂]]
  have h : Matrix.trace (Q * S * Qᵀ) = Matrix.trace S := by
    rw [Matrix.trace_mul_cycle, hQ, one_mul]
  change (Q * S * Qᵀ) 0 0 + (Q * S * Qᵀ) 1 1 = S 0 0 + S 1 1
  simpa only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] using h

/-- The phase slope uses the unchanged phase derivative. -/
theorem slope_changeAngularFrame (α : ℝ) :
    (j.changeAngularFrame Q).slope α = j.slope α := rfl

include hQ in
/-- Orthogonal frame changes preserve the metric numerator. -/
theorem numerator_changeAngularFrame (α L κ : ℝ) :
    (j.changeAngularFrame Q).numerator α L κ = j.numerator α L κ := by
  rw [numerator, numerator, gradSq_changeAngularFrame hQ]
  rfl

include hQ in
/-- Orthogonal frame changes preserve the radial derivative of the metric numerator. -/
theorem numeratorκ_changeAngularFrame (α L κ : ℝ) :
    (j.changeAngularFrame Q).numeratorκ α L κ = j.numeratorκ α L κ := by
  rw [numeratorκ, numeratorκ, gradSq_changeAngularFrame hQ, gradGκ_changeAngularFrame hQ]
  rfl

include hQ in
/-- Orthogonal frame changes preserve the phase derivative of the metric numerator. -/
theorem numeratorA_changeAngularFrame (α L κ : ℝ) :
    (j.changeAngularFrame Q).numeratorA α L κ = j.numeratorA α L κ := by
  rw [numeratorA, numeratorA, gradGa_changeAngularFrame hQ]
  rfl

include hQ in
/-- Orthogonal frame changes preserve the angular numerator contraction. -/
theorem gradGNumerator_changeAngularFrame (α L κ : ℝ) :
    (j.changeAngularFrame Q).gradGNumerator α L κ = j.gradGNumerator α L κ := by
  rw [gradGNumerator, gradGNumerator, gradGκ_changeAngularFrame hQ, hessGG_changeAngularFrame hQ]
  rfl

include hQ in
/-- Orthogonal frame changes preserve the scaled scalar right-hand side. -/
theorem scaledRhs_changeAngularFrame (α L κ δ : ℝ) :
    (j.changeAngularFrame Q).scaledRhs α L κ δ = j.scaledRhs α L κ δ := by
  simp only [scaledRhs, lapG_changeAngularFrame hQ, numerator_changeAngularFrame hQ,
    numeratorκ_changeAngularFrame hQ, numeratorA_changeAngularFrame hQ,
    gradGNumerator_changeAngularFrame hQ, slope_changeAngularFrame]
  rfl

end ScaledAcousticJet

/-- Apply a change of angular frame to the first jet in outer coordinates. -/
@[expose] def acousticOuterFirstChangeFrame (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (p : AcousticOuterFirstJet) : AcousticOuterFirstJet :=
  acousticOuterFirst ((acousticOuterJet p 0).changeAngularFrame Q)

/-- Apply a change of angular frame to the second jet in outer coordinates. -/
@[expose] def acousticOuterSecondChangeFrame (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (H : AcousticOuterSecondJet) : AcousticOuterSecondJet :=
  acousticOuterSecond ((acousticOuterJet 0 H).changeAngularFrame Q)

/-- The two outer coordinate changes assemble into the scaled jet change of frame. -/
theorem acousticOuterJet_changeFrame (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (p : AcousticOuterFirstJet) (H : AcousticOuterSecondJet) :
    acousticOuterJet (acousticOuterFirstChangeFrame Q p) (acousticOuterSecondChangeFrame Q H) =
      (acousticOuterJet p H).changeAngularFrame Q := rfl

variable {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Qᵀ * Q = 1)

include hQ in
/-- The normalized outer residual is independent of the orthogonal angular frame. -/
theorem acousticOuterResidual_changeFrame (α L κ δ : ℝ)
    (p : AcousticOuterFirstJet) (H : AcousticOuterSecondJet) :
    acousticOuterResidual α L κ δ (acousticOuterFirstChangeFrame Q p)
      (acousticOuterSecondChangeFrame Q H) = acousticOuterResidual α L κ δ p H := by
  rw [acousticOuterResidual, acousticOuterJet_changeFrame,
    ScaledAcousticJet.scaledRhs_changeAngularFrame hQ, acousticOuterResidual]

include hQ in
/-- The outer Lorentz numerator is independent of the orthogonal angular frame. -/
theorem acousticOuterNumerator_changeFrame (α L κ : ℝ) (p : AcousticOuterFirstJet) :
    acousticOuterNumerator α L κ (acousticOuterFirstChangeFrame Q p) =
      acousticOuterNumerator α L κ p :=
  ScaledAcousticJet.numerator_changeAngularFrame hQ (acousticOuterJet p 0) α L κ

/-- The outer phase slope is unchanged by an angular frame change. -/
theorem acousticOuterSlope_changeFrame (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (α : ℝ) (p : AcousticOuterFirstJet) :
    acousticOuterSlope α (acousticOuterFirstChangeFrame Q p) = acousticOuterSlope α p := rfl

include hQ in
/-- The three nonvanishing conditions defining the scalar residual domain are invariant. -/
theorem acousticOuter_nondegenerate_changeFrame (α L κ : ℝ) (p : AcousticOuterFirstJet) :
    (ScaledAcousticJet.chartDenom α L κ ≠ 0 ∧
      acousticOuterNumerator α L κ (acousticOuterFirstChangeFrame Q p) ≠ 0 ∧
      acousticOuterSlope α (acousticOuterFirstChangeFrame Q p) ≠ 0) ↔
    (ScaledAcousticJet.chartDenom α L κ ≠ 0 ∧
      acousticOuterNumerator α L κ p ≠ 0 ∧ acousticOuterSlope α p ≠ 0) := by
  rw [acousticOuterNumerator_changeFrame hQ, acousticOuterSlope_changeFrame]

include hQ in
/-- The positive chart, numerator and slope conditions are invariant. -/
theorem acousticOuter_positive_changeFrame (α L κ : ℝ) (p : AcousticOuterFirstJet) :
    (0 < ScaledAcousticJet.chartDenom α L κ ∧
      0 < acousticOuterNumerator α L κ (acousticOuterFirstChangeFrame Q p) ∧
      0 < acousticOuterSlope α (acousticOuterFirstChangeFrame Q p)) ↔
    (0 < ScaledAcousticJet.chartDenom α L κ ∧
      0 < acousticOuterNumerator α L κ p ∧ 0 < acousticOuterSlope α p) := by
  rw [acousticOuterNumerator_changeFrame hQ, acousticOuterSlope_changeFrame]

end NLW
