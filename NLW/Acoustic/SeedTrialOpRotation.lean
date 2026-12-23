module

public import NLW.Acoustic.InteriorCartesianLinearization
public import NLW.Acoustic.SeedChirpEstimate
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import all NLW.Acoustic.InteriorCartesianLinearization
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-! # The trial operator in rotated frames

(6.1), for Lemma 6.2 in the ball. The operator of a trial field is a contraction of tensors. Its
value on jets in an orthonormal frame does not depend on the frame. This is used to compute it in
the hyperbolic charts of bounded geometry recentered at any point of the ball.
-/

public section

open scoped BigOperators Matrix RealInnerProductSpace

namespace NLW

section Matrix

variable {n : ℕ}

/-- A first jet in the frame changed by the matrix `O`. -/
@[expose] def seedTrialOpRotateFirst (O : Matrix (Fin n) (Fin n) ℝ) (p : SeedFirstJet n) :
    SeedFirstJet n := (p.1, O *ᵥ p.2)

/-- A second jet in the frame changed by the matrix `O`. -/
@[expose] def seedTrialOpRotateSecond (O : Matrix (Fin n) (Fin n) ℝ) (H : SeedHessianJet n) :
    SeedHessianJet n := (O * Matrix.of H.1 * Oᵀ, O *ᵥ H.2.1, H.2.2)

private theorem contract_tensor (α : ℝ) (X : SeedFirstJet n) (K : SeedHessianJet n) :
    seedContract K (seedTensor α X) = (Matrix.of K.1).trace -
      2 * α / seedSpacelike X * (X.2 ⬝ᵥ (Matrix.of K.1 *ᵥ X.2)) -
      2 * (1 + 2 * α) / seedSlope X * (K.2.1 ⬝ᵥ X.2) -
      (1 + 2 * α) * seedSpacelike X / seedSlope X ^ 2 * K.2.2 := by
  rw [seedContract_apply]
  have h1 : (∑ i, ∑ j, K.1 i j * (seedTensor α X).1 i j) = (Matrix.of K.1).trace -
      2 * α / seedSpacelike X * (X.2 ⬝ᵥ (Matrix.of K.1 *ᵥ X.2)) := by
    simp only [seedTensor, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.trace, Matrix.diag, Matrix.of_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : (∑ i, 2 * K.2.1 i * (seedTensor α X).2.1 i) =
      -(2 * (1 + 2 * α) / seedSlope X * (K.2.1 ⬝ᵥ X.2)) := by
    simp only [seedTensor, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2]
  simp only [seedTensor]
  ring

private theorem contract_variation (α : ℝ) (X q : SeedFirstJet n) (H : SeedHessianJet n) :
    seedContract H (seedTensorVariation α X q) =
      -(2 * α) * (((q.2 ⬝ᵥ (Matrix.of H.1 *ᵥ X.2) + X.2 ⬝ᵥ (Matrix.of H.1 *ᵥ q.2)) *
          seedSpacelike X - X.2 ⬝ᵥ (Matrix.of H.1 *ᵥ X.2) * seedSpacelikeVariation X q) /
            seedSpacelike X ^ 2) -
      2 * (1 + 2 * α) * (((H.2.1 ⬝ᵥ q.2) * seedSlope X - (H.2.1 ⬝ᵥ X.2) * q.1) /
        seedSlope X ^ 2) +
      H.2.2 * (seedTensorVariation α X q).2.2 := by
  rw [seedContract_apply]
  have h1 : (∑ i, ∑ j, H.1 i j * (seedTensorVariation α X q).1 i j) =
      -(2 * α) * (((q.2 ⬝ᵥ (Matrix.of H.1 *ᵥ X.2) + X.2 ⬝ᵥ (Matrix.of H.1 *ᵥ q.2)) *
          seedSpacelike X - X.2 ⬝ᵥ (Matrix.of H.1 *ᵥ X.2) * seedSpacelikeVariation X q) /
            seedSpacelike X ^ 2) := by
    simp only [seedTensorVariation, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : (∑ i, 2 * H.2.1 i * (seedTensorVariation α X q).2.1 i) =
      -(2 * (1 + 2 * α) * (((H.2.1 ⬝ᵥ q.2) * seedSlope X - (H.2.1 ⬝ᵥ X.2) * q.1) /
        seedSlope X ^ 2)) := by
    simp only [seedTensorVariation, dotProduct, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2]
  ring

variable {O : Matrix (Fin n) (Fin n) ℝ} (hO : Oᵀ * O = 1)
include hO

private theorem dot_rotate (a b : Fin n → ℝ) : (O *ᵥ a) ⬝ᵥ (O *ᵥ b) = a ⬝ᵥ b := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hO,
    Matrix.one_mulVec]

private theorem quad_rotate (H : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) :
    (O *ᵥ a) ⬝ᵥ ((O * H * Oᵀ) *ᵥ (O *ᵥ b)) = a ⬝ᵥ (H *ᵥ b) := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hO, Matrix.mul_one, ← Matrix.mulVec_mulVec,
    dot_rotate hO]

private theorem trace_rotate (H : Matrix (Fin n) (Fin n) ℝ) :
    (O * H * Oᵀ).trace = H.trace := by
  rw [Matrix.trace_mul_cycle, hO, Matrix.one_mul]

theorem seedSpacelike_rotate (p : SeedFirstJet n) :
    seedSpacelike (seedTrialOpRotateFirst O p) = seedSpacelike p := by
  have h (a : Fin n → ℝ) : ∑ i, a i ^ 2 = a ⬝ᵥ a := by simp only [dotProduct, pow_two]
  simp only [seedSpacelike, h, seedTrialOpRotateFirst, dot_rotate hO]

theorem seedSpacelikeVariation_rotate (p q : SeedFirstJet n) :
    seedSpacelikeVariation (seedTrialOpRotateFirst O p) (seedTrialOpRotateFirst O q) =
      seedSpacelikeVariation p q := by
  have h (a b : Fin n → ℝ) : ∑ i, 2 * a i * b i = 2 * (a ⬝ᵥ b) := by
    simp only [dotProduct, Finset.mul_sum, mul_assoc]
  simp only [seedSpacelikeVariation, h, seedTrialOpRotateFirst, dot_rotate hO]

theorem seedContract_seedTensor_rotate (α : ℝ) (X : SeedFirstJet n) (K : SeedHessianJet n) :
    seedContract (seedTrialOpRotateSecond O K) (seedTensor α (seedTrialOpRotateFirst O X)) =
      seedContract K (seedTensor α X) := by
  rw [contract_tensor, contract_tensor, seedSpacelike_rotate hO]
  have h (M : Matrix (Fin n) (Fin n) ℝ) : Matrix.of (fun i j => M i j) = M := rfl
  simp only [seedTrialOpRotateSecond, seedTrialOpRotateFirst, seedSlope, h]
  rw [trace_rotate hO, quad_rotate hO, dot_rotate hO]

theorem seedContract_seedTensorVariation_rotate (α : ℝ) (X q : SeedFirstJet n)
    (H : SeedHessianJet n) :
    seedContract (seedTrialOpRotateSecond O H)
        (seedTensorVariation α (seedTrialOpRotateFirst O X) (seedTrialOpRotateFirst O q)) =
      seedContract H (seedTensorVariation α X q) := by
  have h3 : (seedTensorVariation α (seedTrialOpRotateFirst O X)
      (seedTrialOpRotateFirst O q)).2.2 = (seedTensorVariation α X q).2.2 := by
    simp only [seedTensorVariation, seedSpacelike_rotate hO, seedSpacelikeVariation_rotate hO]
    rfl
  rw [contract_variation, contract_variation, seedSpacelike_rotate hO,
    seedSpacelikeVariation_rotate hO, h3]
  simp only [seedTrialOpRotateSecond, seedTrialOpRotateFirst, seedSlope]
  have h (M : Matrix (Fin n) (Fin n) ℝ) : Matrix.of (fun i j => M i j) = M := rfl
  simp only [h]
  rw [quad_rotate hO, quad_rotate hO, quad_rotate hO, dot_rotate hO, dot_rotate hO]

omit hO in
theorem seedJetSegment_rotate (O : Matrix (Fin n) (Fin n) ℝ) (p v : SeedFirstJet n) (c t : ℝ) :
    seedJetSegment (seedTrialOpRotateFirst O p) (seedTrialOpRotateFirst O v) c t =
      seedTrialOpRotateFirst O (seedJetSegment p v c t) := by
  simp only [seedJetSegment, seedTrialOpRotateFirst, Prod.smul_mk, Prod.mk_add_mk, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_add, Matrix.mulVec_smul]

/-- The operator of a trial field does not change under a change of the
orthonormal frame. -/
theorem seedTrialOperator_rotate (α c : ℝ) (p v q : SeedFirstJet n) (H K : SeedHessianJet n) :
    seedTrialOperator α c (seedTrialOpRotateFirst O p) (seedTrialOpRotateFirst O v)
        (seedTrialOpRotateFirst O q) (seedTrialOpRotateSecond O H) (seedTrialOpRotateSecond O K) =
      seedTrialOperator α c p v q H K := by
  simp only [seedTrialOperator, seedJetSegment_rotate, seedContract_seedTensor_rotate hO,
    seedContract_seedTensorVariation_rotate hO]

/-- The averaged variation of the damping term `k W / w` does not change under a
change of the orthonormal frame. -/
theorem interiorSeedChirpCoefficient_rotate {α c : ℝ} {p v : SeedFirstJet n} (q : SeedFirstJet n)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, seedSlope (seedJetSegment p v c t) ≠ 0)
    (hW : ∀ t ∈ Set.Icc (0 : ℝ) 1, seedSpacelike (seedJetSegment p v c t) ≠ 0) (δ χ : ℝ) :
    seedChirpCoefficient (interiorSeedChirp α) c δ χ (seedTrialOpRotateFirst O p)
        (seedTrialOpRotateFirst O v) (seedTrialOpRotateFirst O q) =
      seedChirpCoefficient (interiorSeedChirp α) c δ χ p v q := by
  rw [interiorSeedChirpCoefficient_apply q hw hW, interiorSeedChirpCoefficient_apply]
  · simp only [seedJetSegment_rotate, seedSpacelike_rotate hO, seedSpacelikeVariation_rotate hO]
    rfl
  · intro t ht
    rw [seedJetSegment_rotate]
    exact hw t ht
  · intro t ht
    rw [seedJetSegment_rotate, seedSpacelike_rotate hO]
    exact hW t ht

end Matrix

section Basis

/-- The matrix between two orthonormal bases. -/
@[expose] noncomputable def seedTrialOpBasisMatrix (e b : OrthonormalBasis (Fin 3) ℝ Space) :
    Matrix (Fin 3) (Fin 3) ℝ := fun i j => ⟪e i, b j⟫

theorem seedTrialOpBasisMatrix_transpose_mul (e b : OrthonormalBasis (Fin 3) ℝ Space) :
    (seedTrialOpBasisMatrix e b)ᵀ * seedTrialOpBasisMatrix e b = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, seedTrialOpBasisMatrix, Matrix.one_apply]
  simp_rw [real_inner_comm (b i)]
  rw [e.sum_inner_mul_inner, b.inner_eq_ite]

private theorem basis_expansion (e b : OrthonormalBasis (Fin 3) ℝ Space) (i : Fin 3) :
    e i = ∑ j, ⟪e i, b j⟫ • b j := by
  conv_lhs => rw [← b.sum_repr' (e i)]
  exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm]

/-- The first jet in two frames. -/
theorem acousticInteriorCartesianFirst_rotate (e b : OrthonormalBasis (Fin 3) ℝ Space)
    (g : ℝ × Space → ℝ) (z : ℝ × Space) :
    acousticInteriorCartesianFirst e g z =
      seedTrialOpRotateFirst (seedTrialOpBasisMatrix e b) (acousticInteriorCartesianFirst b g z) := by
  refine Prod.ext rfl (funext fun i => ?_)
  let J := (fderiv ℝ g z).comp (interiorFrameSpatial z.2)
  change J (e i) = ∑ j, ⟪e i, b j⟫ * J (b j)
  conv_lhs => rw [basis_expansion e b i]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- The second covariant jet in two frames. -/
theorem acousticInteriorCartesianSecond_rotate (e b : OrthonormalBasis (Fin 3) ℝ Space)
    (g : ℝ × Space → ℝ) (z : ℝ × Space) :
    acousticInteriorCartesianSecond e g z =
      seedTrialOpRotateSecond (seedTrialOpBasisMatrix e b)
        (acousticInteriorCartesianSecond b g z) := by
  refine Prod.ext (funext fun i => funext fun j => ?_) (Prod.ext (funext fun i => ?_) rfl)
  · simp only [seedTrialOpRotateSecond, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      interiorCartesianSecond_spatial, seedTrialOpBasisMatrix]
    conv_lhs => rw [basis_expansion e b i, basis_expansion e b j]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  · let J := (fderiv ℝ (fderiv ℝ g) z (1, 0)).comp (interiorFrameSpatial z.2)
    change J (e i) = ∑ j, ⟪e i, b j⟫ * J (b j)
    conv_lhs => rw [basis_expansion e b i]
    simp only [map_sum, map_smul, smul_eq_mul]

/-- The operator of a trial field computed in two frames at the same point. -/
theorem seedTrialOperator_cartesian_basis_eq (α c : ℝ) (e b : OrthonormalBasis (Fin 3) ℝ Space)
    (g f h : ℝ × Space → ℝ) (z : ℝ × Space) :
    seedTrialOperator α c (acousticInteriorCartesianFirst e g z)
        (acousticInteriorCartesianFirst e f z) (acousticInteriorCartesianFirst e h z)
        (acousticInteriorCartesianSecond e g z) (acousticInteriorCartesianSecond e h z) =
      seedTrialOperator α c (acousticInteriorCartesianFirst b g z)
        (acousticInteriorCartesianFirst b f z) (acousticInteriorCartesianFirst b h z)
        (acousticInteriorCartesianSecond b g z) (acousticInteriorCartesianSecond b h z) := by
  simp only [acousticInteriorCartesianFirst_rotate e b, acousticInteriorCartesianSecond_rotate e b]
  exact seedTrialOperator_rotate (seedTrialOpBasisMatrix_transpose_mul e b) α c _ _ _ _ _

end Basis

end NLW
