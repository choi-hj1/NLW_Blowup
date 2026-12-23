module

public import NLW.Acoustic.FiniteGraphPositive
public import NLW.Acoustic.FiniteGraphSystem
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Symmetric principal matrices for the finite graph system

The first coordinate represents the shifted velocity, followed by the four
rescaled gradient coordinates. The equation for the gradient is multiplied on
the left by the modified graph matrix. In particular the coefficient in the
time-angle direction includes the gradient transport block.
-/

public section

open scoped BigOperators Matrix

namespace NLW

private theorem finite_graph_e0_eq_time_covector (i : Fin 4) :
    finiteGraphE0 i = finiteGraphTimeCovector i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [finiteGraphE0, finiteGraphTimeCovector, Fin.cases_zero, ite_true]
  · simp only [finiteGraphE0, finiteGraphTimeCovector, Fin.cases_succ, Fin.succ_ne_zero, ite_false]

private theorem finite_graph_weight_inv_eq_jinv (ε : ℝ) (i : Fin 4) :
    (finiteGraphWeight ε i)⁻¹ = finiteGraphJinv ε i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [finiteGraphWeight, finiteGraphJinv, Fin.cases_zero, ite_true]
  · simp only [finiteGraphWeight, finiteGraphJinv, Fin.cases_succ, Fin.succ_ne_zero,
      ite_false, inv_one]

/-- For both choices of the parameters, in the transition layer and on the outgoing side (Section
6.2), the system matrix is exactly the matrix used for the entrywise error and quadratic estimates.
-/
theorem finite_graph_modified_matrix_eq_transformed
    (mode : FiniteGraphNormalization) (ε d A : ℝ) (T : Fin 4 → ℝ)
    (M : Matrix (Fin 4) (Fin 4) ℝ) :
    finiteGraphModifiedMatrix ε (mode.eta ε) A (mode.b ε d) T M =
      finiteGraphTransformedMatrix mode ε d A T M := by
  ext i j
  simp only [finite_graph_modified_matrix_apply, finiteGraphShiftedMatrix,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, finite_graph_weight_inv_eq_jinv,
    finite_graph_e0_eq_time_covector, finiteGraphTransformedMatrix]
  ring

/-- The joint time matrix after multiplying the gradient equation by the
modified graph matrix `N`. Index zero is the velocity slot. -/
@[expose] noncomputable def finiteGraphMass (A : ℝ) (N : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of <| Fin.cases (Fin.cases A fun _ => 0)
    (fun i => Fin.cases 0 (N i))

/-- The joint principal matrix in direction `Y k`. The lower derivative block comes from multiplying
the gradient equation by `N`, with the extra transport `η b N` exactly in direction `Y 0 = ∂_Ω`. -/
@[expose] noncomputable def finiteGraphPrincipal (ε η A b : ℝ) (T : Fin 4 → ℝ)
    (N : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of <| Fin.cases
    (Fin.cases (finiteGraphModifiedTransport η A b T k)
      (fun j => -b * (finiteGraphJ ε * N) k j))
    (fun i => Fin.cases (-b * (N * finiteGraphJ ε) i k)
      (fun j => if k = 0 then η * b * N i j else 0))

/-- The time matrix acts by `A` on the velocity derivative and by `N` on the
gradient derivative. -/
theorem finite_graph_mass_mulVec (A : ℝ) (N : Matrix (Fin 4) (Fin 4) ℝ)
    (v : ℝ) (q : Fin 4 → ℝ) :
    finiteGraphMass A N *ᵥ Fin.cases v q = Fin.cases (A * v) (N *ᵥ q) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ (n := 4), finiteGraphMass,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add]

/-- Applied to the derivatives in direction `Y k`, the principal matrix
produces the scalar flux and the corresponding contribution to the
gradient equation after left multiplication by `N`. -/
theorem finite_graph_principal_mulVec (ε η A b : ℝ) (T : Fin 4 → ℝ)
    (N : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4) (v : ℝ) (q : Fin 4 → ℝ) :
    finiteGraphPrincipal ε η A b T N k *ᵥ Fin.cases v q =
      Fin.cases
        (finiteGraphModifiedTransport η A b T k * v - b * ((finiteGraphJ ε * N) *ᵥ q) k)
        (fun i => -b * (N * finiteGraphJ ε) i k * v +
          if k = 0 then η * b * (N *ᵥ q) i else 0) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ (n := 4), finiteGraphPrincipal,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_assoc, neg_mul, sub_eq_add_neg,
      Finset.sum_neg_distrib, Finset.mul_sum]
  · by_cases hk : k = 0 <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ (n := 4), finiteGraphPrincipal,
        Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, hk, ite_true, ite_false, mul_assoc,
        ← Finset.mul_sum, zero_mul, Finset.sum_const_zero]

/-- The joint time matrix preserves symmetry of its gradient block. -/
theorem finite_graph_mass_isSymm (A : ℝ) {N : Matrix (Fin 4) (Fin 4) ℝ}
    (hN : N.IsSymm) : (finiteGraphMass A N).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  refine Fin.cases (Fin.cases ?_ (fun _ => ?_) j)
    (fun i => Fin.cases ?_ (fun j => ?_) j) i
  all_goals simp only [finiteGraphMass, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
  exact hN.apply _ _

/-- The flux blocks are transposes because the scaling is diagonal and the
modified graph matrix is symmetric. This also covers the time-angle flux. -/
theorem finite_graph_principal_isSymm (ε η A b : ℝ) (T : Fin 4 → ℝ)
    {N : Matrix (Fin 4) (Fin 4) ℝ} (hN : N.IsSymm) (k : Fin 4) :
    (finiteGraphPrincipal ε η A b T N k).IsSymm := by
  have hcross (i : Fin 4) : (N * finiteGraphJ ε) i k = (finiteGraphJ ε * N) k i := by
    rw [finiteGraphJ, Matrix.mul_diagonal, Matrix.diagonal_mul, hN.apply k i, mul_comm]
  apply Matrix.IsSymm.ext
  intro i j
  refine Fin.cases (Fin.cases ?_ (fun _ => ?_) j)
    (fun i => Fin.cases ?_ (fun j => ?_) j) i
  all_goals simp only [finiteGraphPrincipal, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
    hcross]
  rw [hN.apply i j]

/-- The time matrix and all four principal matrices of the actual transformed
system are symmetric, using the original symmetry of `M`. -/
theorem finite_graph_symmetrizer_isSymm
    (mode : FiniteGraphNormalization) (ε d A : ℝ) (T : Fin 4 → ℝ)
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsSymm) :
    let N := finiteGraphModifiedMatrix ε (mode.eta ε) A (mode.b ε d) T M
    (finiteGraphMass A N).IsSymm ∧
      ∀ k, (finiteGraphPrincipal ε (mode.eta ε) A (mode.b ε d) T N k).IsSymm := by
  dsimp only
  have hN := finite_graph_modified_matrix_isSymm ε (mode.eta ε) A (mode.b ε d) T hM
  exact ⟨finite_graph_mass_isSymm A hN,
    finite_graph_principal_isSymm ε (mode.eta ε) A (mode.b ε d) T hN⟩

/-- The quadratic form of the time matrix is the velocity contribution plus the
quadratic form of the rescaled gradient. -/
theorem finite_graph_mass_quadratic (A : ℝ) (N : Matrix (Fin 4) (Fin 4) ℝ)
    (w : Fin 5 → ℝ) :
    w ⬝ᵥ (finiteGraphMass A N *ᵥ w) =
      A * w 0 ^ 2 + ∑ i : Fin 4, ∑ j : Fin 4, w i.succ * N i j * w j.succ := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ (n := 4), finiteGraphMass, Matrix.of_apply,
    Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
    Finset.mul_sum]
  simp only [mul_assoc]
  congr 1
  ring

/-- In either normalization the joint time matrix controls the full squared
norm with constant `min a (1/2)` whenever `a ≤ A` and the explicit error
budget is at most one eighth. The additional time-angle square is retained. -/
theorem finite_graph_mass_quadratic_lower
    (mode : FiniteGraphNormalization) {ε d d₀ A a C_A C_B δ : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hd₀ : 0 < d₀) (hd : d₀ ≤ d)
    (ha : a ≤ A) (hA : |A| ≤ C_A)
    (XB : Fin 3 → ℝ) (T : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hB : ∀ i, |XB i| ≤ C_B * ε ^ 2)
    (hT : ∀ i, |T i - finiteGraphTransport ε d XB i| ≤ δ)
    (hM : ∀ i j, |M i j - finiteGraphSpatialIdentity i j| ≤ δ)
    (hsmall : δ / ε ^ 4 + 2 * δ / d₀ + C_A * ε ^ 4 + C_B * ε ^ 3 / 2 ≤ 1 / 8)
    (w : Fin 5 → ℝ) :
    min a (1 / 2) * (∑ i, w i ^ 2) + w (0 : Fin 4).succ ^ 2 ≤
      w ⬝ᵥ (finiteGraphMass A
        (finiteGraphModifiedMatrix ε (mode.eta ε) A (mode.b ε d) T M) *ᵥ w) := by
  rw [finite_graph_mass_quadratic, finite_graph_modified_matrix_eq_transformed,
    Fin.sum_univ_succ, mul_add, add_assoc]
  have hvel := mul_le_mul_of_nonneg_right ((min_le_left a (1 / 2)).trans ha) (sq_nonneg (w 0))
  have hq : 0 ≤ ∑ i : Fin 4, w i.succ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg (w i.succ)
  have hgrad := mul_le_mul_of_nonneg_right (min_le_right a (1 / 2)) hq
  have htransformed := finite_graph_transformed_quadratic_lower mode hε hε₁ hd₀ hd hA
    XB T M hB hT hM hsmall (fun i => w i.succ)
  exact add_le_add hvel ((add_le_add hgrad le_rfl).trans htransformed)

end NLW
