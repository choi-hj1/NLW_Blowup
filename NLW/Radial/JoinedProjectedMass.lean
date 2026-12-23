module

public import NLW.Acoustic.FiniteGraphSymmetrizer
public import NLW.Acoustic.ShiftedCompletedMass

/-! # Projected mass equation for the completed finite graph system

The completed rotation block adds the rank-one cyclic projector
`P = k kᵀ` (`k = finiteGraphKernel n`, a unit vector with zero clock entry) to
the principal spatial coefficient. The time matrix of the first order system is
`finiteGraphMass A N` with `N` the modified matrix.

* `finite_graph_kernel_dot_mulVec_completed`: if `N₀ k = μ k` then the scalar
  mass balance obtained by pairing the gradient equation with `k` reads
  `k ⬝ (N q) = (μ + 1) (k ⬝ q)`, and `P` commutes with `N`.
* `finite_graph_modified_matrix_mulVec_kernel_eq_zero`: for the actual model
  (`M k = 0`, transport `T ⬝ k = 0`) the uncompleted time matrix annihilates
  `k` (this is annihilation only; singularity needs `k ≠ 0`, e.g. a unit vector as in
  the noncoercivity theorem below). Then `μ = 0` and the completion supplies unit mass.
* `finite_graph_mass_not_coercive_of_kernel`: without the completion no mass lower
  bound holds.
* `not_commute_projector_of_not_eigen`: the projector does *not* commute with a
  general symmetric time matrix; an explicit counterexample is given, so commutation
  needs the eigenvector hypothesis `N₀ k = μ k`.

Section 6.2, the finite system (6.6): mass balance.
-/

public section

open scoped BigOperators Matrix

namespace NLW

/-- The rank-one projector applied to a vector. -/
theorem kernel_projector_mulVec (k x : Fin 4 → ℝ) :
    Matrix.vecMulVec k k *ᵥ x = (k ⬝ᵥ x) • k := by
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul]

/-- For a symmetric matrix the row vector `k ᵥ* N` is `N k`. -/
theorem kernel_vecMul_eq_mulVec {N : Matrix (Fin 4) (Fin 4) ℝ} (hN : N.IsSymm)
    (k : Fin 4 → ℝ) : k ᵥ* N = N *ᵥ k := by
  rw [← Matrix.vecMul_transpose, hN.eq]

/-- A symmetric matrix with eigenvector `k` commutes with the projector on `k`. -/
theorem kernel_projector_commute {N : Matrix (Fin 4) (Fin 4) ℝ} (hN : N.IsSymm)
    {k : Fin 4 → ℝ} {μ : ℝ} (hk : N *ᵥ k = μ • k) :
    Matrix.vecMulVec k k * N = N * Matrix.vecMulVec k k := by
  rw [Matrix.vecMulVec_mul, Matrix.mul_vecMulVec, kernel_vecMul_eq_mulVec hN, hk]
  ext i j
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The scalar projected mass balance for a symmetric matrix with eigenvector `k`. -/
theorem kernel_dot_mulVec {N : Matrix (Fin 4) (Fin 4) ℝ} (hN : N.IsSymm)
    {k : Fin 4 → ℝ} {μ : ℝ} (hk : N *ᵥ k = μ • k) (q : Fin 4 → ℝ) :
    k ⬝ᵥ (N *ᵥ q) = μ * (k ⬝ᵥ q) := by
  rw [Matrix.dotProduct_mulVec, kernel_vecMul_eq_mulVec hN, hk, smul_dotProduct, smul_eq_mul]

/-- Completing a symmetric matrix with eigenvector `k` of eigenvalue `μ` by the unit
projector gives eigenvalue `μ + 1`. -/
theorem completed_mulVec_kernel {N₀ : Matrix (Fin 4) (Fin 4) ℝ} {k : Fin 4 → ℝ} {μ : ℝ}
    (hk : N₀ *ᵥ k = μ • k) (hn : k ⬝ᵥ k = 1) :
    (N₀ + Matrix.vecMulVec k k) *ᵥ k = (μ + 1) • k := by
  rw [Matrix.add_mulVec, hk, kernel_projector_mulVec, hn, add_smul, one_smul]

/-- Projected mass balance of the completed system, together with commutation of the
projector with the completed time block. -/
theorem finite_graph_kernel_dot_mulVec_completed {N₀ : Matrix (Fin 4) (Fin 4) ℝ}
    (hN : N₀.IsSymm) {k : Fin 4 → ℝ} {μ : ℝ} (hk : N₀ *ᵥ k = μ • k) (hn : k ⬝ᵥ k = 1)
    (q : Fin 4 → ℝ) :
    k ⬝ᵥ ((N₀ + Matrix.vecMulVec k k) *ᵥ q) = (μ + 1) * (k ⬝ᵥ q) ∧
      Matrix.vecMulVec k k * (N₀ + Matrix.vecMulVec k k) =
        (N₀ + Matrix.vecMulVec k k) * Matrix.vecMulVec k k := by
  have hs : (N₀ + Matrix.vecMulVec k k).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, hN.apply i j, mul_comm]
  have hc := completed_mulVec_kernel hk hn
  exact ⟨kernel_dot_mulVec hs hc q, kernel_projector_commute hs hc⟩

/-- The same balance in the joint `(velocity, gradient)` time matrix: pairing with the
kernel vector (zero velocity slot) sees only `(μ + 1) (k ⬝ q)`. -/
theorem finite_graph_mass_kernel_pairing (A : ℝ) {N₀ : Matrix (Fin 4) (Fin 4) ℝ}
    (hN : N₀.IsSymm) {k : Fin 4 → ℝ} {μ : ℝ} (hk : N₀ *ᵥ k = μ • k) (hn : k ⬝ᵥ k = 1)
    (v : ℝ) (q : Fin 4 → ℝ) :
    (Fin.cases 0 k : Fin 5 → ℝ) ⬝ᵥ
      (finiteGraphMass A (N₀ + Matrix.vecMulVec k k) *ᵥ Fin.cases v q) =
      (μ + 1) * (k ⬝ᵥ q) := by
  rw [finite_graph_mass_mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
  exact (finite_graph_kernel_dot_mulVec_completed hN hk hn q).1

/-- A vector with zero clock entry is fixed by the inverse clock scaling. -/
theorem finite_graph_jinv_mulVec_kernel (ε : ℝ) {k : Fin 4 → ℝ} (hk0 : k 0 = 0) :
    finiteGraphJInv ε *ᵥ k = k := by
  ext i
  rw [finiteGraphJInv, Matrix.mulVec_diagonal]
  by_cases hi : i = 0
  · simp only [hi, hk0, mul_zero]
  · simp only [finiteGraphWeight, hi, ite_false, inv_one, one_mul]

/-- For the model matrix (`M k = 0`) and transport killing the kernel (`T ⬝ k = 0`), the
uncompleted modified matrix annihilates `k` (singular only when `k ≠ 0`). -/
theorem finite_graph_modified_matrix_mulVec_kernel_eq_zero (ε η A b : ℝ) (T : Fin 4 → ℝ)
    (M : Matrix (Fin 4) (Fin 4) ℝ) {k : Fin 4 → ℝ} (hk0 : k 0 = 0) (hM : M *ᵥ k = 0)
    (hT : T ⬝ᵥ k = 0) :
    finiteGraphModifiedMatrix ε η A b T M *ᵥ k = 0 := by
  have he : finiteGraphE0 ⬝ᵥ k = 0 := by
    simp only [dotProduct, finiteGraphE0, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hk0]
  have hS : finiteGraphShiftedMatrix η A b T M *ᵥ k = 0 := by
    simp only [finiteGraphShiftedMatrix, Matrix.sub_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, he, hT, hM,
      zero_smul, smul_zero, add_zero, sub_zero]
  rw [finiteGraphModifiedMatrix, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    finite_graph_jinv_mulVec_kernel ε hk0, hS, Matrix.mulVec_zero]

/-- With a kernel vector of the time block, the joint time matrix has zero quadratic form
on the corresponding vector, so no coercive lower bound can hold without the completion. -/
theorem finite_graph_mass_not_coercive_of_kernel (A : ℝ) {N₀ : Matrix (Fin 4) (Fin 4) ℝ}
    {k : Fin 4 → ℝ} (hk : N₀ *ᵥ k = 0) (hn : k ⬝ᵥ k = 1) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ w : Fin 5 → ℝ, c * (∑ i, w i ^ 2) ≤ w ⬝ᵥ (finiteGraphMass A N₀ *ᵥ w) := by
  rintro ⟨c, hc, h⟩
  have h1 := h (Fin.cases 0 k)
  have hz : (Fin.cases 0 k : Fin 5 → ℝ) ⬝ᵥ
      (finiteGraphMass A N₀ *ᵥ Fin.cases 0 k) = 0 := by
    rw [finite_graph_mass_mulVec, mul_zero, hk]
    simp only [dotProduct, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  rw [hz] at h1
  have hs : (∑ i : Fin 5, (Fin.cases 0 k : Fin 5 → ℝ) i ^ 2) = 1 := by
    rw [Fin.sum_univ_succ]
    simpa only [Fin.cases_zero, Fin.cases_succ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, pow_two, dotProduct, mul_zero] using hn
  rw [hs] at h1
  linarith

/-- Counterexample: the projector onto `e₁` does not commute with the symmetric matrix
coupling slots `1` and `2`; hence the eigenvector hypothesis cannot be dropped. -/
theorem not_commute_projector_of_not_eigen :
    ∃ (N : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4 → ℝ), N.IsSymm ∧ k ⬝ᵥ k = 1 ∧ k 0 = 0 ∧
      Matrix.vecMulVec k k * N ≠ N * Matrix.vecMulVec k k := by
  refine ⟨Matrix.of ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 0]],
    ![0, 1, 0, 0], ?_, ?_, rfl, ?_⟩
  · apply Matrix.IsSymm.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · simp only [dotProduct, Fin.sum_univ_four]
    norm_num
  · intro h
    have := congrFun (congrFun h 1) 2
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_four] at this
    norm_num at this

end NLW
