module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The finite-graph change of variables

Pointwise identities for the velocity shift and the diagonal rescaling of the gradient in (6.5). Row
`i` of a spatial jet records differentiation by `Y i`. Only the time-angle direction `Y 0`, the
field `X₀` of the paper, needs to commute with the spatial directions.
-/

public section

open scoped BigOperators Matrix

namespace NLW

/-- The unit vector of the time-angle direction. -/
@[expose] def finiteGraphE0 : Fin 4 → ℝ :=
  fun i => if i = 0 then 1 else 0

/-- The diagonal weights of the gradient rescaling. -/
@[expose] noncomputable def finiteGraphWeight (ε : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then ε ^ 2 else 1

/-- The rescaling matrix with the weights of (6.5), diagonal with entries `(ε², 1, 1, 1)`.
-/
@[expose] noncomputable def finiteGraphJ (ε : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (finiteGraphWeight ε)

/-- The inverse diagonal scaling when `ε ≠ 0`. -/
@[expose] noncomputable def finiteGraphJInv (ε : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal fun i => (finiteGraphWeight ε i)⁻¹

/-- The gradient principal coefficient before conjugating by the inverse scaling. -/
@[expose] noncomputable def finiteGraphShiftedMatrix (η A b : ℝ) (T : Fin 4 → ℝ)
    (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  M + (η / b / 2) • (Matrix.vecMulVec T finiteGraphE0 + Matrix.vecMulVec finiteGraphE0 T) -
    (A * η ^ 2) • Matrix.vecMulVec finiteGraphE0 finiteGraphE0

/-- The modified matrix `ℳ = J₁⁻¹ (M' + shift) J₁⁻¹` of (6.6). -/
@[expose] noncomputable def finiteGraphModifiedMatrix (ε η A b : ℝ) (T : Fin 4 → ℝ)
    (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  finiteGraphJInv ε * finiteGraphShiftedMatrix η A b T M * finiteGraphJInv ε

/-- The correction to the transport coefficient in the velocity equation. -/
@[expose] noncomputable def finiteGraphModifiedTransport (η A b : ℝ)
    (T : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => T i - A * η * b * finiteGraphE0 i

/-- The zeroth-order velocity coefficient after applying the product rule. -/
@[expose] noncomputable def finiteGraphModifiedC (η A c D₀b : ℝ) : ℝ :=
  c - A * η * D₀b

/-- The right-hand-side coefficient paired with the rescaled gradient. -/
@[expose] noncomputable def finiteGraphSourceVector (ε η cShift : ℝ)
    (e : Fin 4 → ℝ) : Fin 4 → ℝ :=
  finiteGraphJInv ε *ᵥ (fun i => cShift * η * finiteGraphE0 i - e i)

/-- The contraction of a principal coefficient matrix with a spatial jet. -/
@[expose] noncomputable def finiteGraphContract (M P : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ i, ∑ j, M i j * P i j

/-- Left multiplication by the rescaling matrix scales each component. -/
theorem finite_graph_j_mulVec (ε : ℝ) (p : Fin 4 → ℝ) (i : Fin 4) :
    (finiteGraphJ ε *ᵥ p) i = finiteGraphWeight ε i * p i :=
  Matrix.mulVec_diagonal _ _ _

private theorem finite_graph_weight_ne_zero {ε : ℝ} (hε : ε ≠ 0) (i : Fin 4) :
    finiteGraphWeight ε i ≠ 0 := by
  by_cases hi : i = 0
  · simpa only [finiteGraphWeight, hi, ite_true] using pow_ne_zero 2 hε
  · simpa only [finiteGraphWeight, hi, ite_false] using (one_ne_zero : (1 : ℝ) ≠ 0)

/-- Entrywise form of the modified matrix, also valid at zero scaling. -/
theorem finite_graph_modified_matrix_apply (ε η A b : ℝ) (T : Fin 4 → ℝ)
    (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    finiteGraphModifiedMatrix ε η A b T M i j =
      (finiteGraphWeight ε i)⁻¹ * finiteGraphShiftedMatrix η A b T M i j *
        (finiteGraphWeight ε j)⁻¹ := by
  simp only [finiteGraphModifiedMatrix, finiteGraphJInv, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- The modified matrix preserves symmetry of the original principal coefficient. -/
theorem finite_graph_modified_matrix_isSymm (ε η A b : ℝ) (T : Fin 4 → ℝ)
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsSymm) :
    (finiteGraphModifiedMatrix ε η A b T M).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [finite_graph_modified_matrix_apply, finiteGraphShiftedMatrix, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, hM.apply i j]
  ring

/-- Rescaling the columns of the spatial jet cancels the right inverse scaling,
and the leading factor `J₁` cancels the left inverse scaling. -/
theorem finite_graph_contract_rescale {ε : ℝ} (hε : ε ≠ 0) (η A b : ℝ)
    (T : Fin 4 → ℝ) (M P : Matrix (Fin 4) (Fin 4) ℝ) :
    finiteGraphContract (finiteGraphJ ε * finiteGraphModifiedMatrix ε η A b T M)
      (Matrix.of fun i j => (finiteGraphJ ε *ᵥ P i) j) =
      finiteGraphContract (finiteGraphShiftedMatrix η A b T M) P := by
  unfold finiteGraphContract
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [finiteGraphJ, Matrix.diagonal_mul, finite_graph_modified_matrix_apply,
    Matrix.of_apply, Matrix.mulVec_diagonal]
  rw [← mul_assoc (finiteGraphWeight ε i), ← mul_assoc (finiteGraphWeight ε i),
    mul_inv_cancel₀ (finite_graph_weight_ne_zero hε i), one_mul]
  rw [← mul_assoc _ (finiteGraphWeight ε j) (P i j), mul_assoc
    (finiteGraphShiftedMatrix η A b T M i j), inv_mul_cancel₀ (finite_graph_weight_ne_zero hε j),
    mul_one]

private theorem sum_finite_graph_e0_right (w : Fin 4 → ℝ) :
    ∑ i, w i * finiteGraphE0 i = w 0 := by
  simp [finiteGraphE0, mul_ite]

private theorem sum_finite_graph_e0_left (w : Fin 4 → ℝ) :
    ∑ i, finiteGraphE0 i * w i = w 0 := by
  simp only [mul_comm (finiteGraphE0 _), sum_finite_graph_e0_right]

/-- Both halves of the symmetric mixed tensor give the same contraction when `Yᵢ p'₀ = Y₀ p'ᵢ`. No
symmetry of the other jet entries is required. -/
theorem finite_graph_contract_shifted (η A b : ℝ) (T : Fin 4 → ℝ)
    (M P : Matrix (Fin 4) (Fin 4) ℝ) (hP : ∀ i, P i 0 = P 0 i) :
    finiteGraphContract (finiteGraphShiftedMatrix η A b T M) P =
      finiteGraphContract M P + (η / b) * (T ⬝ᵥ fun i => P i 0) -
        A * η ^ 2 * P 0 0 := by
  simp only [finiteGraphContract, finiteGraphShiftedMatrix, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, sub_mul, add_mul, mul_assoc,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, dotProduct,
    sum_finite_graph_e0_left]
  have hrow : (∑ j, T j * P 0 j) = ∑ i, T i * P i 0 :=
    Finset.sum_congr rfl fun j _ => congrArg (T j * ·) (hP j).symm
  rw [hrow]
  ring

/-- The corrected source paired with the rescaled gradient is exactly
`cShift η p'₀ - e · p'`. -/
theorem finite_graph_source_dot {ε : ℝ} (hε : ε ≠ 0) (η cShift : ℝ)
    (e p : Fin 4 → ℝ) :
    finiteGraphSourceVector ε η cShift e ⬝ᵥ (finiteGraphJ ε *ᵥ p) =
      cShift * η * p 0 - e ⬝ᵥ p := by
  unfold dotProduct
  calc
    _ = ∑ i, (cShift * η * finiteGraphE0 i - e i) * p i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [finiteGraphSourceVector, finiteGraphJInv, Matrix.mulVec_diagonal,
        finite_graph_j_mulVec]
      rw [mul_comm ((finiteGraphWeight ε i)⁻¹), mul_assoc, ← mul_assoc
        ((finiteGraphWeight ε i)⁻¹), inv_mul_cancel₀ (finite_graph_weight_ne_zero hε i), one_mul]
    _ = _ := by
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
        sum_finite_graph_e0_left]

/-- Exact scalar equation after the velocity shift. Here `P i j = Yᵢ p'ⱼ` and
`pt i = ∂ₜ p'ᵢ`. The definitions in the conclusion are the first jets of
`v = u + η p'₀` and `q = J₁ p'` for constant `η` and `ε`. -/
theorem finite_graph_velocity_eq {ε η A b c u ut f : ℝ}
    {T e p pt Yu Yb : Fin 4 → ℝ} {M P : Matrix (Fin 4) (Fin 4) ℝ}
    (hε : ε ≠ 0) (hb : b ≠ 0)
    (hP : ∀ i, P i 0 = P 0 i) (hpt : ∀ i, pt i = b * Yu i + Yb i * u)
    (hgraph : A * ut + T ⬝ᵥ Yu - b * finiteGraphContract M P + c * u + e ⬝ᵥ p = f) :
    let v := u + η * p 0
    let vt := ut + η * pt 0
    let Yv := fun i => Yu i + η * P i 0
    let q := finiteGraphJ ε *ᵥ p
    let Yq := Matrix.of fun i j => (finiteGraphJ ε *ᵥ P i) j
    let cShift := finiteGraphModifiedC η A c (Yb 0)
    A * vt + finiteGraphModifiedTransport η A b T ⬝ᵥ Yv -
        b * finiteGraphContract (finiteGraphJ ε * finiteGraphModifiedMatrix ε η A b T M) Yq +
        cShift * v =
      f + finiteGraphSourceVector ε η cShift e ⬝ᵥ q := by
  dsimp only
  rw [finite_graph_contract_rescale hε, finite_graph_contract_shifted η A b T M P hP,
    finite_graph_source_dot hε, hpt 0, ← hgraph]
  have hT : finiteGraphModifiedTransport η A b T ⬝ᵥ (fun i => Yu i + η * P i 0) =
      T ⬝ᵥ Yu + η * (T ⬝ᵥ fun i => P i 0) - A * η * b * (Yu 0 + η * P 0 0) := by
    change (T - (A * η * b) • finiteGraphE0) ⬝ᵥ
        (Yu + η • (fun i => P i 0)) = _
    rw [sub_dotProduct, dotProduct_add T, dotProduct_smul, smul_dotProduct]
    simp only [smul_eq_mul, dotProduct, sum_finite_graph_e0_left, Pi.add_apply, Pi.smul_apply]
  rw [hT]
  unfold finiteGraphModifiedC
  field_simp [hb]
  ring

/-- The second transformed equation is equivalent to the product-rule evolution
of each original gradient component with its constraint defect retained. -/
theorem finite_graph_gradient_eq_iff {ε η b u : ℝ} (hε : ε ≠ 0)
    (pt Yu Yb : Fin 4 → ℝ) (P : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) :
    (finiteGraphJ ε *ᵥ pt) i + η * b * (finiteGraphJ ε *ᵥ P 0) i -
        b * (finiteGraphJ ε *ᵥ (fun j => Yu j + η * P j 0)) i =
      (finiteGraphJ ε *ᵥ Yb) i * u ↔
    pt i = b * Yu i + Yb i * u - η * b * (P 0 i - P i 0) := by
  simp only [finite_graph_j_mulVec]
  constructor
  · intro h
    have hscaled : finiteGraphWeight ε i * pt i =
        finiteGraphWeight ε i * (b * Yu i + Yb i * u - η * b * (P 0 i - P i 0)) := by
      calc
        _ = (finiteGraphWeight ε i * Yb i) * u -
              η * b * (finiteGraphWeight ε i * P 0 i) +
              b * (finiteGraphWeight ε i * (Yu i + η * P i 0)) := by
          rw [← h]
          ring
        _ = _ := by ring
    exact mul_left_cancel₀ (finite_graph_weight_ne_zero hε i) hscaled
  · intro h
    rw [h]
    ring

/-- Exact vector equation for the rescaled gradient of a compatible first jet. -/
theorem finite_graph_gradient_eq {ε η b u : ℝ} {pt Yu Yb : Fin 4 → ℝ}
    {P : Matrix (Fin 4) (Fin 4) ℝ} (hε : ε ≠ 0)
    (hP : ∀ i, P i 0 = P 0 i) (hpt : ∀ i, pt i = b * Yu i + Yb i * u) :
    let qt := finiteGraphJ ε *ᵥ pt
    let D₀q := finiteGraphJ ε *ᵥ P 0
    let Yv := fun i => Yu i + η * P i 0
    qt + (η * b) • D₀q - b • (finiteGraphJ ε *ᵥ Yv) =
      u • (finiteGraphJ ε *ᵥ Yb) := by
  dsimp only
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_comm u]
  apply (finite_graph_gradient_eq_iff hε pt Yu Yb P i).2
  rw [hpt i, hP i, sub_self, mul_zero, sub_zero]

/-- Both transformed equations for actual derivatives evaluated at a point.
The algebra map evaluates scalar fields, and the derivations act on the fields
before evaluation. The scalar coefficients `A`, `T`, `M`, `c`, `e`, and `f`
are their values at the evaluation point. -/
theorem finite_graph_system_at {R : Type*} [CommRing R] [Algebra ℝ R]
    (ev : R →ₐ[ℝ] ℝ) (Dₜ : Derivation ℝ R R) (Y : Fin 4 → Derivation ℝ R R)
    (u b : R) (p : Fin 4 → R) {ε η : ℝ} (hε : ε ≠ 0) (hb : ev b ≠ 0)
    (A c f : ℝ) (T e : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hP : ∀ i, ev (Y i (p 0)) = ev (Y 0 (p i)))
    (hpt : ∀ i, ev (Dₜ (p i)) = ev (Y i (b * u)))
    (hgraph : A * ev (Dₜ u) + T ⬝ᵥ (fun i => ev (Y i u)) -
      ev b * finiteGraphContract M (Matrix.of fun i j => ev (Y i (p j))) +
      c * ev u + e ⬝ᵥ (fun i => ev (p i)) = f) :
    let v := u + η • p 0
    let q := fun i => finiteGraphWeight ε i • p i
    let cShift := finiteGraphModifiedC η A c (ev (Y 0 b))
    (A * ev (Dₜ v) + finiteGraphModifiedTransport η A (ev b) T ⬝ᵥ (fun i => ev (Y i v)) -
        ev b * finiteGraphContract (finiteGraphJ ε * finiteGraphModifiedMatrix ε η A (ev b) T M)
          (Matrix.of fun i j => ev (Y i (q j))) + cShift * ev v =
      f + finiteGraphSourceVector ε η cShift e ⬝ᵥ (fun i => ev (q i))) ∧
    (∀ i, ev (Dₜ (q i)) + η * ev b * ev (Y 0 (q i)) -
        ev b * (finiteGraphJ ε *ᵥ (fun j => ev (Y j v))) i =
      (finiteGraphJ ε *ᵥ (fun j => ev (Y j b))) i * ev u) := by
  have hpt' (i : Fin 4) : ev (Dₜ (p i)) = ev b * ev (Y i u) + ev (Y i b) * ev u := by
    rw [hpt i, (Y i).leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      mul_comm (ev u)]
  constructor
  · have hq : finiteGraphJ ε *ᵥ (fun i => ev (p i)) =
        (fun i => finiteGraphWeight ε i * ev (p i)) :=
      funext (finite_graph_j_mulVec ε (fun i => ev (p i)))
    simpa only [finite_graph_j_mulVec, Derivation.map_smul, map_add, map_smul, smul_eq_mul,
      Matrix.of_apply, hq] using
      finite_graph_velocity_eq (η := η) hε hb hP hpt' hgraph
  · intro i
    simpa only [finite_graph_j_mulVec, Derivation.map_smul, map_add, map_smul, smul_eq_mul,
      Matrix.of_apply] using
      (finite_graph_gradient_eq_iff hε (η := η) (b := ev b) (u := ev u)
        (fun j => ev (Dₜ (p j))) (fun j => ev (Y j u)) (fun j => ev (Y j b))
        (Matrix.of fun i j => ev (Y i (p j))) i).2
        (by rw [hpt' i, Matrix.of_apply, Matrix.of_apply, hP i, sub_self, mul_zero, sub_zero])

/-- Spatial derivatives of a potential give the compatible jet entries, and
differentiating the potential evolution gives the original gradient equation. -/
theorem finite_graph_potential_jet {R : Type*} [CommRing R] [Algebra ℝ R]
    (Dₜ : Derivation ℝ R R) (Y : Fin 4 → Derivation ℝ R R) (b u h : R)
    (ht : Dₜ h = b * u)
    (htY : ∀ i, Function.Commute (Dₜ : R → R) (Y i : R → R))
    (hY : ∀ i, Function.Commute (Y i : R → R) (Y 0 : R → R)) :
    (∀ i, Y i (Y 0 h) = Y 0 (Y i h)) ∧
      (∀ i, Dₜ (Y i h) = b * Y i u + Y i b * u) := by
  refine ⟨fun i => hY i h, fun i => ?_⟩
  rw [htY i h, ht, (Y i).leibniz, smul_eq_mul, smul_eq_mul, mul_comm u]

/-- The converse constraint identity. The recovered evolution of `p'` from the second transformed
equation yields `∂ₜ zᵢ = -η Y₀(b zᵢ)` by commutation with the time derivative and between `Yᵢ` and
`Y₀`. -/
theorem finite_graph_constraint_transport {R : Type*} [CommRing R] [Algebra ℝ R]
    (Dₜ : Derivation ℝ R R) (Y : Fin 4 → Derivation ℝ R R) (η : ℝ) (b u : R)
    (p : Fin 4 → R)
    (htY : ∀ i, Function.Commute (Dₜ : R → R) (Y i : R → R))
    (hY : ∀ i, Function.Commute (Y i : R → R) (Y 0 : R → R))
    (hp : ∀ i, Dₜ (p i) = Y i (b * u) - η • (b * (Y 0 (p i) - Y i (p 0)))) :
    ∀ i, Dₜ (Y 0 (p i) - Y i (p 0)) = -η • Y 0 (b * (Y 0 (p i) - Y i (p 0))) := by
  intro i
  have hp₀ : Dₜ (p 0) = Y 0 (b * u) := by
    simpa only [sub_self, mul_zero, smul_zero, sub_zero] using hp 0
  calc
    _ = Y 0 (Dₜ (p i)) - Y i (Dₜ (p 0)) := by
      rw [map_sub, htY 0 (p i), htY i (p 0)]
    _ = _ := by
      rw [hp i, hp₀, map_sub, (Y 0).map_smul, hY i (b * u), sub_sub_cancel_left, neg_smul]

/-- The second transformed equation implies homogeneous constraint transport
for actual derivatives. It is written componentwise in the field algebra
using the diagonal weights of `J₁`. -/
theorem finite_graph_constraint_transport_of_gradient_eq {R : Type*}
    [CommRing R] [Algebra ℝ R]
    (Dₜ : Derivation ℝ R R) (Y : Fin 4 → Derivation ℝ R R) (b u : R) (p : Fin 4 → R)
    {ε η : ℝ} (hε : ε ≠ 0)
    (htY : ∀ i, Function.Commute (Dₜ : R → R) (Y i : R → R))
    (hY : ∀ i, Function.Commute (Y i : R → R) (Y 0 : R → R))
    (hgradient :
      let v := u + η • p 0
      let q := fun i => finiteGraphWeight ε i • p i
      ∀ i, Dₜ (q i) + η • (b * Y 0 (q i)) - b * (finiteGraphWeight ε i • Y i v) =
        (finiteGraphWeight ε i • Y i b) * u) :
    ∀ i, Dₜ (Y 0 (p i) - Y i (p 0)) = -η • Y 0 (b * (Y 0 (p i) - Y i (p 0))) := by
  apply finite_graph_constraint_transport Dₜ Y η b u p htY hY
  intro i
  let w := finiteGraphWeight ε i
  have hw : w ≠ 0 := finite_graph_weight_ne_zero hε i
  have hscaled : w • (Dₜ (p i) + η • (b * Y 0 (p i)) - b * Y i (u + η • p 0)) =
      w • (Y i b * u) := by
    simpa only [smul_add, smul_sub, Derivation.map_smul, mul_smul_comm, smul_mul_assoc,
      smul_comm w η] using hgradient i
  have heq : Dₜ (p i) + η • (b * Y 0 (p i)) - b * Y i (u + η • p 0) = Y i b * u := by
    simpa only [smul_smul, inv_mul_cancel₀ hw, one_smul] using
      congrArg (fun x : R => w⁻¹ • x) hscaled
  calc
    Dₜ (p i) = Y i b * u - η • (b * Y 0 (p i)) + b * Y i (u + η • p 0) := by
      rw [← heq]
      ring
    _ = Y i (b * u) - η • (b * (Y 0 (p i) - Y i (p 0))) := by
      simp only [map_add, Derivation.map_smul, (Y i).leibniz, smul_eq_mul, mul_add, mul_sub,
        smul_sub, mul_smul_comm, mul_comm u]
      ring

end NLW
