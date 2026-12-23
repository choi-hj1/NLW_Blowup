module

public import NLW.Acoustic.ShiftedOuterSystemRealization
public import NLW.Acoustic.AcousticOverlapEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-! # Completion of the shifted graph mass

The rotation frame has two tangent rows and one missing direction. The
projector onto the missing direction is added to the principal spatial
coefficient before applying the clock correction and rescaling.
-/

public section

open scoped BigOperators Matrix Topology
open Filter Set

namespace NLW

/-- With the corrected residual sign, an unnormalized radial entry
`2 E / heightRate²` gives the velocity masses `-E / ε²` and `-E`. -/
theorem finite_graph_signed_velocity_mass_eq
    (mode : FiniteGraphNormalization) {ε d : ℝ} (hε : ε ≠ 0) (hd : d ≠ 0)
    (H : Matrix (Fin 5) (Fin 5) ℝ) (E : ℝ)
    (hH : H 0 0 = 2 * E / (mode.heightRate ε d) ^ 2) :
    (acousticOuterGraphPrincipal (mode.b ε d) ((-mode.residualScale ε d) • H)).1 =
      match mode with
      | .transition => -E / ε ^ 2
      | .outgoing => -E := by
  simp only [acousticOuterGraphPrincipal, Matrix.smul_apply, smul_eq_mul, hH]
  cases mode <;> simp only [FiniteGraphNormalization.b, FiniteGraphNormalization.residualScale,
    FiniteGraphNormalization.heightRate] <;> field_simp [hε, hd]

/-- Embed a spatial kernel vector into the graph frame with zero clock entry. -/
@[expose] def finiteGraphKernel (n : Fin 3 → ℝ) : Fin 4 → ℝ :=
  Fin.cases 0 n

/-- Complete the rotation block while leaving the clock row and column intact. -/
@[expose] noncomputable def finiteGraphComplete (n : Fin 3 → ℝ)
    (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  M + Matrix.vecMulVec (finiteGraphKernel n) (finiteGraphKernel n)

/-- The orthogonal spatial coordinate matrix has the tangent rows first and
the kernel row last. -/
@[expose] def finiteGraphRotationFrame (X : Matrix (Fin 2) (Fin 3) ℝ)
    (n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (Fin.lastCases n (fun i => X i))

/-- The graph coordinate matrix fixes the clock direction and uses the
completed frame in the rotation directions. -/
@[expose] def finiteGraphCompletedFrame (X : Matrix (Fin 2) (Fin 3) ℝ)
    (n : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (Fin.cases finiteGraphE0 (fun i => Fin.cases 0 (finiteGraphRotationFrame X n i)))

/-- The Gram matrix of the completed rotation frame is the tangent Gram matrix
plus the projector onto the missing direction. -/
theorem finite_graph_rotation_frame_complement (X : Matrix (Fin 2) (Fin 3) ℝ)
    (n : Fin 3 → ℝ) :
    (finiteGraphRotationFrame X n)ᵀ * finiteGraphRotationFrame X n =
      Xᵀ * X + Matrix.vecMulVec n n := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [finiteGraphRotationFrame, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.add_apply, Matrix.vecMulVec_apply]
  rfl

/-- Two orthonormal tangent rows and a unit kernel row complete the spatial
identity. In particular the three-coordinate tangent Gram matrix is the
orthogonal complement of the kernel projector. -/
theorem finite_graph_tangent_gram_add_kernel (X : Matrix (Fin 2) (Fin 3) ℝ)
    (n : Fin 3 → ℝ) (hX : X * Xᵀ = 1) (hn : n ⬝ᵥ n = 1) (hXn : X *ᵥ n = 0) :
    Xᵀ * X + Matrix.vecMulVec n n = 1 := by
  rw [← finite_graph_rotation_frame_complement]
  apply mul_eq_one_comm.mp
  ext i j
  refine Fin.lastCases (Fin.lastCases ?_ (fun b => ?_) j)
    (fun a => Fin.lastCases ?_ (fun b => ?_) j) i
  · simpa only [Matrix.mul_apply, Matrix.transpose_apply, finiteGraphRotationFrame,
      Matrix.of_apply, Fin.lastCases_last, Matrix.one_apply, ite_true, dotProduct] using hn
  · simpa only [Matrix.mul_apply, Matrix.transpose_apply, finiteGraphRotationFrame,
      Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, Matrix.one_apply,
      Ne.symm (Fin.castSucc_ne_last b), ite_false, Matrix.mulVec, dotProduct, mul_comm (n _),
      Pi.zero_apply] using congrFun hXn b
  · simpa only [Matrix.mul_apply, Matrix.transpose_apply, finiteGraphRotationFrame,
      Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, Matrix.one_apply,
      Fin.castSucc_ne_last a, ite_false, Matrix.mulVec, dotProduct, Pi.zero_apply] using
      congrFun hXn a
  · simpa only [Matrix.mul_apply, Matrix.transpose_apply, finiteGraphRotationFrame,
      Matrix.of_apply, Fin.lastCases_castSucc, Matrix.one_apply, Fin.castSucc_inj] using
      congrFun (congrFun hX a) b

/-- The completed graph frame is an isometry whenever the tangent Gram matrix
is the orthogonal complement of the unit kernel projector. -/
theorem finite_graph_completed_frame_gram (X : Matrix (Fin 2) (Fin 3) ℝ)
    (n : Fin 3 → ℝ) (hX : Xᵀ * X + Matrix.vecMulVec n n = 1) :
    (finiteGraphCompletedFrame X n)ᵀ * finiteGraphCompletedFrame X n = 1 := by
  have h := (finite_graph_rotation_frame_complement X n).trans hX
  ext i j
  refine Fin.cases (Fin.cases ?_ (fun j => ?_) j)
    (fun a => Fin.cases ?_ (fun b => ?_) j) i
  all_goals
    simp only [Matrix.mul_apply, Matrix.transpose_apply, finiteGraphCompletedFrame,
      Matrix.of_apply, Fin.sum_univ_succ (n := 3), Fin.cases_zero, Fin.cases_succ,
      finiteGraphE0, Fin.succ_ne_zero, ite_false, ite_true, zero_mul, mul_zero, one_mul,
      Finset.sum_const_zero, add_zero, zero_add, Matrix.one_apply, Fin.succ_inj,
      show ∀ a : Fin 3, (0 : Fin 4) ≠ a.succ from fun a => Ne.symm (Fin.succ_ne_zero a)]
  exact congrFun (congrFun h _) _

/-- The completed frame represents its unit kernel by the final coordinate. -/
theorem finite_graph_completed_frame_kernel (X : Matrix (Fin 2) (Fin 3) ℝ)
    (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) (hXn : X *ᵥ n = 0) :
    finiteGraphCompletedFrame X n *ᵥ finiteGraphKernel n = Pi.single (Fin.last 3) 1 := by
  funext i
  refine Fin.cases ?_ (fun i => Fin.lastCases ?_ (fun j => ?_) i) i
  all_goals
    simp only [finiteGraphCompletedFrame, finiteGraphRotationFrame, finiteGraphKernel,
      Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_succ (n := 3),
      Fin.cases_zero, Fin.cases_succ, finiteGraphE0, Fin.succ_ne_zero, ite_false,
      mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
      Pi.single_apply]
  · simp
  · change n ⬝ᵥ n = (if (Fin.last 3 : Fin 4) = Fin.last 3 then 1 else 0)
    simpa only [ite_true] using hn
  · have hj : j.castSucc.succ ≠ Fin.last 3 := by
      intro he
      rw [← Fin.succ_last] at he
      exact Fin.castSucc_ne_last j (Fin.succ_inj.mp he)
    simp only [Fin.lastCases_castSucc, hj, ite_false]
    exact congrFun hXn j

private theorem finite_graph_completed_frame_transpose_e0
    (X : Matrix (Fin 2) (Fin 3) ℝ) (n : Fin 3 → ℝ) :
    (finiteGraphCompletedFrame X n)ᵀ *ᵥ finiteGraphE0 = finiteGraphE0 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, finiteGraphCompletedFrame,
    Matrix.of_apply, Fin.sum_univ_succ (n := 3), Fin.cases_zero, finiteGraphE0,
    Fin.succ_ne_zero, ite_false, ite_true, mul_zero, mul_one, Finset.sum_const_zero, add_zero]

private theorem finite_graph_jInv_commute_completed_frame (ε : ℝ)
    (X : Matrix (Fin 2) (Fin 3) ℝ) (n : Fin 3 → ℝ) :
    finiteGraphJInv ε * (finiteGraphCompletedFrame X n)ᵀ =
      (finiteGraphCompletedFrame X n)ᵀ * finiteGraphJInv ε ∧
    finiteGraphCompletedFrame X n * finiteGraphJInv ε =
      finiteGraphJInv ε * finiteGraphCompletedFrame X n := by
  constructor <;> ext i j <;>
    refine Fin.cases (Fin.cases ?_ (fun j => ?_) j)
      (fun i => Fin.cases ?_ (fun j => ?_) j) i <;>
    simp only [finiteGraphJInv, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.transpose_apply, finiteGraphCompletedFrame, Matrix.of_apply, Fin.cases_zero,
      Fin.cases_succ, finiteGraphE0, finiteGraphWeight, Fin.succ_ne_zero, ite_true, ite_false,
      inv_one, one_mul, mul_one, zero_mul, mul_zero]

private theorem frame_outer_product {B : Matrix (Fin 4) (Fin 4) ℝ} (u v : Fin 4 → ℝ) :
    Bᵀ * Matrix.vecMulVec u v * B = Matrix.vecMulVec (Bᵀ *ᵥ u) (Bᵀ *ᵥ v) := by
  simp only [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.mulVec_transpose]

/-- Passing to orthogonal tangent and kernel coordinates retains the full
clock correction, including both mixed entries and the velocity square. -/
theorem finite_graph_modified_matrix_completed_frame
    (ε η A b : ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) (n : Fin 3 → ℝ)
    (t : Fin 4 → ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ) :
    let B := finiteGraphCompletedFrame X n
    finiteGraphModifiedMatrix ε η A b (Bᵀ *ᵥ t) (Bᵀ * C * B) =
      Bᵀ * finiteGraphModifiedMatrix ε η A b t C * B := by
  dsimp only
  have hshift : finiteGraphShiftedMatrix η A b
      ((finiteGraphCompletedFrame X n)ᵀ *ᵥ t)
      ((finiteGraphCompletedFrame X n)ᵀ * C * finiteGraphCompletedFrame X n) =
      (finiteGraphCompletedFrame X n)ᵀ * finiteGraphShiftedMatrix η A b t C *
        finiteGraphCompletedFrame X n := by
    unfold finiteGraphShiftedMatrix
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, frame_outer_product,
      finite_graph_completed_frame_transpose_e0]
  rw [finiteGraphModifiedMatrix, hshift, finiteGraphModifiedMatrix]
  obtain ⟨hl, hr⟩ := finite_graph_jInv_commute_completed_frame ε X n
  calc
    _ = (finiteGraphJInv ε * (finiteGraphCompletedFrame X n)ᵀ) *
        finiteGraphShiftedMatrix η A b t C *
        (finiteGraphCompletedFrame X n * finiteGraphJInv ε) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hl, hr]; simp only [Matrix.mul_assoc]

/-- Extend a clock-and-tangent matrix by a scalar on the last diagonal. -/
@[expose] def finiteGraphTangentExtension (C : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (Fin.lastCases (Fin.lastCases s fun _ => 0)
    (fun i => Fin.lastCases 0 (fun j => C i j)))

/-- The uncompleted coefficient in rotation coordinates is the pullback of
the clock-and-tangent block, extended by zero in the kernel coordinate. -/
@[expose] noncomputable def finiteGraphTangentPullback (X : Matrix (Fin 2) (Fin 3) ℝ)
    (n : Fin 3 → ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let B := finiteGraphCompletedFrame X n
  Bᵀ * finiteGraphTangentExtension C 0 * B

/-- The graph transport in rotation coordinates also has zero kernel
component in the completed frame. -/
@[expose] noncomputable def finiteGraphTangentTransport (X : Matrix (Fin 2) (Fin 3) ℝ)
    (n : Fin 3 → ℝ) (t : Fin 3 → ℝ) : Fin 4 → ℝ :=
  (finiteGraphCompletedFrame X n)ᵀ *ᵥ Fin.lastCases 0 t

private theorem tangent_extension_add_projector (C : Matrix (Fin 3) (Fin 3) ℝ) :
    finiteGraphTangentExtension C 1 =
      finiteGraphTangentExtension C 0 +
      Matrix.vecMulVec (Pi.single (Fin.last 3) 1) (Pi.single (Fin.last 3) 1) := by
  ext i j
  refine Fin.lastCases (Fin.lastCases ?_ (fun j => ?_) j)
    (fun i => Fin.lastCases ?_ (fun j => ?_) j) i <;>
    simp only [finiteGraphTangentExtension, Matrix.of_apply, Fin.lastCases_last,
      Fin.lastCases_castSucc, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.single_apply,
      Fin.castSucc_ne_last, ite_true, ite_false, mul_zero, zero_mul, one_mul, add_zero,
      zero_add]

/-- Pulling back the identity on the kernel slot is precisely the rank-one
completion in the rotation block. -/
theorem finite_graph_complete_tangent_pullback (X : Matrix (Fin 2) (Fin 3) ℝ)
    (n : Fin 3 → ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ)
    (hX : Xᵀ * X + Matrix.vecMulVec n n = 1) (hn : n ⬝ᵥ n = 1)
    (hXn : X *ᵥ n = 0) :
    finiteGraphComplete n (finiteGraphTangentPullback X n C) =
      (finiteGraphCompletedFrame X n)ᵀ * finiteGraphTangentExtension C 1 *
        finiteGraphCompletedFrame X n := by
  have hk : (finiteGraphCompletedFrame X n)ᵀ *ᵥ Pi.single (Fin.last 3) 1 =
      finiteGraphKernel n := by
    rw [← finite_graph_completed_frame_kernel X n hn hXn, Matrix.mulVec_mulVec,
      finite_graph_completed_frame_gram X n hX, Matrix.one_mulVec]
  rw [tangent_extension_add_projector]
  simp only [finiteGraphComplete, finiteGraphTangentPullback, Matrix.mul_add, Matrix.add_mul]
  rw [frame_outer_product, hk]

private theorem graph_tangent_extension_error (C : Matrix (Fin 3) (Fin 3) ℝ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hC : ∀ i j, |C i j - (if i = j ∧ i ≠ 0 then 1 else 0)| ≤ ρ) :
    ∀ i j, |finiteGraphTangentExtension C 1 i j - finiteGraphSpatialIdentity i j| ≤ ρ := by
  have hn : (Fin.last 3 : Fin 4) ≠ 0 := by decide
  intro i j
  refine Fin.lastCases (Fin.lastCases ?_ (fun b => ?_) j)
    (fun a => Fin.lastCases ?_ (fun b => ?_) j) i
  · simpa only [finiteGraphTangentExtension, Matrix.of_apply, finiteGraphSpatialIdentity,
      Fin.lastCases_last, true_and, ite_eq_left hn, sub_self, abs_zero] using hρ
  · simpa only [finiteGraphTangentExtension, Matrix.of_apply, finiteGraphSpatialIdentity,
      Fin.lastCases_last, Fin.lastCases_castSucc, Ne.symm (Fin.castSucc_ne_last b),
      false_and, ite_false, sub_self, abs_zero] using hρ
  · simpa only [finiteGraphTangentExtension, Matrix.of_apply, finiteGraphSpatialIdentity,
      Fin.lastCases_last, Fin.lastCases_castSucc, Fin.castSucc_ne_last a,
      false_and, ite_false, sub_self, abs_zero] using hρ
  · simpa only [finiteGraphTangentExtension, Matrix.of_apply, finiteGraphSpatialIdentity,
      Fin.lastCases_castSucc, Fin.castSucc_inj, Fin.castSucc_ne_zero_iff] using hC a b

private theorem graph_tangent_transport_error {ε d ρ : ℝ} (t : Fin 3 → ℝ) (g : Fin 2 → ℝ)
    (hρ : 0 ≤ ρ)
    (ht : ∀ i, |t i - Fin.cases (d / ε) (fun j => -(d * g j) / (2 * ε ^ 2)) i| ≤ ρ) :
    ∀ i, |Fin.lastCases 0 t i - finiteGraphTransport ε d (Fin.lastCases 0 g) i| ≤ ρ := by
  intro i
  refine Fin.cases ?_ (fun i => Fin.lastCases ?_ (fun j => ?_) i) i
  · change |Fin.lastCases 0 t (Fin.castSucc (0 : Fin 3)) - d / ε| ≤ ρ
    simpa only [Fin.lastCases_castSucc, Fin.cases_zero] using ht 0
  · change |Fin.lastCases 0 t (Fin.last 3) -
        (-(d * Fin.lastCases 0 g (Fin.last 2)) / (2 * ε ^ 2))| ≤ ρ
    simpa only [Fin.lastCases_last, mul_zero, neg_zero, zero_div, sub_zero, abs_zero] using hρ
  · change |Fin.lastCases 0 t j.succ.castSucc - (-(d * Fin.lastCases 0 g j.castSucc) /
        (2 * ε ^ 2))| ≤ ρ
    simpa only [Fin.lastCases_castSucc, Fin.cases_succ] using ht j.succ

private theorem potential_mass_quadratic_parts
    (A : ℝ) (N : Matrix (Fin 4) (Fin 4) ℝ) (z : Fin 6 → ℝ) :
    z ⬝ᵥ (finiteGraphPotentialMass A N *ᵥ z) =
      z 0 ^ 2 + A * z ((0 : Fin 5).succ) ^ 2 +
      (fun i : Fin 4 => z i.succ.succ) ⬝ᵥ (N *ᵥ fun i => z i.succ.succ) := by
  unfold dotProduct
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ (n := 5),
    Fin.sum_univ_succ (n := 4), finiteGraphPotentialMass, finiteGraphMass, Matrix.of_apply,
    Fin.cases_zero, Fin.cases_succ, one_mul, zero_mul, Finset.sum_const_zero, add_zero,
    zero_add, pow_two]
  ring

/-- At zero chirp the completed mass has the original margin in both
normalizations. The bounds refer only to the clock-and-tangent coefficients.
`A` is the velocity coefficient of the signed normalized residual. -/
theorem finite_graph_completed_mass_quadratic_lower
    (mode : FiniteGraphNormalization) {ε d d₀ A a C_A C_B ρ : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hd₀ : 0 < d₀) (hd : d₀ ≤ d)
    (ha : a ≤ A) (hA : |A| ≤ C_A)
    (X : Matrix (Fin 2) (Fin 3) ℝ) (n : Fin 3 → ℝ)
    (hX : Xᵀ * X + Matrix.vecMulVec n n = 1) (hn : n ⬝ᵥ n = 1) (hXn : X *ᵥ n = 0)
    (g : Fin 2 → ℝ) (t : Fin 3 → ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ)
    (hB : ∀ i, |g i| ≤ C_B * ε ^ 2)
    (hT : ∀ i, |t i - Fin.cases (d / ε) (fun j => -(d * g j) / (2 * ε ^ 2)) i| ≤ ρ)
    (hM : ∀ i j, |C i j - (if i = j ∧ i ≠ 0 then 1 else 0)| ≤ ρ)
    (hsmall : ρ / ε ^ 4 + 2 * ρ / d₀ + C_A * ε ^ 4 + C_B * ε ^ 3 / 2 ≤ 1 / 8)
    (z : Fin 6 → ℝ) :
    min a (1 / 2) * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
      (finiteGraphOverlapMass mode ε d A (finiteGraphTangentTransport X n t)
        (finiteGraphComplete n (finiteGraphTangentPullback X n C)) *ᵥ z) := by
  let B := finiteGraphCompletedFrame X n
  let q : Fin 4 → ℝ := fun i => z i.succ.succ
  let w : Fin 6 → ℝ := Fin.cases (z 0) (Fin.cases (z ((0 : Fin 5).succ)) (B *ᵥ q))
  have hρ := (abs_nonneg _).trans (hM 0 0)
  have hg : ∀ i, |Fin.lastCases 0 g i| ≤ C_B * ε ^ 2 := fun i =>
    Fin.lastCases (by simpa only [Fin.lastCases_last, abs_zero] using
      (abs_nonneg _).trans (hB 0))
      (fun j => by simpa only [Fin.lastCases_castSucc] using hB j) i
  have h := finite_graph_potential_mass_quadratic_lower mode hε hε₁ hd₀ hd ha hA
    (Fin.lastCases 0 g) (Fin.lastCases 0 t) (finiteGraphTangentExtension C 1)
    hg (graph_tangent_transport_error t g hρ hT) (graph_tangent_extension_error C hρ hM) hsmall w
  have hnorm : (∑ i, (B *ᵥ q) i ^ 2) = ∑ i, q i ^ 2 := by
    simp only [pow_two]
    change (B *ᵥ q) ⬝ᵥ (B *ᵥ q) = q ⬝ᵥ q
    rw [← Matrix.dotProduct_transpose_mulVec B q (B *ᵥ q),
      Matrix.mulVec_mulVec, finite_graph_completed_frame_gram X n hX, Matrix.one_mulVec]
  have hw : (∑ i, w i ^ 2) = ∑ i, z i ^ 2 := by
    simp only [Fin.sum_univ_succ (n := 5), Fin.sum_univ_succ (n := 4), w,
      Fin.cases_zero, Fin.cases_succ]
    rw [hnorm]
  rw [hw, potential_mass_quadratic_parts] at h
  rw [finiteGraphOverlapMass, finite_graph_complete_tangent_pullback X n C hX hn hXn,
    finiteGraphTangentTransport, finite_graph_modified_matrix_completed_frame,
    potential_mass_quadratic_parts]
  simp only [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  exact h.trans_eq (by
    congr 1
    exact dotProduct_comm _ _)

/-- Completion contributes exactly the spatial projector to the modified
matrix, because the clock and weight corrections act trivially on that projector. -/
theorem finite_graph_modified_matrix_complete (ε η A b : ℝ) (T : Fin 4 → ℝ)
    (M : Matrix (Fin 4) (Fin 4) ℝ) (n : Fin 3 → ℝ) :
    finiteGraphModifiedMatrix ε η A b T (finiteGraphComplete n M) =
      finiteGraphModifiedMatrix ε η A b T M +
        Matrix.vecMulVec (finiteGraphKernel n) (finiteGraphKernel n) := by
  ext i j
  refine Fin.cases (Fin.cases ?_ (fun j => ?_) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i <;>
    simp only [finite_graph_modified_matrix_apply, finiteGraphShiftedMatrix, finiteGraphComplete,
      finiteGraphKernel, Matrix.add_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
      Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero, add_zero,
      finiteGraphWeight, Fin.succ_ne_zero, ite_false, inv_one, one_mul, mul_one]
  ring

/-- An evaluated spatial gradient satisfying the frame relation is killed by
the added projector even after the clock-only rescaling. -/
theorem finite_graph_kernel_projector_gradient (ε : ℝ) (n : Fin 3 → ℝ)
    (p : Fin 4 → ℝ) (hp : n ⬝ᵥ (fun i : Fin 3 => p i.succ) = 0) :
    Matrix.vecMulVec (finiteGraphKernel n) (finiteGraphKernel n) *ᵥ
      (finiteGraphJ ε *ᵥ p) = 0 := by
  have hd : finiteGraphKernel n ⬝ᵥ (finiteGraphJ ε *ᵥ p) = 0 := by
    simpa only [dotProduct, Fin.sum_univ_succ (n := 3), finiteGraphKernel, Fin.cases_zero,
      Fin.cases_succ, zero_mul, zero_add, finite_graph_j_mulVec, finiteGraphWeight,
      Fin.succ_ne_zero, ite_false, one_mul] using hp
  rw [Matrix.vecMulVec_mulVec, hd, MulOpposite.op_zero, zero_smul]

/-- The completed principal tensor has the same contraction on ordered
potential jets. Each inner derivative is tested against the outer frame
relation, so the proof does not interchange rotation derivatives. -/
theorem finite_graph_complete_contract (n : Fin 3 → ℝ)
    (M P : Matrix (Fin 4) (Fin 4) ℝ)
    (hP : ∀ j : Fin 3, ∑ i : Fin 3, n i * P i.succ j.succ = 0) :
    finiteGraphContract (finiteGraphComplete n M) P = finiteGraphContract M P := by
  unfold finiteGraphComplete finiteGraphContract
  simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  suffices hz : ∑ i, ∑ j,
      Matrix.vecMulVec (finiteGraphKernel n) (finiteGraphKernel n) i j * P i j = 0 by rw [hz, add_zero]
  simp only [Matrix.vecMulVec_apply, finiteGraphKernel, Fin.sum_univ_succ (n := 3),
    Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  calc
    _ = n j * (∑ i : Fin 3, n i * P i.succ j.succ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [hP, mul_zero]

/-- The symmetric graph flux, after completing the rotation block. In the
clock direction it includes the gradient transport term `η b N`. -/
@[expose] noncomputable def finiteGraphCompletedFlux (mode : FiniteGraphNormalization)
    (ε d A : ℝ) (T : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (n : Fin 3 → ℝ) (k : Fin 4) : Matrix (Fin 6) (Fin 6) ℝ :=
  finiteGraphOverlapFlux mode ε d A T (finiteGraphComplete n M) k

/-- The added flux is the gradient-projector flux with zero velocity
transport. It retains both off-diagonal couplings and the clock transport
of the projector itself. -/
theorem finite_graph_completed_flux_eq_add (mode : FiniteGraphNormalization)
    (ε d A : ℝ) (T : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (n : Fin 3 → ℝ) (k : Fin 4) :
    finiteGraphCompletedFlux mode ε d A T M n k =
      finiteGraphOverlapFlux mode ε d A T M k +
      finiteGraphPotentialPrincipal ε (mode.eta ε) 0 (mode.b ε d) 0
        (Matrix.vecMulVec (finiteGraphKernel n) (finiteGraphKernel n)) k := by
  simp only [finiteGraphCompletedFlux, finiteGraphOverlapFlux, finite_graph_modified_matrix_complete]
  ext i j
  refine Fin.cases (Fin.cases ?_ (fun _ => ?_) j)
    (fun _ => Fin.cases ?_ (fun j => ?_) j) i
  all_goals
    simp only [finiteGraphPotentialPrincipal, finiteGraphPrincipal, Matrix.add_apply,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, add_zero]
  rename_i i
  rename_i j
  refine Fin.cases (Fin.cases ?_ (fun _ => ?_) j)
    (fun _ => Fin.cases ?_ (fun _ => ?_) j) i
  all_goals
    simp only [Fin.cases_zero, Fin.cases_succ, finiteGraphModifiedTransport, Pi.zero_apply,
      zero_mul, sub_zero, add_zero, Matrix.add_mul, Matrix.add_apply, mul_add]
  split <;> simp only [add_zero]

/-- In the five uncombined generator directions the two clock fluxes are
weighted by the clock frequencies and the three rotation fluxes use the
completed graph flux directly. -/
@[expose] noncomputable def finiteGraphCompletedGeneratorFlux (mode : FiniteGraphNormalization)
    (ε d A : ℝ) (T : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (n : Fin 3 → ℝ) (Ω : Fin 2 → ℝ) :
    Fin 2 ⊕ Fin 3 → Matrix (Fin 6) (Fin 6) ℝ :=
  Sum.elim (fun j => Ω j • finiteGraphCompletedFlux mode ε d A T M n 0)
    (fun j => finiteGraphCompletedFlux mode ε d A T M n j.succ)

/-- Combining the clock generators before applying the graph flux equals
applying the five generator matrices individually. -/
theorem finite_graph_completed_generator_flux_mulVec (mode : FiniteGraphNormalization)
    (ε d A : ℝ) (T : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (n : Fin 3 → ℝ) (Ω : Fin 2 → ℝ) (W : Fin 2 ⊕ Fin 3 → Fin 6 → ℝ) :
    (∑ k, finiteGraphCompletedGeneratorFlux mode ε d A T M n Ω k *ᵥ W k) =
      ∑ k, finiteGraphCompletedFlux mode ε d A T M n k *ᵥ
        Fin.cases (Ω 0 • W (.inl 0) + Ω 1 • W (.inl 1)) (fun j => W (.inr j)) k := by
  simp only [Fintype.sum_sum_type, finiteGraphCompletedGeneratorFlux, Sum.elim_inl,
    Sum.elim_inr, Fin.sum_univ_succ (n := 3), Fin.sum_univ_two, Fin.cases_zero,
    Fin.cases_succ, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.smul_mulVec]

/-- Completion preserves symmetry of the augmented mass and every corrected
flux in either signed normalization. -/
theorem finite_graph_completed_symmetrizer_isSymm (mode : FiniteGraphNormalization)
    (ε d A : ℝ) (T : Fin 4 → ℝ) {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsSymm)
    (n : Fin 3 → ℝ) :
    (finiteGraphOverlapMass mode ε d A T (finiteGraphComplete n M)).IsSymm ∧
      ∀ k, (finiteGraphCompletedFlux mode ε d A T M n k).IsSymm := by
  apply finite_graph_potential_symmetrizer_isSymm
  apply Matrix.IsSymm.ext
  intro i j
  simp only [finiteGraphComplete, Matrix.add_apply, Matrix.vecMulVec_apply, hM.apply i j,
    mul_comm (finiteGraphKernel n i)]

/-- Compatible potential jets satisfy the completed mass and flux system.
The ordered rotation identity removes the new scalar contraction, while the
same completed matrix multiplies the gradient equation and its source. -/
theorem finite_graph_completed_matrix_system_at
    {R : Type*} [CommRing R] [Algebra ℝ R]
    (ev : R →ₐ[ℝ] ℝ) (Dₜ : Derivation ℝ R R) (Y : Fin 4 → Derivation ℝ R R)
    (mode : FiniteGraphNormalization) {ε d : ℝ} (hε : ε ≠ 0) (hd : d ≠ 0)
    (b u h : R) (hb : ev b = mode.b ε d) (ht : Dₜ h = b * u)
    (htY : ∀ i, Function.Commute (Dₜ : R → R) (Y i : R → R))
    (hY : ∀ i, Function.Commute (Y i : R → R) (Y 0 : R → R))
    (A c z f : ℝ) (T e : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (n : Fin 3 → ℝ)
    (hn : ∀ j : Fin 3, ∑ i : Fin 3, n i * ev (Y i.succ (Y j.succ h)) = 0)
    (hgraph : A * ev (Dₜ u) + T ⬝ᵥ (fun i => ev (Y i u)) -
      ev b * finiteGraphContract M (Matrix.of fun i j => ev (Y i (Y j h))) +
      c * ev u + e ⬝ᵥ (fun i => ev (Y i h)) + z * ev h = f) :
    let η := mode.eta ε
    let v := u + η • Y 0 h
    let q := fun i => finiteGraphWeight ε i • Y i h
    let U := fun g : R → ℝ => Fin.cases (g h) (Fin.cases (g v) (fun i => g (q i)))
    let N := finiteGraphModifiedMatrix ε η (A : ℝ) (mode.b ε d) T (finiteGraphComplete n M)
    finiteGraphOverlapMass mode ε d A T (finiteGraphComplete n M) *ᵥ U (ev ∘ Dₜ) +
      (∑ k, finiteGraphCompletedFlux mode ε d A T M n k *ᵥ U (ev ∘ Y k)) =
      finiteGraphLowerMatrix ε η A (mode.b ε d) c z e (fun i => ev (Y i b)) N *ᵥ U ev +
        Fin.cases 0 (Fin.cases f fun _ => 0) := by
  have hb₀ : ev b ≠ 0 := hb.trans_ne (finite_graph_normalization_b_ne_zero mode hε hd)
  have hcontract := finite_graph_complete_contract n M
    (Matrix.of fun i j => ev (Y i (Y j h))) hn
  dsimp only
  have hm := finite_graph_shifted_matrix_system_at ev Dₜ Y b u h
    (η := mode.eta ε) hε hb₀ ht htY hY A c z f T e (finiteGraphComplete n M) (by
      rw [hcontract]
      exact hgraph)
  dsimp only at hm
  rw [hb] at hm
  exact hm

/-- An ambient principal matrix that kills the kernel on both sides is the
pullback of its clock-and-tangent block. -/
theorem finite_graph_tangent_pullback_eq_of_kernel
    (X : Matrix (Fin 2) (Fin 3) ℝ) (n : Fin 3 → ℝ)
    (hX : Xᵀ * X + Matrix.vecMulVec n n = 1) (hn : n ⬝ᵥ n = 1) (hXn : X *ᵥ n = 0)
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : M *ᵥ finiteGraphKernel n = 0) (hMt : Mᵀ *ᵥ finiteGraphKernel n = 0) :
    let B := finiteGraphCompletedFrame X n
    finiteGraphTangentPullback X n ((B * M * Bᵀ).submatrix Fin.castSucc Fin.castSucc) = M := by
  let B := finiteGraphCompletedFrame X n
  let K := B * M * Bᵀ
  have hBB : Bᵀ * B = 1 := finite_graph_completed_frame_gram X n hX
  have he : Bᵀ *ᵥ Pi.single (Fin.last 3) 1 = finiteGraphKernel n := by
    rw [← finite_graph_completed_frame_kernel X n hn hXn]
    change Bᵀ *ᵥ (B *ᵥ finiteGraphKernel n) = _
    rw [Matrix.mulVec_mulVec, hBB, Matrix.one_mulVec]
  have hcol : ∀ i, K i (Fin.last 3) = 0 := by
    have hv : K *ᵥ Pi.single (Fin.last 3) 1 = 0 := by
      simp only [K, ← Matrix.mulVec_mulVec, he, hM, Matrix.mulVec_zero]
    intro i
    simpa only [Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply, Pi.zero_apply] using
      congrFun hv i
  have hrow : ∀ j, K (Fin.last 3) j = 0 := by
    have hv : Kᵀ *ᵥ Pi.single (Fin.last 3) 1 = 0 := by
      simp only [K, Matrix.transpose_mul, Matrix.transpose_transpose,
        ← Matrix.mulVec_mulVec, he, hMt, Matrix.mulVec_zero]
    intro j
    simpa only [Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply, Pi.zero_apply] using
      congrFun hv j
  have hpad : finiteGraphTangentExtension (K.submatrix Fin.castSucc Fin.castSucc) 0 = K := by
    ext i j
    refine Fin.lastCases (Fin.lastCases ?_ (fun j => ?_) j)
      (fun i => Fin.lastCases ?_ (fun j => ?_) j) i
    all_goals simp only [finiteGraphTangentExtension, Matrix.of_apply,
      Fin.lastCases_last, Fin.lastCases_castSucc, Matrix.submatrix_apply, hrow, hcol]
  change Bᵀ * finiteGraphTangentExtension (K.submatrix Fin.castSucc Fin.castSucc) 0 * B = M
  rw [hpad]
  calc
    Bᵀ * K * B = (Bᵀ * B) * M * (Bᵀ * B) := by simp only [K, Matrix.mul_assoc]
    _ = M := by rw [hBB, Matrix.one_mul, Matrix.mul_one]

/-- An ambient transport covector orthogonal to the kernel is the pullback
of its clock and two tangent coordinates. -/
theorem finite_graph_tangent_transport_eq_of_kernel
    (X : Matrix (Fin 2) (Fin 3) ℝ) (n : Fin 3 → ℝ)
    (hX : Xᵀ * X + Matrix.vecMulVec n n = 1) (T : Fin 4 → ℝ)
    (hT : finiteGraphKernel n ⬝ᵥ T = 0) :
    finiteGraphTangentTransport X n (fun i => (finiteGraphCompletedFrame X n *ᵥ T) i.castSucc) =
      T := by
  let B := finiteGraphCompletedFrame X n
  have hp : Fin.lastCases 0 (fun i : Fin 3 => (B *ᵥ T) i.castSucc) = B *ᵥ T := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hT.symm
    · rw [Fin.lastCases_castSucc]
  change Bᵀ *ᵥ Fin.lastCases 0 (fun i : Fin 3 => (B *ᵥ T) i.castSucc) = T
  rw [hp, Matrix.mulVec_mulVec, finite_graph_completed_frame_gram X n hX, Matrix.one_mulVec]

/-- The positive zero-chirp margin persists uniformly over a compact domain
at small chirp. All coefficient bounds are imposed at zero chirp, in the
clock-and-tangent coordinates. The varying matrices enter only through
continuity of the completed mass. -/
theorem eventually_finite_graph_completed_mass_lower
    {S : Type*} [TopologicalSpace S] {K : Set S} (hK : IsCompact K)
    (mode : FiniteGraphNormalization) {ε d₀ a C_A C_B ρ : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hd₀ : 0 < d₀) (ha₀ : 0 < a)
    (d A : ℝ → S → ℝ) (T : ℝ → S → Fin 4 → ℝ)
    (M : ℝ → S → Matrix (Fin 4) (Fin 4) ℝ)
    (X : S → Matrix (Fin 2) (Fin 3) ℝ) (n : ℝ → S → Fin 3 → ℝ)
    (g : S → Fin 2 → ℝ) (t : S → Fin 3 → ℝ) (C : S → Matrix (Fin 3) (Fin 3) ℝ)
    (hcont : ∀ x ∈ K, ∀ i j, ContinuousAt (fun y : ℝ × S =>
      finiteGraphOverlapMass mode ε (d y.1 y.2) (A y.1 y.2) (T y.1 y.2)
        (finiteGraphComplete (n y.1 y.2) (M y.1 y.2)) i j) (0, x))
    (hd : ∀ x ∈ K, d₀ ≤ d 0 x) (ha : ∀ x ∈ K, a ≤ A 0 x)
    (hA : ∀ x ∈ K, |A 0 x| ≤ C_A)
    (hX : ∀ x ∈ K, (X x)ᵀ * X x + Matrix.vecMulVec (n 0 x) (n 0 x) = 1)
    (hn : ∀ x ∈ K, n 0 x ⬝ᵥ n 0 x = 1)
    (hXn : ∀ x ∈ K, X x *ᵥ n 0 x = 0)
    (hTp : ∀ x ∈ K, T 0 x = finiteGraphTangentTransport (X x) (n 0 x) (t x))
    (hMp : ∀ x ∈ K, M 0 x = finiteGraphTangentPullback (X x) (n 0 x) (C x))
    (hB : ∀ x ∈ K, ∀ i, |g x i| ≤ C_B * ε ^ 2)
    (hT : ∀ x ∈ K, ∀ i,
      |t x i - Fin.cases (d 0 x / ε) (fun j => -(d 0 x * g x j) / (2 * ε ^ 2)) i| ≤ ρ)
    (hM : ∀ x ∈ K, ∀ i j, |C x i j - (if i = j ∧ i ≠ 0 then 1 else 0)| ≤ ρ)
    (hsmall : ρ / ε ^ 4 + 2 * ρ / d₀ + C_A * ε ^ 4 + C_B * ε ^ 3 / 2 ≤ 1 / 8) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ x ∈ K, ∀ z,
      (min a (1 / 2) / 2) * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
        (finiteGraphOverlapMass mode ε (d δ x) (A δ x) (T δ x)
          (finiteGraphComplete (n δ x) (M δ x)) *ᵥ z) := by
  apply eventually_finite_graph_mass_lower hK _ (lt_min ha₀ (by norm_num)) hcont
  intro x hx z
  rw [hTp x hx, hMp x hx]
  exact finite_graph_completed_mass_quadratic_lower mode hε hε₁ hd₀ (hd x hx) (ha x hx)
    (hA x hx) (X x) (n 0 x) (hX x hx) (hn x hx) (hXn x hx) (g x) (t x) (C x)
    (hB x hx) (hT x hx) (hM x hx) hsmall z

/-- The positive margin stated directly for an ambient coefficient that
annihilates the kernel. Its estimated block is the restriction of the
coefficient to the clock and the two tangent directions. -/
theorem finite_graph_completed_mass_quadratic_lower_of_kernel
    (mode : FiniteGraphNormalization) {ε d d₀ A a C_A C_B ρ : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hd₀ : 0 < d₀) (hd : d₀ ≤ d)
    (ha : a ≤ A) (hA : |A| ≤ C_A)
    (X : Matrix (Fin 2) (Fin 3) ℝ) (n : Fin 3 → ℝ)
    (hX : X * Xᵀ = 1) (hn : n ⬝ᵥ n = 1) (hXn : X *ᵥ n = 0)
    (g : Fin 2 → ℝ) (T : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hTn : finiteGraphKernel n ⬝ᵥ T = 0)
    (hMn : M *ᵥ finiteGraphKernel n = 0) (hMnt : Mᵀ *ᵥ finiteGraphKernel n = 0)
    (hB : ∀ i, |g i| ≤ C_B * ε ^ 2)
    (hT : ∀ i : Fin 3, |(finiteGraphCompletedFrame X n *ᵥ T) i.castSucc -
      Fin.cases (d / ε) (fun j => -(d * g j) / (2 * ε ^ 2)) i| ≤ ρ)
    (hM : ∀ i j : Fin 3,
      |(finiteGraphCompletedFrame X n * M * (finiteGraphCompletedFrame X n)ᵀ)
        i.castSucc j.castSucc - (if i = j ∧ i ≠ 0 then 1 else 0)| ≤ ρ)
    (hsmall : ρ / ε ^ 4 + 2 * ρ / d₀ + C_A * ε ^ 4 + C_B * ε ^ 3 / 2 ≤ 1 / 8)
    (z : Fin 6 → ℝ) :
    min a (1 / 2) * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
      (finiteGraphOverlapMass mode ε d A T (finiteGraphComplete n M) *ᵥ z) := by
  have hGram := finite_graph_tangent_gram_add_kernel X n hX hn hXn
  have h := finite_graph_completed_mass_quadratic_lower mode hε hε₁ hd₀ hd ha hA
    X n hGram hn hXn g (fun i => (finiteGraphCompletedFrame X n *ᵥ T) i.castSucc)
    ((finiteGraphCompletedFrame X n * M * (finiteGraphCompletedFrame X n)ᵀ).submatrix
      Fin.castSucc Fin.castSucc) hB hT hM hsmall z
  rw [finite_graph_tangent_pullback_eq_of_kernel X n hGram hn hXn M hMn hMnt,
    finite_graph_tangent_transport_eq_of_kernel X n hGram T hTn] at h
  exact h

/-- The completed gradient multiplier can be cancelled from the gradient
equation as soon as the augmented mass has a strictly positive margin. -/
theorem finite_graph_gradient_mulVec_injective_of_mass_lower {A μ : ℝ}
    {N : Matrix (Fin 4) (Fin 4) ℝ} (hμ : 0 < μ)
    (hN : ∀ z : Fin 6 → ℝ, μ * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (finiteGraphPotentialMass A N *ᵥ z)) :
    Function.Injective (fun q => N *ᵥ q) := by
  intro p q h
  change N *ᵥ p = N *ᵥ q at h
  have hk : N *ᵥ (p - q) = 0 := by
    rw [Matrix.mulVec_sub, h, sub_self]
  let z : Fin 6 → ℝ := Fin.cases 0 (Fin.cases 0 (p - q))
  have hsum := hN z
  rw [potential_mass_quadratic_parts] at hsum
  change μ * (∑ i, z i ^ 2) ≤ (0 : ℝ) ^ 2 + A * 0 ^ 2 + (p - q) ⬝ᵥ (N *ᵥ (p - q)) at hsum
  simp only [hk, dotProduct_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hsum
  have hz : (∑ i, z i ^ 2) ≤ 0 := nonpos_of_mul_nonpos_right hsum hμ
  funext i
  have hi : (p i - q i) ^ 2 ≤ ∑ j, z j ^ 2 :=
    Finset.single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg (z j))
      (Finset.mem_univ i.succ.succ)
  exact sub_eq_zero.mp (by nlinarith only [hi.trans hz, sq_nonneg (p i - q i)])

/-- The completed gradient equation has the original homogeneous constraint
transport. Point evaluations separate the scalar fields, and the positive
mass margin permits cancellation of the completed multiplier at each point. -/
theorem finite_graph_constraint_transport_of_completed_gradient_eq
    {S R : Type*} [CommRing R] [Algebra ℝ R]
    (ev : S → R →ₐ[ℝ] ℝ) (hev : Function.Injective (fun r x => ev x r))
    (Dₜ : Derivation ℝ R R) (Y : Fin 4 → Derivation ℝ R R) (b u : R) (p : Fin 4 → R)
    {ε η μ : ℝ} (hε : ε ≠ 0) (hμ : 0 < μ)
    (htY : ∀ i, Function.Commute (Dₜ : R → R) (Y i : R → R))
    (hY : ∀ i, Function.Commute (Y i : R → R) (Y 0 : R → R))
    (A : S → ℝ) (T : S → Fin 4 → ℝ) (M : S → Matrix (Fin 4) (Fin 4) ℝ) (n : S → Fin 3 → ℝ)
    (hmass : ∀ x (z : Fin 6 → ℝ),
      μ * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (finiteGraphPotentialMass (A x)
        (finiteGraphModifiedMatrix ε η (A x) (ev x b) (T x) (finiteGraphComplete (n x) (M x))) *ᵥ z))
    (hgradient :
      let v := u + η • p 0
      let q := fun i => finiteGraphWeight ε i • p i
      ∀ x,
        let N := finiteGraphModifiedMatrix ε η (A x) (ev x b) (T x)
          (finiteGraphComplete (n x) (M x))
        N *ᵥ (fun i => ev x
          (Dₜ (q i) + η • (b * Y 0 (q i)) - b * (finiteGraphWeight ε i • Y i v))) =
        N *ᵥ (fun i => ev x ((finiteGraphWeight ε i • Y i b) * u))) :
    ∀ i, Dₜ (Y 0 (p i) - Y i (p 0)) = -η • Y 0 (b * (Y 0 (p i) - Y i (p 0))) := by
  apply finite_graph_constraint_transport_of_gradient_eq Dₜ Y b u p hε htY hY
  dsimp only
  intro i
  apply hev
  funext x
  exact congrFun (finite_graph_gradient_mulVec_injective_of_mass_lower hμ (hmass x)
    (hgradient x)) i

end NLW
