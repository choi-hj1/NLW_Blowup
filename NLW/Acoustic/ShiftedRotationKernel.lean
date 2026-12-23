module

public import NLW.Angular.LowWords
public import NLW.Acoustic.ShiftedOuterSystemRealization
public import NLW.Acoustic.AcousticOverlapEnergy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Kernel of the cyclic rotations in the shifted graph equations

The cyclic order is the one used for the torus-sphere generators. The ambient
identities are polynomial in the sphere coordinates and apply at the poles.
-/

public section

open scoped BigOperators ContDiff Matrix

namespace NLW

/-- The axes of the ordered planes `(0,1)`, `(1,2)`, `(2,0)`, respectively. -/
@[expose] def shiftedRotationKernel (y : Space) (i : Fin 3) : ℝ :=
  y (i + 2)

/-- The ordered planes in the torus-sphere generators are cyclic. -/
theorem shifted_rotation_planes :
    (fun i : Fin 3 => (i, i + 1)) = ![(0, 1), (1, 2), (2, 0)] := by
  funext i
  fin_cases i <;> rfl

/-- The ambient infinitesimal direction of a cyclic rotation. -/
@[expose] noncomputable def shiftedRotationDirection (y : Space) (i : Fin 3) : Space :=
  y i • EuclideanSpace.basisFun (Fin 3) ℝ (i + 1) -
    y (i + 1) • EuclideanSpace.basisFun (Fin 3) ℝ i

/-- The graph rotation on the unit-sphere carrier, divided by the physical
radius. -/
@[expose] noncomputable def shiftedRotation (R : ℝ) (i : Fin 3) (h : Space → ℝ) :
    Space → ℝ :=
  scaledAngularWord R [(i, i + 1)] h

/-- The angular derivative includes one inverse physical radius per field. -/
theorem shifted_rotation_apply (R : ℝ) (i : Fin 3) (h : Space → ℝ) (y : Space) :
    shiftedRotation R i h y = R⁻¹ * fderiv ℝ h y (shiftedRotationDirection y i) :=
  rfl

/-- The axis coefficients form a unit vector on the sphere. -/
theorem sum_sq_shifted_rotation_kernel (y : UnitSphere) :
    ∑ i : Fin 3, shiftedRotationKernel (y : Space) i ^ 2 = 1 := by
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  rw [← one_pow 2, ← hy, EuclideanSpace.real_norm_sq_eq]
  have h₀ : (0 : Fin 3) + 2 = 2 := rfl
  have h₁ : (1 : Fin 3) + 2 = 0 := rfl
  have h₂ : (2 : Fin 3) + 2 = 1 := rfl
  simp only [Fin.sum_univ_three, shiftedRotationKernel, h₀, h₁, h₂]
  ring

private theorem shifted_rotation_direction_sum (y : Space) :
    ∑ i : Fin 3, shiftedRotationKernel y i • shiftedRotationDirection y i = 0 := by
  have h₀ : (0 : Fin 3) + 1 = 1 := rfl
  have h₁ : (1 : Fin 3) + 1 = 2 := rfl
  have h₂ : (2 : Fin 3) + 1 = 0 := rfl
  have h₃ : (0 : Fin 3) + 2 = 2 := rfl
  have h₄ : (1 : Fin 3) + 2 = 0 := rfl
  have h₅ : (2 : Fin 3) + 2 = 1 := rfl
  ext k
  fin_cases k <;>
    norm_num [Fin.sum_univ_three, shiftedRotationKernel, shiftedRotationDirection,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.basisFun_apply, h₀, h₁, h₂, h₃, h₄, h₅] <;>
    simp only [h₀, h₁, h₂, h₃, h₄, h₅] <;> ring

/-- The cyclic combination is the zero vector field, with the full physical
radius factor. This holds for all ambient scalar functions. -/
theorem sum_shifted_rotation_eq_zero (R : ℝ) (h : Space → ℝ) (y : Space) :
    ∑ i : Fin 3, shiftedRotationKernel y i * shiftedRotation R i h y = 0 := by
  simp only [shifted_rotation_apply]
  calc
    _ = R⁻¹ * fderiv ℝ h y
        (∑ i : Fin 3, shiftedRotationKernel y i • shiftedRotationDirection y i) := by
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_smul, smul_eq_mul]
        ring
    _ = 0 := by rw [shifted_rotation_direction_sum, map_zero, mul_zero]

/-- Applying a rotation to a kernel coefficient differentiates the
corresponding coordinate and introduces exactly one inverse radius. -/
theorem shifted_rotation_kernel_deriv (R : ℝ) (i j : Fin 3) (y : Space) :
    shiftedRotation R i (fun z => shiftedRotationKernel z j) y =
      R⁻¹ * shiftedRotationDirection y i (j + 2) := by
  rw [shifted_rotation_apply]
  let coord : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) (j + 2)
  change R⁻¹ * fderiv ℝ coord y
      (shiftedRotationDirection y i) = _
  rw [ContinuousLinearMap.fderiv]
  rfl

/-- In the Leibniz term the derivative of the inner kernel coefficient
cancels after summation in the outer rotation. -/
theorem sum_shifted_rotation_kernel_deriv_eq_zero (R : ℝ) (j : Fin 3) (y : Space) :
    ∑ i : Fin 3, shiftedRotationKernel y i *
      shiftedRotation R i (fun z => shiftedRotationKernel z j) y = 0 :=
  sum_shifted_rotation_eq_zero R _ y

/-- The rank-one coefficient annihilates the ordered second rotation jet.
Each inner derivative is a scalar function to which the first cancellation
applies, so no interchange of the rotation fields is needed. -/
theorem sum_shifted_rotation_second_eq_zero (R : ℝ) (h : Space → ℝ) (y : Space) :
    ∑ i : Fin 3, ∑ j : Fin 3, shiftedRotationKernel y i * shiftedRotationKernel y j *
      shiftedRotation R i (shiftedRotation R j h) y = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  calc
    _ = shiftedRotationKernel y j *
        (∑ i : Fin 3, shiftedRotationKernel y i *
          shiftedRotation R i (shiftedRotation R j h) y) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [sum_shifted_rotation_eq_zero, mul_zero]

/-- Constant ambient dilation carries the divided rotation on the sphere
of radius `r` to the divided rotation on the unit-sphere carrier. -/
theorem shifted_rotation_dilate (r : ℝ) (i : Fin 3) (h : Space → ℝ) (y : Space) :
    shiftedRotation r i (fun z => h (r • z)) y = shiftedRotation r i h (r • y) := by
  simp only [shifted_rotation_apply, fderiv_comp_smul]
  change r⁻¹ * (r • fderiv ℝ h (r • y) (shiftedRotationDirection y i)) =
    r⁻¹ * fderiv ℝ h (r • y) (shiftedRotationDirection (r • y) i)
  rw [← map_smul]
  congr 1
  simp only [shiftedRotationDirection, PiLp.smul_apply, smul_eq_mul, smul_sub, mul_smul]

/-- On the unit-sphere carrier, changing the division radius from `J` to
`J / ε` multiplies each rotation by `ε`. -/
theorem shifted_rotation_physical_radius (J ε : ℝ) (i : Fin 3) (h : Space → ℝ)
    (y : Space) :
    shiftedRotation (J / ε) i h y = ε * shiftedRotation J i h y := by
  simp only [shifted_rotation_apply]
  rw [inv_div, div_eq_mul_inv, mul_assoc]

/-- Products of a kernel coefficient and an inner derivative obey the
ordinary Leibniz rule with the rotation divided by the physical radius. -/
theorem shifted_rotation_kernel_mul (R : ℝ) (i j : Fin 3) {g : Space → ℝ}
    {y : Space} (hg : DifferentiableAt ℝ g y) :
    shiftedRotation R i (fun z => shiftedRotationKernel z j * g z) y =
      shiftedRotation R i (fun z => shiftedRotationKernel z j) y * g y +
        shiftedRotationKernel y j * shiftedRotation R i g y := by
  let coord : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) (j + 2)
  have hn : DifferentiableAt ℝ (fun z => shiftedRotationKernel z j) y :=
    coord.differentiableAt
  simp only [shifted_rotation_apply]
  change R⁻¹ * fderiv ℝ ((fun z => shiftedRotationKernel z j) * g) y
    (shiftedRotationDirection y i) = _
  rw [fderiv_mul hn hg]
  let a := fderiv ℝ (fun z => shiftedRotationKernel z j) y (shiftedRotationDirection y i)
  let d := fderiv ℝ g y (shiftedRotationDirection y i)
  change R⁻¹ * (shiftedRotationKernel y j * d + g y * a) =
    R⁻¹ * a * g y + shiftedRotationKernel y j * (R⁻¹ * d)
  ring

/-- The four-component kernel vector has a zero clock component. -/
@[expose] def shiftedRotationGraphKernel (y : Space) : Fin 4 → ℝ :=
  Fin.cases 0 (shiftedRotationKernel y)

/-- The rotational correction is supported on the three rotation slots. -/
@[expose] noncomputable def shiftedRotationProjector (y : Space) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.vecMulVec (shiftedRotationGraphKernel y) (shiftedRotationGraphKernel y)

/-- The correction is symmetric, so it passes unchanged through symmetrization. -/
theorem shifted_rotation_projector_isSymm (y : Space) :
    (shiftedRotationProjector y).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [shiftedRotationProjector, Matrix.vecMulVec_apply, mul_comm]

/-- The projector kills a vector orthogonal to the graph kernel. -/
theorem shifted_rotation_projector_mulVec_of_dot_eq_zero {y : Space} {p : Fin 4 → ℝ}
    (hp : shiftedRotationGraphKernel y ⬝ᵥ p = 0) :
    shiftedRotationProjector y *ᵥ p = 0 := by
  simp only [shiftedRotationProjector, Matrix.vecMulVec_mulVec, hp, MulOpposite.op_zero,
    zero_smul]

/-- The four-component kernel is unit, including its zero clock slot. -/
theorem shifted_rotation_graph_kernel_dot_self (y : UnitSphere) :
    shiftedRotationGraphKernel (y : Space) ⬝ᵥ shiftedRotationGraphKernel (y : Space) = 1 := by
  rw [dotProduct, Fin.sum_univ_succ]
  simpa only [shiftedRotationGraphKernel, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add,
    pow_two] using sum_sq_shifted_rotation_kernel y

/-- On the sphere the correction acts as the identity on the kernel line. -/
theorem shifted_rotation_projector_mulVec_kernel (y : UnitSphere) :
    shiftedRotationProjector (y : Space) *ᵥ shiftedRotationGraphKernel (y : Space) =
      shiftedRotationGraphKernel (y : Space) := by
  simp only [shiftedRotationProjector, Matrix.vecMulVec_mulVec,
    shifted_rotation_graph_kernel_dot_self, MulOpposite.op_one, one_smul]

/-- The angular slots of a scalar gradient are perpendicular to the kernel,
with an arbitrary clock component. -/
theorem shifted_rotation_graph_kernel_dot_gradient (R : ℝ) (h : Space → ℝ) (y : Space)
    (p₀ : ℝ) :
    shiftedRotationGraphKernel y ⬝ᵥ Fin.cases p₀ (fun i => shiftedRotation R i h y) = 0 := by
  rw [dotProduct, Fin.sum_univ_succ]
  simp only [shiftedRotationGraphKernel, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
  exact sum_shifted_rotation_eq_zero R h y

/-- Inserting the projector before the clock shift and conjugation adds the
same projector to the modified matrix. The scaling on its support is one. -/
theorem finite_graph_modified_matrix_add_rotation_projector (ε η A b : ℝ) (T : Fin 4 → ℝ)
    (M : Matrix (Fin 4) (Fin 4) ℝ) (y : Space) :
    finiteGraphModifiedMatrix ε η A b T (M + shiftedRotationProjector y) =
      finiteGraphModifiedMatrix ε η A b T M + shiftedRotationProjector y := by
  ext i j
  rw [finite_graph_modified_matrix_apply, Matrix.add_apply, finite_graph_modified_matrix_apply]
  simp only [finiteGraphShiftedMatrix, Matrix.add_apply, Matrix.sub_apply]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [shiftedRotationProjector, Matrix.vecMulVec_apply, shiftedRotationGraphKernel,
      finiteGraphWeight]
  ring

/-- The left clock scaling leaves the projector unchanged. -/
theorem finite_graph_j_mul_rotation_projector (ε : ℝ) (y : Space) :
    finiteGraphJ ε * shiftedRotationProjector y = shiftedRotationProjector y := by
  ext i j
  rw [finiteGraphJ, Matrix.diagonal_mul]
  refine Fin.cases ?_ (fun i => ?_) i <;>
    simp [finiteGraphWeight, shiftedRotationProjector, Matrix.vecMulVec_apply,
      shiftedRotationGraphKernel]

/-- In a scalar potential jet only the rotational entries contribute to the
projector contraction. All entries involving the clock may be arbitrary. -/
theorem finite_graph_contract_rotation_projector_eq_zero (R : ℝ) (h : Space → ℝ)
    (y : Space) (P : Matrix (Fin 4) (Fin 4) ℝ)
    (hP : ∀ i j : Fin 3, P i.succ j.succ = shiftedRotation R i (shiftedRotation R j h) y) :
    finiteGraphContract (shiftedRotationProjector y) P = 0 := by
  simp only [finiteGraphContract, Fin.sum_univ_succ, shiftedRotationProjector,
    shiftedRotationGraphKernel, Matrix.vecMulVec_apply, Fin.cases_zero, Fin.cases_succ, zero_mul,
    mul_zero, Finset.sum_const_zero, zero_add, hP]
  exact sum_shifted_rotation_second_eq_zero R h y

private theorem finite_graph_contract_add (A B Q : Matrix (Fin 4) (Fin 4) ℝ) :
    finiteGraphContract (A + B) Q = finiteGraphContract A Q + finiteGraphContract B Q := by
  simp only [finiteGraphContract, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- The correction has no effect on the exact scalar equation after
symmetrization and clock scaling. Here the rotational slots of `Q = Yq`
are unchanged by the diagonal gradient rescaling. -/
theorem finite_graph_scalar_jet_add_rotation_projector (ε η A b R : ℝ) (T : Fin 4 → ℝ)
    (M Q : Matrix (Fin 4) (Fin 4) ℝ) (h : Space → ℝ) (y : Space)
    (hQ : ∀ i j : Fin 3, Q i.succ j.succ = shiftedRotation R i (shiftedRotation R j h) y) :
    finiteGraphContract
        (finiteGraphJ ε * finiteGraphModifiedMatrix ε η A b T (M + shiftedRotationProjector y)) Q =
      finiteGraphContract (finiteGraphJ ε * finiteGraphModifiedMatrix ε η A b T M) Q := by
  rw [finite_graph_modified_matrix_add_rotation_projector, Matrix.mul_add,
    finite_graph_j_mul_rotation_projector, finite_graph_contract_add,
    finite_graph_contract_rotation_projector_eq_zero R h y Q hQ, add_zero]

/-- The extra projection has zero action on every actual gradient,
including the rescaled gradients of the potential, shifted velocity, and
product-rule source in the ordinary gradient evolution. -/
theorem shifted_rotation_projector_mulVec_scaled_gradient (ε R : ℝ) (h : Space → ℝ) (y : Space)
    (p₀ : ℝ) :
    shiftedRotationProjector y *ᵥ
      (finiteGraphJ ε *ᵥ Fin.cases p₀ (fun i => shiftedRotation R i h y)) = 0 := by
  apply shifted_rotation_projector_mulVec_of_dot_eq_zero
  simp only [dotProduct, Fin.sum_univ_succ, shiftedRotationGraphKernel, Fin.cases_zero,
    Fin.cases_succ, zero_mul, zero_add, finite_graph_j_mulVec, finiteGraphWeight, Fin.succ_ne_zero,
    ite_false, one_mul]
  exact sum_shifted_rotation_eq_zero R h y

/-- The coordinate matrix of the divided rotation directions in two
physical tangent coordinates. The linear map supplies the two coordinate
functionals of the chosen tangent frame. -/
@[expose] noncomputable def shiftedRotationCoordinates
    (R : ℝ) (L : Space →ₗ[ℝ] (Fin 2 → ℝ)) (y : Space) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun k i => L (R⁻¹ • shiftedRotationDirection y i) k

/-- Every choice of tangent coordinates sends the cyclic kernel to zero. -/
theorem shifted_rotation_coordinates_mulVec_kernel (R : ℝ)
    (L : Space →ₗ[ℝ] (Fin 2 → ℝ)) (y : Space) :
    shiftedRotationCoordinates R L y *ᵥ shiftedRotationKernel y = 0 := by
  ext k
  have hz := congrArg (fun z => L (R⁻¹ • z) k) (shifted_rotation_direction_sum y)
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_sum, Finset.sum_apply,
    smul_zero, map_zero, Pi.zero_apply] at hz
  rw [Finset.mul_sum] at hz
  change (∑ i, L (R⁻¹ • shiftedRotationDirection y i) k * shiftedRotationKernel y i) = 0
  rw [← hz]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- The continuation frame kills the pure rotational kernel. The graph
height slope and graph shear are arbitrary. -/
theorem acoustic_outer_continuation_frame_mulVec_rotation_kernel (mode : FiniteGraphNormalization)
    (ε d : ℝ) (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) (y : Space)
    (hX : X *ᵥ shiftedRotationKernel y = 0) :
    acousticOuterContinuationFrame mode ε d YB X *ᵥ
      Fin.cases 0 (shiftedRotationGraphKernel y) = 0 := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [Fin.cases_zero, mul_zero, zero_add, Pi.zero_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [acousticOuterContinuationFrame, acousticOuterSectionFrame]
  · rw [Fin.sum_univ_succ]
    simp only [shiftedRotationGraphKernel, Fin.cases_zero, mul_zero, zero_add, Fin.cases_succ,
      acousticOuterContinuationFrame, acousticOuterSectionFrame, Matrix.of_apply]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cases_zero, finiteGraphE0, Fin.succ_ne_zero, ite_false, zero_mul,
        Finset.sum_const_zero]
    · simpa only [Fin.cases_succ, Matrix.mulVec, dotProduct, Pi.zero_apply] using congrFun hX i

/-- Before the correction, the realized tensor annihilates the pure
rotational direction, for either normalization. -/
theorem acoustic_outer_continuation_tensor_mulVec_rotation_kernel (mode : FiniteGraphNormalization)
    (ε d α L κ : ℝ) (p : AcousticOuterFirstJet) (YB : Fin 4 → ℝ)
    (X : Matrix (Fin 2) (Fin 3) ℝ) (y : Space) (hX : X *ᵥ shiftedRotationKernel y = 0) :
    acousticOuterContinuationTensor mode ε d α L κ p YB X *ᵥ
      Fin.cases 0 (shiftedRotationGraphKernel y) = 0 := by
  rw [acousticOuterContinuationTensor, Matrix.smul_mulVec, acousticOuterSectionTensor,
    ← Matrix.mulVec_mulVec, acoustic_outer_continuation_frame_mulVec_rotation_kernel
      mode ε d YB X y hX, Matrix.mulVec_zero, smul_zero]

/-- The two angular factors in an ordered second jet each acquire the
physical rescaling factor. -/
theorem shifted_rotation_second_physical_radius (J ε : ℝ) (i j : Fin 3) {h : Space → ℝ}
    (hh : ContDiff ℝ ∞ h) (y : Space) :
    shiftedRotation (J / ε) i (shiftedRotation (J / ε) j h) y =
      ε ^ 2 * shiftedRotation J i (shiftedRotation J j h) y := by
  have hg : DifferentiableAt ℝ (shiftedRotation J j h) y :=
    (contDiff_scaledAngularWord J [(j, j + 1)] hh).differentiable (by simp) y
  rw [shifted_rotation_physical_radius]
  rw [show shiftedRotation (J / ε) j h = fun z => ε * shiftedRotation J j h z from
    funext (shifted_rotation_physical_radius J ε j h)]
  simp only [shifted_rotation_apply]
  change ε * (J⁻¹ * fderiv ℝ (ε • shiftedRotation J j h) y (shiftedRotationDirection y i)) = _
  rw [fderiv_const_smul hg]
  change ε * (J⁻¹ * (ε * fderiv ℝ (shiftedRotation J j h) y (shiftedRotationDirection y i))) = _
  ring

/-- The realization has zero spatial mass and transport on its rotational
kernel before any clock corrections. -/
theorem acoustic_outer_continuation_graph_principal_rotation_kernel
    (mode : FiniteGraphNormalization) (ε d α L κ : ℝ) (p : AcousticOuterFirstJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) (y : Space)
    (hX : X *ᵥ shiftedRotationKernel y = 0) :
    let C := acousticOuterContinuationTensor mode ε d α L κ p YB X
    let G := acousticOuterGraphPrincipal (mode.b ε d) C
    G.2.2 *ᵥ shiftedRotationGraphKernel y = 0 ∧
      G.2.1 ⬝ᵥ shiftedRotationGraphKernel y = 0 := by
  dsimp only
  let C := acousticOuterContinuationTensor mode ε d α L κ p YB X
  let b := mode.b ε d
  let n := shiftedRotationGraphKernel y
  have hC (k : Fin 5) : ∑ j : Fin 4, C k j.succ * n j = 0 := by
    have hk := congrFun (acoustic_outer_continuation_tensor_mulVec_rotation_kernel
      mode ε d α L κ p YB X y hX) k
    simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
      mul_zero, zero_add, Pi.zero_apply, C, n] using hk
  have hS : C.IsSymm := by
    unfold C acousticOuterContinuationTensor
    exact (acoustic_outer_section_tensor_isSymm (acoustic_outer_physical_tensor_isSymm α L κ p)
      _).smul _
  constructor
  · ext i
    change (∑ j, (-C i.succ j.succ / b) * n j) = 0
    calc
      _ = -(∑ j, C i.succ j.succ * n j) / b := by
        simp only [div_eq_mul_inv, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
        exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ => by ring)
      _ = 0 := by rw [hC, neg_zero, zero_div]
  · change (∑ j, b * (C 0 j.succ + C j.succ 0) * n j) = 0
    calc
      _ = (b * 2) * (∑ j, C 0 j.succ * n j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [hS.apply j.succ 0]; ring
      _ = 0 := by rw [hC, mul_zero]

private theorem finite_graph_jInv_mulVec_rotation_kernel (ε : ℝ) (y : Space) :
    finiteGraphJInv ε *ᵥ shiftedRotationGraphKernel y = shiftedRotationGraphKernel y := by
  ext i
  rw [finiteGraphJInv, Matrix.mulVec_diagonal]
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [finiteGraphWeight, shiftedRotationGraphKernel]

/-- The clock correction and diagonal scaling also kill the kernel of
the uncorrected rotational mass. -/
theorem finite_graph_modified_matrix_mulVec_rotation_kernel
    (ε η A b : ℝ) (T : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) (y : Space)
    (hM : M *ᵥ shiftedRotationGraphKernel y = 0)
    (hT : T ⬝ᵥ shiftedRotationGraphKernel y = 0) :
    finiteGraphModifiedMatrix ε η A b T M *ᵥ shiftedRotationGraphKernel y = 0 := by
  have h₀ : finiteGraphE0 ⬝ᵥ shiftedRotationGraphKernel y = 0 := by
    rw [dotProduct, Fin.sum_univ_succ]
    simp only [shiftedRotationGraphKernel, Fin.cases_zero, Fin.cases_succ, mul_zero,
      finiteGraphE0, Fin.succ_ne_zero, ite_false, zero_mul, Finset.sum_const_zero, add_zero]
  simp only [finiteGraphModifiedMatrix, ← Matrix.mulVec_mulVec,
    finite_graph_jInv_mulVec_rotation_kernel, finiteGraphShiftedMatrix, Matrix.sub_mulVec,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hM, hT, h₀,
    MulOpposite.op_zero, zero_smul, add_zero, smul_zero, sub_zero, Matrix.mulVec_zero]

private theorem finite_graph_potential_mass_mulVec_rotation (A : ℝ)
    (N : Matrix (Fin 4) (Fin 4) ℝ) (n : Fin 4 → ℝ) :
    finiteGraphPotentialMass A N *ᵥ Fin.cases 0 (Fin.cases 0 n) =
      Fin.cases 0 (Fin.cases 0 (N *ᵥ n)) := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [Fin.cases_zero, mul_zero, zero_add]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [finiteGraphPotentialMass]
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, mul_zero, zero_add, Fin.cases_succ]
    refine Fin.cases ?_ (fun i => ?_) i
    · change (∑ j : Fin 4, (0 : ℝ) * n j) = 0
      simp only [zero_mul, Finset.sum_const_zero]
    · rfl

/-- The original six-component mass has the pure rotational kernel.
Adding the projector puts eigenvalue one on that direction. -/
theorem acoustic_outer_continuation_mass_rotation_kernel
    (mode : FiniteGraphNormalization) (ε d α L κ : ℝ) (p : AcousticOuterFirstJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) (y : UnitSphere)
    (hX : X *ᵥ shiftedRotationKernel (y : Space) = 0) :
    let n := shiftedRotationGraphKernel (y : Space)
    let z : Fin 6 → ℝ := Fin.cases 0 (Fin.cases 0 n)
    let G := acousticOuterGraphPrincipal (mode.b ε d)
      (acousticOuterContinuationTensor mode ε d α L κ p YB X)
    acousticOuterContinuationMass mode ε d α L κ p YB X *ᵥ z = 0 ∧
      finiteGraphOverlapMass mode ε d G.1 G.2.1 (G.2.2 + shiftedRotationProjector y) *ᵥ z = z := by
  dsimp only
  obtain ⟨hM, hT⟩ := acoustic_outer_continuation_graph_principal_rotation_kernel
    mode ε d α L κ p YB X y hX
  let G := acousticOuterGraphPrincipal (mode.b ε d)
    (acousticOuterContinuationTensor mode ε d α L κ p YB X)
  have hN := finite_graph_modified_matrix_mulVec_rotation_kernel ε (mode.eta ε) G.1
    (mode.b ε d) G.2.1 G.2.2 y hM hT
  constructor
  · change finiteGraphPotentialMass G.1
      (finiteGraphModifiedMatrix ε (mode.eta ε) G.1 (mode.b ε d) G.2.1 G.2.2) *ᵥ
        Fin.cases 0 (Fin.cases 0 (shiftedRotationGraphKernel y)) = 0
    rw [finite_graph_potential_mass_mulVec_rotation, hN]
    funext i
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
  · change finiteGraphPotentialMass G.1
      (finiteGraphModifiedMatrix ε (mode.eta ε) G.1 (mode.b ε d) G.2.1
        (G.2.2 + shiftedRotationProjector y)) *ᵥ
          Fin.cases 0 (Fin.cases 0 (shiftedRotationGraphKernel y)) = _
    rw [finite_graph_potential_mass_mulVec_rotation,
      finite_graph_modified_matrix_add_rotation_projector, Matrix.add_mulVec, hN,
      shifted_rotation_projector_mulVec_kernel, zero_add]

/-- A derivative along any parameter that fixes the sphere point preserves
orthogonality of the rotational gradient to the kernel. This includes the
evolution parameter and the graph clock. -/
theorem shifted_rotation_graph_kernel_dot_parameter_deriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (R : ℝ) (h : E → Space → ℝ) (y : Space)
    (x w : E) (p₀ : ℝ)
    (hh : ∀ i, DifferentiableAt ℝ (fun z => shiftedRotation R i (h z) y) x) :
    shiftedRotationGraphKernel y ⬝ᵥ
      Fin.cases p₀ (fun i => fderiv ℝ (fun z => shiftedRotation R i (h z) y) x w) = 0 := by
  let g := fun (i : Fin 3) (z : E) => shiftedRotationKernel y i * shiftedRotation R i (h z) y
  have hg : (∑ i, g i) = (0 : E → ℝ) :=
    funext fun z => by
      simp only [Finset.sum_apply, g, Pi.zero_apply, sum_shifted_rotation_eq_zero]
  have hd (i : Fin 3) : DifferentiableAt ℝ (g i) x := (hh i).const_mul _
  have hsum := congrArg (fun f : E → ℝ => fderiv ℝ f x w) hg
  have hf (i : Fin 3) :
      fderiv ℝ (g i) x w =
        shiftedRotationKernel y i * fderiv ℝ (fun z => shiftedRotation R i (h z) y) x w := by
    change fderiv ℝ (shiftedRotationKernel y i • (fun z => shiftedRotation R i (h z) y)) x w = _
    rw [fderiv_const_smul (hh i)]
    rfl
  let ev : (E →L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun F => F w
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change ev (fderiv ℝ (∑ i, g i) x) = ev (fderiv ℝ (0 : E → ℝ) x) at hsum
  rw [fderiv_sum (fun i _ => hd i), map_sum] at hsum
  simp only [fderiv_zero, Pi.zero_apply, map_zero] at hsum
  change (∑ i, fderiv ℝ (g i) x w) = 0 at hsum
  simp only [hf] at hsum
  rw [dotProduct, Fin.sum_univ_succ]
  simpa only [shiftedRotationGraphKernel, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
    using hsum

/-- On the ordinary gradient jet, the same projector may be added to the
multiplier of the gradient equation. Its action on the whole residual is
zero, including the clock transport and the product-rule source. -/
theorem finite_graph_gradient_residual_add_rotation_projector {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ε η A b u R : ℝ)
    (T : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) (h : E → Space → ℝ)
    (v β : Space → ℝ) (y : Space) (x wt w₀ : E) (qt₀ clock₀ v₀ β₀ : ℝ)
    (hh : ∀ i, DifferentiableAt ℝ (fun z => shiftedRotation R i (h z) y) x) :
    let qt : Fin 4 → ℝ :=
      Fin.cases qt₀ (fun i => fderiv ℝ (fun z => shiftedRotation R i (h z) y) x wt)
    let clockq : Fin 4 → ℝ :=
      Fin.cases clock₀ (fun i => fderiv ℝ (fun z => shiftedRotation R i (h z) y) x w₀)
    let Yv := Fin.cases v₀ (fun i => shiftedRotation R i v y)
    let Yβ := Fin.cases β₀ (fun i => shiftedRotation R i β y)
    let r := qt + (η * b) • clockq - b • (finiteGraphJ ε *ᵥ Yv) -
      u • (finiteGraphJ ε *ᵥ Yβ)
    finiteGraphModifiedMatrix ε η A b T (M + shiftedRotationProjector y) *ᵥ r =
      finiteGraphModifiedMatrix ε η A b T M *ᵥ r := by
  dsimp only
  rw [finite_graph_modified_matrix_add_rotation_projector, Matrix.add_mulVec]
  have hparam (w : E) (p₀ : ℝ) :
      shiftedRotationProjector y *ᵥ
        Fin.cases p₀ (fun i => fderiv ℝ (fun z => shiftedRotation R i (h z) y) x w) = 0 :=
    shifted_rotation_projector_mulVec_of_dot_eq_zero
      (shifted_rotation_graph_kernel_dot_parameter_deriv R h y x w p₀ hh)
  simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, hparam,
    shifted_rotation_projector_mulVec_scaled_gradient, smul_zero, add_zero, sub_zero]

/-- The projector adds exactly the squared kernel component to the energy. -/
theorem shifted_rotation_projector_quadratic_form (y : Space)
    (N : Matrix (Fin 4) (Fin 4) ℝ) (z : Fin 4 → ℝ) :
    z ⬝ᵥ ((N + shiftedRotationProjector y) *ᵥ z) =
      z ⬝ᵥ (N *ᵥ z) + (shiftedRotationGraphKernel y ⬝ᵥ z) ^ 2 := by
  rw [Matrix.add_mulVec, dotProduct_add]
  simp only [shiftedRotationProjector, Matrix.vecMulVec_mulVec, dotProduct_smul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  rw [dotProduct_comm z (shiftedRotationGraphKernel y), pow_two]

/-- A margin on the orthogonal complement and the new unit kernel eigenvalue
give the full completed margin. The orthogonal estimate is the only
coefficient bound in this statement. -/
theorem le_completed_rotation_quadratic_form (y : UnitSphere)
    (N : Matrix (Fin 4) (Fin 4) ℝ) (hS : N.IsSymm)
    (hN : N *ᵥ shiftedRotationGraphKernel (y : Space) = 0) (c : ℝ) (hc : c ≤ 1)
    (hperp : ∀ w, shiftedRotationGraphKernel (y : Space) ⬝ᵥ w = 0 →
      c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (N *ᵥ w)) (z : Fin 4 → ℝ) :
    c * (z ⬝ᵥ z) ≤ z ⬝ᵥ ((N + shiftedRotationProjector (y : Space)) *ᵥ z) := by
  let n := shiftedRotationGraphKernel (y : Space)
  let a := n ⬝ᵥ z
  let w := z - a • n
  have hunit : n ⬝ᵥ n = 1 := shifted_rotation_graph_kernel_dot_self y
  have hw : n ⬝ᵥ w = 0 := by
    rw [show w = z - a • n from rfl, dotProduct_sub, dotProduct_smul, hunit,
      smul_eq_mul, mul_one]
    exact sub_self a
  have hz : z = w + a • n := (sub_add_cancel z (a • n)).symm
  have hnormal : z ⬝ᵥ z = w ⬝ᵥ w + a ^ 2 := by
    conv_lhs => rw [hz]
    have hw' : w ⬝ᵥ n = 0 := by rwa [dotProduct_comm]
    simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct,
      hw, hw', hunit, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add, pow_two]
  have hleft : n ⬝ᵥ (N *ᵥ w) = 0 := by
    rw [← hS.eq, Matrix.dotProduct_transpose_mulVec, hN, dotProduct_zero]
  have henergy : z ⬝ᵥ (N *ᵥ z) = w ⬝ᵥ (N *ᵥ w) := by
    have hN' : N *ᵥ n = 0 := hN
    conv_lhs => rw [hz]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hN', smul_zero, add_zero,
      add_dotProduct, smul_dotProduct, hleft]
  rw [hnormal, shifted_rotation_projector_quadratic_form, henergy, mul_add]
  exact add_le_add (hperp w hw) (mul_le_of_le_one_left (sq_nonneg a) hc)

/-- The rotation in a plane fixes its axis coordinate. -/
theorem shifted_rotation_own_kernel_deriv_eq_zero (R : ℝ) (i : Fin 3) (y : Space) :
    shiftedRotation R i (fun z => shiftedRotationKernel z i) y = 0 := by
  rw [shifted_rotation_kernel_deriv]
  have h₀ : (0 : Fin 3) + 1 = 1 := rfl
  have h₁ : (1 : Fin 3) + 1 = 2 := rfl
  have h₂ : (2 : Fin 3) + 1 = 0 := rfl
  have h₃ : (0 : Fin 3) + 2 = 2 := rfl
  have h₄ : (1 : Fin 3) + 2 = 0 := rfl
  have h₅ : (2 : Fin 3) + 2 = 1 := rfl
  fin_cases i <;>
    norm_num [shiftedRotationDirection, PiLp.sub_apply, PiLp.smul_apply,
      EuclideanSpace.basisFun_apply, h₀, h₁, h₂, h₃, h₄, h₅]

/-- Differentiating the projector coefficient itself produces no extra term
in the angular divergence. -/
theorem sum_shifted_rotation_projector_deriv_eq_zero (R : ℝ) (j : Fin 3) (y : Space) :
    ∑ i : Fin 3, shiftedRotation R i
      (fun z => shiftedRotationKernel z i * shiftedRotationKernel z j) y = 0 := by
  let coord : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) (j + 2)
  have hn : DifferentiableAt ℝ (fun z => shiftedRotationKernel z j) y :=
    coord.differentiableAt
  calc
    _ = ∑ i : Fin 3, shiftedRotationKernel y i *
        shiftedRotation R i (fun z => shiftedRotationKernel z j) y := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [shifted_rotation_kernel_mul R i i hn, shifted_rotation_own_kernel_deriv_eq_zero,
        zero_mul, zero_add]
    _ = 0 := sum_shifted_rotation_kernel_deriv_eq_zero R j y

/-- The squared length of a linear combination of the cyclic directions
is the Gram form of the redundant frame. -/
theorem norm_sq_sum_shifted_rotation_direction (y : Space) (a : Fin 3 → ℝ) :
    ‖∑ i : Fin 3, a i • shiftedRotationDirection y i‖ ^ 2 =
      ‖y‖ ^ 2 * (a ⬝ᵥ a) - (shiftedRotationKernel y ⬝ᵥ a) ^ 2 := by
  have h₀ : (0 : Fin 3) + 1 = 1 := rfl
  have h₁ : (1 : Fin 3) + 1 = 2 := rfl
  have h₂ : (2 : Fin 3) + 1 = 0 := rfl
  have h₃ : (0 : Fin 3) + 2 = 2 := rfl
  have h₄ : (1 : Fin 3) + 2 = 0 := rfl
  have h₅ : (2 : Fin 3) + 2 = 1 := rfl
  simp only [EuclideanSpace.real_norm_sq_eq, dotProduct, Fin.sum_univ_three,
    shiftedRotationDirection, shiftedRotationKernel]
  norm_num [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.basisFun_apply,
    h₀, h₁, h₂, h₃, h₄, h₅]
  ring

/-- The direction kernel on the unit sphere is exactly the line spanned by
the cyclic unit section. This includes every axis point. -/
theorem sum_shifted_rotation_direction_eq_zero_iff (y : UnitSphere) (a : Fin 3 → ℝ) :
    (∑ i : Fin 3, a i • shiftedRotationDirection (y : Space) i) = 0 ↔
      a = (shiftedRotationKernel (y : Space) ⬝ᵥ a) • shiftedRotationKernel (y : Space) := by
  let n := shiftedRotationKernel (y : Space)
  let c := n ⬝ᵥ a
  have hunit : n ⬝ᵥ n = 1 := by
    simpa only [n, dotProduct, pow_two] using sum_sq_shifted_rotation_kernel y
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hnorm : ‖∑ i : Fin 3, a i • shiftedRotationDirection (y : Space) i‖ ^ 2 =
      a ⬝ᵥ a - c ^ 2 := by
    rw [norm_sq_sum_shifted_rotation_direction, hy, one_pow, one_mul]
  constructor
  · intro h
    rw [h, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hnorm
    have ha : a ⬝ᵥ a = c ^ 2 := sub_eq_zero.mp hnorm.symm
    have hv : (a - c • n) ⬝ᵥ (a - c • n) = 0 := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul,
        smul_dotProduct, smul_dotProduct, dotProduct_smul, hunit, ha, dotProduct_comm a n]
      change c ^ 2 - c * c - (c * c - c * (c * 1)) = 0
      ring
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hv)
  · intro h
    change a = c • n at h
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
      n, shifted_rotation_direction_sum, smul_zero]

/-- The components of the unit kernel are smooth ambient coordinate
functions, including their restrictions at the poles. -/
theorem contDiff_shifted_rotation_kernel (i : Fin 3) :
    ContDiff ℝ ∞ (fun y : Space => shiftedRotationKernel y i) := by
  let coord : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) (i + 2)
  exact coord.contDiff

/-- With a positive margin on the perpendicular subspace, the completed
matrix can be removed from the gradient residual equation. -/
theorem completed_rotation_mulVec_eq_zero_iff (y : UnitSphere)
    (N : Matrix (Fin 4) (Fin 4) ℝ) (hS : N.IsSymm)
    (hN : N *ᵥ shiftedRotationGraphKernel (y : Space) = 0) (c : ℝ) (hc : c ≤ 1) (hc₀ : 0 < c)
    (hperp : ∀ w, shiftedRotationGraphKernel (y : Space) ⬝ᵥ w = 0 →
      c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (N *ᵥ w)) (r : Fin 4 → ℝ) :
    (N + shiftedRotationProjector (y : Space)) *ᵥ r = 0 ↔ r = 0 := by
  constructor
  · intro hr
    have hbound := le_completed_rotation_quadratic_form y N hS hN c hc hperp r
    rw [hr, dotProduct_zero] at hbound
    have hnonneg : 0 ≤ r ⬝ᵥ r :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg (r i)
    have hnonpos : r ⬝ᵥ r ≤ 0 :=
      le_of_not_gt fun hpos => (not_lt_of_ge hbound) (mul_pos hc₀ hpos)
    exact dotProduct_self_eq_zero.mp (le_antisymm hnonpos hnonneg)
  · intro hr
    rw [hr, Matrix.mulVec_zero]

/-- In physical coordinates, the axis entries must be divided by the
physical radius to give the same unit kernel as on the unit carrier. -/
theorem shifted_rotation_kernel_physical_coordinates {r : ℝ} (hr : r ≠ 0)
    (y : Space) (i : Fin 3) :
    shiftedRotationKernel (r • y) i / r = shiftedRotationKernel y i := by
  change (r * shiftedRotationKernel y i) / r = shiftedRotationKernel y i
  rw [mul_comm r, mul_div_cancel_right₀ _ hr]

/-- The uncorrected realization is pointwise singular at every sphere point
where the coordinate matrix represents the cyclic rotations. -/
theorem acoustic_outer_continuation_mass_rotation_not_injective
    (mode : FiniteGraphNormalization) (ε d α L κ : ℝ) (p : AcousticOuterFirstJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) (y : UnitSphere)
    (hX : X *ᵥ shiftedRotationKernel (y : Space) = 0) :
    ¬ Function.Injective (fun z => acousticOuterContinuationMass mode ε d α L κ p YB X *ᵥ z) := by
  intro hinj
  have hmass := (acoustic_outer_continuation_mass_rotation_kernel mode ε d α L κ p YB X y hX).1
  have hz : (Fin.cases 0 (Fin.cases 0 (shiftedRotationGraphKernel (y : Space))) :
      Fin 6 → ℝ) = 0 := hinj (hmass.trans (Matrix.mulVec_zero _).symm)
  have hn : shiftedRotationGraphKernel (y : Space) = 0 := by
    funext i
    exact congrFun hz i.succ.succ
  have hunit := shifted_rotation_graph_kernel_dot_self y
  rw [hn, dotProduct_zero] at hunit
  exact zero_ne_one hunit

/-- At the north axis the first rotation vanishes, and its diagonal entry
in the uncorrected six-component mass is zero. -/
theorem acoustic_outer_continuation_mass_north_rotation_diagonal
    (mode : FiniteGraphNormalization) (ε d α L κ R : ℝ) (p : AcousticOuterFirstJet)
    (YB : Fin 4 → ℝ) (chart : Space →ₗ[ℝ] (Fin 2 → ℝ)) (y : UnitSphere)
    (hy₀ : (y : Space) 0 = 0) (hy₁ : (y : Space) 1 = 0) (hy₂ : (y : Space) 2 = 1) :
    acousticOuterContinuationMass mode ε d α L κ p YB
      (shiftedRotationCoordinates R chart y) 3 3 = 0 := by
  have hk := (acoustic_outer_continuation_mass_rotation_kernel mode ε d α L κ p YB
    (shiftedRotationCoordinates R chart y) y (shifted_rotation_coordinates_mulVec_kernel R chart y)).1
  have hz : (Fin.cases 0 (Fin.cases 0 (shiftedRotationGraphKernel (y : Space))) :
      Fin 6 → ℝ) = Pi.single 3 1 := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · change (y : Space) 2 = 1
      exact hy₂
    · change (y : Space) 0 = 0
      exact hy₀
    · change (y : Space) 1 = 0
      exact hy₁
  change acousticOuterContinuationMass mode ε d α L κ p YB (shiftedRotationCoordinates R chart y) *ᵥ
    Fin.cases 0 (Fin.cases 0 (shiftedRotationGraphKernel (y : Space))) = 0 at hk
  rw [hz, Matrix.mulVec_single_one] at hk
  exact congrFun hk 3

end NLW
