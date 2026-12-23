module

public import NLW.Acoustic.ShiftedSignedNormalization
public import NLW.Acoustic.ShiftedRotationKernel
public import NLW.Acoustic.ShiftedHigherNormalLimits
public import NLW.Acoustic.ShiftedCompletedMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Physically signed continuation in the three rotations

The physical rotations span a two-dimensional tangent plane. The principal
tensor is pulled back to all three rotation coordinates, then completed in
the cyclic kernel direction before forming the symmetric system.
-/

public section

open scoped BigOperators Matrix Topology NNReal
open Filter Set

namespace NLW

/-- The actual cyclic rotation coordinates have orthonormal tangent rows. -/
theorem acoustic_outer_rotation_coordinates_row_gram {y : UnitSphere}
    {e : OrthonormalBasis (Fin 3) ℝ Space} (he : e 0 = (y : Space)) :
    let X := acousticOuterRotationCoordinates (y : Space) e
    X * Xᵀ = 1 := by
  intro X
  ext i j
  have h := congrArg (fun v : Space => inner ℝ v (e j.succ))
    (acoustic_outer_rotation_coordinates_eq he 1 i)
  simp only [inv_one, one_smul, sum_inner, real_inner_smul_left] at h
  change (∑ k : Fin 3, X i k * X j k) = inner ℝ (e i.succ) (e j.succ) at h
  rw [e.inner_eq_ite] at h
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.succ_inj] using h

/-- The orthonormal coordinates still kill the cyclic kernel. -/
theorem acoustic_outer_rotation_coordinates_kernel (y : Space)
    (e : OrthonormalBasis (Fin 3) ℝ Space) :
    acousticOuterRotationCoordinates y e *ᵥ shiftedRotationKernel y = 0 := by
  let L : Space →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v i => inner ℝ v (e i.succ)
      map_add' := fun u v => funext fun i => inner_add_left _ _ _
      map_smul' := fun c v => funext fun i => real_inner_smul_left _ _ _ }
  have h := shifted_rotation_coordinates_mulVec_kernel 1 L y
  simpa only [shiftedRotationCoordinates, inv_one, one_smul, L, LinearMap.coe_mk,
    AddHom.coe_mk, acousticOuterRotationCoordinates, acousticOuterRotationVector,
    shiftedRotationDirection] using h

/-- Including the physical clock scaling preserves the kernel of the pullback frame. -/
theorem acoustic_outer_signed_frame_rotation_kernel (mode : FiniteGraphNormalization)
    (ε d : ℝ) (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) (y : Space)
    (hX : X *ᵥ shiftedRotationKernel y = 0) :
    acousticOuterSignedFrame mode ε d YB X *ᵥ
      Fin.cases 0 (shiftedRotationGraphKernel y) = 0 := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [Fin.cases_zero, mul_zero, zero_add, Pi.zero_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [acousticOuterSignedFrame, acousticOuterSectionFrame]
  · rw [Fin.sum_univ_succ]
    simp only [shiftedRotationGraphKernel, Fin.cases_zero, mul_zero, zero_add, Fin.cases_succ,
      acousticOuterSignedFrame, acousticOuterSectionFrame, Matrix.of_apply]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cases_zero, Pi.smul_apply, smul_eq_mul, finiteGraphE0, Fin.succ_ne_zero,
        ite_false, mul_zero, zero_mul, Finset.sum_const_zero]
    · simpa only [Fin.cases_succ, Matrix.mulVec, dotProduct, Pi.zero_apply] using congrFun hX i

/-- The signed spatial coefficient is symmetric, including the clock row. -/
theorem acoustic_outer_signed_principal_isSymm
    (mode : FiniteGraphNormalization) (ε d α L κ : ℝ) (p : AcousticOuterFirstJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) :
    (acousticOuterSignedPrincipal mode ε d α L κ p YB X).2.2.IsSymm := by
  apply acoustic_outer_graph_spatial_isSymm
  unfold acousticOuterSignedTensor
  exact (acoustic_outer_section_tensor_isSymm
    (acoustic_outer_physical_tensor_isSymm α L κ p) _).smul _

/-- The signed transport and spatial tensor have zero cyclic kernel component
for every graph shear and physical first jet. -/
theorem acoustic_outer_signed_principal_rotation_kernel (mode : FiniteGraphNormalization)
    (ε d α L κ : ℝ) (p : AcousticOuterFirstJet) (YB : Fin 4 → ℝ)
    (X : Matrix (Fin 2) (Fin 3) ℝ) (y : Space) (hX : X *ᵥ shiftedRotationKernel y = 0) :
    let P := acousticOuterSignedPrincipal mode ε d α L κ p YB X
    P.2.2 *ᵥ shiftedRotationGraphKernel y = 0 ∧
      shiftedRotationGraphKernel y ⬝ᵥ P.2.1 = 0 := by
  dsimp only
  let C := acousticOuterSignedTensor mode ε d α L κ p YB X
  let b := mode.b ε d
  let n := shiftedRotationGraphKernel y
  have hk : C *ᵥ Fin.cases 0 n = 0 := by
    dsimp only [C, n]
    rw [acousticOuterSignedTensor, Matrix.smul_mulVec, acousticOuterSectionTensor,
      ← Matrix.mulVec_mulVec, acoustic_outer_signed_frame_rotation_kernel mode ε d YB X y hX,
      Matrix.mulVec_zero, smul_zero]
  have hC (k : Fin 5) : ∑ j : Fin 4, C k j.succ * n j = 0 := by
    simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
      mul_zero, zero_add, Pi.zero_apply] using congrFun hk k
  have hS : C.IsSymm := by
    unfold C acousticOuterSignedTensor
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
  · rw [dotProduct_comm]
    change (∑ j, b * (C 0 j.succ + C j.succ 0) * n j) = 0
    calc
      _ = (b * 2) * (∑ j, C 0 j.succ * n j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [hS.apply j.succ 0]; ring
      _ = 0 := by rw [hC, mul_zero]

/-- The physical rotation generators use radius `J / ε`. The angular
derivative slots of the scaled residual use radius `J`, so the signed
pullback uses the orthonormal rotation coefficients multiplied by `ε⁻¹`. -/
@[expose] noncomputable def acousticOuterPhysicalSignedPrincipal
    (mode : FiniteGraphNormalization) (ε d α L κ : ℝ) (p : AcousticOuterFirstJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) :
    ℝ × (Fin 4 → ℝ) × Matrix (Fin 4) (Fin 4) ℝ :=
  acousticOuterSignedPrincipal mode ε d α L κ p YB (ε⁻¹ • X)

/-- The principal spatial coefficient with the true cyclic projector
inserted before symmetrization. The velocity and transport coefficients are
those of the signed residual. -/
@[expose] noncomputable def acousticOuterCompletedPrincipal
    (mode : FiniteGraphNormalization) (ε d α L κ : ℝ) (p : AcousticOuterFirstJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) (y : UnitSphere) :
    ℝ × (Fin 4 → ℝ) × Matrix (Fin 4) (Fin 4) ℝ :=
  let (A, T, M) := acousticOuterPhysicalSignedPrincipal mode ε d α L κ p YB X
  (A, T, finiteGraphComplete (shiftedRotationKernel (y : Space)) M)

/-- The mass on all six unknowns in the actual three-rotation system. -/
@[expose] noncomputable def acousticOuterCompletedMass
    (mode : FiniteGraphNormalization) (ε d α L κ : ℝ) (p : AcousticOuterFirstJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) (y : UnitSphere) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  let (A, T, M) := acousticOuterCompletedPrincipal mode ε d α L κ p YB X y
  finiteGraphOverlapMass mode ε d A T M

/-- Fluxes along the graph clock and the three actual rotations. -/
@[expose] noncomputable def acousticOuterCompletedFlux
    (mode : FiniteGraphNormalization) (ε d α L κ : ℝ) (p : AcousticOuterFirstJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) (y : UnitSphere) (k : Fin 4) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  let (A, T, M) := acousticOuterCompletedPrincipal mode ε d α L κ p YB X y
  finiteGraphOverlapFlux mode ε d A T M k

/-- The completed lower matrix transports the signed scalar lower terms and
uses the completed gradient multiplier on the product-rule source. -/
@[expose] noncomputable def acousticOuterCompletedLowerMatrix
    (mode : FiniteGraphNormalization) (ε d α L κ : ℝ) (p : AcousticOuterFirstJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) (y : UnitSphere)
    (Yb : Fin 4 → ℝ) (Q : ℝ × (Fin 4 → ℝ) × ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let (A, T, M) := acousticOuterCompletedPrincipal mode ε d α L κ p YB X y
  let b := mode.b ε d
  let η := mode.eta ε
  finiteGraphLowerMatrix ε η A b Q.1 Q.2.2 Q.2.1 Yb
    (finiteGraphModifiedMatrix ε η A b T M)

/-- The shifted trial forcing enters the velocity row of the completed
system with the physical signed differential scale. -/
@[expose] noncomputable def acousticOuterCompletedTrialForcing
    (mode : FiniteGraphNormalization) (ε d α L κ : ℝ) (p : AcousticOuterFirstJet)
    (F : ℝ) : Fin 6 → ℝ :=
  Fin.cases 0 (Fin.cases (acousticOuterSignedTrialSource mode ε d α L κ p F) fun _ => 0)

/-- The two independent clock generators and the three rotations have the
same combined flux action as the four graph derivations. -/
theorem acoustic_outer_completed_generator_flux_mulVec
    (mode : FiniteGraphNormalization) (ε d α L κ : ℝ) (p : AcousticOuterFirstJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) (y : UnitSphere)
    (Ω : Fin 2 → ℝ) (W : Fin 2 ⊕ Fin 3 → Fin 6 → ℝ) :
    let P := acousticOuterPhysicalSignedPrincipal mode ε d α L κ p YB X
    (∑ k, finiteGraphCompletedGeneratorFlux mode ε d P.1 P.2.1 P.2.2
        (shiftedRotationKernel (y : Space)) Ω k *ᵥ W k) =
      ∑ k, acousticOuterCompletedFlux mode ε d α L κ p YB X y k *ᵥ
        Fin.cases (Ω 0 • W (.inl 0) + Ω 1 • W (.inl 1)) (fun j => W (.inr j)) k := by
  intro P
  exact finite_graph_completed_generator_flux_mulVec mode ε d P.1 P.2.1 P.2.2
    (shiftedRotationKernel (y : Space)) Ω W

/-- The completed physical mass and fluxes are symmetric. -/
theorem acoustic_outer_completed_symmetry
    (mode : FiniteGraphNormalization) (ε d α L κ : ℝ) (p : AcousticOuterFirstJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) (y : UnitSphere) :
    (acousticOuterCompletedMass mode ε d α L κ p YB X y).IsSymm ∧
      ∀ k, (acousticOuterCompletedFlux mode ε d α L κ p YB X y k).IsSymm := by
  exact finite_graph_completed_symmetrizer_isSymm mode ε d _ _
    (acoustic_outer_signed_principal_isSymm mode ε d α L κ p YB (ε⁻¹ • X)) _

/-- On compatible potential jets, the completed symmetric system is
equivalent to the signed scalar equation. The rotation representation is
required on restrictions of fields, so it also applies to the ordered
derivatives of the potential. -/
theorem acoustic_outer_completed_system_iff
    {R : Type*} [CommRing R] [Algebra ℝ R]
    (ev : R →ₐ[ℝ] ℝ) (Dₜ : Derivation ℝ R R) (Y : Fin 4 → Derivation ℝ R R)
    (mode : FiniteGraphNormalization) {ε d : ℝ} (hε : ε ≠ 0) (hd : d ≠ 0)
    (α L κ : ℝ) (p : AcousticOuterFirstJet) (YB : Fin 4 → ℝ)
    (X : Matrix (Fin 2) (Fin 3) ℝ) (y : UnitSphere) (J : ℝ)
    (restrict : R → Space → ℝ)
    (hrot : ∀ i : Fin 3, ∀ g : R, ev (Y i.succ g) = shiftedRotation (J / ε) i (restrict g) y)
    (b u h : R) (hb : ev b = mode.b ε d) (ht : Dₜ h = b * u)
    (htY : ∀ i, Function.Commute (Dₜ : R → R) (Y i : R → R))
    (hY : ∀ i, Function.Commute (Y i : R → R) (Y 0 : R → R))
    (Q : ℝ × (Fin 4 → ℝ) × ℝ) (f : ℝ) :
    let P := acousticOuterPhysicalSignedPrincipal mode ε d α L κ p YB X
    let v := u + mode.eta ε • Y 0 h
    let q := fun i => finiteGraphWeight ε i • Y i h
    let U := fun g : R → ℝ => Fin.cases (g h) (Fin.cases (g v) (fun i => g (q i)))
    (acousticOuterCompletedMass mode ε d α L κ p YB X y *ᵥ U (ev ∘ Dₜ) +
      (∑ k, acousticOuterCompletedFlux mode ε d α L κ p YB X y k *ᵥ U (ev ∘ Y k)) =
      acousticOuterCompletedLowerMatrix mode ε d α L κ p YB X y (fun i => ev (Y i b)) Q
        *ᵥ U ev + Fin.cases 0 (Fin.cases f fun _ => 0)) ↔
    P.1 * ev (Dₜ u) + P.2.1 ⬝ᵥ (fun i => ev (Y i u)) -
      ev b * finiteGraphContract P.2.2 (Matrix.of fun i j => ev (Y i (Y j h))) +
      Q.1 * ev u + Q.2.1 ⬝ᵥ (fun i => ev (Y i h)) + Q.2.2 * ev h = f := by
  intro P v q U
  have hn (j : Fin 3) :
      ∑ i : Fin 3, shiftedRotationKernel (y : Space) i * ev (Y i.succ (Y j.succ h)) = 0 := by
    simp only [hrot, sum_shifted_rotation_eq_zero]
  let lhs := P.1 * ev (Dₜ u) + P.2.1 ⬝ᵥ (fun i => ev (Y i u)) -
    ev b * finiteGraphContract P.2.2 (Matrix.of fun i j => ev (Y i (Y j h))) +
    Q.1 * ev u + Q.2.1 ⬝ᵥ (fun i => ev (Y i h)) + Q.2.2 * ev h
  have system (g : ℝ) (hg : lhs = g) :
      acousticOuterCompletedMass mode ε d α L κ p YB X y *ᵥ U (ev ∘ Dₜ) +
        (∑ k, acousticOuterCompletedFlux mode ε d α L κ p YB X y k *ᵥ U (ev ∘ Y k)) =
        acousticOuterCompletedLowerMatrix mode ε d α L κ p YB X y (fun i => ev (Y i b)) Q
          *ᵥ U ev + Fin.cases 0 (Fin.cases g fun _ => 0) :=
    finite_graph_completed_matrix_system_at ev Dₜ Y mode hε hd b u h hb ht htY hY
      P.1 Q.1 Q.2.2 g P.2.1 Q.2.1 P.2.2 _ hn hg
  refine ⟨fun hsys => ?_, system f⟩
  have hrows := congrFun ((system lhs rfl).symm.trans hsys) (1 : Fin 6)
  exact add_left_cancel hrows

/-- The lower matrix from exact comparison subtraction and conjugation
by the physical shift. Both angular slots use the same physical radius
conversion as the principal tensor. -/
@[expose] noncomputable def acousticOuterCompletedSecantLower
    (mode : FiniteGraphNormalization) (ε d α L κ δ γ : ℝ)
    (p pv : AcousticOuterFirstJet) (Hv : AcousticOuterSecondJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) (y : UnitSphere)
    (Yb : Fin 4 → ℝ) (bt : ℝ) (Γ : Fin 4 → Fin 4 → Fin 5 → ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  acousticOuterCompletedLowerMatrix mode ε d α L κ p YB X y Yb
    (acousticOuterSignedSecantLower mode ε d α L κ δ γ p pv Hv YB Yb bt (ε⁻¹ • X) Γ)

/-- The completed matrix system with comparison forcing is precisely the
conjugated signed scalar secant equation on compatible potential jets. -/
theorem acoustic_outer_completed_secant_system_iff
    {R : Type*} [CommRing R] [Algebra ℝ R]
    (ev : R →ₐ[ℝ] ℝ) (Dₜ : Derivation ℝ R R) (Y : Fin 4 → Derivation ℝ R R)
    (mode : FiniteGraphNormalization) {ε d : ℝ} (hε : ε ≠ 0) (hd : d ≠ 0)
    (α L κ δ γ : ℝ) (p pv : AcousticOuterFirstJet) (Hv : AcousticOuterSecondJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) (y : UnitSphere) (J : ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 5 → ℝ) (restrict : R → Space → ℝ)
    (hrot : ∀ i : Fin 3, ∀ g : R, ev (Y i.succ g) = shiftedRotation (J / ε) i (restrict g) y)
    (b u h : R) (hb : ev b = mode.b ε d) (ht : Dₜ h = b * u)
    (htY : ∀ i, Function.Commute (Dₜ : R → R) (Y i : R → R))
    (hY : ∀ i, Function.Commute (Y i : R → R) (Y 0 : R → R)) :
    let W : Fin 5 → Derivation ℝ R R := Fin.cases Dₜ Y
    let C := acousticOuterSignedTensor mode ε d α L κ p YB (ε⁻¹ • X)
    let D := acousticOuterSignedSecantFirst mode ε d α L κ δ p pv Hv YB (ε⁻¹ • X) Γ
    let Fv := acousticOuterResidual α L κ δ pv Hv
    let v := u + mode.eta ε • Y 0 h
    let q := fun i => finiteGraphWeight ε i • Y i h
    let U := fun g : R → ℝ => Fin.cases (g h) (Fin.cases (g v) (fun i => g (q i)))
    (acousticOuterCompletedMass mode ε d α L κ p YB X y *ᵥ U (ev ∘ Dₜ) +
      (∑ k, acousticOuterCompletedFlux mode ε d α L κ p YB X y k *ᵥ U (ev ∘ Y k)) =
      acousticOuterCompletedSecantLower mode ε d α L κ δ γ p pv Hv YB X y
        (fun i => ev (Y i b)) (ev (Dₜ b)) Γ *ᵥ U ev +
          acousticOuterSignedComparisonForcing mode ε d Fv) ↔
    (∑ i, ∑ j, C i j * ev (W i (W j h))) +
      (∑ i, (D i - (ε * γ) * (C i 1 + C 1 i)) * ev (W i h)) +
      (0 - (ε * γ) * D 1 + (ε * γ) ^ 2 * C 1 1) * ev h =
        acousticOuterSignedComparisonSource mode ε d Fv := by
  intro W C D Fv v q U
  let Q := acousticOuterSignedSecantLower mode ε d α L κ δ γ p pv Hv YB
    (fun i => ev (Y i b)) (ev (Dₜ b)) (ε⁻¹ • X) Γ
  have hs := acoustic_outer_graph_scalar_eq ev Dₜ Y b u h
    (hb.trans_ne (finite_graph_normalization_b_ne_zero mode hε hd)) ht htY C D 0 (ε * γ)
  dsimp only at hs
  rw [hb] at hs
  rw [hs]
  have hm := acoustic_outer_completed_system_iff ev Dₜ Y mode hε hd α L κ p YB X y J restrict hrot
    b u h hb ht htY hY Q (acousticOuterSignedComparisonSource mode ε d Fv)
  dsimp only at hm
  rw [hb] at hm
  exact hm

/-- Before conjugation, the signed secant equation with the comparison forcing is equivalent to
vanishing of the actual residual. The frame includes the conversion from each physical graph
rotation. -/
theorem acoustic_outer_physical_secant_residual_iff
    (mode : FiniteGraphNormalization) {ε d : ℝ} (hε : ε ≠ 0) (hd : d ≠ 0)
    (α L κ δ : ℝ) (p pv : AcousticOuterFirstJet) (Hv : AcousticOuterSecondJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) (J : Matrix (Fin 5) (Fin 5) ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 5 → ℝ) (v : Fin 5 → ℝ)
    (hN : ∀ s ∈ Icc (0 : ℝ) 1,
      acousticOuterNumerator α L κ (AffineMap.lineMap pv p s) ≠ 0)
    (hw : ∀ s ∈ Icc (0 : ℝ) 1, acousticOuterSlope α (AffineMap.lineMap pv p s) ≠ 0) :
    let S := acousticOuterSignedFrame mode ε d YB (ε⁻¹ • X)
    let K := S * J * Sᵀ + Matrix.of fun i j => Γ i j ⬝ᵥ v
    let w := S *ᵥ v
    let C := acousticOuterSignedTensor mode ε d α L κ p YB (ε⁻¹ • X)
    let D := acousticOuterSignedSecantFirst mode ε d α L κ δ p pv Hv YB (ε⁻¹ • X) Γ
    p - pv = mode.potentialVariationScale ε • ((2 * w 0, w 1, w 2, w 3) : AcousticOuterFirstJet) →
    K.IsSymm →
    ((∑ i, ∑ j, C i j * J i j) + D ⬝ᵥ v =
      acousticOuterSignedComparisonSource mode ε d (acousticOuterResidual α L κ δ pv Hv) ↔
    acousticOuterResidual α L κ δ p (Hv + mode.potentialVariationScale ε •
      ![2 * K 0 0, 2 * K 1 0, K 1 1, K 0 2, K 0 3, K 1 2, K 1 3, K 2 2, K 2 3, K 3 3]) = 0) := by
  intro S K w C D hp hs
  have h := acoustic_outer_signed_secant_section_eq mode hε d α L κ δ p pv Hv YB
    (ε⁻¹ • X) J Γ v hN hw hp hs
  change _ = Matrix.trace (C * Jᵀ) + D ⬝ᵥ v at h
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply] at h
  rw [← h]
  exact acoustic_outer_signed_comparison_eq_iff mode hε hd _ _

/-- At the flat physical jet both normalizations give a strictly positive
velocity mass, with the signed physical clock transport. -/
theorem acoustic_outer_completed_principal_flat
    (mode : FiniteGraphNormalization) {ε d : ℝ} (hε : ε ≠ 0) (hd : d ≠ 0)
    (α L : ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) (y : UnitSphere) :
    let P := acousticOuterCompletedPrincipal mode ε d α L 0 (1, 0, 0, 0) 0 X y
    P.1 = (match mode with | .transition => (ε ^ 2)⁻¹ | .outgoing => 1) ∧
      P.2.1 = fun i => (1 + 2 * α) * (d / ε) * finiteGraphE0 i :=
  acoustic_outer_signed_principal_flat_eq mode hε hd α L (ε⁻¹ • X)

/-- The physical tensor at zero scaling is exactly the model tensor. -/
theorem acoustic_outer_physical_tensor_model (L κ : ℝ) (p : AcousticOuterFirstJet)
    (hp : p.1 ≠ 0) :
    acousticOuterPhysicalTensor 0 L κ p =
      !![2 * (κ - 1 / p.1), 1, 0, 0;
         1, 0, 0, 0;
         0, 0, 1 / 2, 0;
         0, 0, 0, 1 / 2] := by
  have h (K : AcousticOuterSecondJet) :
      acousticOuterPrincipal 0 L κ p K = K 1 + (κ - 1 / p.1) * K 0 +
        (K 7 + K 9) / 2 := by
    rw [acousticOuterPrincipal, acousticOuterResidual, acousticOuterResidual,
      ScaledAcousticJet.scaledRhs_zero _ _ _ _ hp,
      ScaledAcousticJet.scaledRhs_zero _ _ _ _ hp]
    simp only [ScaledAcousticJet.modelRhs, acousticOuterJet, ScaledAcousticJet.lapG, Pi.zero_apply]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [acousticOuterPhysicalTensor, acousticOuterSecondSlot, h, Pi.single_apply]

/-- The decomposition of the signed tensor into the graph pullback of the
model tensor and of the finite-scaling correction, in the same frame. -/
theorem acoustic_outer_signed_tensor_decomposition
    (mode : FiniteGraphNormalization) (ε d α L κ : ℝ) (p : AcousticOuterFirstJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) :
    acousticOuterSignedTensor mode ε d α L κ p YB X =
      acousticOuterSignedTensor mode ε d 0 L κ p YB X +
        mode.signedResidualScale ε d • acousticOuterSectionTensor
          (acousticOuterPhysicalTensor α L κ p - acousticOuterPhysicalTensor 0 L κ p)
          (acousticOuterSignedFrame mode ε d YB X) := by
  simp only [acousticOuterSignedTensor, acousticOuterSectionTensor, Matrix.mul_sub,
    Matrix.sub_mul, smul_sub, add_sub_cancel]

/-- The exact correction to the normalized velocity, transport and spatial
coefficients is obtained by applying the graph principal map to the
signed pullback of the finite-scaling tensor difference. -/
theorem acoustic_outer_physical_signed_principal_decomposition
    (mode : FiniteGraphNormalization) (ε d α L κ : ℝ) (p : AcousticOuterFirstJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) :
    let P := acousticOuterPhysicalSignedPrincipal mode ε d α L κ p YB X
    let P₀ := acousticOuterPhysicalSignedPrincipal mode ε d 0 L κ p YB X
    let Q := acousticOuterGraphPrincipal (mode.b ε d)
      (mode.signedResidualScale ε d • acousticOuterSectionTensor
        (acousticOuterPhysicalTensor α L κ p - acousticOuterPhysicalTensor 0 L κ p)
        (acousticOuterSignedFrame mode ε d YB (ε⁻¹ • X)))
    P.1 = P₀.1 + Q.1 ∧ P.2.1 = P₀.2.1 + Q.2.1 ∧ P.2.2 = P₀.2.2 + Q.2.2 := by
  dsimp only [acousticOuterPhysicalSignedPrincipal, acousticOuterSignedPrincipal]
  rw [acoustic_outer_signed_tensor_decomposition]
  refine ⟨?_, funext fun i => ?_, Matrix.ext fun i j => ?_⟩
  all_goals simp only [acousticOuterGraphPrincipal, Matrix.add_apply, Matrix.of_apply,
    Pi.add_apply, mul_add, neg_add, add_div]
  ring

/-- The two orthonormal components of the section-height angular gradient. -/
@[expose] noncomputable def acousticOuterTangentHeight
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) : Fin 2 → ℝ :=
  X *ᵥ fun j => YB j.succ

private theorem acoustic_outer_model_section_tensor_apply (L κ : ℝ) (p : AcousticOuterFirstJet)
    (hp : p.1 ≠ 0) (S : Matrix (Fin 4) (Fin 5) ℝ) (i j : Fin 5) :
    acousticOuterSectionTensor (acousticOuterPhysicalTensor 0 L κ p) S i j =
      2 * (κ - 1 / p.1) * S 0 i * S 0 j + S 0 i * S 1 j + S 1 i * S 0 j +
        (S 2 i * S 2 j + S 3 i * S 3 j) / 2 := by
  rw [acoustic_outer_physical_tensor_model L κ p hp, acousticOuterSectionTensor]
  norm_num [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  ring

/-- In the zero-scaling model the velocity mass is the negative graph tilt,
with the extra transition factor. Transport is the physical clock plus
the height-gradient correction, and the spatial block is the tangent Gram
matrix with a zero clock row and column. -/
theorem acoustic_outer_signed_principal_model
    (mode : FiniteGraphNormalization) {ε d : ℝ} (hε : ε ≠ 0) (hd : d ≠ 0)
    (L κ : ℝ) (p : AcousticOuterFirstJet) (hp : p.1 ≠ 0)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) :
    let P := acousticOuterPhysicalSignedPrincipal mode ε d 0 L κ p YB X
    let g := acousticOuterTangentHeight YB X
    let E := κ - 1 / p.1 - YB 0 / ε + (g 0 ^ 2 + g 1 ^ 2) / (4 * ε ^ 2)
    P.1 = (match mode with | .transition => -E / ε ^ 2 | .outgoing => -E) ∧
    P.2.1 = Fin.cases (d / ε) (fun j => -(d * (Xᵀ *ᵥ g) j) / (2 * ε ^ 2)) ∧
    P.2.2 = Matrix.of (Fin.cases 0 (fun i => Fin.cases 0 ((Xᵀ * X) i))) := by
  intro P g E
  let β := mode.heightRate ε d
  let S := acousticOuterSignedFrame mode ε d YB (ε⁻¹ • X)
  let C := acousticOuterSectionTensor (acousticOuterPhysicalTensor 0 L κ p) S
  let σ := mode.signedResidualScale ε d
  let b := mode.b ε d
  have hC (i j : Fin 5) : C i j =
      2 * (κ - 1 / p.1) * S 0 i * S 0 j + S 0 i * S 1 j + S 1 i * S 0 j +
        (S 2 i * S 2 j + S 3 i * S 3 j) / 2 :=
    acoustic_outer_model_section_tensor_apply L κ p hp S i j
  have h00 : S 0 0 = β⁻¹ := rfl
  have h10 : S 1 0 = -(ε⁻¹ * YB 0) / β := by
    change -((ε⁻¹ • finiteGraphE0) ⬝ᵥ YB) / β = _
    simp [dotProduct, finiteGraphE0]
  have hang (i : Fin 2) : S i.succ.succ 0 = -(ε⁻¹ * g i) / β := by
    change -((Fin.cases 0 ((ε⁻¹ • X) i) : Fin 4 → ℝ) ⬝ᵥ YB) / β = _
    simp only [dotProduct, Fin.sum_univ_succ (n := 3), Fin.cases_zero, Fin.cases_succ,
      zero_mul, zero_add, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rfl
  have h0s (j : Fin 4) : S 0 j.succ = 0 := rfl
  have h01 : S 0 1 = 0 := h0s 0
  have h11 : S 1 1 = ε⁻¹ := by
    change ε⁻¹ * finiteGraphE0 0 = _
    simp [finiteGraphE0]
  have h1s (j : Fin 3) : S 1 j.succ.succ = 0 := by
    change ε⁻¹ * finiteGraphE0 j.succ = 0
    simp [finiteGraphE0]
  have hs1 (i : Fin 2) : S i.succ.succ 1 = 0 := rfl
  have hss (i : Fin 2) (j : Fin 3) : S i.succ.succ j.succ.succ = ε⁻¹ * X i j := rfl
  have h20 := hang 0
  have h30 := hang 1
  change S 2 0 = _ at h20
  change S 3 0 = _ at h30
  have h21 := hs1 0
  have h31 := hs1 1
  change S 2 1 = 0 at h21
  change S 3 1 = 0 at h31
  have h2s (j : Fin 3) : S 2 j.succ.succ = ε⁻¹ * X 0 j := hss 0 j
  have h3s (j : Fin 3) : S 3 j.succ.succ = ε⁻¹ * X 1 j := hss 1 j
  refine ⟨?_, ?_, ?_⟩
  · change b * (σ * C 0 0) = _
    rw [hC, h00, h10, h20, h30]
    cases mode <;> simp only [b, σ, β, E, FiniteGraphNormalization.b,
      FiniteGraphNormalization.signedResidualScale, FiniteGraphNormalization.heightRate] <;>
      field_simp [hε, hd] <;> ring
  · funext i
    change b * (σ * C 0 i.succ + σ * C i.succ 0) = _
    refine Fin.cases ?_ (fun j => ?_) i
    · change b * (σ * C 0 1 + σ * C 1 0) = d / ε
      rw [hC, hC, h00, h01, h10, h11, h20, h30, h21, h31]
      cases mode <;> simp only [b, σ, β, FiniteGraphNormalization.b,
        FiniteGraphNormalization.signedResidualScale, FiniteGraphNormalization.heightRate] <;>
        field_simp [hε, hd] <;> ring
    · simp only [Fin.cases_succ]
      rw [hC, hC, h00, h0s, h10, h1s, h20, h30, h2s, h3s]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two]
      cases mode <;> simp only [b, σ, β, FiniteGraphNormalization.b,
        FiniteGraphNormalization.signedResidualScale, FiniteGraphNormalization.heightRate] <;>
        field_simp [hε, hd] <;> ring
  · ext i j
    change -(σ * C i.succ j.succ) / b = _
    refine Fin.cases (Fin.cases ?_ (fun j => ?_) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i
    · change -(σ * C 1 1) / b = 0
      rw [hC, h01, h21, h31]
      ring
    · change -(σ * C 1 j.succ.succ) / b = 0
      rw [hC, h01, h21, h31, h0s]
      ring
    · change -(σ * C i.succ.succ 1) / b = 0
      rw [hC, h01, h21, h31, h0s]
      ring
    · change -(σ * C i.succ.succ j.succ.succ) / b = (Xᵀ * X) i j
      rw [hC, h0s, h0s, h2s, h2s, h3s, h3s, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.transpose_apply]
      cases mode <;> simp only [b, σ, FiniteGraphNormalization.b,
        FiniteGraphNormalization.signedResidualScale] <;> field_simp [hε, hd] <;> ring

/-- Conjugation to the clock and physical tangent rows gives exactly the
model transport and the two-dimensional spatial identity. -/
theorem acoustic_outer_tangent_principal_model
    (mode : FiniteGraphNormalization) {ε d : ℝ} (hε : ε ≠ 0) (hd : d ≠ 0)
    (L κ : ℝ) (p : AcousticOuterFirstJet) (hp : p.1 ≠ 0) (YB : Fin 4 → ℝ)
    (y : UnitSphere) (e : OrthonormalBasis (Fin 3) ℝ Space) (he : e 0 = (y : Space)) :
    let X := acousticOuterRotationCoordinates (y : Space) e
    let B := finiteGraphCompletedFrame X (shiftedRotationKernel (y : Space))
    let P := acousticOuterPhysicalSignedPrincipal mode ε d 0 L κ p YB X
    let g := acousticOuterTangentHeight YB X
    (∀ i : Fin 3, (B *ᵥ P.2.1) i.castSucc =
      Fin.cases (d / ε) (fun j => -(d * g j) / (2 * ε ^ 2)) i) ∧
    (∀ i j : Fin 3, (B * P.2.2 * Bᵀ) i.castSucc j.castSucc =
      if i = j ∧ i ≠ 0 then 1 else 0) := by
  intro X B P g
  let n := shiftedRotationKernel (y : Space)
  let t : Fin 3 → ℝ := Fin.cases (d / ε) (fun j => -(d * g j) / (2 * ε ^ 2))
  let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j =>
    if i = j ∧ i ≠ 0 then 1 else 0
  have ht : P.2.1 = Fin.cases (d / ε) (fun j => -(d * (Xᵀ *ᵥ g) j) / (2 * ε ^ 2)) :=
    (acoustic_outer_signed_principal_model mode hε hd L κ p hp YB X).2.1
  have hM : P.2.2 = Matrix.of (Fin.cases 0 (fun i => Fin.cases 0 ((Xᵀ * X) i))) :=
    (acoustic_outer_signed_principal_model mode hε hd L κ p hp YB X).2.2
  have hn : n ⬝ᵥ n = 1 := by
    simpa only [dotProduct, ← pow_two] using sum_sq_shifted_rotation_kernel y
  have hXn : X *ᵥ n = 0 := acoustic_outer_rotation_coordinates_kernel _ _
  have hBB : B * Bᵀ = 1 := mul_eq_one_comm.mp (finite_graph_completed_frame_gram X n
    (finite_graph_tangent_gram_add_kernel X n (acoustic_outer_rotation_coordinates_row_gram he)
      hn hXn))
  have b₀ (i : Fin 4) : B 0 i = finiteGraphE0 i := rfl
  have b₁ (i : Fin 4) : B 1 i = Fin.cases 0 (X 0) i := rfl
  have b₂ (i : Fin 4) : B 2 i = Fin.cases 0 (X 1) i := rfl
  have t₀ : Fin.lastCases 0 t (0 : Fin 4) = d / ε := rfl
  have t₁ : Fin.lastCases 0 t (1 : Fin 4) = -(d * g 0) / (2 * ε ^ 2) := rfl
  have t₂ : Fin.lastCases 0 t (2 : Fin 4) = -(d * g 1) / (2 * ε ^ 2) := rfl
  have t₃ : Fin.lastCases (motive := fun _ => ℝ) 0 t (3 : Fin 4) = 0 := rfl
  have ht' : P.2.1 = finiteGraphTangentTransport X n t := by
    rw [ht]
    funext i
    change Fin.cases (d / ε) (fun j => -(d * (Xᵀ *ᵥ g) j) / (2 * ε ^ 2)) i =
      (Bᵀ *ᵥ Fin.lastCases 0 t) i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp only [Matrix.transpose_apply, b₀, b₁, b₂, t₀, t₁, t₂, t₃, mul_zero, add_zero]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [finiteGraphE0]
    · simp only [finiteGraphE0, Fin.cases_succ, Fin.succ_ne_zero, ite_false, zero_mul,
        zero_add, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply]
      ring
  let D : Matrix (Fin 4) (Fin 4) ℝ := finiteGraphTangentExtension C 0
  have hD : D = !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hM' : P.2.2 = finiteGraphTangentPullback X n C := by
    rw [hM]
    ext i j
    change _ = (Bᵀ * D * B) i j
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_four]
    have hDB (k j : Fin 4) : (D * B) k j =
        ![(0 : ℝ), B 1 j, B 2 j, 0] k := by
      fin_cases k <;> norm_num [hD, Matrix.mul_apply, Fin.sum_univ_four]
    simp only [hDB, Matrix.transpose_apply, b₁, b₂]
    norm_num
    refine Fin.cases (Fin.cases ?_ (fun j => ?_) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i
    all_goals simp only [Fin.cases_zero, Fin.cases_succ, Pi.zero_apply,
      mul_zero, zero_mul, add_zero, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  constructor
  · intro i
    rw [ht']
    change (B *ᵥ (Bᵀ *ᵥ Fin.lastCases 0 t)) i.castSucc = t i
    rw [Matrix.mulVec_mulVec, hBB, Matrix.one_mulVec, Fin.lastCases_castSucc]
  · intro i j
    rw [hM']
    change (B * (Bᵀ * finiteGraphTangentExtension C 0 * B) * Bᵀ) i.castSucc j.castSucc = C i j
    rw [show B * (Bᵀ * finiteGraphTangentExtension C 0 * B) * Bᵀ =
      (B * Bᵀ) * finiteGraphTangentExtension C 0 * (B * Bᵀ) by simp only [Matrix.mul_assoc],
      hBB, Matrix.one_mul, Matrix.mul_one]
    simp only [finiteGraphTangentExtension, Matrix.of_apply, Fin.lastCases_castSucc]

/-- At zero scaling the completion of the orthogonal tangent projector is
exactly the rotational identity, with clock entries still zero. -/
theorem acoustic_outer_completed_spatial_model
    (mode : FiniteGraphNormalization) {ε d : ℝ} (hε : ε ≠ 0) (hd : d ≠ 0)
    (L κ : ℝ) (p : AcousticOuterFirstJet) (hp : p.1 ≠ 0) (YB : Fin 4 → ℝ)
    (y : UnitSphere) (e : OrthonormalBasis (Fin 3) ℝ Space) (he : e 0 = (y : Space)) :
    let X := acousticOuterRotationCoordinates (y : Space) e
    (acousticOuterCompletedPrincipal mode ε d 0 L κ p YB X y).2.2 =
      Matrix.of (Fin.cases 0 (fun i => Fin.cases 0 ((1 : Matrix (Fin 3) (Fin 3) ℝ) i))) := by
  intro X
  let n := shiftedRotationKernel (y : Space)
  have hn : n ⬝ᵥ n = 1 := by
    simpa only [dotProduct, ← pow_two] using sum_sq_shifted_rotation_kernel y
  have hgram := finite_graph_tangent_gram_add_kernel X n
    (acoustic_outer_rotation_coordinates_row_gram he) hn
    (acoustic_outer_rotation_coordinates_kernel _ _)
  change finiteGraphComplete n
    (acousticOuterPhysicalSignedPrincipal mode ε d 0 L κ p YB X).2.2 = _
  rw [(acoustic_outer_signed_principal_model mode hε hd L κ p hp YB X).2.2]
  ext i j
  refine Fin.cases (Fin.cases ?_ (fun j => ?_) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i
  all_goals simp only [finiteGraphComplete, Matrix.add_apply, Matrix.vecMulVec_apply,
    finiteGraphKernel, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Pi.zero_apply,
    zero_mul, mul_zero, add_zero]
  exact congrFun (congrFun hgram i) j

/-- The full pointwise mass estimate uses the two physical tangent
coordinates and the graph clock. The cyclic kernel receives unit mass from
the projector. -/
theorem acoustic_outer_completed_mass_lower
    (mode : FiniteGraphNormalization) {ε d d₀ α L κ a C_A C_B ρ : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hd₀ : 0 < d₀) (hd : d₀ ≤ d)
    (p : AcousticOuterFirstJet) (YB : Fin 4 → ℝ) (y : UnitSphere)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (he : e 0 = (y : Space)) :
    let X := acousticOuterRotationCoordinates (y : Space) e
    let B := finiteGraphCompletedFrame X (shiftedRotationKernel (y : Space))
    let P := acousticOuterPhysicalSignedPrincipal mode ε d α L κ p YB X
    let g := acousticOuterTangentHeight YB X
    a ≤ P.1 →
    |P.1| ≤ C_A →
    (∀ i, |g i| ≤ C_B * ε ^ 2) →
    (∀ i : Fin 3, |(B *ᵥ P.2.1) i.castSucc -
      Fin.cases (d / ε) (fun j => -(d * g j) / (2 * ε ^ 2)) i| ≤ ρ) →
    (∀ i j : Fin 3, |(B * P.2.2 * Bᵀ) i.castSucc j.castSucc -
      (if i = j ∧ i ≠ 0 then 1 else 0)| ≤ ρ) →
    ρ / ε ^ 4 + 2 * ρ / d₀ + C_A * ε ^ 4 + C_B * ε ^ 3 / 2 ≤ 1 / 8 →
    ∀ z : Fin 6 → ℝ, min a (1 / 2) * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (acousticOuterCompletedMass mode ε d α L κ p YB X y *ᵥ z) := by
  intro X B P g ha hA hB hT hM hsmall z
  let n := shiftedRotationKernel (y : Space)
  have hXn : X *ᵥ n = 0 := acoustic_outer_rotation_coordinates_kernel _ _
  have hn : n ⬝ᵥ n = 1 := by
    simpa only [dotProduct, ← pow_two] using sum_sq_shifted_rotation_kernel y
  obtain ⟨hMn, hTn⟩ :=
    acoustic_outer_signed_principal_rotation_kernel mode ε d α L κ p YB (ε⁻¹ • X)
      (y : Space) (by rw [Matrix.smul_mulVec, hXn, smul_zero])
  have hs : P.2.2.IsSymm :=
    acoustic_outer_signed_principal_isSymm mode ε d α L κ p YB (ε⁻¹ • X)
  exact finite_graph_completed_mass_quadratic_lower_of_kernel mode hε hε₁ hd₀ hd ha hA X n
    (acoustic_outer_rotation_coordinates_row_gram he) hn hXn g P.2.1 P.2.2 hTn hMn
    (hs.eq.symm ▸ hMn) hB hT hM hsmall z

/-- The pointwise mass margin persists uniformly at small chirp on a compact
set of sections. In particular the parameter set can include a closed
evolution interval and the entire torus and sphere. -/
theorem eventually_acoustic_outer_completed_mass_lower
    {S : Type*} [TopologicalSpace S] {K : Set S} (hK : IsCompact K)
    (mode : FiniteGraphNormalization) {ε d₀ L a C_A C_B ρ : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hd₀ : 0 < d₀) (ha₀ : 0 < a)
    (α : ℝ → ℝ) (d κ : ℝ → S → ℝ) (p : ℝ → S → AcousticOuterFirstJet)
    (YB : ℝ → S → Fin 4 → ℝ) (y : S → UnitSphere)
    (e : S → OrthonormalBasis (Fin 3) ℝ Space)
    (he : ∀ x ∈ K, e x 0 = (y x : Space)) :
    let X := fun x => acousticOuterRotationCoordinates (y x : Space) (e x)
    let B := fun x => finiteGraphCompletedFrame (X x) (shiftedRotationKernel (y x : Space))
    let P := fun x => acousticOuterPhysicalSignedPrincipal mode ε (d 0 x) (α 0) L (κ 0 x)
      (p 0 x) (YB 0 x) (X x)
    let g := fun x => acousticOuterTangentHeight (YB 0 x) (X x)
    let M := fun δ x => acousticOuterCompletedMass mode ε (d δ x) (α δ) L (κ δ x)
      (p δ x) (YB δ x) (X x) (y x)
    (∀ x ∈ K, ∀ i j, ContinuousAt (fun w : ℝ × S => M w.1 w.2 i j) (0, x)) →
    (∀ x ∈ K, d₀ ≤ d 0 x) →
    (∀ x ∈ K, a ≤ (P x).1) →
    (∀ x ∈ K, |(P x).1| ≤ C_A) →
    (∀ x ∈ K, ∀ i, |g x i| ≤ C_B * ε ^ 2) →
    (∀ x ∈ K, ∀ i : Fin 3, |(B x *ᵥ (P x).2.1) i.castSucc -
      Fin.cases (d 0 x / ε) (fun j => -(d 0 x * g x j) / (2 * ε ^ 2)) i| ≤ ρ) →
    (∀ x ∈ K, ∀ i j : Fin 3, |(B x * (P x).2.2 * (B x)ᵀ) i.castSucc j.castSucc -
      (if i = j ∧ i ≠ 0 then 1 else 0)| ≤ ρ) →
    ρ / ε ^ 4 + 2 * ρ / d₀ + C_A * ε ^ 4 + C_B * ε ^ 3 / 2 ≤ 1 / 8 →
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ x ∈ K, ∀ z : Fin 6 → ℝ,
      (min a (1 / 2) / 2) * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (M δ x *ᵥ z) := by
  intro X B P g M hcont hd ha hA hg hT hM hsmall
  apply eventually_finite_graph_mass_lower hK M (lt_min ha₀ (by norm_num)) hcont
  intro x hx
  exact acoustic_outer_completed_mass_lower mode hε hε₁ hd₀ (hd x hx) (p 0 x) (YB 0 x)
    (y x) (e x) (he x hx) (ha x hx) (hA x hx) (hg x hx) (hT x hx) (hM x hx) hsmall

/-- If the compact family starts at the exact model, matching the model
transport and tangent identity follows from the physical tensor calculation.
Only the height gradient and the velocity mass require size bounds there. -/
theorem eventually_acoustic_outer_completed_mass_lower_from_model
    {S : Type*} [TopologicalSpace S] {K : Set S} (hK : IsCompact K)
    (mode : FiniteGraphNormalization) {ε d₀ L a C_A C_B : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hd₀ : 0 < d₀) (ha₀ : 0 < a)
    (α : ℝ → ℝ) (d κ : ℝ → S → ℝ) (p : ℝ → S → AcousticOuterFirstJet)
    (YB : ℝ → S → Fin 4 → ℝ) (y : S → UnitSphere)
    (e : S → OrthonormalBasis (Fin 3) ℝ Space)
    (he : ∀ x ∈ K, e x 0 = (y x : Space)) :
    let X := fun x => acousticOuterRotationCoordinates (y x : Space) (e x)
    let A := fun x => (acousticOuterPhysicalSignedPrincipal mode ε (d 0 x) 0 L (κ 0 x)
      (p 0 x) (YB 0 x) (X x)).1
    let g := fun x => acousticOuterTangentHeight (YB 0 x) (X x)
    let M := fun δ x => acousticOuterCompletedMass mode ε (d δ x) (α δ) L (κ δ x)
      (p δ x) (YB δ x) (X x) (y x)
    α 0 = 0 →
    (∀ x ∈ K, (p 0 x).1 ≠ 0) →
    (∀ x ∈ K, ∀ i j, ContinuousAt (fun w : ℝ × S => M w.1 w.2 i j) (0, x)) →
    (∀ x ∈ K, d₀ ≤ d 0 x) →
    (∀ x ∈ K, a ≤ A x) →
    (∀ x ∈ K, |A x| ≤ C_A) →
    (∀ x ∈ K, ∀ i, |g x i| ≤ C_B * ε ^ 2) →
    C_A * ε ^ 4 + C_B * ε ^ 3 / 2 ≤ 1 / 8 →
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ x ∈ K, ∀ z : Fin 6 → ℝ,
      (min a (1 / 2) / 2) * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (M δ x *ᵥ z) := by
  intro X A g M hα hp hcont hd ha hA hg hsmall
  have hmodel (x : S) (hx : x ∈ K) :=
    acoustic_outer_tangent_principal_model mode hε.ne' (hd₀.trans_le (hd x hx)).ne'
      L (κ 0 x) (p 0 x) (hp x hx) (YB 0 x) (y x) (e x) (he x hx)
  apply eventually_acoustic_outer_completed_mass_lower hK mode (ρ := 0) hε hε₁ hd₀ ha₀
    α d κ p YB y e he hcont hd
  · simpa only [hα] using ha
  · simpa only [hα] using hA
  · exact hg
  · intro x hx i
    rw [hα, (hmodel x hx).1 i, sub_self, abs_zero]
  · intro x hx i j
    rw [hα, (hmodel x hx).2 i j, sub_self, abs_zero]
  · simpa only [zero_div, mul_zero, zero_add] using hsmall

open MeasureTheory

local notation "OuterSection" => OuterTorus × UnitSphere
local notation "SectionL2" => L2Array (Fin 6) outerTransverseMeasure

/-- A continuous completed physical mass on the closed interval supplies
the section matrices for the coercive operator and the normal recovery. -/
@[expose] noncomputable def acousticOuterCompletedIntervalMass {a b : ℝ}
    (mode : FiniteGraphNormalization) (ε α L : ℝ)
    (d κ : Icc a b × OuterSection → ℝ) (p : Icc a b × OuterSection → AcousticOuterFirstJet)
    (YB : Icc a b × OuterSection → Fin 4 → ℝ)
    (X : Icc a b × OuterSection → Matrix (Fin 2) (Fin 3) ℝ)
    (hcont : Continuous fun w =>
      (acousticOuterCompletedMass mode ε (d w) α L (κ w) (p w) (YB w) (X w) w.2.2 :
        Fin 6 → Fin 6 → ℝ)) : C(Icc a b × OuterSection, Fin 6 → Fin 6 → ℝ) :=
  ⟨_, hcont⟩

/-- The continuous completed mass on each closed-interval section acts on
the whole square-integrable array. Its bound follows from the supremum norm
of the section matrix. -/
@[expose] noncomputable def acousticOuterSectionMassOperator {a b : ℝ}
    (M : C(Icc a b × OuterSection, Fin 6 → Fin 6 → ℝ)) (t : Icc a b) :
    SectionL2 →L[ℝ] SectionL2 :=
  l2MatrixMultiplier
    (a := fun x => Matrix.of (M (t, x)))
    (fun i j => ((continuous_apply j).comp ((continuous_apply i).comp
      (M.continuous.comp (continuous_const.prodMk continuous_id)))).measurable)
    (B := ‖M.curry t‖₊)
    (fun x i j => (norm_le_pi_norm (M (t, x) i) j).trans
      ((norm_le_pi_norm (M (t, x)) i).trans (ContinuousMap.norm_coe_le_norm (M.curry t) x)))

/-- A full pointwise margin on the closed interval yields the same
coercivity constant in the unprojected section space. -/
theorem acoustic_outer_section_mass_coercive {a b c : ℝ}
    (M : C(Icc a b × OuterSection, Fin 6 → Fin 6 → ℝ))
    (hM : ∀ t x (z : Fin 6 → ℝ), c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (M (t, x)) *ᵥ z)) (t : Icc a b) (u : SectionL2) :
    c * ‖u‖ ^ 2 ≤ inner ℝ u (acousticOuterSectionMassOperator M t u) :=
  mul_norm_sq_le_inner_l2MatrixMultiplier _ _ (hM t) u

/-- The positive completed mass supplies a two-sided bounded inverse
uniformly on the closed interval, including both endpoint sections. -/
theorem acoustic_outer_section_mass_inverse {a b c : ℝ} (hc : 0 < c)
    (M : C(Icc a b × OuterSection, Fin 6 → Fin 6 → ℝ))
    (hM : ∀ t x (z : Fin 6 → ℝ), c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (M (t, x)) *ᵥ z)) :
    ∃ N : Icc a b → SectionL2 →L[ℝ] SectionL2,
      ∀ t, Function.LeftInverse (N t) (acousticOuterSectionMassOperator M t) ∧
        Function.RightInverse (N t) (acousticOuterSectionMassOperator M t) ∧ ‖N t‖ ≤ c⁻¹ := by
  have h (t : Icc a b) := exists_bounded_inverse_of_shifted_mass_coercive
    (acousticOuterSectionMassOperator M t) hc (acoustic_outer_section_mass_coercive M hM t)
  choose N hN using h
  exact ⟨N, hN⟩

/-- On the entire closed interval, a positive completed mass turns the
unprojected limit equation and its integral relation into the strong
normal derivative. The inverse has the same uniform norm bound at the
endpoint sections. -/
theorem acoustic_outer_completed_normal_recovery
    {a b c : ℝ} (hc : 0 < c)
    (M : C(Icc a b × OuterSection, Fin 6 → Fin 6 → ℝ))
    (hM : ∀ t x (z : Fin 6 → ℝ), c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (M (t, x)) *ᵥ z))
    {U V G : ℝ → SectionL2} {W : Fin 4 → ℝ → SectionL2}
    {Q : ℝ → SectionL2 →L[ℝ] SectionL2}
    {S : Fin 4 → ℝ → SectionL2 →L[ℝ] SectionL2}
    (hV : ContinuousOn V (Icc a b))
    (hUV : ∀ r ∈ Icc a b, ∀ z ∈ Icc a b, U z = U r + ∫ x in r..z, V x)
    (hEq : ∀ t (ht : t ∈ Icc a b),
      acousticOuterSectionMassOperator M ⟨t, ht⟩ (V t) + (∑ j, S j t (W j t)) =
        Q t (U t) + G t) :
    ∃ N : Icc a b → SectionL2 →L[ℝ] SectionL2,
      (∀ t, Function.LeftInverse (N t) (acousticOuterSectionMassOperator M t) ∧
        Function.RightInverse (N t) (acousticOuterSectionMassOperator M t) ∧ ‖N t‖ ≤ c⁻¹) ∧
      ∀ t (ht : t ∈ Icc a b), HasDerivWithinAt U
        ((N ⟨t, ht⟩).comp (Q t) (U t) +
          (∑ j, (-(N ⟨t, ht⟩).comp (S j t)) (W j t)) + N ⟨t, ht⟩ (G t)) (Icc a b) t := by
  obtain ⟨N, hN⟩ := acoustic_outer_section_mass_inverse hc M hM
  refine ⟨N, hN, fun t ht => ?_⟩
  exact hasDerivWithinAt_shifted_normal_of_unprojected_eq
    (M := fun _ => acousticOuterSectionMassOperator M ⟨t, ht⟩) (N := fun _ => N ⟨t, ht⟩)
    hV hUV ht (hN ⟨t, ht⟩).1 (hEq t ht)

end NLW
