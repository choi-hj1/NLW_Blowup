module

public import NLW.Acoustic.FiniteFrameResidual
public import NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.ShiftedSignedNormalization
import all NLW.Acoustic.ShiftedOuterSystemRealization
import Mathlib.Tactic.FinCases

/-! # Orthogonal overlap covariance of the finite acoustic coefficients -/

public section

namespace NLW

open MeasureTheory Set
open scoped BigOperators Matrix

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Mat₄" => Matrix (Fin 4) (Fin 4) ℝ

/-- The change of the orthonormal angular frame, with radial and phase
directions fixed. -/
@[expose] def acousticOuterFrameAction (Q : Mat₂) : Mat₄ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, Q 0 0, Q 0 1; 0, 0, Q 1 0, Q 1 1]

private theorem acousticOuterFirstChangeFrame_apply (Q : Mat₂) (p : AcousticOuterFirstJet) :
    acousticOuterFirstChangeFrame Q p =
      (p.1, p.2.1, (Q *ᵥ ![p.2.2.1, p.2.2.2]) 0, (Q *ᵥ ![p.2.2.1, p.2.2.2]) 1) := rfl

private noncomputable def acousticOuterFirstFrameCLM (Q : Mat₂) :
    AcousticOuterFirstJet →L[ℝ] AcousticOuterFirstJet :=
  ({ toFun := acousticOuterFirstChangeFrame Q
     map_add' := fun u v => by
       simp only [acousticOuterFirstChangeFrame_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
         Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add]
       congr 1
       ring_nf
     map_smul' := fun c u => by
       simp only [acousticOuterFirstChangeFrame_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
         Matrix.cons_val_zero, Matrix.cons_val_one, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd,
         smul_eq_mul, RingHom.id_apply]
       congr 1
       ring_nf } : AcousticOuterFirstJet →ₗ[ℝ] AcousticOuterFirstJet).toContinuousLinearMap

private theorem acousticOuterFirstFrameCLM_apply (Q : Mat₂) (p : AcousticOuterFirstJet) :
    acousticOuterFirstFrameCLM Q p = acousticOuterFirstChangeFrame Q p := rfl

private theorem acousticOuterFirstChangeFrame_lineMap (Q : Mat₂) (p pv : AcousticOuterFirstJet) (t : ℝ) :
    AffineMap.lineMap (acousticOuterFirstChangeFrame Q pv) (acousticOuterFirstChangeFrame Q p) t =
      acousticOuterFirstChangeFrame Q (AffineMap.lineMap pv p t) := by
  simp only [← acousticOuterFirstFrameCLM_apply, AffineMap.lineMap_apply_module, map_smul, map_add]

private def acousticOuterFirstOfVec (v : Fin 4 → ℝ) : AcousticOuterFirstJet :=
  (2 * v 0, v 1, v 2, v 3)

private theorem acousticOuterFirstOfVec_frame (Q : Mat₂) (v : Fin 4 → ℝ) :
    acousticOuterFirstOfVec (acousticOuterFrameAction Q *ᵥ v) =
      acousticOuterFirstChangeFrame Q (acousticOuterFirstOfVec v) := by
  simp [acousticOuterFirstOfVec, acousticOuterFirstChangeFrame_apply, acousticOuterFrameAction,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]

private theorem acousticOuterShiftFirst_frame (Q : Mat₂) (γ f : ℝ) (p : AcousticOuterFirstJet) :
    acousticOuterShiftFirst γ f (acousticOuterFirstChangeFrame Q p) =
      acousticOuterFirstChangeFrame Q (acousticOuterShiftFirst γ f p) := rfl

/-- The graph pullback frame has exactly the same two-row transformation
as the physical tangent frame. -/
theorem acousticOuterSignedFrame_changeFrame
    (Q : Mat₂) (mode : FiniteGraphNormalization) (ε d : ℝ) (YB : Fin 4 → ℝ)
    (X : Matrix (Fin 2) (Fin 3) ℝ) :
    acousticOuterSignedFrame mode ε d YB (Q * X) =
      acousticOuterFrameAction Q * acousticOuterSignedFrame mode ε d YB X := by
  let A (X : Matrix (Fin 2) (Fin 3) ℝ) := acousticOuterSignedFrame mode ε d YB X
  have h0 (j : Fin 5) : A (Q * X) 0 j = A X 0 j := rfl
  have h1 (j : Fin 5) : A (Q * X) 1 j = A X 1 j := rfl
  have hA (X : Matrix (Fin 2) (Fin 3) ℝ) (i : Fin 2) (j : Fin 5) :
      A X i.succ.succ j = Fin.cases
        (-(∑ k : Fin 3, X i k * YB k.succ) / mode.heightRate ε d) (Fin.cases 0 (X i)) j := by
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [A, acousticOuterSignedFrame, acousticOuterSectionFrame, Matrix.of_apply,
        Fin.cases_succ, Fin.cases_zero, dotProduct, Fin.sum_univ_succ (n := 3), zero_mul, zero_add]
    · rfl
  have hrow (i : Fin 2) (j : Fin 5) :
      A (Q * X) i.succ.succ j = Q i 0 * A X 2 j + Q i 1 * A X 3 j := by
    rw [show (2 : Fin 4) = (0 : Fin 2).succ.succ from rfl,
      show (3 : Fin 4) = (1 : Fin 2).succ.succ from rfl, hA, hA, hA]
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [Fin.cases_zero, Matrix.mul_apply, Fin.sum_univ_two, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum, div_eq_mul_inv]
      ring_nf
    · refine Fin.cases ?_ (fun l => ?_) k
      · simp only [Fin.cases_succ, Fin.cases_zero, mul_zero, add_zero]
      · simp only [Fin.cases_succ, Matrix.mul_apply, Fin.sum_univ_two]
  ext i j
  change A (Q * X) i j = (acousticOuterFrameAction Q * A X) i j
  fin_cases i
  · simpa [acousticOuterFrameAction, Matrix.mul_apply, Fin.sum_univ_four] using h0 j
  · simpa [acousticOuterFrameAction, Matrix.mul_apply, Fin.sum_univ_four] using h1 j
  · simpa [acousticOuterFrameAction, Matrix.mul_apply, Fin.sum_univ_four] using hrow 0 j
  · simpa [acousticOuterFrameAction, Matrix.mul_apply, Fin.sum_univ_four] using hrow 1 j

/-- The simultaneous local frame change, with all other geometric scalars,
the ambient spherical point, and the six global trial components fixed.
Each connection column transforms in the two physical derivative slots. -/
noncomputable def finiteAcousticPointChangeFrame (Q : Mat₂) (p : FiniteAcousticPoint) :
    FiniteAcousticPoint :=
  let T := acousticOuterFrameAction Q
  let frame : Fin 2 → Fin 3 → ℝ := Q * Matrix.of p.frame
  let Γ : Fin 4 → Fin 4 → Fin 5 → ℝ :=
    fun i j a => (T * Matrix.of (fun k l => p.connection k l a) * Tᵀ) i j
  let geom := (((p.speed, p.height), (p.shear, frame)), ((p.weightGrad, p.weightTime), (Γ, p.sphere)))
  let ref := ((acousticOuterFirstChangeFrame Q p.prevFirst, acousticOuterSecondChangeFrame Q p.prevSecond), p.undoShift)
  ((geom, ref), p.2)

private theorem finiteAcousticPointChangeFrame_matrix (Q : Mat₂) (p : FiniteAcousticPoint) :
    Matrix.of (finiteAcousticPointChangeFrame Q p).frame = Q * Matrix.of p.frame := rfl

/-- The reconstructed first jet transforms as a physical first jet for
each value of the six trial coordinates. -/
theorem finiteAcousticPointJet_changeFrame (Q : Mat₂) (mode : FiniteGraphNormalization)
    (ε γ : ℝ) (p : FiniteAcousticPoint) :
    finiteAcousticPointJet mode ε γ (finiteAcousticPointChangeFrame Q p) =
      acousticOuterFirstChangeFrame Q (finiteAcousticPointJet mode ε γ p) := by
  let q := finiteAcousticPointChangeFrame Q p
  let z : Fin 4 → ℝ := fun i => p.2 i.succ.succ
  let u := finiteGraphOrdinaryVelocity ε (mode.eta ε) (p.2 1) z
  let W : Fin 5 → ℝ := Fin.cases (mode.b ε p.speed * u) (fun i => (finiteGraphWeight ε i)⁻¹ * z i)
  let S := acousticOuterSignedFrame mode ε p.speed p.shear (ε⁻¹ • Matrix.of p.frame)
  have hs : acousticTrialPointFrame mode ε q = acousticOuterFrameAction Q * S := by
    change acousticOuterSignedFrame mode ε p.speed p.shear (ε⁻¹ • Matrix.of q.frame) = _
    rw [finiteAcousticPointChangeFrame_matrix, ← Matrix.mul_smul, acousticOuterSignedFrame_changeFrame]
  change acousticOuterFirstChangeFrame Q p.prevFirst + (mode.potentialVariationScale ε * p.undoShift) •
      acousticOuterShiftFirst γ (p.2 0) (acousticOuterFirstOfVec (acousticTrialPointFrame mode ε q *ᵥ W)) =
    acousticOuterFirstChangeFrame Q (p.prevFirst + (mode.potentialVariationScale ε * p.undoShift) •
      acousticOuterShiftFirst γ (p.2 0) (acousticOuterFirstOfVec (S *ᵥ W)))
  rw [hs, ← Matrix.mulVec_mulVec, acousticOuterFirstOfVec_frame, acousticOuterShiftFirst_frame]
  simp only [← acousticOuterFirstFrameCLM_apply, map_add, map_smul]

/-- The domain of the actual pointwise secant coefficients is independent
of the choice of orthonormal angular frame. -/
theorem finiteAcousticPointDomain_changeFrame {Q : Mat₂} (hQ : Qᵀ * Q = 1)
    (mode : FiniteGraphNormalization) (ε α ℓ γ : ℝ) (p : FiniteAcousticPoint) :
    finiteAcousticPointChangeFrame Q p ∈ finiteAcousticPointDomain mode ε α ℓ γ ↔
      p ∈ finiteAcousticPointDomain mode ε α ℓ γ := by
  let q := finiteAcousticPointChangeFrame Q p
  change (p.speed ≠ 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, secantSegment (finiteAcousticPointSecant mode ε γ q) t ∈
    residualDomain α ℓ) ↔
    (p.speed ≠ 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, secantSegment (finiteAcousticPointSecant mode ε γ p) t ∈
    residualDomain α ℓ)
  refine and_congr_right fun _ => forall_congr' fun t => forall_congr' fun _ => ?_
  change (ScaledAcousticJet.chartDenom α ℓ p.height ≠ 0 ∧
    acousticOuterNumerator α ℓ p.height (AffineMap.lineMap q.prevFirst (finiteAcousticPointJet mode ε γ q) t) ≠ 0 ∧
    acousticOuterSlope α (AffineMap.lineMap q.prevFirst (finiteAcousticPointJet mode ε γ q) t) ≠ 0) ↔ _
  have hline : AffineMap.lineMap q.prevFirst (finiteAcousticPointJet mode ε γ q) t =
      acousticOuterFirstChangeFrame Q (AffineMap.lineMap p.prevFirst (finiteAcousticPointJet mode ε γ p) t) := by
    rw [finiteAcousticPointJet_changeFrame]
    exact acousticOuterFirstChangeFrame_lineMap Q _ _ _
  rw [hline]
  exact acousticOuter_nondegenerate_changeFrame hQ α ℓ p.height _

/-- The segment-averaged first derivative acts identically on a test
first jet and its rotated representative. -/
theorem acousticOuterFirstSecant_changeFrame {Q : Mat₂} (hQ : Qᵀ * Q = 1)
    (α L κ δ : ℝ) (p pv : AcousticOuterFirstJet) (Hv : AcousticOuterSecondJet)
    (hN : ∀ s ∈ Icc (0 : ℝ) 1, acousticOuterNumerator α L κ (AffineMap.lineMap pv p s) ≠ 0)
    (hw : ∀ s ∈ Icc (0 : ℝ) 1, acousticOuterSlope α (AffineMap.lineMap pv p s) ≠ 0)
    (v : AcousticOuterFirstJet) :
    acousticOuterFirstSecant α L κ δ (acousticOuterFirstChangeFrame Q p)
      (acousticOuterFirstChangeFrame Q pv) (acousticOuterSecondChangeFrame Q Hv)
      (acousticOuterFirstChangeFrame Q v) = acousticOuterFirstSecant α L κ δ p pv Hv v := by
  let T := acousticOuterFirstFrameCLM Q
  let f (w : AcousticOuterFirstJet) := acousticOuterResidual α L κ δ w Hv
  let g (w : AcousticOuterFirstJet) := acousticOuterResidual α L κ δ w (acousticOuterSecondChangeFrame Q Hv)
  let X := AffineMap.lineMap (k := ℝ) pv p
  let Y := AffineMap.lineMap (k := ℝ) (T pv) (T p)
  have hYX (s : ℝ) : Y s = T (X s) := acousticOuterFirstChangeFrame_lineMap Q p pv s
  have he : g ∘ T = f := funext fun w => acousticOuterResidual_changeFrame hQ α L κ δ w Hv
  have hf (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) : ContDiffAt ℝ 1 f (X s) := by
    rw [uIcc_of_le zero_le_one] at hs
    exact outer_residual_first_contDiffAt α L κ δ _ Hv (hN s hs) (hw s hs)
  have hg (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) : ContDiffAt ℝ 1 g (Y s) := by
    rw [uIcc_of_le zero_le_one] at hs
    apply outer_residual_first_contDiffAt
    · rw [hYX, acousticOuterFirstFrameCLM_apply, acousticOuterNumerator_changeFrame hQ]
      exact hN s hs
    · rw [hYX, acousticOuterFirstFrameCLM_apply, acousticOuterSlope_changeFrame]
      exact hw s hs
  have hf' : ContinuousOn (fun s => fderiv ℝ f (X s)) (uIcc (0 : ℝ) 1) :=
    fun s hs => (((hf s hs).continuousAt_fderiv one_ne_zero).comp
      (AffineMap.hasDerivAt_lineMap (a := pv) (b := p) (x := s)).continuousAt).continuousWithinAt
  have hg' : ContinuousOn (fun s => fderiv ℝ g (Y s)) (uIcc (0 : ℝ) 1) :=
    fun s hs => (((hg s hs).continuousAt_fderiv one_ne_zero).comp
      (AffineMap.hasDerivAt_lineMap (a := T pv) (b := T p) (x := s)).continuousAt).continuousWithinAt
  change (∫ s in (0 : ℝ)..1, fderiv ℝ g (Y s)) (T v) =
    (∫ s in (0 : ℝ)..1, fderiv ℝ f (X s)) v
  rw [ContinuousLinearMap.intervalIntegral_apply hg'.intervalIntegrable,
    ContinuousLinearMap.intervalIntegral_apply hf'.intervalIntegrable]
  apply intervalIntegral.integral_congr
  intro s hs
  have hd := ((hg s hs).differentiableAt one_ne_zero).hasFDerivAt
  rw [hYX] at hd
  have hd' := hd.comp (X s) T.hasFDerivAt
  rw [he] at hd'
  have heq := hd'.unique ((hf s hs).differentiableAt one_ne_zero).hasFDerivAt
  change fderiv ℝ g (Y s) (T v) = fderiv ℝ f (X s) v
  rw [hYX]
  exact congrArg (fun M : AcousticOuterFirstJet →L[ℝ] ℝ => M v) heq

private def acousticOuterSecondOfMatrix (H : Mat₄) : AcousticOuterSecondJet :=
  ![2 * H 0 0, 2 * H 1 0, H 1 1, H 0 2, H 0 3, H 1 2, H 1 3, H 2 2, H 2 3, H 3 3]

private theorem acousticOuterSecondOfMatrix_frame (Q : Mat₂) (H : Mat₄) (hH : H.IsSymm) :
    acousticOuterSecondChangeFrame Q (acousticOuterSecondOfMatrix H) =
      acousticOuterSecondOfMatrix (acousticOuterFrameAction Q * H * (acousticOuterFrameAction Q)ᵀ) := by
  ext i
  fin_cases i <;>
    simp [acousticOuterSecondChangeFrame, acousticOuterSecondOfMatrix,
      ScaledAcousticJet.changeAngularFrame, acousticOuterJet, acousticOuterSecond,
      acousticOuterFrameAction, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
      Fin.sum_univ_four, Fin.sum_univ_two, hH.apply (3 : Fin 4) (2 : Fin 4)] <;> ring_nf

private theorem acousticOuterSecondChangeFrame_zero (Q : Mat₂) :
    acousticOuterSecondChangeFrame Q 0 = 0 := by
  ext i
  fin_cases i <;> simp [acousticOuterSecondChangeFrame, ScaledAcousticJet.changeAngularFrame,
    acousticOuterJet, acousticOuterSecond, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem finiteGraphContract_frame (T C H : Mat₄) :
    finiteGraphContract C (T * H * Tᵀ) = finiteGraphContract (Tᵀ * C * T) H := by
  rw [finite_graph_contract_eq_trace, finite_graph_contract_eq_trace, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    Matrix.trace (C * (T * (Hᵀ * Tᵀ))) = Matrix.trace ((C * T * Hᵀ) * Tᵀ) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Tᵀ * (C * T * Hᵀ)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (Tᵀ * C * T * Hᵀ) := by simp only [Matrix.mul_assoc]

private theorem mat_eq_of_contract_eq {A B : Mat₄} (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ H : Mat₄, H.IsSymm → finiteGraphContract A H = finiteGraphContract B H) : A = B := by
  let E := A - B
  have hE : E.IsSymm := hA.sub hB
  have hz : ∑ i, ∑ j, E i j ^ 2 = 0 := by
    calc
      _ = finiteGraphContract A E - finiteGraphContract B E := by
        simp only [finiteGraphContract, ← Finset.sum_sub_distrib, ← sub_mul, ← Matrix.sub_apply,
          pow_two, E]
      _ = 0 := sub_eq_zero.mpr (h E hE)
  have hi (i : Fin 4) : ∑ j, E i j ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (E i j))).mp hz
      i (Finset.mem_univ i)
  ext i j
  have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (E i j))).mp (hi i) j
    (Finset.mem_univ j)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hij)

private theorem frame_congruence_isSymm {C : Mat₄} (hC : C.IsSymm) (T : Mat₄) :
    (Tᵀ * C * T).IsSymm := by
  change (Tᵀ * C * T)ᵀ = _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hC.eq, Matrix.mul_assoc]

/-- Contracting the physical principal tensor is invariant under the two
angular frame changes. The assertion is the full matrix congruence. -/
theorem acousticOuterPhysicalTensor_changeFrame {Q : Mat₂} (hQ : Qᵀ * Q = 1)
    (α L κ : ℝ) (p : AcousticOuterFirstJet) :
    (acousticOuterFrameAction Q)ᵀ * acousticOuterPhysicalTensor α L κ (acousticOuterFirstChangeFrame Q p) *
      acousticOuterFrameAction Q = acousticOuterPhysicalTensor α L κ p := by
  have hsym := frame_congruence_isSymm
    (acoustic_outer_physical_tensor_isSymm α L κ (acousticOuterFirstChangeFrame Q p))
    (acousticOuterFrameAction Q)
  apply mat_eq_of_contract_eq hsym (acoustic_outer_physical_tensor_isSymm α L κ p)
  intro H hH
  have hH' : (acousticOuterFrameAction Q * H * (acousticOuterFrameAction Q)ᵀ).IsSymm := by
    simpa only [Matrix.transpose_transpose] using frame_congruence_isSymm hH (acousticOuterFrameAction Q)ᵀ
  rw [← finiteGraphContract_frame, ← acoustic_outer_principal_eq_contract _ _ _ _ _ hH',
    ← acoustic_outer_principal_eq_contract _ _ _ _ _ hH]
  change acousticOuterPrincipal α L κ (acousticOuterFirstChangeFrame Q p)
      (acousticOuterSecondOfMatrix (acousticOuterFrameAction Q * H * (acousticOuterFrameAction Q)ᵀ)) =
        acousticOuterPrincipal α L κ p (acousticOuterSecondOfMatrix H)
  rw [← acousticOuterSecondOfMatrix_frame Q H hH]
  unfold acousticOuterPrincipal
  have hz := acousticOuterResidual_changeFrame hQ α L κ 0 p (0 : AcousticOuterSecondJet)
  rw [acousticOuterSecondChangeFrame_zero] at hz
  rw [acousticOuterResidual_changeFrame hQ, hz]

/-- The signed graph tensor is independent of the rotated physical frame. -/
theorem acousticOuterSignedTensor_changeFrame {Q : Mat₂} (hQ : Qᵀ * Q = 1)
    (mode : FiniteGraphNormalization) (ε d α L κ : ℝ) (p : AcousticOuterFirstJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) :
    acousticOuterSignedTensor mode ε d α L κ (acousticOuterFirstChangeFrame Q p) YB (Q * X) =
      acousticOuterSignedTensor mode ε d α L κ p YB X := by
  rw [acousticOuterSignedTensor, acousticOuterSignedTensor, acousticOuterSignedFrame_changeFrame]
  unfold acousticOuterSectionTensor
  rw [Matrix.transpose_mul]
  congr 1
  let S := acousticOuterSignedFrame mode ε d YB X
  let T := acousticOuterFrameAction Q
  let C' := acousticOuterPhysicalTensor α L κ (acousticOuterFirstChangeFrame Q p)
  calc
    (Sᵀ * Tᵀ) * C' * (T * S) = Sᵀ * (Tᵀ * C' * T) * S := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [acousticOuterPhysicalTensor_changeFrame hQ]

/-- The averaged first coefficient and the actual Hessian contracted with
the covariant connection together give an invariant lower row. -/
theorem acousticOuterSignedSecantFirst_changeFrame {Q : Mat₂} (hQ : Qᵀ * Q = 1)
    (mode : FiniteGraphNormalization) (ε d α L κ δ : ℝ) (p pv : AcousticOuterFirstJet)
    (Hv : AcousticOuterSecondJet) (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 5 → ℝ)
    (hN : ∀ s ∈ Icc (0 : ℝ) 1, acousticOuterNumerator α L κ (AffineMap.lineMap pv p s) ≠ 0)
    (hw : ∀ s ∈ Icc (0 : ℝ) 1, acousticOuterSlope α (AffineMap.lineMap pv p s) ≠ 0) :
    let T := acousticOuterFrameAction Q
    acousticOuterSignedSecantFirst mode ε d α L κ δ (acousticOuterFirstChangeFrame Q p)
      (acousticOuterFirstChangeFrame Q pv) (acousticOuterSecondChangeFrame Q Hv) YB (Q * X)
      (fun i j a => (T * Matrix.of (fun k l => Γ k l a) * Tᵀ) i j) =
    acousticOuterSignedSecantFirst mode ε d α L κ δ p pv Hv YB X Γ := by
  intro T
  unfold acousticOuterSignedSecantFirst
  dsimp only
  rw [acousticOuterSignedFrame_changeFrame]
  congr 1
  funext a
  let C := acousticOuterPhysicalTensor α L κ p
  let C' := acousticOuterPhysicalTensor α L κ (acousticOuterFirstChangeFrame Q p)
  let S := acousticOuterSignedFrame mode ε d YB X
  let D := acousticOuterFirstSecant α L κ δ p pv Hv
  let D' := acousticOuterFirstSecant α L κ δ (acousticOuterFirstChangeFrame Q p)
    (acousticOuterFirstChangeFrame Q pv) (acousticOuterSecondChangeFrame Q Hv)
  let K := Matrix.of (fun i j => Γ i j a)
  change ![D' (2, 0, 0, 0), D' (0, 1, 0, 0), D' (0, 0, 1, 0), D' (0, 0, 0, 1)] ⬝ᵥ
        (T *ᵥ fun i => S i a) + finiteGraphContract C' (T * K * Tᵀ) =
    ![D (2, 0, 0, 0), D (0, 1, 0, 0), D (0, 0, 1, 0), D (0, 0, 0, 1)] ⬝ᵥ
        (fun i => S i a) + finiteGraphContract C K
  rw [finiteGraphContract_frame, acousticOuterPhysicalTensor_changeFrame hQ]
  rw [← outer_first_clm_eq_dot, ← outer_first_clm_eq_dot]
  change D' (acousticOuterFirstOfVec (T *ᵥ fun i => S i a)) + finiteGraphContract C K =
    D (acousticOuterFirstOfVec fun i => S i a) + finiteGraphContract C K
  rw [acousticOuterFirstOfVec_frame, acousticOuterFirstSecant_changeFrame hQ α L κ δ p pv Hv hN hw]

/-- The completed mass, all four completed fluxes, the full signed secant
lower matrix, and the comparison forcing agree in two orthonormal local
angular frames for the same six-component state. -/
theorem finiteAcousticPointCoefficients_changeFrame {Q : Mat₂} (hQ : Qᵀ * Q = 1)
    (mode : FiniteGraphNormalization) (ε α ℓ δ γ : ℝ) (p : FiniteAcousticPoint)
    (hp : p ∈ finiteAcousticPointDomain mode ε α ℓ γ) :
    finiteAcousticPointCoefficients mode ε α ℓ δ γ (finiteAcousticPointChangeFrame Q p) =
      finiteAcousticPointCoefficients mode ε α ℓ δ γ p := by
  let q := finiteAcousticPointChangeFrame Q p
  let j := finiteAcousticPointJet mode ε γ p
  let X := (ε⁻¹ • Matrix.of p.frame : Matrix (Fin 2) (Fin 3) ℝ)
  have hX : (ε⁻¹ • Matrix.of q.frame : Matrix (Fin 2) (Fin 3) ℝ) = Q * X := by
    rw [finiteAcousticPointChangeFrame_matrix, Matrix.mul_smul]
  have hN (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : acousticOuterNumerator α ℓ p.height
      (AffineMap.lineMap p.prevFirst j s) ≠ 0 := (hp.2 s hs).2.1
  have hw (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      acousticOuterSlope α (AffineMap.lineMap p.prevFirst j s) ≠ 0 := (hp.2 s hs).2.2
  have hj : finiteAcousticPointJet mode ε γ q = acousticOuterFirstChangeFrame Q j :=
    finiteAcousticPointJet_changeFrame Q mode ε γ p
  have hT : acousticOuterSignedTensor mode ε p.speed α ℓ p.height (acousticOuterFirstChangeFrame Q j)
      p.shear (Q * X) = acousticOuterSignedTensor mode ε p.speed α ℓ p.height j p.shear X :=
    acousticOuterSignedTensor_changeFrame hQ mode ε p.speed α ℓ p.height j p.shear X
  have hP : acousticOuterPhysicalSignedPrincipal mode ε q.speed α ℓ q.height
      (finiteAcousticPointJet mode ε γ q) q.shear (Matrix.of q.frame) =
    acousticOuterPhysicalSignedPrincipal mode ε p.speed α ℓ p.height j p.shear (Matrix.of p.frame) := by
    change acousticOuterGraphPrincipal (mode.b ε p.speed)
      (acousticOuterSignedTensor mode ε p.speed α ℓ p.height (finiteAcousticPointJet mode ε γ q)
        p.shear (ε⁻¹ • Matrix.of q.frame)) =
      acousticOuterGraphPrincipal (mode.b ε p.speed) (acousticOuterSignedTensor mode ε p.speed α ℓ p.height j p.shear X)
    rw [hj, hX, hT]
  have hS : acousticOuterSignedSecantLower mode ε q.speed α ℓ q.height δ γ
      (finiteAcousticPointJet mode ε γ q) q.prevFirst q.prevSecond q.shear q.weightGrad q.weightTime
        (ε⁻¹ • Matrix.of q.frame) q.connection =
      acousticOuterSignedSecantLower mode ε p.speed α ℓ p.height δ γ j p.prevFirst p.prevSecond
        p.shear p.weightGrad p.weightTime X p.connection := by
    unfold acousticOuterSignedSecantLower
    rw [hj, hX]
    have hT' : acousticOuterSignedTensor mode ε q.speed α ℓ q.height (acousticOuterFirstChangeFrame Q j)
        q.shear (Q * X) = acousticOuterSignedTensor mode ε p.speed α ℓ p.height j p.shear X := hT
    rw [hT']
    have hC := acousticOuterSignedSecantFirst_changeFrame hQ mode ε p.speed α ℓ p.height δ j p.prevFirst
      p.prevSecond p.shear X p.connection hN hw
    dsimp only at hC
    rw [show q.prevFirst = acousticOuterFirstChangeFrame Q p.prevFirst from rfl,
      show q.prevSecond = acousticOuterSecondChangeFrame Q p.prevSecond from rfl]
    exact congrArg (fun D => acousticOuterGraphLower (mode.b ε p.speed) p.weightTime p.weightGrad
      (acousticOuterSignedTensor mode ε p.speed α ℓ p.height j p.shear X) D 0 (ε * γ)) hC
  have hF : acousticOuterResidual α ℓ q.height δ q.prevFirst q.prevSecond =
      acousticOuterResidual α ℓ p.height δ p.prevFirst p.prevSecond :=
    acousticOuterResidual_changeFrame hQ α ℓ p.height δ p.prevFirst p.prevSecond
  change finiteAcousticPointCoefficients mode ε α ℓ δ γ q = _
  simp only [finiteAcousticPointCoefficients, hP, hS, hF]
  rfl

/-- The pointwise compatibility required for localized uniqueness follows
from a simultaneous orthogonal frame change at the comparison state. -/
theorem finiteAcousticPoint_overlap_compatible_of_frame {Q : Mat₂} (hQ : Qᵀ * Q = 1)
    (mode : FiniteGraphNormalization) (ε α ℓ δ γ : ℝ) {p q : FiniteAcousticPoint}
    (hp : p ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    (hq : q = finiteAcousticPointChangeFrame Q p) :
    q ∈ finiteAcousticPointDomain mode ε α ℓ γ ∧
      finiteAcousticPointCoefficients mode ε α ℓ δ γ q =
        finiteAcousticPointCoefficients mode ε α ℓ δ γ p :=
  hq.symm ▸ ⟨(finiteAcousticPointDomain_changeFrame hQ mode ε α ℓ γ p).2 hp,
    finiteAcousticPointCoefficients_changeFrame hQ mode ε α ℓ δ γ p hp⟩

end NLW
