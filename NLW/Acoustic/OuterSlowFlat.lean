module

public import NLW.Acoustic.BaseFamilyOuterPrefixReference
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.FiniteClock
import NLW.Acoustic.JetParameter
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import NLW.Acoustic.ShiftedCompletedMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The outgoing coefficients over a flat graph at `α = 0`

(6.9) (Section 6.3) on the slow disks. There the graph is `κ = 1 - s + ε² c₀` up to all orders, so
its speed is one and its angular derivatives, the derivatives of `b₁` and the connection vanish up
to all orders. For such a graph and for `α = 0`, without damping and shift, the matrices of the
finite outgoing system at zero difference are affine in the two numbers `A = 1 / R - κ` and `c = R_κ
/ R²`. This file proves the formulas at `α = 0` for the residual, the tensor and the first
derivatives, and defines the flat matrices. `OuterSlowFlatMatrix` proves that they are the matrices
of the system.
-/

public section

open Matrix
open scoped BigOperators

namespace NLW

local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "L'" => ShiftedAcousticTangentialLetter

/-- At `α = 0` and without damping the outer residual is the leading one. -/
theorem outerSlow_residual_zero (L κ : ℝ) {p : AcousticOuterFirstJet} (hR : p.1 ≠ 0)
    (H : AcousticOuterSecondJet) :
    acousticOuterResidual 0 L κ 0 p H = H 1 + (κ - 1 / p.1) * H 0 + (H 7 + H 9) / 2 + 2 * L := by
  rw [acousticOuterResidual, ScaledAcousticJet.scaledRhs_zero _ _ _ _ hR, ScaledAcousticJet.modelRhs]
  simp only [acousticOuterJet, ScaledAcousticJet.lapG, zero_mul, add_zero]

/-- The physical tensor at `α = 0`. -/
theorem outerSlow_physicalTensor_zero (L κ : ℝ) {p : AcousticOuterFirstJet} (hR : p.1 ≠ 0) :
    acousticOuterPhysicalTensor 0 L κ p =
      !![2 * (κ - 1 / p.1), 1, 0, 0;
         1, 0, 0, 0;
         0, 0, 1 / 2, 0;
         0, 0, 0, 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [acousticOuterPhysicalTensor, acousticOuterSecondSlot, acousticOuterPrincipal,
      outerSlow_residual_zero L κ hR]

/-- The first derivatives of the leading residual at a state: only the velocity
enters, through `R_κ / R²`. -/
theorem outerSlow_firstSecant_zero (L κ : ℝ) {p : AcousticOuterFirstJet} (hR : p.1 ≠ 0)
    (H : AcousticOuterSecondJet) (v : AcousticOuterFirstJet) :
    acousticOuterFirstSecant 0 L κ 0 p p H v = H 0 / p.1 ^ 2 * v.1 := by
  have hf : HasFDerivAt (fun q : AcousticOuterFirstJet => acousticOuterResidual 0 L κ 0 q H)
      ((H 0 / p.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)) p := by
    have hne : ∀ᶠ q : AcousticOuterFirstJet in nhds p, q.1 ≠ 0 :=
      continuous_fst.continuousAt.eventually_ne hR
    have hinv : HasFDerivAt (fun q : AcousticOuterFirstJet => 1 / q.1)
        (-(p.1 ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)) p := by
      have h := (hasDerivAt_inv hR).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => one_div _)
    have h := (((hinv.const_sub κ).mul_const (H 0)).const_add (H 1)).add_const ((H 7 + H 9) / 2)
      |>.add_const (2 * L)
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (hne.mono fun q hq =>
      outerSlow_residual_zero L κ hq H)
    ext <;> simp; ring
  have hc (s : ℝ) : AffineMap.lineMap (k := ℝ) p p s = p := AffineMap.lineMap_same_apply _ _
  rw [acousticOuterFirstSecant]
  simp only [hc, hf.fderiv, intervalIntegral.integral_const, sub_zero, one_smul]
  rfl

/-- The moving frame over the flat graph. -/
private theorem flat_frame (ε : ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) :
    acousticOuterSignedFrame .outgoing ε 1 0 (ε⁻¹ • X) =
      Matrix.of ![![-1, 0, 0, 0, 0], ![0, ε⁻¹, 0, 0, 0],
        ![0, 0, ε⁻¹ * X 0 0, ε⁻¹ * X 0 1, ε⁻¹ * X 0 2],
        ![0, 0, ε⁻¹ * X 1 0, ε⁻¹ * X 1 1, ε⁻¹ * X 1 2]] := by
  let W : Matrix (Fin 3) (Fin 4) ℝ :=
    Matrix.of (Fin.cases (ε⁻¹ • finiteGraphE0) (fun i => Fin.cases 0 ((ε⁻¹ • X) i)))
  have h₀ (i : Fin 3) : acousticOuterSignedFrame .outgoing ε 1 0 (ε⁻¹ • X) i.succ 0 = 0 := by
    change -(W i ⬝ᵥ (0 : Fin 4 → ℝ)) / _ = 0
    simp
  have h₁ (i : Fin 3) (j : Fin 4) :
      acousticOuterSignedFrame .outgoing ε 1 0 (ε⁻¹ • X) i.succ j.succ = W i j := rfl
  have hr (j : Fin 4) : acousticOuterSignedFrame .outgoing ε 1 0 (ε⁻¹ • X) 0 j.succ = 0 := rfl
  have hn : acousticOuterSignedFrame .outgoing ε 1 0 (ε⁻¹ • X) 0 0 = -1 := by
    change (-(1 : ℝ))⁻¹ = -1
    norm_num
  have hc (j : Fin 4) : W 0 j = ε⁻¹ * finiteGraphE0 j := rfl
  have hw (i : Fin 2) (j : Fin 3) : W i.succ j.succ = ε⁻¹ * X i j := rfl
  have hw₀ (i : Fin 2) : W i.succ 0 = 0 := rfl
  ext i j
  refine Fin.cases (Fin.cases ?_ (fun j => ?_) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i
  · exact hn
  · rw [hr]
    fin_cases j <;> rfl
  · rw [h₀]
    fin_cases i <;> rfl
  · rw [h₁]
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [hc]
      fin_cases j <;> simp [finiteGraphE0]
    · refine Fin.cases ?_ (fun j => ?_) j
      · rw [hw₀]
        fin_cases i <;> rfl
      · rw [hw]
        fin_cases i <;> fin_cases j <;> rfl

/-- The Hessian tensor of the section over the flat graph. -/
private theorem flat_tensor {ε : ℝ} (hε : ε ≠ 0) (L κ : ℝ) {p : AcousticOuterFirstJet} (hR : p.1 ≠ 0)
    (X : Matrix (Fin 2) (Fin 3) ℝ) :
    acousticOuterSignedTensor .outgoing ε 1 0 L κ p 0 (ε⁻¹ • X) =
      Matrix.of ![![2 * ε * (1 / p.1 - κ), 1, 0, 0, 0], ![1, 0, 0, 0, 0],
        ![0, 0, -(2 * ε)⁻¹ * (Xᵀ * X) 0 0, -(2 * ε)⁻¹ * (Xᵀ * X) 0 1, -(2 * ε)⁻¹ * (Xᵀ * X) 0 2],
        ![0, 0, -(2 * ε)⁻¹ * (Xᵀ * X) 1 0, -(2 * ε)⁻¹ * (Xᵀ * X) 1 1, -(2 * ε)⁻¹ * (Xᵀ * X) 1 2],
        ![0, 0, -(2 * ε)⁻¹ * (Xᵀ * X) 2 0, -(2 * ε)⁻¹ * (Xᵀ * X) 2 1,
          -(2 * ε)⁻¹ * (Xᵀ * X) 2 2]] := by
  rw [acousticOuterSignedTensor, flat_frame, outerSlow_physicalTensor_zero L κ hR,
    FiniteGraphNormalization.signedResidualScale, acousticOuterSectionTensor]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ] <;>
    field_simp; ring

/-- The time matrix over the flat graph. -/
@[expose] def outerSlowMassMatrix (ε A : ℝ) : Mat :=
  Matrix.diagonal ![1, A, 2 - A * ε ^ 4, 1, 1, 1]

/-- The flux matrices over the flat graph, in the clock direction and in the three
rotation directions. -/
@[expose] noncomputable def outerSlowFluxMatrix (ε A : ℝ) : Fin 4 → Mat :=
  ![!![0, 0, 0, 0, 0, 0;
       0, ε⁻¹ - A * ε ^ 3 / 2, -ε + A * ε ^ 5 / 2, 0, 0, 0;
       0, -ε + A * ε ^ 5 / 2, ε ^ 3 - A * ε ^ 7 / 2, 0, 0, 0;
       0, 0, 0, ε ^ 3 / 2, 0, 0;
       0, 0, 0, 0, ε ^ 3 / 2, 0;
       0, 0, 0, 0, 0, ε ^ 3 / 2],
    !![0, 0, 0, 0, 0, 0;
       0, 0, 0, -(2 * ε)⁻¹, 0, 0;
       0, 0, 0, 0, 0, 0;
       0, -(2 * ε)⁻¹, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0],
    !![0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, -(2 * ε)⁻¹, 0;
       0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0;
       0, -(2 * ε)⁻¹, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0],
    !![0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, -(2 * ε)⁻¹;
       0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0;
       0, -(2 * ε)⁻¹, 0, 0, 0, 0]]

/-- The reaction matrix over the flat graph. The entry `(2 ε)⁻¹` is the equation
`h_t = b₁ u`. -/
@[expose] noncomputable def outerSlowReactionMatrix (ε c : ℝ) : Mat :=
  !![0, (2 * ε)⁻¹, -ε / 2, 0, 0, 0;
     0, -c, c * ε ^ 2, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0]

private theorem pointJet_zero (ε : ℝ) (p : FiniteAcousticPoint) :
    finiteAcousticPointJet .outgoing ε 0 (p.1, 0) = p.prevFirst := by
  simp [finiteAcousticPointJet, finiteGraphOrdinaryVelocity, acousticOuterShiftFirst,
    Matrix.mulVec, dotProduct, show (Fin.cases (0 : ℝ) (fun _ : Fin 4 ↦ 0) : Fin 5 → ℝ) = 0 from
      funext (fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)]

/-- The principal coefficients over the flat graph, with the completed rotation block. -/
private theorem flat_principal {ε : ℝ} (hε : ε ≠ 0) (L κ : ℝ) {p : AcousticOuterFirstJet}
    (hR : p.1 ≠ 0) {X : Matrix (Fin 2) (Fin 3) ℝ} {n : Fin 3 → ℝ}
    (hX : Xᵀ * X + Matrix.vecMulVec n n = 1) :
    let P := acousticOuterPhysicalSignedPrincipal .outgoing ε 1 0 L κ p 0 X
    P.1 = 1 / p.1 - κ ∧ P.2.1 = (fun i => ε⁻¹ * finiteGraphE0 i) ∧
      finiteGraphComplete n P.2.2 = Matrix.diagonal ![0, 1, 1, 1] := by
  intro P
  have hT := flat_tensor hε L κ hR X
  have hb : FiniteGraphNormalization.outgoing.b ε 1 = 1 / (2 * ε) := rfl
  refine ⟨?_, ?_, ?_⟩
  · change FiniteGraphNormalization.outgoing.b ε 1 * _ = _
    rw [hT, hb]
    simp
    field_simp
  · funext i
    change FiniteGraphNormalization.outgoing.b ε 1 * (_ + _) = _
    rw [hT, hb]
    fin_cases i <;> simp [finiteGraphE0]
    field_simp
    norm_num
  · have hg (i j : Fin 3) : (Xᵀ * X) i j + n i * n j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      rw [← hX]
      rfl
    have hM (i j : Fin 4) : finiteGraphComplete n P.2.2 i j =
        -(acousticOuterSignedTensor .outgoing ε 1 0 L κ p 0 (ε⁻¹ • X) i.succ j.succ) /
          FiniteGraphNormalization.outgoing.b ε 1 + finiteGraphKernel n i * finiteGraphKernel n j :=
      rfl
    have hv (a b : Fin 3) : acousticOuterSignedTensor .outgoing ε 1 0 L κ p 0 (ε⁻¹ • X)
        a.succ.succ b.succ.succ = -(2 * ε)⁻¹ * (Xᵀ * X) a b := by
      rw [hT]
      fin_cases a <;> fin_cases b <;> rfl
    ext i j
    refine Fin.cases (Fin.cases ?_ (fun b => ?_) j) (fun a => Fin.cases ?_ (fun b => ?_) j) i
    · rw [hM, hT, hb]
      simp [finiteGraphKernel]
    · rw [hM, hT, hb]
      fin_cases b <;> simp [finiteGraphKernel]
    · rw [hM, hT, hb]
      fin_cases a <;> simp [finiteGraphKernel]
    · rw [hM, hv, hb]
      change -(-(2 * ε)⁻¹ * (Xᵀ * X) a b) / (1 / (2 * ε)) + n a * n b = _
      rw [show -(-(2 * ε)⁻¹ * (Xᵀ * X) a b) / (1 / (2 * ε)) = (Xᵀ * X) a b by field_simp, hg]
      fin_cases a <;> fin_cases b <;> simp [Matrix.diagonal]

/-- The modified matrix over the flat graph. -/
private theorem flat_modified {ε : ℝ} (hε : ε ≠ 0) (A : ℝ) :
    finiteGraphModifiedMatrix ε (FiniteGraphNormalization.outgoing.eta ε) A
        (FiniteGraphNormalization.outgoing.b ε 1) (fun i => ε⁻¹ * finiteGraphE0 i)
        (Matrix.diagonal ![0, 1, 1, 1]) = Matrix.diagonal ![2 - A * ε ^ 4, 1, 1, 1] := by
  have hη : FiniteGraphNormalization.outgoing.eta ε = ε ^ 4 := rfl
  have hb : FiniteGraphNormalization.outgoing.b ε 1 = 1 / (2 * ε) := rfl
  rw [hη, hb]
  ext i j
  rw [finiteGraphModifiedMatrix, finiteGraphJInv, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [finiteGraphShiftedMatrix, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [finiteGraphWeight, finiteGraphE0, Matrix.diagonal]
  field_simp
  ring

end NLW
