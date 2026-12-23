module

public import NLW.Acoustic.OuterSlowFlat
import all NLW.Acoustic.BaseFamilyOuterGraphPointwise
import all NLW.Acoustic.OuterSlowFlat
import all NLW.Acoustic.FiniteNonlinearGalerkin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The principal matrices of the outgoing system over a general graph

Section 6.3, (6.9), on the angular charts. At `α = 0` the time coefficient, the transport and the
modified matrix of the finite outgoing system are explicit functions of `ε`, of the speed `d_B` and
the gradient of the graph and of the velocity. The rotation frame enters only through the projection
to the tangent plane.
-/

public section

open Matrix
open scoped BigOperators

namespace NLW

/-- The tangential part of the angular gradient of the graph in the three rotations. -/
@[expose] def outerChartRefSlope (X : Matrix (Fin 2) (Fin 3) ℝ) (YB : Fin 4 → ℝ) (j : Fin 3) : ℝ :=
  ∑ i, X i j * ∑ k, X i k * YB k.succ

/-- The time coefficient `1 / R - κ + ∂_Ω B / ε - |∇B|² / (4 ε²)`. -/
@[expose] noncomputable def outerChartRefTime (ε κ R : ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ)
    (YB : Fin 4 → ℝ) : ℝ :=
  1 / R - κ + ε⁻¹ * YB 0 - ((ε⁻¹ * ∑ k, X 0 k * YB k.succ) ^ 2 +
    (ε⁻¹ * ∑ k, X 1 k * YB k.succ) ^ 2) / 4

/-- The transport `d_B ∂_Ω / ε - d_B ∇B / (2 ε²)`. -/
@[expose] noncomputable def outerChartRefTransport (ε d : ℝ) (g : Fin 3 → ℝ) : Fin 4 → ℝ :=
  Fin.cases (d * ε⁻¹) fun j ↦ -(d * g j) / (2 * ε ^ 2)

/-- The modified matrix. -/
@[expose] noncomputable def outerChartRefModified (ε A : ℝ) (g : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2 - A * ε ^ 4, -(ε * g 0) / 2, -(ε * g 1) / 2, -(ε * g 2) / 2;
     -(ε * g 0) / 2, 1, 0, 0;
     -(ε * g 1) / 2, 0, 1, 0;
     -(ε * g 2) / 2, 0, 0, 1]

/-- The Hessian tensor of the section over a general graph at `α = 0`. -/
theorem outerChartRef_tensor {ε d : ℝ} (hε : ε ≠ 0) (hd : d ≠ 0) (L κ : ℝ) {p : AcousticOuterFirstJet}
    (hR : p.1 ≠ 0) (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) :
    let C := acousticOuterSignedTensor .outgoing ε d 0 L κ p YB (ε⁻¹ • X)
    let g := outerChartRefSlope X YB
    C 0 0 = 2 * ε / d * outerChartRefTime ε κ p.1 X YB ∧ C 0 1 = 1 ∧ C 1 0 = 1 ∧ C 1 1 = 0 ∧
      (∀ j : Fin 3, C 0 j.succ.succ = -(g j) / (2 * ε) ∧ C j.succ.succ 0 = -(g j) / (2 * ε) ∧
        C 1 j.succ.succ = 0 ∧ C j.succ.succ 1 = 0) ∧
      ∀ i j : Fin 3, C i.succ.succ j.succ.succ = -d / (2 * ε) * (Xᵀ * X) i j := by
  intro C g
  have hC : C = -(d * ε) • acousticOuterSectionTensor
      !![2 * (κ - 1 / p.1), 1, 0, 0; 1, 0, 0, 0; 0, 0, 1 / 2, 0; 0, 0, 0, 1 / 2]
      (acousticOuterSignedFrame .outgoing ε d YB (ε⁻¹ • X)) := by
    simp only [C, acousticOuterSignedTensor, outerSlow_physicalTensor_zero L κ hR]
    rfl
  rw [acousticOuterSignedFrame_outgoing_eq] at hC
  refine ⟨?_, ?_, ?_, ?_, fun j ↦ ⟨?_, ?_, ?_, ?_⟩, fun i j ↦ ?_⟩
  · rw [hC]
    simp [acousticOuterSectionTensor, Matrix.mul_apply, Fin.sum_univ_succ, outerChartRefTime]
    field_simp
    ring
  · rw [hC]
    simp [acousticOuterSectionTensor, Matrix.mul_apply, Fin.sum_univ_succ]
    field_simp
  · rw [hC]
    simp [acousticOuterSectionTensor, Matrix.mul_apply, Fin.sum_univ_succ]
    field_simp
  · rw [hC]
    simp [acousticOuterSectionTensor, Matrix.mul_apply, Fin.sum_univ_succ]
  · rw [hC]
    fin_cases j <;>
      simp [acousticOuterSectionTensor, Matrix.mul_apply, Fin.sum_univ_succ, g, outerChartRefSlope] <;>
      field_simp <;> ring
  · rw [hC]
    fin_cases j <;>
      simp [acousticOuterSectionTensor, Matrix.mul_apply, Fin.sum_univ_succ, g, outerChartRefSlope] <;>
      field_simp <;> ring
  · rw [hC]
    fin_cases j <;> simp [acousticOuterSectionTensor, Matrix.mul_apply, Fin.sum_univ_succ]
  · rw [hC]
    fin_cases j <;> simp [acousticOuterSectionTensor, Matrix.mul_apply, Fin.sum_univ_succ]
  · rw [hC]
    fin_cases i <;> fin_cases j <;>
      simp [acousticOuterSectionTensor, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      field_simp

/-- Section 6.3: the principal coefficients over a general graph at `α = 0`, with the completed
rotation block. -/
theorem outerChartRef_principal {ε d : ℝ} (hε : ε ≠ 0) (hd : d ≠ 0) (L κ : ℝ)
    {p : AcousticOuterFirstJet} (hR : p.1 ≠ 0) (YB : Fin 4 → ℝ) {X : Matrix (Fin 2) (Fin 3) ℝ}
    {n : Fin 3 → ℝ} (hX : Xᵀ * X + Matrix.vecMulVec n n = 1) :
    let P := acousticOuterPhysicalSignedPrincipal .outgoing ε d 0 L κ p YB X
    P.1 = outerChartRefTime ε κ p.1 X YB ∧
      P.2.1 = outerChartRefTransport ε d (outerChartRefSlope X YB) ∧
      finiteGraphComplete n P.2.2 = Matrix.diagonal ![0, 1, 1, 1] := by
  intro P
  obtain ⟨h₀₀, h₀₁, h₁₀, h₁₁, hj, hij⟩ := outerChartRef_tensor hε hd L κ hR YB X
  have hb : FiniteGraphNormalization.outgoing.b ε d = d / (2 * ε) := rfl
  refine ⟨?_, ?_, ?_⟩
  · change FiniteGraphNormalization.outgoing.b ε d * _ = _
    rw [h₀₀, hb]
    field_simp
  · funext i
    change FiniteGraphNormalization.outgoing.b ε d *
      (acousticOuterSignedTensor .outgoing ε d 0 L κ p YB (ε⁻¹ • X) 0 i.succ +
        acousticOuterSignedTensor .outgoing ε d 0 L κ p YB (ε⁻¹ • X) i.succ 0) = _
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change _ * (acousticOuterSignedTensor .outgoing ε d 0 L κ p YB (ε⁻¹ • X) 0 1 +
        acousticOuterSignedTensor .outgoing ε d 0 L κ p YB (ε⁻¹ • X) 1 0) = d * ε⁻¹
      rw [h₀₁, h₁₀, hb]
      field_simp
      norm_num
    · change _ = -(d * outerChartRefSlope X YB j) / (2 * ε ^ 2)
      rw [(hj j).1, (hj j).2.1, hb]
      field_simp
      ring
  · have hg (i j : Fin 3) : (Xᵀ * X) i j + n i * n j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      rw [← hX]
      rfl
    have hM (i j : Fin 4) : finiteGraphComplete n P.2.2 i j =
        -(acousticOuterSignedTensor .outgoing ε d 0 L κ p YB (ε⁻¹ • X) i.succ j.succ) /
          FiniteGraphNormalization.outgoing.b ε d + finiteGraphKernel n i * finiteGraphKernel n j :=
      rfl
    ext i j
    refine Fin.cases (Fin.cases ?_ (fun b ↦ ?_) j) (fun a ↦ Fin.cases ?_ (fun b ↦ ?_) j) i
    · rw [hM]
      change -(acousticOuterSignedTensor .outgoing ε d 0 L κ p YB (ε⁻¹ • X) 1 1) / _ + 0 * 0 = 0
      rw [h₁₁]
      simp
    · rw [hM]
      change -(acousticOuterSignedTensor .outgoing ε d 0 L κ p YB (ε⁻¹ • X) 1 b.succ.succ) / _ +
        0 * n b = _
      rw [(hj b).2.2.1]
      fin_cases b <;> simp
    · rw [hM]
      change -(acousticOuterSignedTensor .outgoing ε d 0 L κ p YB (ε⁻¹ • X) a.succ.succ 1) / _ +
        n a * 0 = _
      rw [(hj a).2.2.2]
      fin_cases a <;> simp
    · rw [hM, hij, hb]
      change -(-d / (2 * ε) * (Xᵀ * X) a b) / (d / (2 * ε)) + n a * n b = _
      rw [show -(-d / (2 * ε) * (Xᵀ * X) a b) / (d / (2 * ε)) = (Xᵀ * X) a b by field_simp, hg]
      fin_cases a <;> fin_cases b <;> simp [Matrix.diagonal]

/-- The modified matrix over a general graph. -/
theorem outerChartRef_modified {ε d : ℝ} (hε : ε ≠ 0) (hd : d ≠ 0) (A : ℝ) (g : Fin 3 → ℝ) :
    finiteGraphModifiedMatrix ε (FiniteGraphNormalization.outgoing.eta ε) A
        (FiniteGraphNormalization.outgoing.b ε d) (outerChartRefTransport ε d g)
        (Matrix.diagonal ![0, 1, 1, 1]) = outerChartRefModified ε A g := by
  have hη : FiniteGraphNormalization.outgoing.eta ε = ε ^ 4 := rfl
  have hb : FiniteGraphNormalization.outgoing.b ε d = d / (2 * ε) := rfl
  have h₀ : outerChartRefTransport ε d g 0 = d * ε⁻¹ := rfl
  have h₁ (j : Fin 3) : outerChartRefTransport ε d g j.succ = -(d * g j) / (2 * ε ^ 2) := rfl
  have e₁ : outerChartRefTransport ε d g 1 = -(d * g 0) / (2 * ε ^ 2) := h₁ 0
  have e₂ : outerChartRefTransport ε d g 2 = -(d * g 1) / (2 * ε ^ 2) := h₁ 1
  have e₃ : outerChartRefTransport ε d g 3 = -(d * g 2) / (2 * ε ^ 2) := h₁ 2
  rw [hη, hb]
  ext i j
  rw [finiteGraphModifiedMatrix, finiteGraphJInv, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [finiteGraphShiftedMatrix, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [finiteGraphWeight, finiteGraphE0, Matrix.diagonal, outerChartRefModified, h₀, e₁, e₂, e₃] <;>
    field_simp
  ring

end NLW
