module

public import NLW.Acoustic.OuterChartRefLower
public import NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.OuterSlowPoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The connection of a moving graph

Section 6.3, for the proof of (6.9): the first order terms of the scaled equation on the graph
contain the derivatives of the section frame. This file proves two facts used for the traces of this
connection: the clock and the three rotations of the section are linearly dependent on the sphere,
and the rotations are antisymmetric. The traces themselves are computed in `OuterChartRefTraces`
(`outerChartRef_trace_connection`). -/

public section

open Set Matrix
open scoped BigOperators ContDiff InnerProductSpace

namespace NLW

local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Dir" => AcousticPhysicalDirection
local notation "Angles" => ℝ × ℝ

/-- The generators of the section are linearly dependent on the sphere. -/
theorem outerChartRef_kernel_generators (J : ℝ) (Ω : Angles) (y : Space) :
    ∑ j : Fin 3, shiftedRotationKernel y j • acousticPhysicalSectionGenerators J Ω y j.succ.succ = 0 := by
  have h : ∑ j : Fin 3, shiftedRotationKernel y j • acousticOuterRotationVector y j = 0 := by
    ext i
    fin_cases i <;>
      simp [Fin.sum_univ_three, shiftedRotationKernel, acousticOuterRotationVector] <;> ring
  have h₁ (j : Fin 3) : shiftedRotationKernel y j • acousticPhysicalSectionGenerators J Ω y j.succ.succ =
      ((0, ((0, 0), J⁻¹ • (shiftedRotationKernel y j • acousticOuterRotationVector y j))) : Phys) := by
    change shiftedRotationKernel y j • ((0, ((0, 0), J⁻¹ • acousticOuterRotationVector y j)) : Phys) = _
    refine Prod.ext (mul_zero _) (Prod.ext (Prod.ext (mul_zero _) (mul_zero _)) ?_)
    exact smul_comm _ _ _
  rw [Finset.sum_congr rfl fun j _ ↦ h₁ j]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum, Prod.fst_sum]
  · rw [Prod.snd_sum, Prod.snd_sum]
    change ∑ j : Fin 3, J⁻¹ • (shiftedRotationKernel y j • acousticOuterRotationVector y j) = 0
    rw [← Finset.smul_sum, h, smul_zero]

/-- The rotations are antisymmetric. -/
theorem outerChartRef_rotation_self (v : Space) (j : Fin 3) :
    ⟪acousticOuterRotationVector v j, v⟫_ℝ = 0 := by
  simp [acousticOuterRotationVector, inner_sub_left, real_inner_smul_left,
    EuclideanSpace.inner_single_left]
  ring

variable {ε J : ℝ} {Ω : Angles} {speed : Phys → ℝ} {shear : Phys → Fin 4 → ℝ} {x : Phys}

/-- The first column of the section at a fixed physical direction. -/
private theorem column_zero (v : Dir) (z : Phys) :
    acousticPhysicalSignedColumns .outgoing ε (speed z) (shear z) z.2.2 0 v =
      (-speed z)⁻¹ * v.1.1 - ε⁻¹ * ((-speed z)⁻¹ * shear z 0) * v.1.2 -
        ε⁻¹ * ∑ j : Fin 3, ((-speed z)⁻¹ * shear z j.succ) *
          ⟪acousticOuterRotationVector z.2.2 j, v.2⟫_ℝ := by
  change (-speed z)⁻¹ * (v.1.1 - (∑ k, shear z k • acousticPhysicalTangentialColumns ε z.2.2 k) v) = _
  rw [Fin.sum_univ_succ]
  change (-speed z)⁻¹ * (v.1.1 - (shear z 0 * (ε⁻¹ * v.1.2) +
    (∑ j : Fin 3, shear z j.succ • acousticPhysicalTangentialColumns ε z.2.2 j.succ) v)) = _
  have h : (∑ j : Fin 3, shear z j.succ • acousticPhysicalTangentialColumns ε z.2.2 j.succ) v =
      ∑ j : Fin 3, shear z j.succ * (ε⁻¹ * ⟪acousticOuterRotationVector z.2.2 j, v.2⟫_ℝ) := by
    simp only [FunLike.coe_sum, Finset.sum_apply]
    rfl
  rw [h, mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum]
  have h' : ∑ j : Fin 3, (-speed z)⁻¹ * (shear z j.succ * (ε⁻¹ * ⟪acousticOuterRotationVector z.2.2 j, v.2⟫_ℝ)) =
      ∑ j : Fin 3, ε⁻¹ * ((-speed z)⁻¹ * shear z j.succ * ⟪acousticOuterRotationVector z.2.2 j, v.2⟫_ℝ) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h']
  ring

private theorem hasFDerivAt_rotation_inner (j : Fin 3) (v : Space) (z : Phys) :
    HasFDerivAt (fun z : Phys ↦ ⟪acousticOuterRotationVector z.2.2 j, v⟫_ℝ)
      ((innerSL ℝ v).comp ((((EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
        (EuclideanSpace.basisFun (Fin 3) ℝ (j + 1))) - ((EuclideanSpace.proj (𝕜 := ℝ) (j + 1)).smulRight
          (EuclideanSpace.basisFun (Fin 3) ℝ j))).comp ((ContinuousLinearMap.snd ℝ Angles Space).comp
            (ContinuousLinearMap.snd ℝ ℝ (Angles × Space))))) z := by
  let T : Phys →L[ℝ] ℝ := (innerSL ℝ v).comp ((((EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
        (EuclideanSpace.basisFun (Fin 3) ℝ (j + 1))) - ((EuclideanSpace.proj (𝕜 := ℝ) (j + 1)).smulRight
          (EuclideanSpace.basisFun (Fin 3) ℝ j))).comp ((ContinuousLinearMap.snd ℝ Angles Space).comp
            (ContinuousLinearMap.snd ℝ ℝ (Angles × Space))))
  have h : (fun z : Phys ↦ ⟪acousticOuterRotationVector z.2.2 j, v⟫_ℝ) = T :=
    funext fun z ↦ (real_inner_comm (acousticOuterRotationVector z.2.2 j) v).symm
  rw [h]
  exact T.hasFDerivAt

private theorem fderiv_rotation_inner (j : Fin 3) (v : Space) (z w : Phys) :
    fderiv ℝ (fun z : Phys ↦ ⟪acousticOuterRotationVector z.2.2 j, v⟫_ℝ) z w =
      ⟪acousticOuterRotationVector w.2.2 j, v⟫_ℝ := by
  rw [(hasFDerivAt_rotation_inner j v z).fderiv]
  exact real_inner_comm (acousticOuterRotationVector w.2.2 j) v

/-- The connection at fixed directions is the derivative of the coefficient. -/
private theorem connection_apply (b : Fin 5) (hF : DifferentiableAt ℝ (fun v : Phys ↦
      acousticPhysicalSignedColumns .outgoing ε (speed v) (shear v) v.2.2 b) x) (u v : Dir) :
    acousticPhysicalConnection .outgoing ε J Ω speed shear x b u v =
      fderiv ℝ (fun z : Phys ↦ acousticPhysicalSignedColumns .outgoing ε (speed z) (shear z) z.2.2 b v) x
        (acousticPhysicalSectionVelocity .outgoing ε J Ω (speed x) (shear x) x.2.2 u) := by
  have h := (hF.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv
  rw [h]
  simp [acousticPhysicalConnection, acousticPhysicalConnectionTensor]

/-- The velocity of the section in a physical direction. -/
private theorem velocity_apply (d : ℝ) (sh : Fin 4 → ℝ) (y : Space) (u : Dir) :
    acousticPhysicalSectionVelocity .outgoing ε J Ω d sh y u =
      acousticPhysicalSignedColumns .outgoing ε d sh y 0 u • acousticPhysicalSectionGenerators J Ω y 0 +
        ((ε⁻¹ * u.1.2) • acousticPhysicalSectionGenerators J Ω y 1 +
          ∑ j : Fin 3, (ε⁻¹ * ⟪acousticOuterRotationVector y j, u.2⟫_ℝ) •
            acousticPhysicalSectionGenerators J Ω y j.succ.succ) := by
  simp only [acousticPhysicalSectionVelocity, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  rfl

/-- The derivative of the first column at a fixed direction. -/
private theorem fderiv_column_zero (hr : DifferentiableAt ℝ (fun z ↦ (-speed z)⁻¹) x)
    (hS : ∀ k, DifferentiableAt ℝ (fun z ↦ (-speed z)⁻¹ * shear z k) x) (v : Dir) (w : Phys) :
    fderiv ℝ (fun z : Phys ↦ acousticPhysicalSignedColumns .outgoing ε (speed z) (shear z) z.2.2 0 v) x w =
      fderiv ℝ (fun z ↦ (-speed z)⁻¹) x w * v.1.1 -
        ε⁻¹ * fderiv ℝ (fun z ↦ (-speed z)⁻¹ * shear z 0) x w * v.1.2 -
        ε⁻¹ * ∑ j : Fin 3, (fderiv ℝ (fun z ↦ (-speed z)⁻¹ * shear z j.succ) x w *
          ⟪acousticOuterRotationVector x.2.2 j, v.2⟫_ℝ +
            ((-speed x)⁻¹ * shear x j.succ) * ⟪acousticOuterRotationVector w.2.2 j, v.2⟫_ℝ) := by
  have h₁ := (hr.hasFDerivAt.mul_const v.1.1).sub (((hS 0).hasFDerivAt.const_mul ε⁻¹).mul_const v.1.2)
  have h₂ (j : Fin 3) := (hS j.succ).hasFDerivAt.mul (hasFDerivAt_rotation_inner j v.2 x)
  have h₃ := h₁.sub ((HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ h₂ j).const_mul ε⁻¹)
  have h₄ : (fun z : Phys ↦ acousticPhysicalSignedColumns .outgoing ε (speed z) (shear z) z.2.2 0 v) = _ :=
    funext fun z ↦ column_zero v z
  rw [h₄]
  refine (congrArg (fun T : Phys →L[ℝ] ℝ ↦ T w) h₃.fderiv).trans ?_
  simp only [sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, add_apply, smul_eq_mul]
  have h₅ (j : Fin 3) := fderiv_rotation_inner j v.2 x w
  simp only [(hasFDerivAt_rotation_inner _ v.2 x).fderiv] at h₅
  simp only [h₅]
  have h₆ : ∑ j : Fin 3, ((-speed x)⁻¹ * shear x j.succ * ⟪acousticOuterRotationVector w.2.2 j, v.2⟫_ℝ +
      ⟪acousticOuterRotationVector x.2.2 j, v.2⟫_ℝ *
        fderiv ℝ (fun z ↦ (-speed z)⁻¹ * shear z j.succ) x w) =
      ∑ j : Fin 3, (fderiv ℝ (fun z ↦ (-speed z)⁻¹ * shear z j.succ) x w *
          ⟪acousticOuterRotationVector x.2.2 j, v.2⟫_ℝ +
            ((-speed x)⁻¹ * shear x j.succ) * ⟪acousticOuterRotationVector w.2.2 j, v.2⟫_ℝ) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h₆]
  ring

end NLW
