module

public import NLW.Acoustic.OuterSlowGraphFrame
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.OuterSlowRetract
import NLW.Acoustic.ShiftedOuterSystemRealization
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The connection of the moving section, entry by entry

Section 6.3, for the proof of (6.9). An entry of a connection column is a sum over the five section
vectors. For the four tangential columns only the derivatives of the rotations along the rotations
divided by `J` occur, with a factor `1 / J`. For the first column every term contains the shear or a
derivative of the speed or of the shear. The identities are exact.
-/

public section

open Set
open scoped ContDiff InnerProductSpace

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Dir" => AcousticPhysicalDirection

/-- The tangential columns without their factor `1 / ε`. -/
noncomputable def outerSlowTangent (k : Fin 4) (y : Space) (e : Dir) : ℝ :=
  Fin.cases (motive := fun _ ↦ ℝ) e.1.2 (fun l ↦ ⟪acousticOuterRotationVector y l, e.2⟫_ℝ) k

/-- The derivatives of the tangential columns along the section vectors, without the factors
`1 / ε` and `1 / J`. -/
noncomputable def outerSlowBracket (a : Fin 5) (k : Fin 4) (y w : Space) : ℝ :=
  Fin.cases (motive := fun _ ↦ ℝ) 0 (fun a ↦ Fin.cases (motive := fun _ ↦ ℝ) 0
    (fun m ↦ Fin.cases (motive := fun _ ↦ ℝ) 0 (fun l ↦
      ⟪acousticOuterRotationVector (acousticOuterRotationVector y m) l, w⟫_ℝ) k) a) a

theorem outerSlow_column_eq (ε : ℝ) (k : Fin 4) (y : Space) (e : Dir) :
    acousticPhysicalTangentialColumns ε y k e = ε⁻¹ * outerSlowTangent k y e := by
  refine Fin.cases ?_ (fun l ↦ ?_) k <;> rfl

variable {ε J : ℝ} {Ω : Angles}

/-- The columns of the signed section frame at a direction. -/
theorem outerSlow_signedColumn_zero (speed : ℝ) (shear : Fin 4 → ℝ) (y : Space) (e : Dir) :
    acousticPhysicalSignedColumns .outgoing ε speed shear y 0 e =
      -(speed⁻¹ * (e.1.1 - ∑ k, shear k * (ε⁻¹ * outerSlowTangent k y e))) := by
  have h : acousticPhysicalSignedColumns .outgoing ε speed shear y 0 e =
      (-speed)⁻¹ * (e.1.1 - (∑ k, shear k • acousticPhysicalTangentialColumns ε y k) e) := rfl
  rw [h, inv_neg, neg_mul, FunLike.coe_sum, Finset.sum_apply]
  simp only [← outerSlow_column_eq]
  rfl

theorem outerSlow_signedColumn_succ (speed : ℝ) (shear : Fin 4 → ℝ) (y : Space) (k : Fin 4) (e : Dir) :
    acousticPhysicalSignedColumns .outgoing ε speed shear y k.succ e = ε⁻¹ * outerSlowTangent k y e :=
  outerSlow_column_eq ε k y e

/-- A rotation vector as a linear map of the point. -/
private noncomputable def rotationMap (l : Fin 3) : Space →L[ℝ] Space :=
  (EuclideanSpace.proj (𝕜 := ℝ) l).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ (l + 1)) -
    (EuclideanSpace.proj (𝕜 := ℝ) (l + 1)).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ l)

private theorem rotationMap_apply (l : Fin 3) (y : Space) :
    rotationMap l y = acousticOuterRotationVector y l := by rfl

/-- The derivative of a tangential column along a section vector. -/
private theorem hasFDerivAt_tangent (k : Fin 4) (e : Dir) (x : Phys) : ∃ L : Phys →L[ℝ] ℝ,
    HasFDerivAt (fun v : Phys ↦ outerSlowTangent k v.2.2 e) L x ∧
      ∀ a, L (acousticPhysicalSectionGenerators J Ω x.2.2 a) = J⁻¹ * outerSlowBracket a k x.2.2 e.2 := by
  refine Fin.cases ?_ (fun l ↦ ?_) k
  · refine ⟨0, hasFDerivAt_const e.1.2 x, fun a ↦ ?_⟩
    have h : outerSlowBracket a 0 x.2.2 e.2 = 0 := by
      refine Fin.cases rfl (fun a ↦ Fin.cases rfl (fun m ↦ rfl) a) a
    rw [h, mul_zero]
    rfl
  · let S : Phys →L[ℝ] Space := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space).comp
      (ContinuousLinearMap.snd ℝ ℝ E)
    let L : Phys →L[ℝ] ℝ := ((innerSL ℝ e.2).comp (rotationMap l)).comp S
    have hL (v : Phys) : L v = ⟪acousticOuterRotationVector v.2.2 l, e.2⟫_ℝ := by
      change ⟪e.2, rotationMap l v.2.2⟫_ℝ = _
      rw [rotationMap_apply, real_inner_comm]
    refine ⟨L, ?_, fun a ↦ ?_⟩
    · exact L.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ (hL v).symm)
    · have h₀ (z : ℝ × (ℝ × ℝ)) : L (z.1, (z.2, 0)) = 0 := by
        change ⟪e.2, rotationMap l 0⟫_ℝ = 0
        rw [map_zero, inner_zero_right]
      refine Fin.cases ?_ (fun a ↦ Fin.cases ?_ (fun m ↦ ?_) a) a
      · exact (h₀ (1, (0, 0))).trans (mul_zero _).symm
      · exact (h₀ (0, Ω)).trans (mul_zero _).symm
      · change ⟪e.2, rotationMap l (J⁻¹ • acousticOuterRotationVector x.2.2 m)⟫_ℝ =
          J⁻¹ * ⟪acousticOuterRotationVector (acousticOuterRotationVector x.2.2 m) l, e.2⟫_ℝ
        rw [map_smul, real_inner_smul_right, rotationMap_apply, real_inner_comm]

variable {speed : Phys → ℝ} {shear : Phys → Fin 4 → ℝ}

/-- An entry of the connection as a sum over the section vectors. -/
private theorem connection_sum (hs : ContDiff ℝ ∞ speed) (hS : ContDiff ℝ ∞ shear)
    (hne : ∀ x, speed x ≠ 0) (x : Phys) (b : Fin 5) (e e' : Dir) :
    acousticPhysicalConnection .outgoing ε J Ω speed shear x b e e' =
      ∑ a, acousticPhysicalSignedColumns .outgoing ε (speed x) (shear x) x.2.2 a e *
        fderiv ℝ (fun v ↦ acousticPhysicalSignedColumns .outgoing ε (speed v) (shear v) v.2.2 b e') x
          (acousticPhysicalSectionGenerators J Ω x.2.2 a) := by
  let F := fun v ↦ acousticPhysicalSignedColumns .outgoing ε (speed v) (shear v) v.2.2 b
  have hF : ContDiff ℝ ∞ F := contDiffOn_univ.mp
    (contDiffOn_acousticPhysicalSignedColumns .outgoing ε hs.contDiffOn hS.contDiffOn
      (fun x _ ↦ neg_ne_zero.mpr (hne x)) b)
  have h₁ := (((ContinuousLinearMap.apply ℝ ℝ e').hasFDerivAt).comp x
    (hF.differentiable (by simp) x).hasFDerivAt).fderiv
  have h₂ (v : Phys) : fderiv ℝ (fun v ↦ F v e') x v = fderiv ℝ F x v e' :=
    congrFun (congrArg DFunLike.coe h₁) v
  change fderiv ℝ F x (acousticPhysicalSectionVelocity .outgoing ε J Ω (speed x) (shear x) x.2.2 e) e' = _
  rw [← h₂, acousticPhysicalSectionVelocity, FunLike.coe_sum, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact map_smul (fderiv ℝ (fun v ↦ F v e') x)
    (acousticPhysicalSignedColumns .outgoing ε (speed x) (shear x) x.2.2 a e)
    (acousticPhysicalSectionGenerators J Ω x.2.2 a)

/-- The connection of a tangential column has the factor `1 / J`. -/
theorem outerSlow_connection_succ (hs : ContDiff ℝ ∞ speed) (hS : ContDiff ℝ ∞ shear)
    (hne : ∀ x, speed x ≠ 0) (x : Phys) (k : Fin 4) (e e' : Dir) :
    acousticPhysicalConnection .outgoing ε J Ω speed shear x k.succ e e' =
      ∑ a, acousticPhysicalSignedColumns .outgoing ε (speed x) (shear x) x.2.2 a e *
        (ε⁻¹ * (J⁻¹ * outerSlowBracket a k x.2.2 e'.2)) := by
  rw [connection_sum hs hS hne]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg _ ?_
  obtain ⟨L, hL, hLa⟩ := hasFDerivAt_tangent (J := J) (Ω := Ω) k e' x
  have h : (fun v ↦ acousticPhysicalSignedColumns .outgoing ε (speed v) (shear v) v.2.2 k.succ e') =
      fun v ↦ ε⁻¹ * outerSlowTangent k v.2.2 e' := funext fun v ↦ outerSlow_signedColumn_succ _ _ _ k e'
  rw [h, (hL.const_mul ε⁻¹).fderiv]
  exact congrArg (ε⁻¹ * ·) (hLa a)

/-- The connection of the first column. Every term contains the shear, or a derivative of the speed
or of the shear along a section vector. -/
theorem outerSlow_connection_zero (hs : ContDiff ℝ ∞ speed) (hS : ContDiff ℝ ∞ shear)
    (hne : ∀ x, speed x ≠ 0) (x : Phys) (e e' : Dir) :
    acousticPhysicalConnection .outgoing ε J Ω speed shear x 0 e e' =
      ∑ a, acousticPhysicalSignedColumns .outgoing ε (speed x) (shear x) x.2.2 a e *
        (((speed x)⁻¹ * (speed x)⁻¹ * fderiv ℝ speed x (acousticPhysicalSectionGenerators J Ω x.2.2 a)) *
            (e'.1.1 - ∑ k, shear x k * (ε⁻¹ * outerSlowTangent k x.2.2 e')) +
          (speed x)⁻¹ * ∑ k,
            (fderiv ℝ (fun v ↦ shear v k) x (acousticPhysicalSectionGenerators J Ω x.2.2 a) *
                (ε⁻¹ * outerSlowTangent k x.2.2 e') +
              shear x k * (ε⁻¹ * (J⁻¹ * outerSlowBracket a k x.2.2 e'.2)))) := by
  rw [connection_sum hs hS hne]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg _ ?_
  choose L hL hLa using fun k ↦ hasFDerivAt_tangent (J := J) (Ω := Ω) k e' x
  have h : (fun v ↦ acousticPhysicalSignedColumns .outgoing ε (speed v) (shear v) v.2.2 0 e') =
      fun v ↦ -((speed v)⁻¹ * (e'.1.1 - ∑ k, shear v k * (ε⁻¹ * outerSlowTangent k v.2.2 e'))) :=
    funext fun v ↦ outerSlow_signedColumn_zero _ _ _ e'
  have h₁ := (hs.differentiable (by simp) x).hasFDerivAt
  have h₂ (k : Fin 4) : HasFDerivAt (fun v ↦ shear v k) (fderiv ℝ (fun v ↦ shear v k) x) x :=
    ((contDiff_pi.mp hS k).differentiable (by simp) x).hasFDerivAt
  have h₃ (k : Fin 4) := (h₂ k).mul ((hL k).const_mul ε⁻¹)
  have h₄ := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ h₃ k
  have h₅ := (hasDerivAt_inv (hne x)).comp_hasFDerivAt x h₁
  have h₆ := ((h₅.mul ((hasFDerivAt_const e'.1.1 x).sub h₄)).neg).fderiv
  set Z := acousticPhysicalSectionGenerators J Ω x.2.2 a
  rw [h]
  refine (congrFun (congrArg DFunLike.coe h₆) Z).trans ?_
  set τ := fun k ↦ fderiv ℝ (fun v ↦ shear v k) x Z
  set σ := fderiv ℝ speed x Z
  have h₇ : (∑ k, (shear x k • ε⁻¹ • L k + (ε⁻¹ * outerSlowTangent k x.2.2 e') •
      fderiv ℝ (fun v ↦ shear v k) x)) Z = ∑ k, (τ k * (ε⁻¹ * outerSlowTangent k x.2.2 e') +
        shear x k * (ε⁻¹ * (J⁻¹ * outerSlowBracket a k x.2.2 e'.2))) := by
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change shear x k * (ε⁻¹ * L k Z) + (ε⁻¹ * outerSlowTangent k x.2.2 e') * τ k = _
    rw [hLa k]
    ring
  change -((speed x)⁻¹ * ((0 : ℝ) - (∑ k, (shear x k • ε⁻¹ • L k +
    (ε⁻¹ * outerSlowTangent k x.2.2 e') • fderiv ℝ (fun v ↦ shear v k) x)) Z) +
      (e'.1.1 - ∑ k, shear x k * (ε⁻¹ * outerSlowTangent k x.2.2 e')) * (-(speed x ^ 2)⁻¹ * σ)) = _
  rw [h₇, sq, mul_inv]
  ring

end NLW
