module

public import NLW.Acoustic.VanishCloseRayGeomFrame

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The spatial jet of the ray coefficients in round coordinates

(7.13). The derivatives `∂_r` and `∇_s` of the coefficients are at fixed torus phase, `∂_r` at fixed
direction and `∇_s` at fixed `r`. They are read through the vector field `rayGeomLift J f z (r, w)`,
the spatial vector which moves the outer coordinate by `r` and the point of the sphere of radius `J`
by the tangent part of `w`.

* `rayGeomChart`: the position `(r, y)`, with differential `fderiv_rayGeomChart`.
* `rayGeomLift`, `fderiv_rayGeomChart_lift`: the right inverse of this differential.
* `rayGeomPacketJet`: the jet used by `packet_ray_cosine_gt_of_control` and
  `round_outer_slope_ge`.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "Base" => TorusPhase × Space
local notation "Round" => ℝ × Space

/-- The tangential projection as a linear map. -/
@[expose] def rayGeomTangentL (y : Space) : Space →L[ℝ] Space :=
  ContinuousLinearMap.id ℝ Space - (‖y‖ ^ 2)⁻¹ • (innerSL ℝ y).smulRight y

theorem rayGeomTangentL_apply (y u : Space) : rayGeomTangentL y u = rayGeomTangent y u := by
  change u - (‖y‖ ^ 2)⁻¹ • (⟪y, u⟫_ℝ • y) = u - (⟪y, u⟫_ℝ / ‖y‖ ^ 2) • y
  rw [smul_smul, div_eq_inv_mul]

/-- The new position: the outer coordinate and the point on the sphere of radius `J`. -/
@[expose] def rayGeomChart (J : ℝ) (f : Base → ℝ) (z : Base) : Round :=
  (pathOuterCoordinate f z, (J * ‖z.2‖⁻¹) • z.2)

/-- The spatial vector over a displacement of the new position. -/
@[expose] def rayGeomLift (J : ℝ) (f : Base → ℝ) (z : Base) : Round →L[ℝ] Space :=
  let D := pathOuterGradient (rayGeomJet f z) z.2
  let T := (‖z.2‖ / J) • (rayGeomTangentL z.2).comp (ContinuousLinearMap.snd ℝ ℝ Space)
  T + ((⟪z.2, D⟫_ℝ)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ Space - (innerSL ℝ D).comp T)).smulRight z.2

variable {J : ℝ} {f : Base → ℝ} {z : Base}

theorem rayGeomLift_apply (J : ℝ) (f : Base → ℝ) (z : Base) (r : ℝ) (w : Space) :
    let D := pathOuterGradient (rayGeomJet f z) z.2
    rayGeomLift J f z (r, w) = (‖z.2‖ / J) • rayGeomTangent z.2 w +
      ((⟪z.2, D⟫_ℝ)⁻¹ * (r - ⟪D, (‖z.2‖ / J) • rayGeomTangent z.2 w⟫_ℝ)) • z.2 := by
  rw [← rayGeomTangentL_apply]
  rfl

/-- The chart is `C³` off the center. -/
theorem contDiffAt_rayGeomChart (J : ℝ) (hf : ContDiff ℝ 3 f) (hz : z.2 ≠ 0) :
    ContDiffAt ℝ 3 (rayGeomChart J f) z := by
  have hn : ContDiffAt ℝ 3 (fun z : Base ↦ ‖z.2‖) z := contDiffAt_snd.norm ℝ hz
  have hn₀ : ‖z.2‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hp : (1 + ‖z.2‖ : ℝ) ≠ 0 := by positivity
  have h₁ : ContDiffAt ℝ 3 (pathOuterCoordinate f) z :=
    contDiffAt_const.mul (((contDiffAt_const.add hn).log hp).sub hf.contDiffAt)
  have h₂ : ContDiffAt ℝ 3 (fun z : Base ↦ (J * ‖z.2‖⁻¹) • z.2) z :=
    (contDiffAt_const.mul (hn.inv hn₀)).smul contDiffAt_snd
  exact h₁.prodMk h₂

/-- The differential of the angular part of the chart. -/
theorem hasFDerivAt_rayGeomAngle (J : ℝ) (hz : z.2 ≠ 0) :
    HasFDerivAt (fun z : Base ↦ (J * ‖z.2‖⁻¹) • z.2)
      ((J * ‖z.2‖⁻¹) • (rayGeomTangentL z.2).comp (ContinuousLinearMap.snd ℝ TorusPhase Space))
      z := by
  have hn₀ : ‖z.2‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hs : HasFDerivAt (fun z : Base ↦ z.2) (ContinuousLinearMap.snd ℝ TorusPhase Space) z :=
    hasFDerivAt_snd
  have hsq : HasFDerivAt (fun z : Base ↦ ‖z.2‖ ^ 2)
      ((2 : ℝ) • (innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ TorusPhase Space)) z := by
    simpa only [two_smul, ofNat_smul_eq_nsmul] using hs.norm_sq
  have hsq' : ∀ z : Base, ‖z.2‖⁻¹ = (Real.sqrt (‖z.2‖ ^ 2))⁻¹ := fun z ↦ by
    rw [Real.sqrt_sq (norm_nonneg _)]
  have hinv := (hasDerivAt_inv (by rw [Real.sqrt_sq (norm_nonneg _)]; exact hn₀)).comp_hasFDerivAt
    z (hsq.sqrt (pow_ne_zero 2 hn₀))
  have h := (hinv.const_mul J).smul hs
  have hfun : (fun z : Base ↦ (J * ‖z.2‖⁻¹) • z.2) =
      (fun z : Base ↦ J * ((fun t : ℝ ↦ t⁻¹) ∘ fun z : Base ↦ Real.sqrt (‖z.2‖ ^ 2)) z) •
        fun z : Base ↦ z.2 := by
    funext z
    rw [hsq' z]
    rfl
  rw [hfun]
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun u ↦ ?_
  change (J * (Real.sqrt (‖z.2‖ ^ 2))⁻¹) • u.2 + (J * (-(Real.sqrt (‖z.2‖ ^ 2) ^ 2)⁻¹ *
    (1 / (2 * Real.sqrt (‖z.2‖ ^ 2)) * (2 * ⟪z.2, u.2⟫_ℝ)))) • z.2 =
      (J * ‖z.2‖⁻¹) • rayGeomTangentL z.2 u.2
  have e : J * (-(‖z.2‖ ^ 2)⁻¹ * (1 / (2 * ‖z.2‖) * (2 * ⟪z.2, u.2⟫_ℝ))) =
      -(J * ‖z.2‖⁻¹ * (⟪z.2, u.2⟫_ℝ / ‖z.2‖ ^ 2)) := by
    field_simp
  rw [Real.sqrt_sq (norm_nonneg _), e, rayGeomTangentL_apply, rayGeomTangent]
  module

/-- The differential of the chart. -/
theorem fderiv_rayGeomChart (J : ℝ) (hf : ContDiff ℝ 3 f) (hz : z.2 ≠ 0) (a : TorusPhase)
    (u : Space) :
    fderiv ℝ (rayGeomChart J f) z (a, u) =
      (⟪pathOuterGradient (rayGeomJet f z) z.2, u⟫_ℝ - 2 * fderiv ℝ f z (a, 0),
        (J * ‖z.2‖⁻¹) • rayGeomTangent z.2 u) := by
  have hf' : DifferentiableAt ℝ f z := (hf.differentiable (by norm_num)) z
  obtain ⟨h₁, h₂⟩ := hasFDerivAt_pathOuterCoordinate hz hf'
  have h := (h₁.hasFDerivAt.prodMk (hasFDerivAt_rayGeomAngle J hz)).fderiv
  change fderiv ℝ (rayGeomChart J f) z = _ at h
  rw [h]
  refine Prod.ext ?_ ?_
  · change fderiv ℝ (pathOuterCoordinate f) z (a, u) = _
    rw [h₂]
    have e : fderiv ℝ f z (a, u) = fderiv ℝ f z (a, 0) + ⟪rayGeomJet f z, u⟫_ℝ := by
      rw [inner_rayGeomJet, ← map_add]
      simp
    dsimp only
    rw [e, pathOuterGradient, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    ring
  · change (J * ‖z.2‖⁻¹) • rayGeomTangentL z.2 u = _
    rw [rayGeomTangentL_apply]

/-- The lift is a right inverse of the differential of the chart, up to the projection of the
angular displacement to the tangent plane. -/
theorem fderiv_rayGeomChart_lift (hJ : J ≠ 0) (hf : ContDiff ℝ 3 f) (hz : z.2 ≠ 0)
    (hD : ⟪z.2, pathOuterGradient (rayGeomJet f z) z.2⟫_ℝ ≠ 0) (r : ℝ) (w : Space) :
    fderiv ℝ (rayGeomChart J f) z (0, rayGeomLift J f z (r, w)) = (r, rayGeomTangent z.2 w) := by
  have hn₀ : ‖z.2‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  rw [fderiv_rayGeomChart J hf hz, Prod.mk_zero_zero, map_zero, mul_zero, sub_zero,
    rayGeomLift_apply]
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [inner_add_right, real_inner_smul_right (x := pathOuterGradient (rayGeomJet f z) z.2)
      (y := z.2), real_inner_comm z.2]
    field_simp
    ring
  · dsimp only
    rw [← rayGeomTangentL_apply, map_add, map_smul, map_smul, rayGeomTangentL_apply,
      rayGeomTangentL_apply, rayGeomTangent_self hz, smul_zero, add_zero,
      rayGeomTangent_eq_self (inner_rayGeomTangent hz w), smul_smul]
    have e : J * ‖z.2‖⁻¹ * (‖z.2‖ / J) = 1 := by field_simp
    rw [e, one_smul]

/-- A normal angular displacement has the zero lift. -/
theorem rayGeomLift_normal (J : ℝ) (f : Base → ℝ) (hz : z.2 ≠ 0) (c : ℝ) :
    rayGeomLift J f z (0, c • z.2) = 0 := by
  have h : rayGeomTangent z.2 (c • z.2) = 0 := by
    rw [← rayGeomTangentL_apply, map_smul, rayGeomTangentL_apply, rayGeomTangent_self hz,
      smul_zero]
  rw [rayGeomLift_apply, h]
  simp

/-- The lift sees only the tangent part of the angular displacement. -/
theorem rayGeomLift_tangent (J : ℝ) (f : Base → ℝ) (hz : z.2 ≠ 0) (r : ℝ) (w : Space) :
    rayGeomLift J f z (r, rayGeomTangent z.2 w) = rayGeomLift J f z (r, w) := by
  rw [rayGeomLift_apply, rayGeomLift_apply, rayGeomTangent_eq_self (inner_rayGeomTangent hz w)]

/-- The spatial jet of the coefficients of (7.10) in round coordinates. -/
@[expose] def rayGeomPacketJet (α J : ℝ) (Ω : ℝ × ℝ) (f : Base → ℝ) (z : Base) :
    PacketRayJet Space :=
  let S := (ContinuousLinearMap.inr ℝ TorusPhase Space).comp (rayGeomLift J f z)
  let Sr := S (1, 0)
  let Sy := S.comp (ContinuousLinearMap.inr ℝ ℝ Space)
  { b := rayGeomB Ω f z
    C := rayGeomC α J Ω f z
    U := rayGeomU J Ω f z
    br := fderiv ℝ (rayGeomB Ω f) z Sr
    Cr := fderiv ℝ (rayGeomC α J Ω f) z Sr
    Ur := fderiv ℝ (rayGeomU J Ω f) z Sr
    byy := (InnerProductSpace.toDual ℝ Space).symm ((fderiv ℝ (rayGeomB Ω f) z).comp Sy)
    Cy := (InnerProductSpace.toDual ℝ Space).symm ((fderiv ℝ (rayGeomC α J Ω f) z).comp Sy)
    Uy := (fderiv ℝ (rayGeomU J Ω f) z).comp Sy }

/-- The affine jet is the derivative of the coefficients along the lift. -/
theorem rayGeomPacketJet_apply (α J : ℝ) (Ω : ℝ × ℝ) (f : Base → ℝ) (z : Base) (r : ℝ)
    (w : Space) :
    let j := rayGeomPacketJet α J Ω f z
    let V : Base := (0, rayGeomLift J f z (r, w))
    j.br * r + ⟪j.byy, w⟫_ℝ = fderiv ℝ (rayGeomB Ω f) z V ∧
      j.Cr * r + ⟪j.Cy, w⟫_ℝ = fderiv ℝ (rayGeomC α J Ω f) z V ∧
      r • j.Ur + j.Uy w = fderiv ℝ (rayGeomU J Ω f) z V := by
  intro j V
  have e : V = r • ((0, rayGeomLift J f z (1, 0)) : Base) + (0, rayGeomLift J f z (0, w)) := by
    have h : ((r, w) : Round) = r • ((1, 0) : Round) + (0, w) := by simp
    change ((0, rayGeomLift J f z (r, w)) : Base) = _
    rw [h, map_add, map_smul]
    simp
  have hb : ⟪j.byy, w⟫_ℝ = fderiv ℝ (rayGeomB Ω f) z (0, rayGeomLift J f z (0, w)) :=
    InnerProductSpace.toDual_symm_apply
  have hC : ⟪j.Cy, w⟫_ℝ = fderiv ℝ (rayGeomC α J Ω f) z (0, rayGeomLift J f z (0, w)) :=
    InnerProductSpace.toDual_symm_apply
  refine ⟨?_, ?_, ?_⟩
  · rw [hb, e, map_add, map_smul, smul_eq_mul, mul_comm r]
    rfl
  · rw [hC, e, map_add, map_smul, smul_eq_mul, mul_comm r]
    rfl
  · rw [e, map_add, map_smul]
    rfl

end NLW
