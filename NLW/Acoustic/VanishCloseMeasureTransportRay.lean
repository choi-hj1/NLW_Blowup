module

public import NLW.Acoustic.VanishCloseMeasureTransportVelocity
public import NLW.Acoustic.VanishCloseSignedSlices

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Tests in ray coordinates

(7.1), and (8.13). A test `f` of the ray coordinates gives the test `k f` on the ray phase space,
`k` being the magnitude in the limiting metric. Its derivative along the velocity of the rays is `k`
times the transport form of `f`, up to the weight.

* `measureTransportRay`: phase, position, magnitude and unit direction of a covector.
* `fderiv_measureTransportRay`: the velocity of the rays in these coordinates.
* `fderiv_measureTransportLift`: the derivative of `k f` along the velocity.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)

/-- The derivative of the unit direction. -/
theorem hasFDerivAt_measureTransport_unit {z : Space} (hz : z ≠ 0) :
    HasFDerivAt (fun z : Space ↦ ‖z‖⁻¹ • z) (‖z‖⁻¹ • (ContinuousLinearMap.id ℝ Space -
      (innerSL ℝ (‖z‖⁻¹ • z)).smulRight (‖z‖⁻¹ • z))) z := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have h₁ : HasFDerivAt (fun z : Space ↦ ‖z‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have h₂ := h₁.sqrt (pow_ne_zero 2 hn)
  have h₃ : HasFDerivAt (fun z : Space ↦ ‖z‖) ((1 / (2 * √(‖z‖ ^ 2))) • (2 • innerSL ℝ z)) z :=
    h₂.congr_of_eventuallyEq (.of_forall fun z ↦ (Real.sqrt_sq (norm_nonneg z)).symm)
  have h₄ := ((hasDerivAt_inv hn).comp_hasFDerivAt z h₃).smul (hasFDerivAt_id z)
  refine h₄.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  rw [Real.sqrt_sq (norm_nonneg z)]
  change ‖z‖⁻¹ • w + (-(‖z‖ ^ 2)⁻¹ • ((1 / (2 * ‖z‖)) * ((2 : ℕ) • ⟪z, w⟫_ℝ))) • z =
    ‖z‖⁻¹ • (w - ⟪‖z‖⁻¹ • z, w⟫_ℝ • (‖z‖⁻¹ • z))
  rw [real_inner_smul_left, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  rw [smul_eq_mul, nsmul_eq_mul]
  field_simp
  push_cast
  ring

/-- Phase, position, magnitude and unit direction of a point of the ray phase space. -/
@[expose] def measureTransportRay (k : TorusRayPhase Space → ℝ) (q : TorusRayPhase Space) : Ray :=
  logFaceResolvedToRay (q.1, q.2.1, k q, ‖q.2.2‖⁻¹ • q.2.2)

theorem measureTransportRay_magnitude (k : TorusRayPhase Space → ℝ) (q : TorusRayPhase Space) :
    measureTransportRay k q 10 = k q := rfl

section Velocity

variable {k m : TorusRayPhase Space → ℝ} (Ω : ℝ × ℝ) (δ c v : ℝ) {q : TorusRayPhase Space}

theorem hasFDerivAt_measureTransportRay (hk : DifferentiableAt ℝ k q) (hz : q.2.2 ≠ 0)
    (w : TorusRayPhase Space) : DifferentiableAt ℝ (measureTransportRay k) q ∧
      fderiv ℝ (measureTransportRay k) q w = logFaceResolvedToRay (w.1, w.2.1, fderiv ℝ k q w,
        ‖q.2.2‖⁻¹ • (w.2.2 - ⟪‖q.2.2‖⁻¹ • q.2.2, w.2.2⟫_ℝ • (‖q.2.2‖⁻¹ • q.2.2))) := by
  have hs : HasFDerivAt (fun q : TorusRayPhase Space ↦ q.2.2) ((ContinuousLinearMap.snd ℝ Space Space).comp
      (ContinuousLinearMap.snd ℝ TorusPhase (Space × Space))) q :=
    ((ContinuousLinearMap.snd ℝ Space Space).comp
      (ContinuousLinearMap.snd ℝ TorusPhase (Space × Space))).hasFDerivAt
  have hy : HasFDerivAt (fun q : TorusRayPhase Space ↦ q.2.1) ((ContinuousLinearMap.fst ℝ Space Space).comp
      (ContinuousLinearMap.snd ℝ TorusPhase (Space × Space))) q :=
    ((ContinuousLinearMap.fst ℝ Space Space).comp
      (ContinuousLinearMap.snd ℝ TorusPhase (Space × Space))).hasFDerivAt
  have h := logFaceResolvedToRay.hasFDerivAt.comp q ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk
    (hy.prodMk (hk.hasFDerivAt.prodMk ((hasFDerivAt_measureTransport_unit hz).comp q hs))))
  have h' : HasFDerivAt (measureTransportRay k) _ q := h
  refine ⟨h'.differentiableAt, ?_⟩
  rw [h'.fderiv]
  rfl

/-- The velocity of the rays in ray coordinates. -/
theorem fderiv_measureTransportRay (hkh : torus_ray_pos_homogeneous k) (hmh : torus_ray_pos_homogeneous m)
    (hk : DifferentiableAt ℝ k q) (hm : DifferentiableAt ℝ m q) (hz : q.2.2 ≠ 0) (hp : 0 < k q) :
    fderiv ℝ (measureTransportRay k) q (torusRayVelocity k m Ω δ q v) =
      (logFaceRayField k m Ω δ c (measureTransportRay k q) v).1 := by
  have hn : 0 < ‖q.2.2‖ := norm_pos_iff.mpr hz
  let u : Space := ‖q.2.2‖⁻¹ • q.2.2
  let q₁ : TorusRayPhase Space := (q.1, q.2.1, u)
  have hq : q = torusRayFiberScale ‖q.2.2‖ q₁ := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change q.2.2 = ‖q.2.2‖ • (‖q.2.2‖⁻¹ • q.2.2)
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hq₁ : q₁ = torusRayFiberScale ‖q.2.2‖⁻¹ q := rfl
  have hk₁ : DifferentiableAt ℝ k q₁ := torus_ray_differentiableAt_fiberScale hkh (inv_pos.mpr hn) hk
  have hm₁ : DifferentiableAt ℝ m q₁ := torus_ray_differentiableAt_fiberScale hmh (inv_pos.mpr hn) hm
  obtain ⟨hv, he⟩ := torus_ray_velocity_error_fiberScale Ω δ v q₁ hn hkh hmh hk₁ hm₁
  rw [torusRayFiberScaleEquiv_apply, ← hq] at hv he
  rw [torusRayFiberScaleEquiv_apply] at hv
  have hr : logFaceRayToResolved (measureTransportRay k q) = (q.1, q.2.1, k q, u) :=
    logFaceRayToResolved_resolvedToRay _
  rw [(hasFDerivAt_measureTransportRay hk hz _).2, torus_ray_fderiv_magnitude Ω δ v hkh hk hm hp,
    logFaceRayField_apply]
  dsimp only
  rw [hr, resolved_rayVelocity_apply, resolved_raySplit_apply]
  refine congrArg logFaceResolvedToRay (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · change (torusRayVelocity k m Ω δ q v).1 = (torusRayVelocity k m Ω δ q₁ v).1
    rw [hv]
    rfl
  · change (torusRayVelocity k m Ω δ q v).2.1 = (torusRayVelocity k m Ω δ q₁ v).2.1
    rw [hv]
    rfl
  · change (δ + torusRayError k m Ω q) * v * k q = (δ + torusRayError k m Ω q₁) * v * k q
    rw [he]
  · change ‖q.2.2‖⁻¹ • ((torusRayVelocity k m Ω δ q v).2.2 -
      ⟪u, (torusRayVelocity k m Ω δ q v).2.2⟫_ℝ • u) = (torusRayVelocity k m Ω δ q₁ v).2.2 -
        ⟪u, (torusRayVelocity k m Ω δ q₁ v).2.2⟫_ℝ • u
    have h₂ : (torusRayVelocity k m Ω δ q v).2.2 = ‖q.2.2‖ • (torusRayVelocity k m Ω δ q₁ v).2.2 := by
      rw [hv]
      rfl
    rw [h₂, real_inner_smul_right, smul_sub, smul_smul, smul_smul, ← mul_assoc,
      inv_mul_cancel₀ hn.ne', one_smul, one_mul]

/-- The test `k f` on the ray phase space of a test `f` of the ray coordinates. -/
@[expose] def measureTransportLift (k : TorusRayPhase Space → ℝ) (f : Ray → ℝ) (q : TorusRayPhase Space) : ℝ :=
  k q * f (measureTransportRay k q)

/-- The derivative of `k f` along the velocity at control `v` is `k` times the transport form of `f`, up to a
multiple of the test. -/
theorem fderiv_measureTransportLift (hkh : torus_ray_pos_homogeneous k) (hmh : torus_ray_pos_homogeneous m)
    (hk : DifferentiableAt ℝ k q) (hm : DifferentiableAt ℝ m q) (hz : q.2.2 ≠ 0) (hp : 0 < k q) {f : Ray → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    fderiv ℝ (measureTransportLift k f) q (torusRayVelocity k m Ω δ q v) =
      k q * vanishCloseTransport (logFaceRayField k m Ω δ c) f (measureTransportRay k q) v +
        (δ - 2 * c) * v * measureTransportLift k f q := by
  have hd := (hasFDerivAt_measureTransportRay hk hz 0).1
  have h := hk.hasFDerivAt.fun_mul ((hf.differentiable (by simp) (measureTransportRay k q)).hasFDerivAt.comp q
    hd.hasFDerivAt)
  have h' : HasFDerivAt (measureTransportLift k f) _ q := h
  have hr : logFaceRayToResolved (measureTransportRay k q) = (q.1, q.2.1, k q, ‖q.2.2‖⁻¹ • q.2.2) :=
    logFaceRayToResolved_resolvedToRay _
  have hn : 0 < ‖q.2.2‖ := norm_pos_iff.mpr hz
  have he : torusRayError k m Ω q = resolvedRayError k m Ω (logFaceRayToResolved (measureTransportRay k q)) := by
    rw [hr]
    have h₁ := (torus_ray_velocity_error_fiberScale Ω δ v q (inv_pos.mpr hn) hkh hmh hk hm).2
    exact h₁.symm
  rw [h'.fderiv]
  change k q * fderiv ℝ f (measureTransportRay k q) (fderiv ℝ (measureTransportRay k) q _) +
    f (measureTransportRay k q) * fderiv ℝ k q _ = _
  rw [fderiv_measureTransportRay Ω δ c v hkh hmh hk hm hz hp, torus_ray_fderiv_magnitude Ω δ v hkh hk hm hp, he]
  unfold vanishCloseTransport measureTransportLift
  rw [logFaceRayField_action]
  ring

end Velocity

end NLW
