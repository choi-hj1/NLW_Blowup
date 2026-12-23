module

public import NLW.Acoustic.VanishCloseRayGeomPacket

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The derivative in the time angles at a fixed outer coordinate and angular position

Section 7.3: derivatives in `r`, `y` and `a` hold the other two coordinates fixed. The vector
`rayGeomSlow` of the base is the derivative in `a` at fixed `r` and `y`. A displacement of the base
is the lift of its rates in `r` and `y` plus a multiple of it.

* `rayGeomSlow`: the vector.
* `rayGeom_displacement_eq`: the decomposition of a displacement.
* `RayGeomChartAt.slow_jet`: the derivatives of `b`, `C`, `U` in `a`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Base" => TorusPhase × Space
local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space

/-- The derivative `∂_τ` at fixed `r` and `y`, as a vector of the base. -/
@[expose] def rayGeomSlow (J : ℝ) (Ω : Angles) (f : Base → ℝ) (z : Base) : Base :=
  (torusAngularVelocity Ω z.1,
    rayGeomLift J f z (2 * fderiv ℝ f z (torusAngularVelocity Ω z.1, 0), 0))

variable {J : ℝ} {f : Base → ℝ} {z : Base}

/-- The lift of the spatial rates of a displacement is the displacement. -/
theorem rayGeomLift_rates (hJ : J ≠ 0) (hz : z.2 ≠ 0)
    (hD : ⟪z.2, pathOuterGradient (rayGeomJet f z) z.2⟫_ℝ ≠ 0) (u : Space) :
    rayGeomLift J f z (⟪pathOuterGradient (rayGeomJet f z) z.2, u⟫_ℝ,
      rayGeomAngleRate J z.2 u) = u := by
  set D := pathOuterGradient (rayGeomJet f z) z.2
  have hn : ‖z.2‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have e₁ : (‖z.2‖ / J) • rayGeomTangent z.2 (rayGeomAngleRate J z.2 u) = rayGeomTangent z.2 u := by
    have h₁ : rayGeomTangent z.2 (rayGeomAngleRate J z.2 u) = rayGeomAngleRate J z.2 u := by
      refine rayGeomTangent_eq_self ?_
      rw [rayGeomAngleRate, real_inner_smul_right, inner_rayGeomTangent hz, mul_zero]
    rw [h₁, rayGeomAngleRate, smul_smul]
    have : ‖z.2‖ / J * (J * ‖z.2‖⁻¹) = 1 := by field_simp
    rw [this, one_smul]
  have h₂ := rayGeomLift_apply J f z ⟪D, u⟫_ℝ (rayGeomAngleRate J z.2 u)
  dsimp only at h₂
  rw [h₂, e₁]
  have e₂ : ⟪D, u⟫_ℝ - ⟪D, rayGeomTangent z.2 u⟫_ℝ = ⟪z.2, u⟫_ℝ / ‖z.2‖ ^ 2 * ⟪z.2, D⟫_ℝ := by
    rw [rayGeomTangent, inner_sub_right, real_inner_smul_right, real_inner_comm D z.2]
    ring
  rw [e₂, show (⟪z.2, D⟫_ℝ)⁻¹ * (⟪z.2, u⟫_ℝ / ‖z.2‖ ^ 2 * ⟪z.2, D⟫_ℝ) = ⟪z.2, u⟫_ℝ / ‖z.2‖ ^ 2 by
    field_simp, rayGeomTangent, sub_add_cancel]

/-- The rates of `r` and of the angular position along `rayGeomSlow` are zero. -/
theorem rayGeomSlow_rates (hJ : J ≠ 0) (Ω : Angles) (hf : ContDiff ℝ 3 f) (hz : z.2 ≠ 0)
    (hD : ⟪z.2, pathOuterGradient (rayGeomJet f z) z.2⟫_ℝ ≠ 0) :
    fderiv ℝ (rayGeomChart J f) z (rayGeomSlow J Ω f z) = 0 := by
  set r := 2 * fderiv ℝ f z (torusAngularVelocity Ω z.1, 0) with hr
  have h₁ := fderiv_rayGeomChart_lift hJ hf hz hD r 0
  have hT : rayGeomTangent z.2 0 = 0 := by
    rw [rayGeomTangent, inner_zero_right, zero_div, zero_smul, sub_zero]
  rw [hT, fderiv_rayGeomChart J hf hz] at h₁
  rw [rayGeomSlow, fderiv_rayGeomChart J hf hz]
  have e₁ := congrArg Prod.fst h₁
  have e₂ := congrArg Prod.snd h₁
  dsimp only at e₁ e₂
  have e₀ : fderiv ℝ f z ((0 : TorusPhase), (0 : Space)) = 0 := map_zero _
  rw [e₀, mul_zero, sub_zero] at e₁
  exact Prod.ext (by change _ - _ = (0 : ℝ); rw [e₁, hr, sub_self]) e₂

/-- A displacement of the base is the lift of its rates in `r` and in the angular position, plus the
displacement in `a` at fixed `r` and `y`. -/
theorem rayGeom_displacement_eq (hJ : J ≠ 0) (Ω : Angles) (hf : ContDiff ℝ 3 f) (hz : z.2 ≠ 0)
    (hD : ⟪z.2, pathOuterGradient (rayGeomJet f z) z.2⟫_ℝ ≠ 0) (c : ℝ) (u : Space) :
    ((c • torusAngularVelocity Ω z.1, u) : Base) =
      (0, rayGeomLift J f z (fderiv ℝ (pathOuterCoordinate f) z (c • torusAngularVelocity Ω z.1, u),
        rayGeomAngleRate J z.2 u)) + c • rayGeomSlow J Ω f z := by
  set D := pathOuterGradient (rayGeomJet f z) z.2
  set t := fderiv ℝ f z (torusAngularVelocity Ω z.1, 0) with ht
  have hc := ((contDiffAt_rayGeomChart J hf hz).differentiableAt (by norm_num)).hasFDerivAt
  have h₁ : fderiv ℝ (pathOuterCoordinate f) z (c • torusAngularVelocity Ω z.1, u) =
      ⟪D, u⟫_ℝ - c * (2 * t) := by
    have h₂ : fderiv ℝ (pathOuterCoordinate f) z (c • torusAngularVelocity Ω z.1, u) =
        (fderiv ℝ (rayGeomChart J f) z (c • torusAngularVelocity Ω z.1, u)).1 :=
      DFunLike.congr_fun hc.fst.fderiv _
    rw [h₂, fderiv_rayGeomChart J hf hz]
    have e : fderiv ℝ f z (c • torusAngularVelocity Ω z.1, 0) = c * t := by
      rw [ht, ← smul_eq_mul, ← map_smul]
      congr 1
      ext <;> simp
    rw [e]
    ring
  have h₂ : rayGeomLift J f z (⟪D, u⟫_ℝ - c * (2 * t), rayGeomAngleRate J z.2 u) +
      c • rayGeomLift J f z (2 * t, 0) = u := by
    have h₃ := rayGeomLift_rates hJ hz hD u
    rw [← map_smul, ← map_add]
    refine Eq.trans (congrArg (rayGeomLift J f z) ?_) h₃
    refine Prod.ext ?_ ?_
    · change ⟪D, u⟫_ℝ - c * (2 * t) + c * (2 * t) = _
      ring
    · change rayGeomAngleRate J z.2 u + c • (0 : Space) = _
      rw [smul_zero, add_zero]
  rw [h₁]
  refine Prod.ext ?_ h₂.symm
  change _ = (0 : TorusPhase) + c • torusAngularVelocity Ω z.1
  rw [zero_add]

namespace RayGeomChartAt

variable {Ω : Angles} {α L P : ℝ} {G : Profile → ℝ} {p : TorusPhase} {y : Space}
  (h : RayGeomChartAt Ω f α L P G p y)
include h

/-- (7.18): the derivatives of the coefficients in `a` at fixed `r` and `y`. -/
theorem slow_jet (hD : ⟪y, pathOuterGradient (rayGeomJet f (p, y)) y⟫_ℝ ≠ 0) :
    let J := nullSphereRadius (α * L)
    let A := rayGeomSlow J Ω f (p, y)
    |fderiv ℝ (rayGeomB Ω f) (p, y) A| ≤ 360 * α * P ^ 7 ∧
      |fderiv ℝ (rayGeomC α J Ω f) (p, y) A| ≤ 14 * P ^ 5 ∧
      ‖fderiv ℝ (rayGeomU J Ω f) (p, y) A‖ ≤ 60 * P ^ 6 := by
  intro J A
  have hJ : J ≠ 0 := (one_pos.trans_le h.one_le_radius).ne'
  have hc := ((contDiffAt_rayGeomChart J h.smooth (z := (p, y)) h.ne_zero).differentiableAt
    (by norm_num)).hasFDerivAt
  have h₀ := rayGeomSlow_rates hJ Ω h.smooth (z := (p, y)) h.ne_zero hD
  have hA : A = ((1 : ℝ) • torusAngularVelocity Ω p, A.2) := by rw [one_smul]; rfl
  have hr : fderiv ℝ (pathOuterCoordinate f) (p, y) A = 0 :=
    (DFunLike.congr_fun hc.fst.fderiv A).trans (congrArg Prod.fst h₀)
  have hY : rayGeomAngleRate J y A.2 = 0 := by
    have h₁ := congrArg Prod.snd h₀
    rw [rayGeomSlow, fderiv_rayGeomChart J h.smooth h.ne_zero] at h₁
    exact h₁
  obtain ⟨t₁, t₂, t₃⟩ := h.total_rates hD 1 A.2
  rw [← hA, hr] at t₁ t₂ t₃
  change |_| ≤ 360 * α * P ^ 7 * (|(0 : ℝ)| / α + |(1 : ℝ)| + ‖rayGeomAngleRate J y A.2‖) at t₁
  change |_ - _ * (0 : ℝ)| ≤ 14 * P ^ 5 * (|(1 : ℝ)| + ‖rayGeomAngleRate J y A.2‖) at t₂
  change ‖_‖ ≤ 60 * P ^ 6 * (|(0 : ℝ)| / α + |(1 : ℝ)| + ‖rayGeomAngleRate J y A.2‖) at t₃
  rw [hY] at t₁ t₂ t₃
  simp only [abs_zero, zero_div, abs_one, norm_zero, zero_add, add_zero, mul_one, mul_zero,
    sub_zero] at t₁ t₂ t₃
  exact ⟨t₁, t₂, t₃⟩

end RayGeomChartAt

end NLW
