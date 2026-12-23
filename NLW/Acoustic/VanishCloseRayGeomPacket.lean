module

public import NLW.Acoustic.VanishCloseRayGeomCoeff

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficient jet in round coordinates

(7.18). The jet `rayGeomPacketJet` contains the derivatives of `b`, `C`, `U` in `r` and in the
angular position at fixed phase. Its bounds follow from the bound `P` of the profile jets, and `C_r
= R_κ / (2 α R³) + O(1)`.

* `RayGeomChartAt.lift_rates`: the rates of `r` and of the angle along the lift.
* `RayGeomChartAt.radial_jet`: the entries `b_r`, `C_r`, `U_r`.
* `RayGeomChartAt.angular_jet`: the entries `∇_y b`, `∇_y C`, `∇_y U`.
* `RayGeomChartAt.total_rates`: the differentials along a general direction.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Base" => TorusPhase × Space
local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space

theorem norm_rayGeomTangent_le {y : Space} (hy : y ≠ 0) (u : Space) :
    ‖rayGeomTangent y u‖ ≤ ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg u)).mp ?_
  rw [norm_rayGeomTangent_sq hy]
  have : 0 ≤ ⟪y, u⟫_ℝ ^ 2 / ‖y‖ ^ 2 := by positivity
  linarith only [this]

namespace RayGeomChartAt

variable {Ω : Angles} {f : Base → ℝ} {α L P : ℝ} {G : Profile → ℝ} {p : TorusPhase} {y : Space}
  (h : RayGeomChartAt Ω f α L P G p y)
include h

/-- Along the lift the outer coordinate and the angular position have the prescribed rates. -/
theorem lift_rates (hD : ⟪y, pathOuterGradient (rayGeomJet f (p, y)) y⟫_ℝ ≠ 0) (r : ℝ)
    (w : Space) :
    let J := nullSphereRadius (α * L)
    let u := rayGeomLift J f (p, y) (r, w)
    fderiv ℝ (pathOuterCoordinate f) (p, y) (0, u) = r ∧
      rayGeomAngleRate J y u = rayGeomTangent y w := by
  intro J u
  have hJ : J ≠ 0 := (one_pos.trans_le h.one_le_radius).ne'
  have h₁ := fderiv_rayGeomChart_lift hJ h.smooth (z := (p, y)) h.ne_zero hD r w
  have hc := ((contDiffAt_rayGeomChart J h.smooth (z := (p, y)) h.ne_zero).differentiableAt
    (by norm_num)).hasFDerivAt
  have h₂ : fderiv ℝ (pathOuterCoordinate f) (p, y) (0, u) =
      (fderiv ℝ (rayGeomChart J f) (p, y) (0, u)).1 :=
    DFunLike.congr_fun hc.fst.fderiv (0, u)
  have h₃ := fderiv_rayGeomChart J h.smooth (z := (p, y)) h.ne_zero 0 u
  refine ⟨h₂.trans (by rw [h₁]), ?_⟩
  exact (congrArg Prod.snd h₃).symm.trans (by rw [h₁])

/-- (7.18), the radial derivatives. -/
theorem radial_jet (hD : ⟪y, pathOuterGradient (rayGeomJet f (p, y)) y⟫_ℝ ≠ 0) :
    let j := rayGeomPacketJet α (nullSphereRadius (α * L)) Ω f (p, y)
    let q : Profile := (0, rayGeomKappa α L y, (sphereNormalize y : Space))
    |j.br| ≤ 120 * P ^ 6 ∧
      |j.Cr - fderiv ℝ (phaseGraphRadial G) q (0, 1, 0) /
        (2 * α * phaseGraphRadial G q ^ 3)| ≤ 400 * P ^ 7 ∧
      ‖j.Ur‖ ≤ 20 * P ^ 5 / α := by
  intro j q
  set J := nullSphereRadius (α * L) with hJ
  set u := rayGeomLift J f (p, y) (1, 0) with hu
  obtain ⟨h₁, h₂⟩ := h.lift_rates hD 1 0
  have hT : rayGeomTangent y 0 = 0 := by
    rw [rayGeomTangent, inner_zero_right, zero_div, zero_smul, sub_zero]
  rw [hT] at h₂
  have hα := h.α_pos
  have hP : 0 < P := one_pos.trans_le h.one_le
  have hR : 0 < phaseGraphRadial G q := (div_pos one_pos hP).trans_le h.bounds.radial_lower
  have hκ := h.abs_kappaRate_le 0 u
  have hκ₁ := h.kappaRate_eq 0 u
  obtain ⟨r₁, r₂, r₃⟩ := h.rates 0 u
  dsimp only at hκ hκ₁ r₁ r₂ r₃
  rw [← hJ, h₂] at hκ hκ₁ r₁ r₂ r₃
  rw [zero_smul, h₁] at hκ hκ₁
  rw [zero_smul] at r₁ r₂ r₃
  simp only [abs_zero, mul_zero, zero_mul, add_zero, zero_add, norm_zero, inner_zero_right,
    abs_one] at hκ hκ₁ r₁ r₂ r₃
  have b₁ : j.br = fderiv ℝ (rayGeomB Ω f) (p, y) (0, u) := rfl
  have b₂ : j.Cr = fderiv ℝ (rayGeomC α J Ω f) (p, y) (0, u) := rfl
  have b₃ : j.Ur = fderiv ℝ (rayGeomU J Ω f) (p, y) (0, u) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [b₁]
    refine r₁.trans ?_
    calc 120 * α * P ^ 5 * |rayGeomKappaRate α L y u| ≤ 120 * α * P ^ 5 * (P * (1 / α)) := by
          gcongr
      _ = 120 * P ^ 6 := by field_simp
  · rw [b₂]
    have e : fderiv ℝ (phaseGraphRadial G) q (0, 1, 0) / (2 * α * phaseGraphRadial G q ^ 3) =
        -(rayGeomKappaRate α L y u * fderiv ℝ (phaseGraphRadial G) q (0, 1, 0) /
          (2 * phaseGraphRadial G q ^ 2)) := by
      have hκ₂ : rayGeomKappaRate α L y u = -(1 / α) / phaseGraphRadial G q := hκ₁
      rw [hκ₂]
      field_simp
    rw [e, sub_neg_eq_add]
    refine r₂.trans ?_
    calc 400 * α * P ^ 6 * |rayGeomKappaRate α L y u| ≤ 400 * α * P ^ 6 * (P * (1 / α)) := by
          gcongr
      _ = 400 * P ^ 7 := by field_simp
  · rw [b₃]
    refine r₃.trans ?_
    calc 20 * P ^ 4 * |rayGeomKappaRate α L y u| ≤ 20 * P ^ 4 * (P * (1 / α)) := by gcongr
      _ = 20 * P ^ 5 / α := by ring

/-- (7.18), the angular derivatives, with separate bounds `V₁` of `‖∇G‖` and `s₁` of `‖∇R‖` for the
entry `∇_y C`. -/
theorem angular_jet (hD : ⟪y, pathOuterGradient (rayGeomJet f (p, y)) y⟫_ℝ ≠ 0) {V₁ s₁ : ℝ}
    (hV₁ : ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G 0 (rayGeomKappa α L y)
      (sphereNormalize y)‖ ≤ V₁)
    (hs₁ : ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) (phaseGraphRadial G) 0
      (rayGeomKappa α L y) (sphereNormalize y)‖ ≤ s₁) :
    let j := rayGeomPacketJet α (nullSphereRadius (α * L)) Ω f (p, y)
    ‖j.byy‖ ≤ 360 * α * P ^ 7 ∧
      ‖j.Cy‖ ≤ P ^ 2 / 2 * (2 * P ^ 2 * V₁ + s₁) + 1200 * α * P ^ 8 ∧
      ‖j.Uy‖ ≤ 60 * P ^ 6 := by
  intro j
  set J := nullSphereRadius (α * L) with hJ
  set q : Profile := (0, rayGeomKappa α L y, (sphereNormalize y : Space)) with hq
  have hα := h.α_pos
  have hP : 0 < P := one_pos.trans_le h.one_le
  have hV₀ : 0 ≤ V₁ := (norm_nonneg _).trans hV₁
  have hs₀ : 0 ≤ s₁ := (norm_nonneg _).trans hs₁
  have hR₁ := h.bounds.radial_lower
  have hR : 0 < phaseGraphRadial G q := (div_pos one_pos hP).trans_le hR₁
  have hRi : (phaseGraphRadial G q)⁻¹ ≤ P := by
    rw [one_div] at hR₁
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hP) hR₁
  have key (w : Space) : |fderiv ℝ (rayGeomB Ω f) (p, y) (0, rayGeomLift J f (p, y) (0, w))| ≤
        360 * α * P ^ 7 * ‖w‖ ∧
      |fderiv ℝ (rayGeomC α J Ω f) (p, y) (0, rayGeomLift J f (p, y) (0, w))| ≤
        (P ^ 2 / 2 * (2 * P ^ 2 * V₁ + s₁) + 1200 * α * P ^ 8) * ‖w‖ ∧
      ‖fderiv ℝ (rayGeomU J Ω f) (p, y) (0, rayGeomLift J f (p, y) (0, w))‖ ≤
        60 * P ^ 6 * ‖w‖ := by
    set u := rayGeomLift J f (p, y) (0, w) with hu
    obtain ⟨h₁, h₂⟩ := h.lift_rates hD 0 w
    have hκ := h.abs_kappaRate_le 0 u
    obtain ⟨r₁, r₂, r₃⟩ := h.rates 0 u
    dsimp only at hκ r₁ r₂ r₃
    rw [← hJ, h₂] at hκ r₁ r₂ r₃
    rw [zero_smul, h₁] at hκ
    rw [zero_smul] at r₁ r₂ r₃
    rw [← hq] at r₂
    simp only [abs_zero, mul_zero, zero_mul, zero_div, zero_add] at hκ r₁ r₂ r₃
    set Y := rayGeomTangent y w
    set κ' := rayGeomKappaRate α L y u
    have hY : ‖Y‖ ≤ ‖w‖ := norm_rayGeomTangent_le h.ne_zero w
    have hκV : |κ'| ≤ 2 * P * V₁ * ‖Y‖ := hκ.trans (by
      calc P * (2 * ‖phaseGraphAngularGradient J G 0 (rayGeomKappa α L y) (sphereNormalize y)‖ *
            ‖Y‖) ≤ P * (2 * V₁ * ‖Y‖) := by gcongr
        _ = _ := by ring)
    have hκP : |κ'| ≤ 2 * P ^ 2 * ‖Y‖ := hκ.trans (by
      calc P * (2 * ‖phaseGraphAngularGradient J G 0 (rayGeomKappa α L y) (sphereNormalize y)‖ *
            ‖Y‖) ≤ P * (2 * P * ‖Y‖) := by gcongr; exact h.bounds.angular
        _ = _ := by ring)
    have hσ : |κ'| + ‖Y‖ ≤ 3 * P ^ 2 * ‖w‖ := by
      have h1 : ‖Y‖ ≤ P ^ 2 * ‖Y‖ :=
        le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h.one_le)
      calc |κ'| + ‖Y‖ ≤ 3 * P ^ 2 * ‖Y‖ := by linarith only [hκP, h1]
        _ ≤ _ := by gcongr
    refine ⟨r₁.trans ?_, ?_, r₃.trans ?_⟩
    · calc 120 * α * P ^ 5 * (|κ'| + ‖Y‖) ≤ 120 * α * P ^ 5 * (3 * P ^ 2 * ‖w‖) := by gcongr
        _ = _ := by ring
    · set R₁ := κ' * fderiv ℝ (phaseGraphRadial G) q (0, 1, 0) +
        ⟪phaseGraphAngularGradient J (phaseGraphRadial G) 0 (rayGeomKappa α L y)
          (sphereNormalize y), Y⟫_ℝ with hR₁
      have hR₂ : |R₁| ≤ (2 * P ^ 2 * V₁ + s₁) * ‖w‖ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        have h1 := (abs_real_inner_le_norm (phaseGraphAngularGradient J (phaseGraphRadial G) 0
          (rayGeomKappa α L y) (sphereNormalize y)) Y).trans
            (mul_le_mul_of_nonneg_right hs₁ (norm_nonneg Y))
        calc |κ'| * |fderiv ℝ (phaseGraphRadial G) q (0, 1, 0)| +
              |⟪phaseGraphAngularGradient J (phaseGraphRadial G) 0 (rayGeomKappa α L y)
                (sphereNormalize y), Y⟫_ℝ| ≤ 2 * P * V₁ * ‖Y‖ * P + s₁ * ‖Y‖ := by
              gcongr
              exact h.bounds.radial_radial
          _ = (2 * P ^ 2 * V₁ + s₁) * ‖Y‖ := by ring
          _ ≤ _ := by gcongr
      have hR₃ : |R₁ / (2 * phaseGraphRadial G q ^ 2)| ≤
          P ^ 2 / 2 * (2 * P ^ 2 * V₁ + s₁) * ‖w‖ := by
        have e : R₁ / (2 * phaseGraphRadial G q ^ 2) =
            (phaseGraphRadial G q)⁻¹ ^ 2 / 2 * R₁ := by field_simp
        rw [e, abs_mul, abs_of_nonneg (by positivity)]
        calc (phaseGraphRadial G q)⁻¹ ^ 2 / 2 * |R₁| ≤
            P ^ 2 / 2 * ((2 * P ^ 2 * V₁ + s₁) * ‖w‖) := by gcongr
          _ = _ := by ring
      have h2 : 400 * α * P ^ 6 * (|κ'| + ‖Y‖) ≤ 1200 * α * P ^ 8 * ‖w‖ := by
        calc 400 * α * P ^ 6 * (|κ'| + ‖Y‖) ≤ 400 * α * P ^ 6 * (3 * P ^ 2 * ‖w‖) := by gcongr
          _ = _ := by ring
      have h3 := abs_sub (fderiv ℝ (rayGeomC α J Ω f) (p, y) (0, u) +
        R₁ / (2 * phaseGraphRadial G q ^ 2)) (R₁ / (2 * phaseGraphRadial G q ^ 2))
      rw [add_sub_cancel_right] at h3
      linarith only [h3, r₂, hR₃, h2]
    · calc 20 * P ^ 4 * (|κ'| + ‖Y‖) ≤ 20 * P ^ 4 * (3 * P ^ 2 * ‖w‖) := by gcongr
        _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · refine ((InnerProductSpace.toDual ℝ Space).symm.norm_map _).trans_le
      (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ (key w).1)
  · refine ((InnerProductSpace.toDual ℝ Space).symm.norm_map _).trans_le
      (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ (key w).2.1)
  · exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ (key w).2.2

private theorem rate_sum_le (c : ℝ) (u : Space) :
    let r' := fderiv ℝ (pathOuterCoordinate f) (p, y) (c • torusAngularVelocity Ω p, u)
    let Y := rayGeomAngleRate (nullSphereRadius (α * L)) y u
    |c| + |rayGeomKappaRate α L y u| + ‖Y‖ ≤ 3 * P ^ 2 * (|r'| / α + |c| + ‖Y‖) := by
  intro r' Y
  have hα := h.α_pos
  have hP : 0 < P := one_pos.trans_le h.one_le
  have hκ := h.abs_kappaRate_le c u
  dsimp only at hκ
  have h₁ : 1 ≤ P ^ 2 := one_le_pow₀ h.one_le
  have h₂ : P ≤ P ^ 2 := le_self_pow₀ h.one_le two_ne_zero
  have hκ₁ : |rayGeomKappaRate α L y u| ≤ P ^ 2 * (|r'| / α) + 2 * P ^ 2 * |c| +
      2 * P ^ 2 * ‖Y‖ := by
    refine hκ.trans ?_
    calc P * (|r'| / α + 2 * P * |c| + 2 * ‖phaseGraphAngularGradient (nullSphereRadius (α * L))
          G 0 (rayGeomKappa α L y) (sphereNormalize y)‖ * ‖Y‖) ≤
        P * (|r'| / α + 2 * P * |c| + 2 * P * ‖Y‖) := by
          gcongr
          exact h.bounds.angular
      _ = P * (|r'| / α) + 2 * P ^ 2 * |c| + 2 * P ^ 2 * ‖Y‖ := by ring
      _ ≤ _ := by gcongr
  have h₃ : |c| ≤ P ^ 2 * |c| := le_mul_of_one_le_left (abs_nonneg _) h₁
  have h₄ : ‖Y‖ ≤ P ^ 2 * ‖Y‖ := le_mul_of_one_le_left (norm_nonneg _) h₁
  have h₅ : 0 ≤ P ^ 2 * (|r'| / α) := by positivity
  linarith only [hκ₁, h₃, h₄, h₅]

/-- (7.18) along a general direction of the base. The part of the derivative of `C` which is not
carried by the rate of `r` has no factor `1 / α`. -/
theorem total_rates (hD : ⟪y, pathOuterGradient (rayGeomJet f (p, y)) y⟫_ℝ ≠ 0) (c : ℝ)
    (u : Space) :
    let J := nullSphereRadius (α * L)
    let j := rayGeomPacketJet α J Ω f (p, y)
    let W : Base := (c • torusAngularVelocity Ω p, u)
    let r' := fderiv ℝ (pathOuterCoordinate f) (p, y) W
    let Y := rayGeomAngleRate J y u
    |fderiv ℝ (rayGeomB Ω f) (p, y) W| ≤ 360 * α * P ^ 7 * (|r'| / α + |c| + ‖Y‖) ∧
      |fderiv ℝ (rayGeomC α J Ω f) (p, y) W - j.Cr * r'| ≤ 14 * P ^ 5 * (|c| + ‖Y‖) ∧
      ‖fderiv ℝ (rayGeomU J Ω f) (p, y) W‖ ≤ 60 * P ^ 6 * (|r'| / α + |c| + ‖Y‖) := by
  intro J j W r' Y
  have hα := h.α_pos
  have hP : 0 < P := one_pos.trans_le h.one_le
  have hσ := h.rate_sum_le c u
  obtain ⟨r₁, -, r₃⟩ := h.rates c u
  dsimp only at hσ r₁ r₃
  refine ⟨r₁.trans ?_, ?_, r₃.trans ?_⟩
  · calc _ ≤ 120 * α * P ^ 5 * (3 * P ^ 2 * (|r'| / α + |c| + ‖Y‖)) := by gcongr
      _ = _ := by ring
  · set l := rayGeomLift J f (p, y) (1, 0) with hl
    set u₂ := u - r' • l with hu₂
    obtain ⟨h₁, h₂⟩ := h.lift_rates hD 1 0
    have hT : rayGeomTangent y 0 = 0 := by
      rw [rayGeomTangent, inner_zero_right, zero_div, zero_smul, sub_zero]
    rw [hT] at h₂
    have hW : ((c • torusAngularVelocity Ω p, u₂) : Base) = W - r' • ((0, l) : Base) := by
      simp only [W, Prod.smul_mk, Prod.mk_sub_mk, smul_zero, sub_zero, hu₂]
    have hr₂ : fderiv ℝ (pathOuterCoordinate f) (p, y) (c • torusAngularVelocity Ω p, u₂) = 0 := by
      rw [hW, map_sub, map_smul, h₁, smul_eq_mul, mul_one, sub_self]
    have hY₂ : rayGeomAngleRate J y u₂ = Y := by
      have e (v : Space) : rayGeomAngleRate J y v = (J * ‖y‖⁻¹) • rayGeomTangentL y v := by
        rw [rayGeomTangentL_apply, rayGeomAngleRate]
      have h₂' : rayGeomAngleRate J y l = 0 := h₂
      rw [e] at h₂'
      rw [e, hu₂, map_sub, map_smul, smul_sub, smul_comm, h₂', smul_zero, sub_zero, ← e]
    have hC₂ : fderiv ℝ (rayGeomC α J Ω f) (p, y) W - j.Cr * r' =
        fderiv ℝ (rayGeomC α J Ω f) (p, y) (c • torusAngularVelocity Ω p, u₂) := by
      rw [hW, map_sub, map_smul, smul_eq_mul, mul_comm r']
      rfl
    have hσ₂ := h.rate_sum_le c u₂
    obtain ⟨-, r₂, -⟩ := h.rates c u₂
    dsimp only at hσ₂ r₂
    rw [hr₂] at hσ₂
    rw [hY₂] at hσ₂ r₂
    rw [abs_zero, zero_div, zero_add] at hσ₂
    set κ' := rayGeomKappaRate α L y u₂
    set q : Profile := (0, rayGeomKappa α L y, (sphereNormalize y : Space))
    set s := |c| + ‖Y‖ with hs
    have hs₀ : 0 ≤ s := by positivity
    have hR₁ := h.bounds.radial_lower
    have hR : 0 < phaseGraphRadial G q := (div_pos one_pos hP).trans_le hR₁
    have hRi : (phaseGraphRadial G q)⁻¹ ≤ P := by
      rw [one_div] at hR₁
      simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hP) hR₁
    set R₁ := c * fderiv ℝ (phaseGraphRadial G) q (1, 0, 0) +
      κ' * fderiv ℝ (phaseGraphRadial G) q (0, 1, 0) +
        ⟪phaseGraphAngularGradient J (phaseGraphRadial G) 0 (rayGeomKappa α L y)
          (sphereNormalize y), Y⟫_ℝ with hR₁
    have hR₂ : |R₁| ≤ P * (3 * P ^ 2 * s) := by
      refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
      rw [abs_mul, abs_mul]
      have h1 := (abs_real_inner_le_norm (phaseGraphAngularGradient J (phaseGraphRadial G) 0
        (rayGeomKappa α L y) (sphereNormalize y)) Y).trans
          (mul_le_mul_of_nonneg_right h.bounds.angular_radial (norm_nonneg Y))
      have h2 := mul_le_mul_of_nonneg_left h.bounds.radial_slow (abs_nonneg c)
      have h3 := mul_le_mul_of_nonneg_left h.bounds.radial_radial (abs_nonneg κ')
      have h4 := mul_le_mul_of_nonneg_left hσ₂ hP.le
      linarith only [h1, h2, h3, h4]
    have hR₃ : |R₁ / (2 * phaseGraphRadial G q ^ 2)| ≤ 3 / 2 * (P ^ 5 * s) := by
      have e : R₁ / (2 * phaseGraphRadial G q ^ 2) =
          (phaseGraphRadial G q)⁻¹ ^ 2 / 2 * R₁ := by field_simp
      rw [e, abs_mul, abs_of_nonneg (by positivity)]
      calc (phaseGraphRadial G q)⁻¹ ^ 2 / 2 * |R₁| ≤ P ^ 2 / 2 * (P * (3 * P ^ 2 * s)) := by gcongr
        _ = _ := by ring
    have h2 : 400 * α * P ^ 6 * (|c| + |κ'| + ‖Y‖) ≤ 12 * (P ^ 5 * s) := by
      calc 400 * α * P ^ 6 * (|c| + |κ'| + ‖Y‖) ≤ 400 * α * P ^ 6 * (3 * P ^ 2 * s) := by gcongr
        _ = 12 * (100 * (α * P ^ 6)) * (P ^ 2 * s) := by ring
        _ ≤ 12 * 1 * (P ^ 5 * s) := by
          gcongr
          · exact h.small
          · exact h.one_le
          · norm_num
        _ = _ := by ring
    rw [hC₂]
    have h3 := abs_sub (fderiv ℝ (rayGeomC α J Ω f) (p, y) (c • torusAngularVelocity Ω p, u₂) +
      R₁ / (2 * phaseGraphRadial G q ^ 2)) (R₁ / (2 * phaseGraphRadial G q ^ 2))
    rw [add_sub_cancel_right] at h3
    have h4 : 0 ≤ P ^ 5 * s := by positivity
    linarith only [h3, r₂, hR₃, h2, h4]
  · calc _ ≤ 20 * P ^ 4 * (3 * P ^ 2 * (|r'| / α + |c| + ‖Y‖)) := by gcongr
      _ = _ := by ring

end RayGeomChartAt

end NLW
