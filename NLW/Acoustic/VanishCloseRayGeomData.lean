module

public import NLW.Acoustic.VanishCloseRayGeomStop
public import NLW.Acoustic.GraphFullConeMargin

import NLW.Acoustic.VanishClosePathEstOuter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The phase data of the frozen symbols and the outer coefficients at a state

Section 7.3, (7.18).

* `RayGeomPhaseData`: the frozen symbols are the acoustic symbols of a phase whose outer chart is a
  profile with the bounds of Theorem 2, over a ball inside `κ ≥ -1/4`.
* `RayGeomRange`: the smallness of `ε` and `α` on the range `κ ≤ A`.
* `RayGeomPhaseData.state_coeff`: (7.18) at a state with `κ ≤ A`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "Base" => TorusPhase × Space
local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

variable {R : ℝ}

/-- The symbols `S` over the ball of radius `R` are the acoustic symbols of the phase `f`, with
outer profile `Gc` satisfying Theorem 2; the ball is inside the region `κ ≥ -1/4`, and the packet
centers are separated by `d` on the round sphere. -/
structure RayGeomPhaseData {ι : Type*} (S : GraphJoinPlateauLimitSymbols R) (f : Base → ℝ)
    (q α L K ε Λ d C c : ℝ) (rate : Angles)
    (center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))) (Gc : Seed → ℝ) :
    Prop where
  symbols : RayGeomSymbols S f q
  radius_lt : R < q
  cone : R ≤ fullConeSimilarityRadius α L
  chart : RayGeomOuterChart S.Ω rate f α L K Gc
  bounds : RayPhaseBounds (nullSphereRadius (α * L)) K ε Λ d C c rate center Gc
  separated : ∀ ⦃i j⦄, i ≠ j →
    d ≤ nullSphereRadius (α * L) * packetRoundAngle (center i) (center j)

/-- The assumed smallness conditions for the coefficient bounds on `-1/4 ≤ κ ≤ A`.
`eventually_rayGeom_slope_budgets` gives them with `A = K`, for `α ≤ ε ^ 22` and small `ε`. -/
structure RayGeomRange (α L K ε Λ C c A : ℝ) : Prop where
  α_pos : 0 < α
  α_lt : α < 1
  L_pos : 0 < L
  L_le : L ≤ 1
  core : α * L * K < 1
  radius : 1 ≤ nullSphereRadius (α * L)
  ε_pos : 0 < ε
  ε_le : ε ≤ 1
  one_le_C : 1 ≤ C
  one_le_Λ : 1 ≤ Λ
  c_pos : 0 < c
  width : α * Λ ≤ 1
  two_le : 2 ≤ A
  le_K : A ≤ K
  small : 100 * (α * (5 * C * A) ^ 6) ≤ 1
  sign : 1600 * C ^ 3 * (5 * C * A) ^ 7 * α ≤ min c 1 * ε ^ 2

namespace RayGeomRange

variable {α L K ε Λ C c A : ℝ} (h : RayGeomRange α L K ε Λ C c A)
include h

theorem αL_lt : α * L < 1 := by
  have := mul_le_mul_of_nonneg_left h.L_le h.α_pos.le
  linarith only [this, h.α_lt]

theorem K_nonneg : 0 ≤ K := by linarith only [h.two_le, h.le_K]

theorem radius_pos : 0 < nullSphereRadius (α * L) := one_pos.trans_le h.radius

theorem ne_zero {y : Space} (hy : rayGeomKappa α L y ≤ A) : y ≠ 0 :=
  ne_zero_of_rayGeomKappa_le h.α_pos h.L_pos h.K_nonneg h.core (hy.trans h.le_K)

theorem continuous_kappa : Continuous (rayGeomKappa α L) := by
  have h₁ := h.α_pos
  have h₂ := h.L_pos
  have e : rayGeomKappa α L = fun y ↦ (1 - ‖y‖) / (α * L * (1 + ‖y‖)) :=
    funext fun y ↦ rayGeomKappa_eq α L y
  rw [e]
  exact (continuous_const.sub continuous_norm).div
    (continuous_const.mul (continuous_const.add continuous_norm)) fun y ↦ by positivity

end RayGeomRange

namespace RayGeomPhaseData

variable {ι : Type*} {S : GraphJoinPlateauLimitSymbols R} {f : Base → ℝ}
  {q α L K ε Λ d C c A : ℝ} {rate : Angles}
  {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))} {Gc : Seed → ℝ}

/-- The states over the ball lie in `κ ≥ -1/4`. -/
theorem kappa_ge (hd : RayGeomPhaseData S f q α L K ε Λ d C c rate center Gc) (hα : 0 < α)
    (hL : 0 < L) (hαL : α * L < 1) {y : Space} (hy : y ∈ closedBall (0 : Space) R) :
    -(1 / 4 : ℝ) ≤ rayGeomKappa α L y := by
  have h₁ := (mem_closedBall_zero_iff.mp hy).trans hd.cone
  have hdo : 0 < 1 - α * L / 4 := by linarith only [hαL]
  have hαL₀ := mul_pos hα hL
  rw [fullConeSimilarityRadius, le_div_iff₀ hdo] at h₁
  rw [rayGeomKappa_eq, le_div_iff₀ (by positivity)]
  linarith only [h₁]

/-- (7.18) at a state with `κ ≤ A`, including the sign of `C_r` (`∂_{r₊} ϑ` in the paper) off the
packets. -/
theorem state_coeff (hd : RayGeomPhaseData S f q α L K ε Λ d C c rate center Gc)
    (h : RayGeomRange α L K ε Λ C c A) {x : RayT} (hp : x.1 ∈ torusPhaseSet)
    (hx : x.2.1 ∈ closedBall (0 : Space) R) (hκ : rayGeomKappa α L x.2.1 ≤ A) :
    let j := rayGeomStateJet α (nullSphereRadius (α * L)) S.Ω f x
    RayOuterCoeff α Λ (rayOuterConst C A) (rayGeomKappa α L x.2.1) (1 / (12 * C)) j ∧
      (rayGeomKappa α L x.2.1 ≤ 2 → j.C ≤ C) ∧
      ∀ Y : Metric.sphere (0 : Space) (nullSphereRadius (α * L)),
        (Y : Space) = rayGeomSphere (nullSphereRadius (α * L)) x →
        (∀ i, d / 4 ≤ nullSphereRadius (α * L) * packetRoundAngle Y (center i)) →
          j.Cr ≤ -(min c 1 / (4 * C ^ 3) * ε ^ 2 / α) := by
  intro j
  have hκ' : rayGeomKappa α L x.2.1 ∈ Icc (-(1 / 4 : ℝ)) A :=
    ⟨hd.kappa_ge h.α_pos h.L_pos h.αL_lt hx, hκ⟩
  have hx₀ := h.ne_zero hκ
  obtain ⟨θ, hθ⟩ := hd.bounds.chartAt hd.symbols.smooth hd.chart h.α_pos h.α_lt h.L_pos h.L_le
    h.core h.radius h.one_le_C h.one_le_Λ h.ε_pos.le h.ε_le h.two_le h.le_K h.small hp
  have hc := hθ x.2.1 hκ'
  have hD := (hd.symbols.outer_pos hp (closedBall_subset_closedBall hd.radius_lt.le hx) hx₀).ne'
  obtain ⟨h₁, h₂⟩ := hd.bounds.outerCoeff hc hD h.one_le_C h.one_le_Λ h.width h.ε_le h.two_le
    h.le_K hκ'
  refine ⟨h₁, h₂, fun Y hY hO ↦ ?_⟩
  refine hd.bounds.outerSign hc hD h.one_le_C h.c_pos (pow_le_one₀ h.ε_pos.le h.ε_le) h.le_K
    h.sign hκ' Y ?_ hO
  rw [hY, rayGeomSphere, coe_sphereNormalize_of_ne_zero hx₀, smul_smul]

end RayGeomPhaseData

end NLW
