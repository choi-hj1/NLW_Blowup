module

public import NLW.Acoustic.OuterChartRefScalar
public import NLW.Acoustic.OuterChartDataActual
public import NLW.Acoustic.BaseFamilyOuterGlobalProfile
import all NLW.Angular.OutgoingFlatIdentification
import NLW.Angular.FrameSupport
import NLW.Angular.ChartSourceJets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The normal chart about a packet in the coordinates of the comparison

Section 3.3, (3.24), and Section 6.3. The frame of the projection chart about a point `c` of the
sphere and the directions of the outgoing profiles satisfy `OuterChartRefSetting`, with the clock of
the packet construction. In this frame the linear chart map of the comparison is the projection to
the tangent plane together with the translated angles.
-/

public section

open Set
open scoped BigOperators InnerProductSpace

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The two tangent vectors at `c` of the frame of the projection chart. -/
@[expose] noncomputable def outerChartRefFrame (c : UnitSphere) (v : Fin 2) : Space :=
  (sphereFrame c).symm (EuclideanSpace.single v.castSucc (1 : ℝ))

theorem outerChartRefFrame_inner (c : UnitSphere) (v : Fin 2) (x : Space) :
    ⟪outerChartRefFrame c v, x⟫_ℝ = sphereFrame c x v.castSucc := by
  rw [← (sphereFrame c).inner_map_map, outerChartRefFrame, LinearIsometryEquiv.apply_symm_apply,
    EuclideanSpace.inner_single_left, map_one, one_mul]

/-- The frame is tangent to the sphere at `c`. -/
theorem outerChartRefFrame_center (c : UnitSphere) (v : Fin 2) :
    ⟪outerChartRefFrame c v, (c : Space)⟫_ℝ = 0 := by
  rw [outerChartRefFrame_inner, sphereFrame_apply_center]
  fin_cases v <;> rfl

theorem outerChartRefFrame_orthonormal (c : UnitSphere) (v w : Fin 2) :
    ⟪outerChartRefFrame c v, outerChartRefFrame c w⟫_ℝ = if v = w then 1 else 0 := by
  rw [outerChartRefFrame_inner, outerChartRefFrame, LinearIsometryEquiv.apply_symm_apply]
  fin_cases v <;> fin_cases w <;> simp

/-- The frame of the chart and the directions of the outgoing profiles, with the clock of the
packets. -/
theorem outerChartRef_setting_packet {ε J : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hJ : 1 ≤ J) (N Λ : ℕ)
    (c : UnitSphere) : OuterChartRefSetting ε J (outerGlobalClock N) (outerChartRefFrame c)
      (outerChartActualFrame N Λ) where
  eps_pos := hε
  eps_le := hε₁
  one_le := hJ
  frame := outerChartRefFrame_orthonormal c
  clock := by
    rw [outerGlobalClock, smul_smul, mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul]
    simp only [outerChartActualFrame, angularTime, Nat.cast_mul, Nat.cast_ofNat]

/-- The chart map of the comparison is the projection to the tangent plane together with the angles
translated by the chart position. -/
theorem outerChartRefMap_packet (ε Q : ℝ) (N Λ : ℕ) (c : UnitSphere) (t : ℝ) (θ : Angles) (x : Space) :
    outerChartRefMap ε Q (outerChartRefFrame c) (outerChartActualFrame N Λ) (t, (θ, x)) =
      (t, (frameProjection c (Q • x), (2 * Real.pi) • θ +
        ((Λ : ℝ) / (10 * (N : ℝ)) / ε) • frameProjection c (Q • x))) := by
  have h (v : Fin 2) : ⟪outerChartRefFrame c v, x⟫_ℝ = sphereFrame c x v.castSucc :=
    outerChartRefFrame_inner c v x
  have hp : frameProjection c (Q • x) = (Q * sphereFrame c x 0, Q * sphereFrame c x 1) := by
    unfold frameProjection
    rw [map_smul]
    rfl
  rw [outerChartRefMap_apply, hp]
  simp only [h, outerChartActualFrame, outgoingFlatAngular]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change (2 * Real.pi) • θ + _ = (2 * Real.pi) • θ + _
  congr 1
  refine Prod.ext ?_ ?_
  · simp
    ring
  · simp
    ring

/-- The projection of a direction in the chart is shorter than the chord to the center. -/
theorem outerChartRef_planarNorm_le (Q : ℝ) (c : UnitSphere) (y : UnitSphere) :
    (frameProjection c (Q • (y : Space))).1 ^ 2 + (frameProjection c (Q • (y : Space))).2 ^ 2 ≤
      (Q * ‖(y : Space) - c‖) ^ 2 := by
  have h₀ : (frameProjection c (Q • (y : Space))) = (Q * sphereFrame c ((y : Space) - c) 0,
      Q * sphereFrame c ((y : Space) - c) 1) := by
    unfold frameProjection
    rw [map_smul, map_sub, sphereFrame_apply_center]
    refine Prod.ext ?_ ?_
    · change Q * sphereFrame c (y : Space) 0 = Q * (sphereFrame c (y : Space) 0 - 0)
      rw [sub_zero]
    · change Q * sphereFrame c (y : Space) 1 = Q * (sphereFrame c (y : Space) 1 - 0)
      rw [sub_zero]
  have h₁ : ‖sphereFrame c ((y : Space) - c)‖ ^ 2 = ‖(y : Space) - c‖ ^ 2 := by
    rw [LinearIsometryEquiv.norm_map]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h₁
  rw [h₀]
  dsimp only
  rw [mul_pow, mul_pow, mul_pow, ← h₁]
  have h₂ := mul_nonneg (sq_nonneg Q) (sq_nonneg (sphereFrame c ((y : Space) - c) 2))
  linarith only [h₂]

end NLW
