module

public import NLW.Radial.JoinedLocalMultiplierSeam
public import NLW.Radial.BasicBCloseConnectActualClock

import all NLW.Radial.Asymptotic
import NLW.Radial.LogDerivative
import NLW.Radial.RatioExpansion
import NLW.Radial.JoinedKernelSupports
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The ball clock in the outer variable on the overlap

Section 5.1 and (5.29). On the part `K ≤ κ ≤ 2 K` of the ball the radial variable is expressed by `x
= (κ - 1) / ε`. For the actual clock `ξ` the inverse function `r(x)` satisfies `ξ (r(x)) = ξ(κ)`,
its derivative is `-ε / (2 P_b)`, and the principal coefficient is at least `a₀ ε ^ 2` there.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

variable {ε ℓ α a₀ Cρ rc : ℝ} {v ξ q : ℝ → ℝ}

local notation "c" => radialOuterCoefficients ε ℓ α v
local notation "Ξ" => radialXi α (ε ^ 2 * ℓ)
local notation "clock" => physicalJoinedClockOfShell ε ℓ α v

/-- The overlap `K ≤ κ ≤ 2 K` in the outer variable. -/
@[expose] noncomputable def smallCollar (ε : ℝ) : Set ℝ :=
  Icc ((radialCut ε - 1) / ε) ((2 * radialCut ε - 1) / ε)

theorem kappa_mem_of_mem_smallCollar (hε : 0 < ε) {x : ℝ} (hx : x ∈ smallCollar ε) :
    1 + ε * x ∈ Icc (radialCut ε) (2 * radialCut ε) := by
  have h₁ := (div_le_iff₀ hε).1 hx.1
  have h₂ := (le_div_iff₀ hε).1 hx.2
  constructor
  · linarith only [h₁]
  · linarith only [h₂]

private theorem continuous_slope (hv : ContDiff ℝ ∞ v)
    (hA : ∀ y, 0 < 1 - v y ^ 2 ∧ 0 < radialA α (v y) ∧ radialA α (v y) ≤ 1) :
    Continuous fun y => radialA α (v y) := by
  unfold radialA
  exact (continuous_const.sub (continuous_const.mul (hv.continuous.pow 2))).div
    (continuous_const.sub (hv.continuous.pow 2)) fun y => (hA y).1.ne'

/-- The integral of the inverse Jacobian along the clock is the time. -/
theorem IsActualRadialClock.integral_inv (h : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) :
    ∫ u in (0 : ℝ)..ξ r, (radialA α (v u))⁻¹ = r := by
  have hAc := continuous_slope hv h.coefficient
  have hi : Continuous fun y => (radialA α (v y))⁻¹ :=
    hAc.inv₀ fun y => (h.coefficient y).2.1.ne'
  let G : ℝ → ℝ := fun y => ∫ u in (0 : ℝ)..y, (radialA α (v u))⁻¹
  have hG (r : ℝ) : HasDerivAt (fun r => G (ξ r) - r) 0 r := by
    have h₁ : HasDerivAt G (radialA α (v (ξ r)))⁻¹ (ξ r) :=
      intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable _ _)
        (hi.stronglyMeasurableAtFilter _ _) hi.continuousAt
    refine ((h₁.comp r (h.hasDerivAt r)).sub (hasDerivAt_id r)).congr_deriv ?_
    rw [inv_mul_cancel₀ (h.coefficient _).2.1.ne', sub_self]
  have hc := is_const_of_deriv_eq_zero (fun r => (hG r).differentiableAt)
    (fun r => (hG r).deriv) r 0
  have h₀ : G (ξ 0) - 0 = 0 := by
    change (∫ u in (0 : ℝ)..ξ 0, (radialA α (v u))⁻¹) - 0 = 0
    rw [h.zero, intervalIntegral.integral_same, sub_zero]
  exact sub_eq_zero.1 (hc.trans h₀)

theorem radialXi_sub_le (hα : 0 < α) (hL : 0 < ε ^ 2 * ℓ) {K κ : ℝ} (hK : 0 < K)
    (hκ : κ ∈ Icc K (2 * K)) : Ξ κ ≤ Ξ K ∧ Ξ K - Ξ κ ≤ 1 / 2 := by
  have hκ₀ : 0 < κ := hK.trans_le hκ.1
  have hp : 0 < α * (ε ^ 2 * ℓ) := mul_pos hα hL
  have he {t : ℝ} (ht : 0 < t) : Ξ t = -(Real.log (α * (ε ^ 2 * ℓ)) + Real.log t) / 2 := by
    rw [radialXi, one_div, Real.log_inv, Real.log_mul hp.ne' ht.ne']
  have hlog : Real.log K ≤ Real.log κ := Real.log_le_log hK hκ.1
  have hlog' : Real.log κ ≤ Real.log 2 + Real.log K := by
    rw [← Real.log_mul two_ne_zero hK.ne']
    exact Real.log_le_log hκ₀ hκ.2
  have h2 : Real.log 2 ≤ 1 :=
    (Real.log_le_sub_one_of_pos two_pos).trans_eq (by norm_num)
  rw [he hκ₀, he hK]
  constructor <;> linarith only [hlog, hlog', h2]

/-- On the overlap the inverse clock is a time of the ball interval at which the
clock equals the hyperbolic radius of `κ`. -/
theorem IsActualRadialClock.clock_ofShell (h : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (hv : ContDiff ℝ ∞ v) (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) {x : ℝ}
    (hx : x ∈ smallCollar ε) :
    clock x ∈ Ioc 0 rc ∧ ξ (clock x) = Ξ (1 + ε * x) ∧ ξ rc - ξ (clock x) ≤ 1 / 2 := by
  have hK := radialCut_pos hε
  obtain ⟨h₁, h₂⟩ := radialXi_sub_le hα (by positivity : 0 < ε ^ 2 * ℓ) hK
    (kappa_mem_of_mem_smallCollar hε hx)
  rw [← h.seam] at h₁ h₂
  have h₃ : 0 < Ξ (1 + ε * x) := by linarith only [h₂, h.two_le_seam]
  obtain ⟨r, hr, hre⟩ : Ξ (1 + ε * x) ∈ ξ '' Icc 0 rc :=
    intermediate_value_Icc h.time_pos.le h.smooth.continuous.continuousOn
      ⟨h.zero.trans_le h₃.le, h₁⟩
  have hc : clock x = r := by
    change (∫ u in (0 : ℝ)..Ξ (1 + ε * x), (radialA α (v u))⁻¹) = r
    rw [← hre, h.integral_inv hv]
  rw [hc]
  refine ⟨⟨hr.1.lt_of_ne fun h₀ => ?_, hr.2⟩, hre, by rwa [hre]⟩
  rw [← h₀, h.zero] at hre
  exact h₃.ne hre

/-- The interface is the end of the ball interval. -/
theorem IsActualRadialClock.clock_ofShell_seam (h : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (hv : ContDiff ℝ ∞ v) (hε : 0 < ε) : clock (c).xc = rc := by
  rw [physical_joined_clock_of_shell_interface hε.ne', ← h.seam]
  exact h.integral_inv hv rc

/-- The principal coefficient on the overlap is `κ A_b`, and it is at least
`a₀ ε ^ 2`. -/
theorem IsActualRadialClock.principal_ofShell (h : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (hv : IsActualRadialSlope α v) (hε : 0 < ε) (hK : 1 ≤ radialCut ε) (hℓ : 0 < ℓ) (hα : 0 < α)
    {x : ℝ} (hx : x ∈ smallCollar ε) :
    (c).P x = (1 + ε * x) * radialA α (v (Ξ (1 + ε * x))) ∧ a₀ * ε ^ 2 ≤ (c).P x ∧
      (c).P x ≤ 2 * radialCut ε := by
  obtain ⟨hr, hre, -⟩ := h.clock_ofShell hv.smooth hε hℓ hα hx
  have hκ := kappa_mem_of_mem_smallCollar hε hx
  have hκ₁ : 1 ≤ 1 + ε * x := hK.trans hκ.1
  have hξ : 0 < Ξ (1 + ε * x) := by
    rw [← hre, ← h.zero]
    exact h.strictMono hr.1
  have hP : (c).P x = (1 + ε * x) * radialA α (v (Ξ (1 + ε * x))) := by
    rw [(radialOuterCoefficients_eq_physical (ε := ε) (ℓ := ℓ) (α := α) (v := v)
      (by linarith only [hκ₁] : 1 / 2 ≤ 1 + ε * x)).1]
    exact outerPrincipal_eq_mul_radialA hα (by positivity) (zero_lt_one.trans_le hκ₁)
      (hv.bounds _ hξ).1 ((hv.bounds _ hξ).2.trans (sub_lt_self 1 hα))
  obtain ⟨-, hA, hA₁⟩ := h.coefficient (Ξ (1 + ε * x))
  refine ⟨hP, ?_, ?_⟩
  · rw [hP]
    have h₁ := h.lower _ hr
    rw [hre] at h₁
    exact h₁.trans (le_mul_of_one_le_left hA.le hκ₁)
  · rw [hP]
    exact (mul_le_of_le_one_right (zero_le_one.trans hκ₁) hA₁).trans hκ.2

/-- The derivative of the inverse clock is `-ε / (2 P_b)`. -/
theorem IsActualRadialClock.hasDerivAt_clock (h : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (hv : IsActualRadialSlope α v) (hε : 0 < ε) (hK : 1 ≤ radialCut ε) (hℓ : 0 < ℓ) (hα : 0 < α)
    {x : ℝ} (hx : x ∈ smallCollar ε) :
    HasDerivAt clock (-(ε / (2 * (c).P x))) x := by
  have hκ : 0 < 1 + ε * x :=
    (radialCut_pos hε).trans_le (kappa_mem_of_mem_smallCollar hε hx).1
  have hi : Continuous fun y => (radialA α (v y))⁻¹ :=
    (continuous_slope hv.smooth h.coefficient).inv₀ fun y => (h.coefficient y).2.1.ne'
  have h₁ : HasDerivAt (fun y => ∫ u in (0 : ℝ)..y, (radialA α (v u))⁻¹)
      (radialA α (v (Ξ (1 + ε * x))))⁻¹ (Ξ (1 + ε * x)) :=
    intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable _ _)
      (hi.stronglyMeasurableAtFilter _ _) hi.continuousAt
  have h₂ := (hasDerivAt_radial_xi hα (by positivity : 0 < ε ^ 2 * ℓ) hκ).comp x
    (((hasDerivAt_id x).const_mul ε).const_add 1)
  refine (h₁.comp x h₂).congr_deriv ?_
  rw [(h.principal_ofShell hv hε hK hℓ hα hx).1]
  have hA := (h.coefficient (Ξ (1 + ε * x))).2.1
  field_simp [hκ.ne', hA.ne']

end NLW
