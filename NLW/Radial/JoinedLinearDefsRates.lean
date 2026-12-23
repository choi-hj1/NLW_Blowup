module

public import NLW.Radial.JoinedLinearDefsMaps
import NLW.Radial.LogDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The radial derivatives of the change of representation

Section 5.2, (5.14) and (5.3), in the variable `x` of the outer interval. On `clampInterval`, where
`0.8 K < κ < 1.7 K`, one has `κ = 1 + ε x` and `dξ/dx = -ε / (2 κ)`. The file computes there the
derivatives of `ξ`, of the radius, of the phase and of the amplitude used in the outer
representation of a field. The radial derivative of the representation itself is
`radial_transition_apply` in `NLW.Radial.JoinedLinearDefsTransition`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

variable (q : JoinedParams)

/-- The interval `0.8 K < κ < 1.7 K` on which `κ = 1 + ε x` is not changed by the clamp. -/
@[expose] noncomputable def clampInterval : Set ℝ :=
  Ioo ((4 / 5 * q.K - 1) / q.ε) ((17 / 10 * q.K - 1) / q.ε)

theorem mem_clampInterval {x : ℝ} : x ∈ q.clampInterval ↔ 4 / 5 * q.K < 1 + q.ε * x ∧
    1 + q.ε * x < 17 / 10 * q.K := by
  rw [clampInterval, mem_Ioo, div_lt_iff₀ q.eps_pos, lt_div_iff₀ q.eps_pos]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem isOpen_clampInterval : IsOpen q.clampInterval := isOpen_Ioo

theorem overlap_subset_clampInterval : q.overlap ⊆ q.clampInterval := fun x hx => by
  obtain ⟨h₁, h₂⟩ := q.mem_overlap.1 hx
  exact q.mem_clampInterval.2 ⟨by linarith [q.K_pos], by linarith [q.K_pos]⟩

section Rates

variable {q} {x : ℝ} (hx : x ∈ q.clampInterval)

include hx

theorem kappa_eq_of_mem : q.kappa x = 1 + q.ε * x :=
  q.kappa_eq (q.mem_clampInterval.1 hx).1.le (q.mem_clampInterval.1 hx).2.le

theorem hasDerivAt_xi : HasDerivAt q.xi (-(q.ε / (2 * q.kappa x))) x := by
  have hκ : HasDerivAt q.kappa q.ε x := by
    have h₁ : HasDerivAt (fun x => 1 + q.ε * x) q.ε x := by
      simpa using ((hasDerivAt_id x).const_mul q.ε).const_add 1
    refine h₁.congr_of_eventuallyEq ?_
    filter_upwards [q.isOpen_clampInterval.mem_nhds hx] with y hy
    exact kappa_eq_of_mem hy
  refine ((hasDerivAt_radial_xi q.alpha_pos q.L_pos (q.kappa_pos x)).comp x hκ).congr_deriv ?_
  have := (q.kappa_pos x).ne'
  field_simp

theorem hasDerivAt_comp_xi {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' (q.xi x)) :
    HasDerivAt (fun x => g (q.xi x)) (-(q.ε / (2 * q.kappa x)) * g') x :=
  (hg.comp x (hasDerivAt_xi hx)).congr_deriv (mul_comm _ _)

theorem hasDerivAt_radius :
    HasDerivAt q.radius (-(q.ε / (2 * q.kappa x)) * Real.cosh (q.xi x)) x :=
  hasDerivAt_comp_xi hx (Real.hasDerivAt_sinh _)

private theorem hasDerivAt_primitive {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0)) :
    HasDerivAt (fun x => ∫ u in q.xiCut..q.xi x, g u)
      (-(q.ε / (2 * q.kappa x)) * g (q.xi x)) x := by
  refine hasDerivAt_comp_xi hx (g := fun t => ∫ u in q.xiCut..t, g u) ?_
  have hc : ContinuousOn g (uIcc q.xiCut (q.xi x)) := hg.mono fun u hu =>
    (lt_min q.xiCut_pos (q.xi_pos x)).trans_le hu.1
  exact intervalIntegral.integral_hasDerivAt_right hc.intervalIntegrable
    (hg.stronglyMeasurableAtFilter isOpen_Ioi _ (q.xi_pos x))
    (hg.continuousAt (Ioi_mem_nhds (q.xi_pos x)))

theorem hasDerivAt_phase : HasDerivAt q.phase (1 / (2 * q.kappa x) *
    (((1 + 2 * q.α) * q.v (q.xi x) - Real.sqrt (1 + 2 * q.α)) / radialA q.α (q.v (q.xi x)))) x := by
  have hc : Continuous fun u => ((1 + 2 * q.α) * q.v u - Real.sqrt (1 + 2 * q.α)) /
      radialA q.α (q.v u) :=
    ((continuous_const.mul q.slope.smooth.continuous).sub continuous_const).div
      q.contDiff_radialA.continuous fun u => (q.coefficient_bounds u).2.1.ne'
  refine ((hasDerivAt_primitive hx hc.continuousOn).const_mul (-(1 / q.ε))).congr_deriv ?_
  have h₁ := q.eps_pos.ne'
  have h₂ := (q.kappa_pos x).ne'
  field_simp

theorem hasDerivAt_amplitude : HasDerivAt q.amplitude (q.amplitude x *
    (-(q.ε / (2 * q.kappa x)) * ((Real.cosh (q.xi x) / Real.sinh (q.xi x) - radialConjugationB q.α) /
      radialA q.α (q.v (q.xi x))))) x := by
  have hc : ContinuousOn (fun u => (Real.cosh u / Real.sinh u - radialConjugationB q.α) /
      radialA q.α (q.v u)) (Ioi 0) :=
    ((Real.continuous_cosh.continuousOn.div Real.continuous_sinh.continuousOn fun u hu =>
      (Real.sinh_pos_iff.2 hu).ne').sub continuousOn_const).div
        q.contDiff_radialA.continuous.continuousOn fun u _ => (q.coefficient_bounds u).2.1.ne'
  exact (hasDerivAt_primitive hx hc).exp

end Rates

end JoinedParams

end NLW
