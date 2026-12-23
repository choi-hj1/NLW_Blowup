module

public import NLW.Radial.BasicBCloseConnectPairing
public import NLW.Radial.JoinedLinearBridgeTorus
public import NLW.Radial.JoinedLinearDefsSpace
import all NLW.Radial.JoinedHighOrderActualFields
import NLW.Radial.JetBox
import NLW.Radial.JoinedPhysicalInverse
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The conjugated field of a joined field in the radial clock of the ball

Section 5.2. In the clock `r` of the ball, with `ξ_r = A_b`, the conjugated field is `F(r, Θ, ω) =
d_b(r) f(Θ - Ω H_b(r) / ε, sinh ξ(r) ω)`. The file defines it as a smooth function of `(r, Θ, y)`,
shows that it vanishes at the center, and proves that near the interface it is the outer
representation of `f` read in the variable `x = (κ - 1) / ε`. For a joined field it follows that the
values agree at the interface and that `F_r = -(2 P_b / ε) F_x` there. The clock is a hypothesis
(`IsActualRadialClock`). The agreement with the outer representation holds on a left neighbourhood
of the interface. -/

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

/-- The phase `-H_b(r) / ε` in the clock of the ball. -/
@[expose] noncomputable def clockPhase (rc : ℝ) (ξ : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(1 / q.ε) * radialConjugationShift q.α rc (q.v ∘ ξ) r

variable {q} {a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ} (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)

include H in
theorem contDiff_clockPhase : ContDiff ℝ ∞ (q.clockPhase rc ξ) :=
  contDiff_const.mul (contDiff_radialConjugationShift (q.slope.smooth.comp H.smooth))

/-- Section 5.2: the conjugated field `d_b(r) f(Θ - Ω H_b(r) / ε, sinh ξ(r) y)` in the clock of the
ball. -/
@[expose] noncomputable def clockField : Ball →ₗ[ℝ] Smooth :=
  joinedTransition (contDiff_joinedRegularAmplitude (rc := rc) H.smooth H.remainder_smooth)
    (contDiff_clockPhase H) (Real.contDiff_sinh.comp H.smooth) q.Ω

theorem clockField_apply (f : Ball) (z : Outer) : (clockField H f : Outer → ℝ) z =
    joinedRegularAmplitude rc ξ ϱ z.1 *
      (f : Cell → ℝ) (z.2.1 + q.clockPhase rc ξ z.1 • q.Ω, Real.sinh (ξ z.1) • z.2.2) := rfl

/-- The conjugated field vanishes at the center. -/
theorem clockField_zero (f : Ball) (y : Cell) : (clockField H f : Outer → ℝ) (0, y) = 0 := by
  rw [clockField_apply, joinedRegularAmplitude_zero H.zero, zero_mul]

/-- The conjugated field of a periodic field is periodic: the time translation is a translation
of the torus. -/
theorem clockField_mem_smallPeriodic {f : Ball} (hf : f ∈ joinedLinearBallPeriodic) :
    clockField H f ∈ smallPeriodic := fun i z => by
  rw [clockField_apply, clockField_apply]
  have h₁ : (z + smallTorusUnit i).1 = z.1 := add_zero _
  have h₂ := hf i (z.2.1 + q.clockPhase rc ξ z.1 • q.Ω, Real.sinh (ξ z.1) • z.2.2)
  rw [h₁, ← h₂]
  refine congrArg (fun y : Cell => _ * (f : Cell → ℝ) y) (Prod.ext ?_ ?_)
  · exact add_right_comm _ _ _
  · change Real.sinh (ξ z.1) • (z.2.2 + 0) = Real.sinh (ξ z.1) • z.2.2 + 0
    rw [add_zero, add_zero]

/-- The outer variable `x = (κ - 1) / ε` in the clock of the ball. -/
@[expose] noncomputable def clockOuter (q : JoinedParams) (ξ : ℝ → ℝ) : ℝ → ℝ :=
  radialOuterCoordinate q.ε q.α q.L ξ

include H

theorem clock_pos {r : ℝ} (hr : 0 < r) : 0 < ξ r := by
  rw [← H.zero]
  exact H.strictMono hr

theorem clockOuter_right : q.clockOuter ξ rc = q.right :=
  radialOuterCoordinate_interface (v := q.v) q.alpha_pos q.L_pos q.K_pos H.seam

theorem hasDerivAt_clockOuter : HasDerivAt (q.clockOuter ξ)
    (-(2 * (q.K * radialA q.α (q.v (ξ rc))) / q.ε)) rc := by
  have h := hasDerivAt_radialOuterCoordinate (ε := q.ε) (α := q.α) (L := q.L) (H.hasDerivAt rc)
  have h₁ : radialKappa q.α q.L (ξ rc) = q.K := by
    rw [H.seam]
    exact radialKappa_radialXi q.alpha_pos q.L_pos q.K_pos
  rwa [h₁] at h

private theorem eventually_xi : ∀ᶠ r in 𝓝 rc, 0 < r ∧ q.xi (q.clockOuter ξ r) = ξ r := by
  have hK := q.K_pos
  have hc : Continuous fun r => radialKappa q.α q.L (ξ r) :=
    (Real.continuous_exp.comp (continuous_const.mul H.smooth.continuous)).div_const _
  have h₁ : radialKappa q.α q.L (ξ rc) = q.K := by
    rw [H.seam]
    exact radialKappa_radialXi q.alpha_pos q.L_pos hK
  have h₂ : ∀ᶠ r in 𝓝 rc, radialKappa q.α q.L (ξ r) ∈ Ioo (4 / 5 * q.K) (17 / 10 * q.K) :=
    hc.continuousAt.eventually_mem (Ioo_mem_nhds (by rw [h₁]; linarith) (by rw [h₁]; linarith))
  filter_upwards [h₂, lt_mem_nhds H.time_pos] with r hr hr₀
  refine ⟨hr₀, ?_⟩
  have h₃ : 1 + q.ε * q.clockOuter ξ r = radialKappa q.α q.L (ξ r) := by
    rw [clockOuter, radialOuterCoordinate, mul_div_cancel₀ _ q.eps_pos.ne', add_sub_cancel]
  rw [xi, q.kappa_eq (h₃ ▸ hr.1.le) (h₃ ▸ hr.2.le), h₃,
    radialXi_radialKappa q.alpha_pos q.L_pos]

/-- The change of variables `ξ = ξ(r)` in the integrals of the phase and the amplitude. -/
private theorem integral_clock {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0)) {r : ℝ} (hr : 0 < r) :
    ∫ u in q.xiCut..ξ r, g u / radialA q.α (q.v u) = ∫ s in rc..r, g (ξ s) := by
  have hpos : ∀ s ∈ uIcc rc r, 0 < ξ s := fun s hs => clock_pos H ((lt_min H.time_pos hr).trans_le hs.1)
  have hA : Continuous fun u => radialA q.α (q.v u) := q.contDiff_radialA.continuous
  have h := intervalIntegral.integral_comp_mul_deriv' (a := rc) (b := r)
    (g := fun u => g u / radialA q.α (q.v u)) (fun s _ => H.hasDerivAt s)
    (hA.comp H.smooth.continuous).continuousOn
    ((hg.div hA.continuousOn fun u _ => (q.coefficient_bounds u).2.1.ne').mono (by
      rintro _ ⟨s, hs, rfl⟩
      exact hpos s hs))
  have h₁ : ξ rc = q.xiCut := H.seam
  rw [← h₁, ← h]
  exact intervalIntegral.integral_congr fun s _ =>
    div_mul_cancel₀ _ (q.coefficient_bounds (ξ s)).2.1.ne'

/-- Near the interface the conjugated field is the outer representation read in the outer
variable. -/
theorem eventually_clockField_eq : ∀ᶠ r in 𝓝[≤] rc, ∀ (f : Ball) (y : Cell),
    (clockField H f : Outer → ℝ) (r, y) = (q.transition f : Outer → ℝ) (q.clockOuter ξ r, y) := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_xi H), self_mem_nhdsWithin] with r hr hrc
  obtain ⟨hr, hxi⟩ := hr
  intro f y
  have hphase : q.phase (q.clockOuter ξ r) = q.clockPhase rc ξ r := by
    rw [phase, hxi, clockPhase]
    exact congrArg _ (integral_clock H ((contDiff_const.mul q.slope.smooth).sub
      contDiff_const).continuous.continuousOn hr)
  have hamp : q.amplitude (q.clockOuter ξ r) = joinedRegularAmplitude rc ξ ϱ r := by
    rw [joinedRegularAmplitude_eq_radialConjugationAmplitude (α := q.α)
      (A := fun s => radialA q.α (q.v (ξ s))) hrc (fun s hs => clock_pos H (hr.trans_le hs.1))
      (q.contDiff_radialA.continuous.comp H.smooth.continuous).continuousOn
      (fun s _ => H.hasDerivAt s) (fun s hs => H.remainder_eq s (hr.trans_le hs.1)),
      amplitude, hxi, radialConjugationAmplitude, radialConjugationLogAmplitude]
    refine congrArg _ ((integral_clock H (g := fun u => Real.cosh u / Real.sinh u -
      radialConjugationB q.α) ?_ hr).trans ?_)
    · exact (Real.continuous_cosh.continuousOn.div Real.continuous_sinh.continuousOn
        fun u hu => (Real.sinh_pos_iff.2 hu).ne').sub continuousOn_const
    · refine intervalIntegral.integral_congr fun s _ => ?_
      change _ = Real.coth (ξ s) - radialConjugationB q.α
      rw [Real.coth_eq_cosh_div_sinh]
  rw [clockField_apply, transition_apply, hphase, hamp, radius, hxi]

/-- Section 5.2: the values of the two representations of a joined field agree at the interface.
-/
theorem clockField_seam {z : Ball × Smooth} (hz : z ∈ q.fieldSpace) (y : Cell) :
    (clockField H z.1 : Outer → ℝ) (rc, y) = (z.2 : Outer → ℝ) (q.right, y) := by
  have h₁ := (eventually_clockField_eq H).self_of_nhdsWithin self_mem_Iic z.1 y
  have h₂ : (z.2 : Outer → ℝ) (q.right, y) - (q.transition z.1 : Outer → ℝ) (q.right, y) = 0 :=
    hz.2.2.2 (q.right, y) (not_not_intro q.right_mem_overlap)
  rw [h₁, clockOuter_right H, sub_eq_zero.1 h₂]

/-- Section 5.2: at the interface `F_r = -(2 P_b / ε) F_x`, with `P_b = K A_b`. -/
theorem radial_clockField_seam {z : Ball × Smooth} (hz : z ∈ q.fieldSpace) (y : Cell) :
    (joinedSmoothRadial (clockField H z.1) : Outer → ℝ) (rc, y) =
      -(2 * (q.K * radialA q.α (q.v (ξ rc))) / q.ε) *
        (joinedSmoothRadial z.2 : Outer → ℝ) (q.right, y) := by
  have hx := clockOuter_right H
  have hnear : ∀ᶠ r in 𝓝[≤] rc, (clockField H z.1 : Outer → ℝ) (r, y) =
      (z.2 : Outer → ℝ) (q.clockOuter ξ r, y) := by
    have hopen : ∀ᶠ r in 𝓝 rc, q.clockOuter ξ r ∈ q.overlap :=
      (hasDerivAt_clockOuter H).continuousAt.eventually_mem
        (isOpen_Ioo.mem_nhds (by rw [hx]; exact q.right_mem_overlap))
    filter_upwards [eventually_clockField_eq H, mem_nhdsWithin_of_mem_nhds hopen] with r h₁ h₂
    have h₃ : (z.2 : Outer → ℝ) (q.clockOuter ξ r, y) -
        (q.transition z.1 : Outer → ℝ) (q.clockOuter ξ r, y) = 0 :=
      hz.2.2.2 (q.clockOuter ξ r, y) (not_not_intro h₂)
    rw [h₁, sub_eq_zero.1 h₃]
  have h₁ := (HasDerivAt.comp_of_eq rc (hasDerivAt_joinedLinearRadial z.2 q.right y) (hasDerivAt_clockOuter H)
    hx.symm).hasDerivWithinAt (s := Iic rc)
  have h₂ := h₁.congr_of_eventuallyEq hnear (hnear.self_of_nhdsWithin self_mem_Iic)
  have h₃ := (uniqueDiffWithinAt_Iic rc).eq_deriv _ (hasDerivAt_joinedLinearRadial (clockField H z.1) rc y).hasDerivWithinAt h₂
  rw [h₃, mul_comm]

end JoinedParams

end NLW
