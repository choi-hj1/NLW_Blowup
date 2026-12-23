module

public import NLW.Radial.PrincipalSmallClock
public import NLW.Radial.JoinedLinearBridgePairing

import all NLW.Radial.JoinedHighOrderActualFields
import all NLW.Radial.JoinedLinearBridgeClock
import NLW.Radial.JetBox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The conjugated field on the ball beyond the interface, in the outer variable

Section 5.2 and (5.29). Assume a clock of the ball. For `K ≤ κ < 1.7 K` the point `x = (κ - 1) / ε`
of the outer line has a time `r(x)` in this clock. At this time the conjugated field of `f` is the
outer representation of `f` at `x` and its derivative `∂_τ` is `ε⁻¹ ∂_Ω`, for every `K ≤ κ < 1.7 K`.
For `K < κ < 1.7 K`, that is away from the interface, its radial derivative is `-(2 P_b / ε)` times
the derivative in `x`.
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

variable {q : JoinedParams}

/-- The time in the clock of the ball of a point of the outer line. -/
@[expose] noncomputable def smallClock (q : JoinedParams) (x : ℝ) : ℝ :=
  physicalJoinedClockOfShell q.ε q.ℓ q.α q.v x

/-- The part `K ≤ κ < 1.7 K` of the outer line. -/
@[expose] noncomputable def smallBeyond (q : JoinedParams) : Set ℝ :=
  Ico q.right ((17 / 10 * q.K - 1) / q.ε)

theorem mem_smallBeyond {x : ℝ} :
    x ∈ q.smallBeyond ↔ q.K ≤ 1 + q.ε * x ∧ 1 + q.ε * x < 17 / 10 * q.K := by
  rw [smallBeyond, mem_Ico, right, div_le_iff₀ q.eps_pos, lt_div_iff₀ q.eps_pos]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem smallBeyond_subset : q.smallBeyond ⊆ smallCollar q.ε := fun x hx => by
  obtain ⟨h₁, h₂⟩ := mem_smallBeyond.1 hx
  have hK := q.K_pos
  refine ⟨hx.1, (le_div_iff₀ q.eps_pos).2 ?_⟩
  change x * q.ε ≤ 2 * q.K - 1
  linarith

variable {a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ} (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)

include H

theorem smallClock_mem {x : ℝ} (hx : x ∈ q.smallBeyond) : q.smallClock x ∈ Ioc 0 rc :=
  (H.clock_ofShell q.slope.smooth q.eps_pos q.ell_pos q.alpha_pos (smallBeyond_subset hx)).1

/-- The hyperbolic radius at the time of a point of the outer line. -/
theorem small_xi_eq {x : ℝ} (hx : x ∈ q.smallBeyond) : q.xi x = ξ (q.smallClock x) := by
  obtain ⟨h₁, h₂⟩ := mem_smallBeyond.1 hx
  have hK := q.K_pos
  refine Eq.trans ?_ (H.clock_ofShell q.slope.smooth q.eps_pos q.ell_pos q.alpha_pos
    (smallBeyond_subset hx)).2.1.symm
  rw [xi, q.kappa_eq (by linarith) h₂.le]
  rfl

theorem small_phase_eq {x : ℝ} (hx : x ∈ q.smallBeyond) :
    q.phase x = q.clockPhase rc ξ (q.smallClock x) := by
  rw [phase, small_xi_eq H hx, clockPhase]
  exact congrArg _ (integral_clock H ((contDiff_const.mul q.slope.smooth).sub
    contDiff_const).continuous.continuousOn (smallClock_mem H hx).1)

theorem small_amplitude_eq {x : ℝ} (hx : x ∈ q.smallBeyond) :
    q.amplitude x = joinedRegularAmplitude rc ξ ϱ (q.smallClock x) := by
  obtain ⟨hr, hrc⟩ := smallClock_mem H hx
  set r := q.smallClock x with hr'
  rw [joinedRegularAmplitude_eq_radialConjugationAmplitude (α := q.α)
    (A := fun s => radialA q.α (q.v (ξ s))) hrc (fun s hs => clock_pos H (hr.trans_le hs.1))
    (q.contDiff_radialA.continuous.comp H.smooth.continuous).continuousOn
    (fun s _ => H.hasDerivAt s) (fun s hs => H.remainder_eq s (hr.trans_le hs.1)),
    amplitude, small_xi_eq H hx, ← hr', radialConjugationAmplitude, radialConjugationLogAmplitude]
  refine congrArg _ ((integral_clock H (g := fun u => Real.cosh u / Real.sinh u -
    radialConjugationB q.α) ?_ hr).trans ?_)
  · exact (Real.continuous_cosh.continuousOn.div Real.continuous_sinh.continuousOn
      fun u hu => (Real.sinh_pos_iff.2 hu).ne').sub continuousOn_const
  · refine intervalIntegral.integral_congr fun s _ => ?_
    change _ = Real.coth (ξ s) - radialConjugationB q.α
    rw [Real.coth_eq_cosh_div_sinh]

/-- Section 5.2: at the time of a point of the outer line the conjugated field is the outer
representation. -/
theorem small_clockField_eq {x : ℝ} (hx : x ∈ q.smallBeyond) (f : Ball) (y : Cell) :
    (clockField H f : Outer → ℝ) (q.smallClock x, y) = (q.transition f : Outer → ℝ) (x, y) := by
  rw [clockField_apply, transition_apply, small_phase_eq H hx, small_amplitude_eq H hx, radius,
    small_xi_eq H hx]

/-- The derivative of the time along the outer line. -/
theorem hasDerivAt_smallClock {x : ℝ} (hx : x ∈ q.smallBeyond) :
    0 < q.coefficients.P x ∧
      HasDerivAt q.smallClock (-(q.ε / (2 * q.coefficients.P x))) x := by
  have h := smallBeyond_subset hx
  have hP := (H.principal_ofShell q.slope q.eps_pos q.one_le_K q.ell_pos q.alpha_pos h).1
  have hA := (H.coefficient (radialXi q.α (q.ε ^ 2 * q.ℓ) (1 + q.ε * x))).2.1
  refine ⟨?_, H.hasDerivAt_clock q.slope q.eps_pos q.one_le_K q.ell_pos q.alpha_pos h⟩
  rw [hP]
  exact mul_pos (q.K_pos.trans_le (mem_smallBeyond.1 hx).1) hA

/-- The radial derivative of the conjugated field at the time of a point beyond the interface. -/
theorem small_radial_clockField {x : ℝ} (hx : x ∈ q.smallBeyond) (hx₀ : x ≠ q.right) (f : Ball)
    (y : Cell) : (joinedSmoothRadial (clockField H f) : Outer → ℝ) (q.smallClock x, y) =
      -(2 * q.coefficients.P x / q.ε) *
        (joinedSmoothRadial (q.transition f) : Outer → ℝ) (x, y) := by
  obtain ⟨hP, hd⟩ := hasDerivAt_smallClock H hx
  have h₁ := (hasDerivAt_joinedLinearRadial (clockField H f) (q.smallClock x) y).comp x hd
  have h₂ : HasDerivAt ((fun s => (clockField H f : Outer → ℝ) (s, y)) ∘ q.smallClock)
      ((joinedSmoothRadial (q.transition f) : Outer → ℝ) (x, y)) x := by
    refine (hasDerivAt_joinedLinearRadial (q.transition f) x y).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne hx.1 hx₀.symm) hx.2] with s hs
    exact small_clockField_eq H ⟨hs.1.le, hs.2⟩ f y
  have hε := q.eps_pos.ne'
  rw [← h₁.unique h₂]
  field_simp

/-- The derivative `∂_τ` of the conjugated field at the time of a point of the outer line. -/
theorem small_phase_clockField {x : ℝ} (hx : x ∈ q.smallBeyond) (f : Ball) (y : Cell) :
    (joinedLinearPhase (q.ε⁻¹ • q.Ω) (clockField H f) : Outer → ℝ) (q.smallClock x, y) =
      q.ε⁻¹ * (q.outerField (some none) (q.transition f) : Outer → ℝ) (x, y) := by
  have h₁ : (joinedLinearPhase (q.ε⁻¹ • q.Ω) (clockField H f) : Outer → ℝ) (q.smallClock x, y) =
      (joinedLinearPhase (q.ε⁻¹ • q.Ω) (q.transition f) : Outer → ℝ) (x, y) := by
    have h₂ := hasDerivAt_joinedLinearPhase (clockField H f) (q.ε⁻¹ • q.Ω) (q.smallClock x) 0 y.1 y.2
    have h₃ := hasDerivAt_joinedLinearPhase (q.transition f) (q.ε⁻¹ • q.Ω) x 0 y.1 y.2
    simp only [small_clockField_eq H hx] at h₂
    have h₄ := h₂.unique h₃
    simpa only [zero_smul, add_zero] using h₄
  rw [h₁, ← outerField_phase]
  change fderiv ℝ (q.transition f : Outer → ℝ) (x, y) ((0, q.ε⁻¹ • q.Ω, 0) + 0) =
    q.ε⁻¹ * fderiv ℝ (q.transition f : Outer → ℝ) (x, y) ((0, q.Ω, 0) + 0)
  rw [← smul_eq_mul, ← map_smul]
  refine congrArg _ ?_
  simp

end JoinedParams

end NLW
