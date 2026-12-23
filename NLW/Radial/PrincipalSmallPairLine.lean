module

public import NLW.Radial.PrincipalSmallPairTest
public import NLW.Radial.PrincipalSmallDescent
public import NLW.Radial.JoinedLinearBallPairing

import NLW.Radial.JetBox
import NLW.Radial.Range
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The density of the pairing on the ball, in the outer variable

(5.16), (5.17) and (5.29). Assume a clock of the ball, a joined field in `fieldSpace` and an outer
source `h` which vanishes for `κ ≥ 1.4 K`. At every point `K ≤ κ < 1.7 K` of the outer line with `x
≠ x_c`, the density of the pairing on the ball, multiplied by the Jacobian `ε / (2 P_b)` of the
clock, is minus the product of the interface weight, the local multiplier and `h` in the outer
variable (`small_ballLoadDensity_clock`). This is a pointwise identity. The integrated pairing
identity is proved in `NLW.Radial.PrincipalSmallPairIntegral`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Z" => OuterTorus × UnitSphere

namespace JoinedParams

variable {q : JoinedParams} {a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ}
  (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)

/-- The scaled coordinate of a point of the ball in the clock. -/
theorem small_ballKappa {r : ℝ} (hr : 0 < r) (y : UnitSphere) (H : IsActualRadialClock q.ε q.ℓ q.α
    a₀ Cρ q.v ξ ϱ rc) : q.ballKappa (Real.sinh (ξ r) • (y : Space)) = radialKappa q.α q.L (ξ r) := by
  have hs := Real.sinh_pos_iff.2 (clock_pos H hr)
  rw [ballKappa, norm_smul, mem_sphere_zero_iff_norm.1 y.2, mul_one, Real.norm_of_nonneg hs.le,
    Real.arsinh_sinh]

include H

/-- The time of the point of the outer line with the scaled coordinate of a time of the clock. -/
theorem small_exists_clock {r : ℝ} (hr : r ∈ Ioc 0 rc)
    (hκ : radialKappa q.α q.L (ξ r) < 7 / 5 * q.K) :
    ∃ x ∈ q.smallBeyond, q.smallClock x = r := by
  have hK := q.K_pos
  have hκ₀ : 0 < radialKappa q.α q.L (ξ r) := by
    unfold radialKappa
    exact div_pos (Real.exp_pos _) (mul_pos q.alpha_pos q.L_pos)
  have h₁ : q.K ≤ radialKappa q.α q.L (ξ r) := by
    have h₂ : radialKappa q.α q.L (ξ rc) = q.K := by
      rw [H.seam]
      exact radialKappa_radialXi q.alpha_pos q.L_pos hK
    rw [← h₂]
    exact antitone_radial_kappa q.alpha_pos q.L_pos (H.strictMono.monotone hr.2)
  let x := (radialKappa q.α q.L (ξ r) - 1) / q.ε
  have hx : 1 + q.ε * x = radialKappa q.α q.L (ξ r) := by
    rw [mul_div_cancel₀ _ q.eps_pos.ne', add_sub_cancel]
  have hmem : x ∈ q.smallBeyond := mem_smallBeyond.2 (by rw [hx]; constructor <;> linarith)
  refine ⟨x, hmem, H.strictMono.injective ?_⟩
  rw [← small_xi_eq H hmem, xi, q.kappa_eq (by rw [hx]; linarith) (by rw [hx]; linarith), hx,
    radialXi_radialKappa q.alpha_pos q.L_pos]

theorem small_kappa_clock {x : ℝ} (hx : x ∈ q.smallBeyond) :
    radialKappa q.α q.L (ξ (q.smallClock x)) = 1 + q.ε * x := by
  obtain ⟨h₁, h₂⟩ := mem_smallBeyond.1 hx
  have hK := q.K_pos
  rw [← small_xi_eq H hx, xi, q.kappa_eq (by linarith) h₂.le]
  exact radialKappa_radialXi q.alpha_pos q.L_pos (by linarith)

theorem smallClock_injOn : InjOn q.smallClock q.smallBeyond := fun x hx x' hx' h => by
  have h₁ := small_kappa_clock H hx
  rw [h, small_kappa_clock H hx'] at h₁
  exact mul_left_cancel₀ q.eps_pos.ne' (by linarith)

/-- The representation on the ball of an outer source which vanishes for `κ ≥ 1.4 K` vanishes at
the corresponding times. -/
theorem small_sourceToBall_eq_zero {h : Smooth}
    (hh : ∀ w : Outer, 7 / 5 * q.K ≤ 1 + q.ε * w.1 → (h : Outer → ℝ) w = 0) {z : ℝ × Z}
    (hr : 0 < z.1) (hκ : 7 / 5 * q.K ≤ radialKappa q.α q.L (ξ z.1)) :
    (q.sourceToBall h : Cell → ℝ) (q.ballClockPoint rc ξ z) = 0 := by
  rw [sourceToBall_apply, hh _ ?_, mul_zero]
  change 7 / 5 * q.K ≤ 1 + q.ε * ((q.ballKappa (Real.sinh (ξ z.1) • (z.2.2 : Space)) - 1) / q.ε)
  rw [mul_div_cancel₀ _ q.eps_pos.ne', add_sub_cancel, small_ballKappa hr z.2.2 H]
  exact hκ

/-- The representation on the ball of an outer source at the time of a point of the outer line. -/
theorem small_sourceToBall_clock (h : Smooth) {x : ℝ} (hx : x ∈ q.smallBeyond)
    (hκ : 1 + q.ε * x < 7 / 5 * q.K) (y : Z) :
    q.sourceFactor x * (q.sourceToBall h : Cell → ℝ) (q.ballClockPoint rc ξ (q.smallClock x, y)) =
      smallLineFun h (x, y) := by
  have hK := q.K_pos
  have ho : x ∈ q.overlap := q.mem_overlap.2
    ⟨by linarith [(mem_smallBeyond.1 hx).1], by linarith⟩
  have h₁ := q.sourceTransition_sourceToBall h (z := (x, joinedLinearTorusRep y.1, y.2)) ho
    (mem_sphere_zero_iff_norm.1 y.2.2)
  rw [sourceTransition_apply, small_phase_eq H hx, radius, small_xi_eq H hx] at h₁
  exact h₁

/-- Beyond the interface, for `κ < 1.4 K` and `x ≠ x_c`, the ball multiplier of a joined field, read
in the clock, is the local multiplier in the outer variable with the factor `-(ε / 2) ρ_c`. -/
theorem small_ballMultiplier_clock {z : Ball × Smooth} (hz : z ∈ q.fieldSpace)
    (i : Option UnitSphere) {x : ℝ} (hx : x ∈ q.smallBeyond) (hx₀ : x ≠ q.right)
    (hκ : 1 + q.ε * x < 7 / 5 * q.K) (y : Z) :
    ballMultiplier (ballFields H z.1 y) (ballMultipliers H i y.2) (q.smallClock x) 0 =
      -(q.ε / 2 * (q.smallWeight i y.2 * q.smallPairTest rc ξ i (smallLineFun z.2)
        (fun k => smallLineFun (q.outerField k z.2)) (x, y))) := by
  have hK := q.K_pos
  have hε := q.eps_pos
  have hP := (hasDerivAt_smallClock H hx).1
  have hρ := (q.smallWeight_pos i y.2).ne'
  have ho : x ∈ q.overlap := q.mem_overlap.2
    ⟨by linarith [(mem_smallBeyond.1 hx).1], by linarith⟩
  let w : Cell := (joinedLinearTorusRep y.1, y.2)
  have hnear : (q.transition z.1 : Outer → ℝ) =ᶠ[𝓝 (x, w)] (z.2 : Outer → ℝ) := by
    filter_upwards [continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds ho)] with p hp
    exact (sub_eq_zero.1 (hz.2.2.2 p (not_not_intro hp))).symm
  have hs : y.1 + outerPhaseShift (q.ε⁻¹ • q.Ω) 0 = y.1 := by simp [outerPhaseShift]
  have hF : (ballFields H z.1 y).F (q.smallClock x) 0 = smallLineFun z.2 (x, y) := by
    change (clockField H z.1 : Outer → ℝ) (_, joinedLinearTorusRep (y.1 + _), y.2) = _
    rw [hs, small_clockField_eq H hx]
    exact hnear.self_of_nhds
  have hU : (ballFields H z.1 y).U (q.smallClock x) 0 = -(2 * q.coefficients.P x / q.ε) *
      smallLineFun (q.outerField none z.2) (x, y) := by
    change (joinedSmoothRadial (clockField H z.1) : Outer → ℝ)
      (_, joinedLinearTorusRep (y.1 + _), y.2) = _
    rw [hs, small_radial_clockField H hx hx₀,
      (joinedLinearDerivation_congr joinedSmoothRadial hnear).self_of_nhds]
    rfl
  have hV : (ballFields H z.1 y).V (q.smallClock x) 0 =
      q.ε⁻¹ * smallLineFun (q.outerField (some none) z.2) (x, y) := by
    change (joinedLinearPhase (q.ε⁻¹ • q.Ω) (clockField H z.1) : Outer → ℝ)
      (_, joinedLinearTorusRep (y.1 + _), y.2) = _
    rw [hs, small_phase_clockField H hx,
      (joinedLinearDerivation_congr (q.outerField (some none)) hnear).self_of_nhds]
    rfl
  have hend : x ∈ Ioc q.right (smallCollarEnd q.ε) :=
    ⟨lt_of_le_of_ne hx.1 hx₀.symm, (smallBeyond_subset hx).2⟩
  have hl := q.left_lt_right.le
  rw [ballMultiplier, hF, hU, hV]
  simp only [smallPairTest]
  rw [smallSeam_of_lt hl hend, smallSeam_of_lt hl hend, smallSeam_of_lt hl hend, smallPairRadial,
    smallPairWeight]
  change (ballMultipliers H i y.2).a (q.smallClock x) * _ +
    (ballMultipliers H i y.2).w (q.smallClock x) * _ = -(q.ε / 2 * (q.smallWeight i y.2 *
      (4 * q.coefficients.P x / q.ε ^ 2 * ((ballMultipliers H i y.2).a (q.smallClock x) /
        q.smallWeight i y.2) * _ + -(2 / q.ε ^ 2 * ((ballMultipliers H i y.2).w (q.smallClock x) /
          q.smallWeight i y.2)) * _ + 2 / q.ε * ((ballMultipliers H i y.2).w (q.smallClock x) /
            q.smallWeight i y.2) * _)))
  field_simp
  ring

/-- The density of the pairing on the ball in the outer variable, with the Jacobian of the
clock. -/
theorem small_ballLoadDensity_clock {z : Ball × Smooth} (hz : z ∈ q.fieldSpace) {h : Smooth}
    (hh : ∀ w : Outer, 7 / 5 * q.K ≤ 1 + q.ε * w.1 → (h : Outer → ℝ) w = 0)
    (i : Option UnitSphere) {x : ℝ} (hx : x ∈ q.smallBeyond) (hx₀ : x ≠ q.right) (y : Z) :
    q.ε / (2 * q.coefficients.P x) * ballLoadDensity H i z.1 (q.sourceToBall h : Cell → ℝ)
        (q.smallClock x, y) =
      -(q.smallWeight i y.2 * q.smallPairTest rc ξ i (smallLineFun z.2)
        (fun k => smallLineFun (q.outerField k z.2)) (x, y) * smallLineFun h (x, y)) := by
  have hK := q.K_pos
  have hε := q.eps_pos
  by_cases hκ : 1 + q.ε * x < 7 / 5 * q.K
  · have hP := (hasDerivAt_smallClock H hx).1
    have hκ₀ : 0 < 1 + q.ε * x := hK.trans_le (mem_smallBeyond.1 hx).1
    have hPA : q.coefficients.P x = (1 + q.ε * x) * radialA q.α (q.v (ξ (q.smallClock x))) := by
      have hcol := smallBeyond_subset hx
      rw [(H.principal_ofShell q.slope q.eps_pos q.one_le_K q.ell_pos q.alpha_pos hcol).1]
      have h₁ := (H.clock_ofShell q.slope.smooth q.eps_pos q.ell_pos q.alpha_pos hcol).2.1
      rw [← h₁]
      rfl
    have hamp := q.amplitude_pos x
    have hsrc := small_sourceToBall_clock H h hx hκ y
    rw [sourceFactor, q.kappa_eq (by linarith [(mem_smallBeyond.1 hx).1]) (by linarith)] at hsrc
    rw [ballLoadDensity, ← small_amplitude_eq H hx, small_ballMultiplier_clock H hz i hx hx₀ hκ,
      ← hsrc]
    set A := radialA q.α (q.v (ξ (q.smallClock x)))
    have hA : 0 < A := (H.coefficient _).2.1
    rw [hPA]
    field_simp
    ring
  · rw [not_lt] at hκ
    have h₁ : smallLineFun h (x, y) = 0 := hh _ hκ
    rw [ballLoadDensity, small_sourceToBall_eq_zero H hh (smallClock_mem H hx).1
      (by rw [small_kappa_clock H hx]; exact hκ), h₁]
    simp

end JoinedParams

end NLW
