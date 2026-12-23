module

public import NLW.Radial.JoinedLinearBridgeOperator
public import NLW.Radial.JoinedLinearBridgePairing
import all NLW.Radial.BallEllipticFields
import all NLW.Radial.JoinedHighOrderCloseModel
import NLW.Radial.Increasing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The conjugated operator on the ball is the operator `L_b`

Section 5.2, (5.14). For a smooth periodic function `f` on the ball, the operator of the energy
inequality applied to the conjugated field at the clock time `r > 0` is `d_b A_b` times `L_b f` at
the point `(Θ - Ω H_b(r) / ε, sinh ξ(r) y)`. The proof is the computation in Section 5.2 for general
smooth functions; it uses the radial equation for the slope `v`. The clock is a hypothesis
(`IsActualRadialClock`).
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

section Slices

variable (f : Ball) (Θ : ℝ × ℝ) (x : Space)

private theorem second_differentiable : DifferentiableAt ℝ (fderiv ℝ (ballSlice f Θ)) x :=
  ((contDiff_ballSlice f Θ).fderiv_right (m := ∞) (by simp)).differentiable (by simp) x

private theorem euler_slice : (ballEulerField f : Cell → ℝ) (Θ, x) = fderiv ℝ (ballSlice f Θ) x x :=
  congrFun (ballSlice_eulerField f Θ) x

private theorem euler_euler_slice : (ballEulerField (ballEulerField f) : Cell → ℝ) (Θ, x) =
    fderiv ℝ (fderiv ℝ (ballSlice f Θ)) x x x + fderiv ℝ (ballSlice f Θ) x x := by
  rw [euler_slice, ballSlice_eulerField]
  rw [fderiv_clm_apply (u := fun x => x) (second_differentiable f Θ x) differentiableAt_fun_id]
  simp [add_comm]

private theorem flat_slice : (ballFlatLaplacian f : Cell → ℝ) (Θ, x) =
    ∑ i, fderiv ℝ (fderiv ℝ (ballSlice f Θ)) x (ballFrame i) (ballFrame i) := by
  rw [ballFlatLaplacian_apply]
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrFun (ballSlice_constantField (ballConstantField (ballFrame i) f) Θ (ballFrame i)) x
  refine Eq.trans h ?_
  rw [ballSlice_constantField]
  rw [fderiv_clm_apply (second_differentiable f Θ x) (differentiableAt_const _)]
  simp

end Slices

/-- The derivative of `A_b = 1 - (q v) v` along the hyperbolic radius. -/
private theorem hasDerivAt_radialA {α : ℝ} {v : ℝ → ℝ} (hv : IsBallProfile v) (s : ℝ) :
    HasDerivAt (fun t => radialA α (v t))
      (-(ballRatioSlope α v s * v s + ballRatio α v s * v s * deriv v s)) s := by
  have h₁ : HasDerivAt (fun t => ballRatio α v t * v t) (ballRatioSlope α v s) s :=
    (((contDiff_ballRatio (α := α) hv.smooth hv.one_sub_ne).mul hv.smooth).differentiable
      (by simp) s).hasDerivAt
  have h₂ := (h₁.mul ((hv.smooth.differentiable (by simp)) s).hasDerivAt).const_sub 1
  refine h₂.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  have h := hv.one_sub_ne t
  change radialA α (v t) = 1 - 2 * α / (1 - v t ^ 2) * v t * v t
  rw [radialA]
  field_simp
  ring

namespace JoinedParams

variable {q : JoinedParams} {a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ}
  (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)

/-- The derivative `∂_τ` commutes with the conjugation. -/
theorem phase_clockField (f : Ball) : joinedLinearPhase (q.ε⁻¹ • q.Ω) (clockField H f) =
    clockField H (ballTimeField q.ε q.Ω f) := by
  refine Subtype.ext <| funext fun z => ?_
  have h₁ := hasDerivAt_joinedLinearPhase (clockField H f) (q.ε⁻¹ • q.Ω) z.1 0 z.2.1 z.2.2
  rw [zero_smul, add_zero] at h₁
  let P : Cell := (z.2.1 + q.clockPhase rc ξ z.1 • q.Ω, Real.sinh (ξ z.1) • z.2.2)
  have h₀ : HasDerivAt (fun s : ℝ => ((z.2.1 + s • (q.ε⁻¹ • q.Ω) + q.clockPhase rc ξ z.1 • q.Ω,
      Real.sinh (ξ z.1) • z.2.2) : Cell)) (q.ε⁻¹ • q.Ω, 0) 0 := by
    have h : HasDerivAt (fun s : ℝ => z.2.1 + s • (q.ε⁻¹ • q.Ω) + q.clockPhase rc ξ z.1 • q.Ω)
        (q.ε⁻¹ • q.Ω) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (q.ε⁻¹ • q.Ω)).const_add z.2.1).add_const
        (q.clockPhase rc ξ z.1 • q.Ω)
    exact h.prodMk (hasDerivAt_const _ _)
  have hP : ((z.2.1 + (0 : ℝ) • (q.ε⁻¹ • q.Ω) + q.clockPhase rc ξ z.1 • q.Ω,
      Real.sinh (ξ z.1) • z.2.2) : Cell) = P := by rw [zero_smul, add_zero]
  have hf := ((joinedSmoothAlgebra_contDiff f).differentiable (by simp) P).hasFDerivAt
  rw [← hP] at hf
  have h₂ := (hf.comp_hasDerivAt (0 : ℝ) h₀).const_mul (joinedRegularAmplitude rc ξ ϱ z.1)
  rw [hP] at h₂
  refine (h₁.unique h₂).trans ?_
  change _ = _ * fderiv ℝ (f : Cell → ℝ) P ((q.ε⁻¹ • q.Ω, 0) + 0)
  rw [add_zero]

private theorem shift_zero' (θ : OuterTorus) : θ + outerPhaseShift (q.ε⁻¹ • q.Ω) 0 = θ := by
  simp [outerPhaseShift]

/-- The spherical Laplacian of the conjugated field. -/
private theorem lap_ballFields (f : Ball) (r : ℝ) (z : Z) :
    let P := q.clockPoint rc ξ r (joinedLinearTorusRep z.1, z.2)
    (ballFields H f z).lap r 0 = joinedRegularAmplitude rc ξ ϱ r *
      (Real.sinh (ξ r) ^ 2 * (ballFlatLaplacian f : Cell → ℝ) P -
        (ballEulerField (ballEulerField f) : Cell → ℝ) P - (ballEulerField f : Cell → ℝ) P) := by
  intro P
  let Θ := joinedLinearTorusRep z.1 + q.clockPhase rc ξ r • q.Ω
  have hP : P = (Θ, Real.sinh (ξ r) • (z.2 : Space)) := rfl
  have h₁ : joinedLinearDescent (clockField H f) r z.1 =
      fun w => joinedRegularAmplitude rc ξ ϱ r * ballSlice f Θ (Real.sinh (ξ r) • w) := rfl
  change sphereLaplacian (fun w : UnitSphere => joinedLinearDescent (clockField H f) r
    (z.1 + outerPhaseShift (q.ε⁻¹ • q.Ω) 0) w) z.2 = _
  rw [shift_zero', sphereLaplacian_restrict (contDiff_joinedLinearDescent _ _ _), h₁,
    sphericalLaplaceAt_dilation _ _ (contDiff_ballSlice f Θ), hP, euler_euler_slice, euler_slice,
    flat_slice]
  ring

/-- Section 5.2, (5.14), for a smooth periodic function `f` on the ball: at the clock time `r > 0`
the operator of the energy inequality on the conjugated field is `d_b A_b L_b f` at the translated
point. -/
theorem operator_ballFields {f : Ball} (hf : f ∈ joinedLinearBallPeriodic) {r : ℝ} (hr : 0 < r)
    (z : Z) : (actualBallCoefficients q.α q.v ξ).operator (ballFields H f z) r 0 =
      joinedRegularAmplitude rc ξ ϱ r * radialA q.α (q.v (ξ r)) *
        (q.ballOperator f : Cell → ℝ) (q.clockPoint rc ξ r (joinedLinearTorusRep z.1, z.2)) := by
  have hξ := clock_pos H hr
  have hG := clockField_mem_smallPeriodic H hf
  let G := clockField H f
  let y : Cell := (joinedLinearTorusRep z.1, z.2)
  -- the derivatives of the conjugated field
  have hw : HasDerivAt (fun s => q.v (ξ s)) (deriv q.v (ξ r) * radialA q.α (q.v (ξ r))) r :=
    ((q.slope.smooth.differentiable (by simp)) (ξ r)).hasDerivAt.comp r (H.hasDerivAt r)
  have hh := hasDerivAt_radialConjugationShiftRate (α := q.α) hw
  have hκ : HasDerivAt (q.clockRadial ξ) (-1 / Real.sinh (ξ r) ^ 2 * radialA q.α (q.v (ξ r)) *
      radialA q.α (q.v (ξ r)) + Real.coth (ξ r) * (-(ballRatioSlope q.α q.v (ξ r) * q.v (ξ r) +
        ballRatio q.α q.v (ξ r) * q.v (ξ r) * deriv q.v (ξ r)) * radialA q.α (q.v (ξ r)))) r :=
    ((hasDerivAt_coth hξ).comp r (H.hasDerivAt r)).mul
      ((hasDerivAt_radialA (α := q.α) q.isBallProfile (ξ r)).comp r (H.hasDerivAt r))
  have h₁ : deriv (fun s => (ballFields H f z).U s 0) r =
      (joinedSmoothRadial (joinedSmoothRadial G) : Outer → ℝ) (r, y) := by
    simp only [ballFields, ballOrbitFields, shift_zero']
    exact (hasDerivAt_joinedLinearDescent_radial (joinedSmoothRadial G) r z.1 z.2).deriv
  have h₂ : deriv ((ballFields H f z).U r) 0 =
      (joinedSmoothRadial (clockField H (ballTimeField q.ε q.Ω f)) : Outer → ℝ) (r, y) := by
    have h := (hasDerivAt_joinedLinearDescent_phase (radial_mem_smallPeriodic hG) (q.ε⁻¹ • q.Ω) r 0
      z.1 z.2).deriv
    rw [← joinedSmoothRadial_phase, phase_clockField, shift_zero'] at h
    exact h
  have h₃ : (ballFields H f z).U r 0 = (joinedSmoothRadial G : Outer → ℝ) (r, y) := by
    simp only [ballFields, ballOrbitFields, shift_zero']
    rfl
  have h₄ : (ballFields H f z).F r 0 = (G : Outer → ℝ) (r, y) := by
    simp only [ballFields, ballOrbitFields, shift_zero']
    rfl
  -- the operator on the ball at the same point
  have hy : ‖(z.2 : Space)‖ = 1 := mem_sphere_zero_iff_norm.1 z.2.2
  have hL := ballActualOperator_point (joinedLinearTorusRep z.1 + q.clockPhase rc ξ r • q.Ω) hy
    q.isBallProfile q.α q.ε q.Ω f hξ
  have hS : Real.sinh (ξ r) ≠ 0 := (Real.sinh_pos_iff.2 hξ).ne'
  have hv := q.isBallProfile.one_sub_ne (ξ r)
  have hA := joinedLinear_conjugation_algebra (c := Real.coth (ξ r)) (σ := 1 / Real.sinh (ξ r) ^ 2)
    (w := q.v (ξ r)) (w' := deriv q.v (ξ r)) (Q := ballRatio q.α q.v (ξ r))
    (M := ballRatioSlope q.α q.v (ξ r)) (A := radialA q.α (q.v (ξ r)))
    (s := Real.sqrt (1 + 2 * q.α)) (α := q.α) (S := Real.sinh (ξ r))
    (u := (f : Cell → ℝ) (q.clockPoint rc ξ r y))
    (uE := (ballEulerField f : Cell → ℝ) (q.clockPoint rc ξ r y))
    (uD := (ballTimeField q.ε q.Ω f : Cell → ℝ) (q.clockPoint rc ξ r y))
    (uL := (ballFlatLaplacian f : Cell → ℝ) (q.clockPoint rc ξ r y))
    (uEE := (ballEulerField (ballEulerField f) : Cell → ℝ) (q.clockPoint rc ξ r y))
    (uED := (ballEulerField (ballTimeField q.ε q.Ω f) : Cell → ℝ) (q.clockPoint rc ξ r y))
    (uDD := (ballTimeField q.ε q.Ω (ballTimeField q.ε q.Ω f) : Cell → ℝ) (q.clockPoint rc ξ r y))
    (by
      have h := Real.cosh_sq_sub_sinh_sq (ξ r)
      rw [Real.coth_eq_cosh_div_sinh]
      field_simp
      linear_combination h)
    (one_div_mul_cancel (pow_ne_zero 2 hS))
    (by
      rw [radialA, ballRatio]
      field_simp
      ring)
    (div_mul_cancel₀ _ hv) (Real.sq_sqrt (by linarith only [q.alpha_pos]))
    (q.slope.ode (ξ r) hξ)
  have hlap := lap_ballFields H f r z
  let P : Cell := q.clockPoint rc ξ r y
  have hL' : (q.ballOperator f : Cell → ℝ) P =
      (ballFlatLaplacian f : Cell → ℝ) P + (ballEulerField (ballEulerField f) : Cell → ℝ) P +
        2 * (ballEulerField f : Cell → ℝ) P -
        ballRatio q.α q.v (ξ r) * ((q.v (ξ r) * Real.coth (ξ r)) ^ 2 *
            (ballEulerField (ballEulerField f) : Cell → ℝ) P +
          q.v (ξ r) * (deriv q.v (ξ r) * Real.coth (ξ r) - q.v (ξ r) * (1 / Real.sinh (ξ r) ^ 2)) *
            (ballEulerField f : Cell → ℝ) P) -
        ballRatioSlope q.α q.v (ξ r) * (q.v (ξ r) * Real.coth (ξ r) *
          (ballEulerField f : Cell → ℝ) P) -
          2 * (1 + 2 * q.α) * (q.v (ξ r) * Real.coth (ξ r) *
            (ballEulerField (ballTimeField q.ε q.Ω f) : Cell → ℝ) P) -
            (1 + 2 * q.α) * ((1 - q.v (ξ r) ^ 2) *
              (ballTimeField q.ε q.Ω (ballTimeField q.ε q.Ω f) : Cell → ℝ) P) := hL
  change _ = joinedRegularAmplitude rc ξ ϱ r * radialA q.α (q.v (ξ r)) *
    (q.ballOperator f : Cell → ℝ) P
  rw [hL', mul_assoc (joinedRegularAmplitude rc ξ ϱ r)]
  refine Eq.trans ?_ (congrArg (joinedRegularAmplitude rc ξ ϱ r * ·) hA)
  rw [BallCoefficients.operator, h₁, h₂, h₃, h₄, hlap, radial_radial_clockField H f hr y hh hκ,
    radial_clockField H _ hr y, radial_clockField H _ hr y, clockField_eq]
  simp only [actualBallCoefficients, localizedBallCoefficients, radialConjugationB,
    radialConjugationLogRate, radialConjugationShiftRate, clockRadial]
  ring

end JoinedParams

end NLW
