module

public import NLW.Radial.JoinedLinearBallVolume
public import NLW.Radial.JoinedLinearBridgeJets
public import NLW.Radial.JoinedLinearDefsSpace

import all NLW.Radial.BasicBCloseConnectBall
import all NLW.Radial.OuterAverage
import NLW.Radial.JoinedPhysicalInverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The physical energy density of a field on the ball in the clock

Section 5.2, (5.20) and step 3 of the proof of Proposition 5.4. For a smooth function `f` on the
ball and its conjugated field `F(r, Θ, y) = d_b f(Θ - Ω H_b / ε, sinh ξ(r) y)`, the jets `F, F_r,
∂_τ F, ∇₀ F` determine `f, f_ξ, ∂_τ f` and the angular gradient at the translated point. The file
proves that the energy density of the energy inequality is the volume density times `f² + (∂_τ f)² +
Σ (E_i f)²`, where `E_i` is the orthonormal frame of the joined norms.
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

/-- The orthonormal frame of the hyperbolic space in the coordinates `Y = s y`, `|y| = 1`,
`c = √(1 + s²)`: the squares of the frame derivatives add up to the square of the radial
derivative `c ∂_{|Y|}` and of the tangential gradient. -/
private theorem frame_sum_sq (L : Space →L[ℝ] ℝ) {y : Space} (hy : ‖y‖ = 1) {s c : ℝ}
    (hc : 0 < c) (hsc : c ^ 2 = 1 + s ^ 2) :
    ∑ i : Fin 3, (L (ballFrame i) + s * y i / (1 + c) * L (s • y)) ^ 2 =
      ∑ i : Fin 3, L (ballFrame i) ^ 2 + s ^ 2 * L y ^ 2 := by
  have hy₂ : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq y
    rw [hy, Fin.sum_univ_three] at h
    linarith
  have hL : L y = y 0 * L (ballFrame 0) + y 1 * L (ballFrame 1) + y 2 * L (ballFrame 2) := by
    have h := congrArg L ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y)
    rw [map_sum, Fin.sum_univ_three] at h
    simpa [ballFrame] using h.symm
  have hk (t : ℝ) : s * t / (1 + c) * L (s • y) = (c - 1) * t * L y := by
    rw [map_smul, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff (by linarith)]
    linear_combination (-(t * L y)) * hsc
  simp only [hk, Fin.sum_univ_three]
  linear_combination ((c - 1) ^ 2 * L y ^ 2) * hy₂ - 2 * (c - 1) * L y * hL + L y ^ 2 * hsc

/-- The square of the rotation gradient on the unit sphere is the square of the tangential
gradient. -/
private theorem norm_sq_rotationGradient {f : Space → ℝ} {y : Space} (hy : ‖y‖ = 1) (k : ℝ)
    (L : Space →L[ℝ] ℝ) (hf : ∀ w, fderiv ℝ f y w = k * L w) :
    ‖outerRotationGradient 1 f y‖ ^ 2 = k ^ 2 * (∑ i : Fin 3, L (ballFrame i) ^ 2 - L y ^ 2) := by
  have hy₂ : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq y
    rw [hy, Fin.sum_univ_three] at h
    linarith
  have hL : L y = y 0 * L (ballFrame 0) + y 1 * L (ballFrame 1) + y 2 * L (ballFrame 2) := by
    have h := congrArg L ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y)
    rw [map_sum, Fin.sum_univ_three] at h
    simpa [ballFrame] using h.symm
  have h₂ : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hcoord (ij : Fin 3 × Fin 3) : (outerRotationGradient 1 f y) ij ^ 2 =
      1 / 2 * (k * (y ij.1 * L (ballFrame ij.2) - y ij.2 * L (ballFrame ij.1))) ^ 2 := by
    change ((Real.sqrt 2)⁻¹ * (1⁻¹ * fderiv ℝ f y (y ij.1 • ballFrame ij.2 -
      y ij.2 • ballFrame ij.1))) ^ 2 = _
    rw [hf, map_sub, map_smul, map_smul, inv_one, one_mul, mul_pow, h₂, smul_eq_mul, smul_eq_mul]
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [hcoord, Fintype.sum_prod_type, Fin.sum_univ_three, hL]
  linear_combination (k ^ 2 * (L (ballFrame 0) ^ 2 + L (ballFrame 1) ^ 2 + L (ballFrame 2) ^ 2)) * hy₂

namespace JoinedParams

variable {q : JoinedParams} {a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ}
  (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)

private theorem hasFDerivAt_ball (f : Ball) (P : Cell) :
    HasFDerivAt (f : Cell → ℝ) (fderiv ℝ (f : Cell → ℝ) P) P :=
  ((joinedSmoothAlgebra_contDiff f).differentiable (by simp) P).hasFDerivAt

include H in
private theorem hasDerivAt_clockPhase (r : ℝ) : HasDerivAt (q.clockPhase rc ξ)
    (-(1 / q.ε) * radialConjugationShiftRate q.α (q.v (ξ r))) r := by
  have h : Continuous fun r => radialConjugationShiftRate q.α ((q.v ∘ ξ) r) :=
    (continuous_const.mul (q.slope.smooth.continuous.comp H.smooth.continuous)).sub continuous_const
  exact ((h.integral_hasStrictDerivAt rc r).hasDerivAt).const_mul _

/-- Section 5.2: the radial derivative of the conjugated field. -/
private theorem radial_clockField (f : Ball) {r : ℝ} (hr : 0 < r) (Θ : ℝ × ℝ) (y : Space) :
    (joinedSmoothRadial (clockField H f) : Outer → ℝ) (r, Θ, y) =
      joinedRegularAmplitude rc ξ ϱ r *
        (radialConjugationLogRate q.α (ξ r) *
            (f : Cell → ℝ) (Θ + q.clockPhase rc ξ r • q.Ω, Real.sinh (ξ r) • y) +
          fderiv ℝ (f : Cell → ℝ) (Θ + q.clockPhase rc ξ r • q.Ω, Real.sinh (ξ r) • y)
            ((-(1 / q.ε) * radialConjugationShiftRate q.α (q.v (ξ r))) • q.Ω,
              (Real.cosh (ξ r) * radialA q.α (q.v (ξ r))) • y)) := by
  have hd := hasDerivAt_joinedRegularAmplitude (α := q.α) (rc := rc) H.remainder_smooth.continuous
    (clock_pos H hr).ne' (H.hasDerivAt r) (H.remainder_eq r hr)
  have hP : HasDerivAt (fun s => ((Θ + q.clockPhase rc ξ s • q.Ω, Real.sinh (ξ s) • y) : Cell))
      ((-(1 / q.ε) * radialConjugationShiftRate q.α (q.v (ξ r))) • q.Ω,
        (Real.cosh (ξ r) * radialA q.α (q.v (ξ r))) • y) r :=
    (((hasDerivAt_clockPhase H r).smul_const q.Ω).const_add Θ).prodMk
      ((H.hasDerivAt r).sinh.smul_const y)
  have h := hd.mul ((hasFDerivAt_ball f _).comp_hasDerivAt r hP)
  refine (hasDerivAt_joinedLinearRadial (clockField H f) r (Θ, y)).unique (h.congr_deriv ?_)
  rw [mul_add, ← mul_assoc]
  rfl

/-- Section 5.2: the time derivative of the conjugated field. -/
private theorem phase_clockField (f : Ball) (r : ℝ) (Θ : ℝ × ℝ) (y : Space) (Ω : ℝ × ℝ) :
    (joinedLinearPhase Ω (clockField H f) : Outer → ℝ) (r, Θ, y) =
      joinedRegularAmplitude rc ξ ϱ r *
        fderiv ℝ (f : Cell → ℝ) (Θ + q.clockPhase rc ξ r • q.Ω, Real.sinh (ξ r) • y) (Ω, 0) := by
  have h₁ : HasDerivAt (fun s : ℝ => Θ + s • Ω + q.clockPhase rc ξ r • q.Ω) Ω 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const Ω).const_add Θ).add_const
      (q.clockPhase rc ξ r • q.Ω)
  have hP := h₁.prodMk (hasDerivAt_const (0 : ℝ) (Real.sinh (ξ r) • y))
  have hf := hasFDerivAt_ball f (Θ + (0 : ℝ) • Ω + q.clockPhase rc ξ r • q.Ω, Real.sinh (ξ r) • y)
  have h := (hf.comp_hasDerivAt (0 : ℝ) hP).const_mul (joinedRegularAmplitude rc ξ ϱ r)
  have h₂ := hasDerivAt_joinedLinearPhase (clockField H f) Ω r 0 Θ y
  rw [zero_smul, add_zero] at h₂ h
  exact h₂.unique h

/-- Section 5.2: the derivative of the conjugated field in the direction variable. -/
private theorem fderiv_clockField_slice (f : Ball) (r : ℝ) (θ : OuterTorus) (y w : Space) :
    fderiv ℝ (joinedLinearDescent (clockField H f) r θ) y w =
      joinedRegularAmplitude rc ξ ϱ r * Real.sinh (ξ r) * fderiv ℝ (f : Cell → ℝ)
        (joinedLinearTorusRep θ + q.clockPhase rc ξ r • q.Ω, Real.sinh (ξ r) • y) (0, w) := by
  have hP : HasFDerivAt (fun y : Space =>
      ((joinedLinearTorusRep θ + q.clockPhase rc ξ r • q.Ω, Real.sinh (ξ r) • y) : Cell))
      ((0 : Space →L[ℝ] ℝ × ℝ).prod (Real.sinh (ξ r) • ContinuousLinearMap.id ℝ Space)) y :=
    (hasFDerivAt_const _ y).prodMk (Real.sinh (ξ r) • ContinuousLinearMap.id ℝ Space).hasFDerivAt
  have h := ((hasFDerivAt_ball f _).comp y hP).const_mul (joinedRegularAmplitude rc ξ ϱ r)
  have h₁ := congrArg (fun T : Space →L[ℝ] ℝ => T w) h.fderiv
  refine h₁.trans ?_
  change joinedRegularAmplitude rc ξ ϱ r * fderiv ℝ (f : Cell → ℝ) _ (0, Real.sinh (ξ r) • w) = _
  rw [show ((0 : ℝ × ℝ), Real.sinh (ξ r) • w) = Real.sinh (ξ r) • ((0 : ℝ × ℝ), w) by
    rw [Prod.smul_mk, smul_zero], map_smul, smul_eq_mul, mul_assoc]

/-- The point of the ball at the clock point `z` has time component `cosh ξ`. -/
private theorem time_ballClockPoint (z : ℝ × Z) :
    joinedHyperboloidTime (q.ballClockPoint rc ξ z).2 = Real.cosh (ξ z.1) := by
  change √(1 + ‖Real.sinh (ξ z.1) • (z.2.2 : Space)‖ ^ 2) = _
  rw [norm_smul, mem_sphere_zero_iff_norm.1 z.2.2.2, mul_one, Real.norm_eq_abs, sq_abs,
    ← Real.cosh_sq', Real.sqrt_sq (Real.cosh_pos _).le]

/-- Section 5.1: the sum of the squares of the components `f, ∂_τ f, E_i f` of a field on the ball
at a clock point. -/
private theorem sum_ballComponent_sq (f : Ball) (z : ℝ × Z) :
    let P := q.ballClockPoint rc ξ z
    let L := (fderiv ℝ (f : Cell → ℝ) P).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) Space)
    ∑ a, (q.ballComponent a f : Cell → ℝ) P ^ 2 = (f : Cell → ℝ) P ^ 2 +
      (fderiv ℝ (f : Cell → ℝ) P (q.ε⁻¹ • q.Ω, 0) ^ 2 +
        (∑ i : Fin 3, L (ballFrame i) ^ 2 + Real.sinh (ξ z.1) ^ 2 * L (z.2.2 : Space) ^ 2)) := by
  intro P L
  have h₁ : (q.ballComponent (some none) f : Cell → ℝ) P =
      fderiv ℝ (f : Cell → ℝ) P (q.ε⁻¹ • q.Ω, 0) := by
    change fderiv ℝ (f : Cell → ℝ) P ((q.ε⁻¹ • q.Ω, 0) + 0) = _
    rw [add_zero]
  have h₂ (i : Fin 3) : (q.ballComponent (some (some i)) f : Cell → ℝ) P =
      L (ballFrame i) + Real.sinh (ξ z.1) * (z.2.2 : Space) i / (1 + Real.cosh (ξ z.1)) *
        L (Real.sinh (ξ z.1) • (z.2.2 : Space)) := by
    change fderiv ℝ (f : Cell → ℝ) P ((0, ballFrame i) + 0) +
      P.2 i / (1 + joinedHyperboloidTime P.2) * fderiv ℝ (f : Cell → ℝ) P (0 + (0, P.2)) = _
    rw [add_zero, zero_add, time_ballClockPoint]
    rfl
  rw [Fintype.sum_option, Fintype.sum_option, h₁]
  simp only [h₂]
  rw [frame_sum_sq L (mem_sphere_zero_iff_norm.1 z.2.2.2) (Real.cosh_pos _) (Real.cosh_sq' _)]
  rfl

private theorem phaseShift_zero (Ω : ℝ × ℝ) (θ : OuterTorus) : θ + outerPhaseShift Ω 0 = θ := by
  simp [outerPhaseShift]

/-- Section 5.2, (5.20): the physical energy density of the conjugated field of `f` is the
hyperbolic volume density in the clock times `f² + (∂_τ f)² + Σ (E_i f)²` at the translated point.
-/
theorem actualBallEnergyDensity_clockField (f : Ball) (z : ℝ × Z) (hz : z.1 ∈ Ioc 0 rc) :
    actualBallEnergyDensity q.ε q.ℓ q.α q.v ξ ϱ rc (fun y : Z => ballOrbitFields (q.ε⁻¹ • q.Ω)
        (joinedLinearDescent (clockField H f))
        (joinedLinearDescent (joinedSmoothRadial (clockField H f)))
        (joinedLinearDescent (joinedLinearPhase (q.ε⁻¹ • q.Ω) (clockField H f))) y.1 y.2) z =
      ballPhysicalDensity q.S 1 (ξ z.1) (radialA q.α (q.v (ξ z.1))) *
        ∑ a, (q.ballComponent a f : Cell → ℝ) (q.ballClockPoint rc ξ z) ^ 2 := by
  rw [sum_ballComponent_sq]
  set P := q.ballClockPoint rc ξ z with hP
  set L := (fderiv ℝ (f : Cell → ℝ) P).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) Space) with hL
  set T := fderiv ℝ (f : Cell → ℝ) P (q.ε⁻¹ • q.Ω, 0) with hT
  set d := joinedRegularAmplitude rc ξ ϱ z.1 with hd
  set s := Real.sinh (ξ z.1) with hs
  set A := radialA q.α (q.v (ξ z.1)) with hA
  have hd₀ : d ≠ 0 := by
    rw [hd, actualClock_amplitude_eq q.slope H hz]
    exact (Real.exp_pos _).ne'
  have hs₀ : 0 < s := Real.sinh_pos_iff.2 (clock_pos H hz.1)
  have hA₀ : A ≠ 0 := (H.coefficient (ξ z.1)).2.1.ne'
  have eU : joinedLinearDescent (joinedSmoothRadial (clockField H f)) z.1 z.2.1 z.2.2 =
      d * (radialConjugationLogRate q.α (ξ z.1) * (f : Cell → ℝ) P +
        (-(radialConjugationShiftRate q.α (q.v (ξ z.1))) * T +
          Real.cosh (ξ z.1) * A * L z.2.2)) := by
    refine (radial_clockField H f hz.1 _ _).trans ?_
    refine congrArg (fun t => d * (radialConjugationLogRate q.α (ξ z.1) *
      (f : Cell → ℝ) P + t)) ?_
    have h : (((-(1 / q.ε) * radialConjugationShiftRate q.α (q.v (ξ z.1))) • q.Ω,
        (Real.cosh (ξ z.1) * A) • (z.2.2 : Space)) : Cell) =
        (-(radialConjugationShiftRate q.α (q.v (ξ z.1)))) • (q.ε⁻¹ • q.Ω, (0 : Space)) +
          (Real.cosh (ξ z.1) * A) • ((0 : ℝ × ℝ), (z.2.2 : Space)) := by
      refine Prod.ext ?_ ?_
      · change _ • q.Ω = (-(radialConjugationShiftRate q.α (q.v (ξ z.1)))) • (q.ε⁻¹ • q.Ω) +
          (Real.cosh (ξ z.1) * A) • (0 : ℝ × ℝ)
        rw [smul_zero, add_zero, smul_smul, one_div, neg_mul_comm, mul_comm]
      · change _ = (-(radialConjugationShiftRate q.α (q.v (ξ z.1)))) • (0 : Space) +
          (Real.cosh (ξ z.1) * A) • (z.2.2 : Space)
        rw [smul_zero, zero_add]
    refine (congrArg (fderiv ℝ (f : Cell → ℝ) P) h).trans ?_
    rw [map_add, map_smul, map_smul]
    rfl
  have eV : joinedLinearDescent (joinedLinearPhase (q.ε⁻¹ • q.Ω) (clockField H f)) z.1 z.2.1 z.2.2 =
      d * T := phase_clockField H f z.1 _ _ _
  have eF : joinedLinearDescent (clockField H f) z.1 z.2.1 z.2.2 = d * (f : Cell → ℝ) P := rfl
  have eG := norm_sq_rotationGradient (mem_sphere_zero_iff_norm.1 z.2.2.2) (d * s) L
    fun w => fderiv_clockField_slice H f z.1 z.2.1 z.2.2 w
  have hk : Real.sqrt (1 + 2 * q.α) ^ 2 = 1 + 2 * q.α :=
    Real.sq_sqrt (by linarith [q.alpha_pos])
  rw [actualBallEnergyDensity]
  dsimp only [ballOrbitFields]
  rw [← hd, ← hA, ← hs, phaseShift_zero, eU, eV, eF, div_pow _ (|d| * s), eG, mul_pow |d|, sq_abs]
  refine congrArg₂ (· * ·) rfl ?_
  have h₁ : (d * (radialConjugationLogRate q.α (ξ z.1) * (f : Cell → ℝ) P +
      (-(radialConjugationShiftRate q.α (q.v (ξ z.1))) * T + Real.cosh (ξ z.1) * A * L z.2.2)) / d -
        ((actualBallCoefficients q.α q.v ξ).s - (actualBallCoefficients q.α q.v ξ).s ^ 2 *
          q.v (ξ z.1)) * (d * T / d) -
        (Real.coth (ξ z.1) - (actualBallCoefficients q.α q.v ξ).B) *
          (d * (f : Cell → ℝ) P / d)) / A = Real.cosh (ξ z.1) * L z.2.2 := by
    rw [mul_div_cancel_left₀ _ hd₀, mul_div_cancel_left₀ _ hd₀, mul_div_cancel_left₀ _ hd₀,
      div_eq_iff hA₀]
    change _ - (Real.sqrt (1 + 2 * q.α) - Real.sqrt (1 + 2 * q.α) ^ 2 * q.v (ξ z.1)) * T -
      (Real.coth (ξ z.1) - radialConjugationB q.α) * _ = _
    rw [radialConjugationLogRate, radialConjugationShiftRate, hk]
    ring
  rw [h₁, mul_div_cancel_left₀ _ hd₀, mul_div_cancel_left₀ _ hd₀]
  have h₂ : (d * s) ^ 2 * (∑ i : Fin 3, L (ballFrame i) ^ 2 - L (z.2.2 : Space) ^ 2) /
      (d ^ 2 * s ^ 2) = ∑ i : Fin 3, L (ballFrame i) ^ 2 - L (z.2.2 : Space) ^ 2 := by
    rw [mul_pow, mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero 2 hd₀) (pow_pos hs₀ 2).ne')]
  rw [h₂]
  linear_combination (L (z.2.2 : Space) ^ 2) * Real.cosh_sq' (ξ z.1)

end JoinedParams

end NLW
