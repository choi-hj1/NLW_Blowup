module

public import NLW.Radial.JoinedLinearBridgeClock
public import NLW.Radial.JoinedLinearBridgeLimit
public import NLW.Radial.JoinedLinearBridgeOuter
import all NLW.Radial.BasicBCloseConnectPairing
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! # The energy inequality for the smooth joined fields

Proposition 5.4. For all small `ε`, every smooth joined field `(f, F)` of Section 5.1 and every
weight of the joined norms, the localized weights of every exponent `N₀ ≥ 4` and the weight one, the
outer pairing of `L_x F` minus the ball pairing of the conjugated field is at most minus the ball
bulk minus `ε` times the outer energy. The outer terms are integrals of smooth functions in the
measure of the joined norms. The parameters have the scale `ℓ` and satisfy `α ≤ ε ^ 5 / 100` and `|1
/ α - ε² ℓ exp (1 / ε)| ≤ 1 / 2`. The radial clock of the ball, with `a₀ > 0`, is a hypothesis. The
threshold for `ε` depends only on `ℓ`.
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

section Fields

variable {q : JoinedParams} {a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ}
  (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)

/-- The fields of the energy inequality of a field on the ball: the conjugated field on the torus
with its radial derivative and its derivative `D_a` (the derivative in the slow time). -/
noncomputable abbrev ballFields (f : Ball) (z : Z) :
    BallFields (EuclideanSpace ℝ (Fin 3 × Fin 3)) :=
  ballOrbitFields (q.ε⁻¹ • q.Ω) (joinedLinearDescent (clockField H f))
    (joinedLinearDescent (joinedSmoothRadial (clockField H f)))
      (joinedLinearDescent (joinedLinearPhase (q.ε⁻¹ • q.Ω) (clockField H f))) z.1 z.2

/-- The two ball multipliers with the weight of a center. -/
noncomputable abbrev ballMultipliers (_H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)
    (i : Option UnitSphere) : UnitSphere → BallWeights (EuclideanSpace ℝ (Fin 3 × Fin 3)) :=
  joinedLinearBallWeights q.ε q.ℓ q.α q.v ξ rc q.N₀ joinedBallCutoff i

/-- Section 5.2, (5.17): the pairing of the conjugated ball operator with the ball multipliers of a
center. -/
@[expose] noncomputable def ballPairing (i : Option UnitSphere) (f : Ball) : ℝ :=
  ∫ r in 0..rc, ∫ z : Z, (actualBallCoefficients q.α q.v ξ).multiplierPairing (ballFields H f z)
    (ballMultipliers H i z.2) r 0 ∂(joinedAngularArea q.S • outerTransverseMeasure)

/-- Section 5.2: the ball bulk `ℐ_b` of a field on the ball with the weight of a center. -/
@[expose] noncomputable def ballBulk (i : Option UnitSphere) (f : Ball) : ℝ :=
  ∫ r in 0..rc, ∫ z : Z, (actualBallCoefficients q.α q.v ξ).multiplierBulk (ballFields H f z)
    (ballMultipliers H i z.2) r 0 ∂(joinedAngularArea q.S • outerTransverseMeasure)

/-- Section 5.2: a periodic smooth field on the ball gives a smooth ball field. -/
theorem isSmoothBallField {f : Ball} (hf : f ∈ joinedLinearBallPeriodic) :
    IsSmoothBallField rc (q.ε⁻¹ • q.Ω) (joinedLinearDescent (clockField H f))
      (joinedLinearDescent (joinedSmoothRadial (clockField H f)))
        (joinedLinearDescent (joinedLinearPhase (q.ε⁻¹ • q.Ω) (clockField H f))) :=
  isSmoothBallField_descent (clockField_mem_smallPeriodic H hf) _ rc (clockField_zero H f)

include H in
/-- Section 5.2: the principal coefficient at the interface. -/
theorem principal_right : q.coefficients.P q.right = q.K * radialA q.α (q.v (ξ rc)) := by
  have hK := q.K_pos
  have h₁ : 1 + q.ε * q.right = q.K := by
    rw [right, mul_div_cancel₀ _ q.eps_pos.ne', add_sub_cancel]
  have hpos : 0 < radialXi q.α q.L q.K := q.radialXi_pos hK (by linarith)
  have hv := q.slope.bounds _ hpos
  have h₂ := (radialOuterCoefficients_eq_physical (ε := q.ε) (ℓ := q.ℓ) (α := q.α) (v := q.v)
    (x := q.right) (by rw [h₁]; linarith [q.one_le_K])).1
  rw [h₁] at h₂
  have h₃ : ξ rc = radialXi q.α q.L q.K := H.seam
  rw [h₃]
  exact h₂.trans (outerPrincipal_eq_mul_radialA q.alpha_pos q.L_pos hK hv.1
    (hv.2.trans (sub_lt_self _ q.alpha_pos)))

end Fields

/-- The outer integrals with the localized weights converge to those with the weight one as the
exponent tends to infinity. -/
private theorem tendsto_outer (q : JoinedParams) (ystar : UnitSphere) {φ : Smooth}
    (hφ : φ ∈ smallPeriodic) :
    Tendsto (fun N : ℕ => ∫ z : Z, (∫ x in q.left..q.right,
        radialOuterRho q.ε q.ℓ q.α N ystar z.2 * joinedLinearDescent φ x z.1 z.2)
          ∂(joinedAngularArea q.S • outerTransverseMeasure)) atTop
      (𝓝 (∫ w, (φ : Outer → ℝ) w ∂q.outerMeasure none)) := by
  have : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  rw [← q.integral_outerMeasure none hφ]
  simp only [intervalIntegral.integral_const_mul]
  let m := fun z : Z => ∫ x in q.left..q.right, joinedLinearDescent φ x z.1 z.2
  have hm : Continuous m := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (z : Z) x => joinedLinearDescent φ x z.1 z.2)
      ((continuous_joinedLinearDescent hφ).comp continuous_swap) _ _
  have hi : Integrable (fun z => ‖m z‖) (joinedAngularArea q.S • outerTransverseMeasure) :=
    hm.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hρ (N : ℕ) : Continuous fun z : Z => radialOuterRho q.ε q.ℓ q.α N ystar z.2 :=
    (contDiff_radialOuterRho q.ε q.ℓ q.α N ystar).continuous.comp
      (continuous_subtypeVal.comp continuous_snd)
  refine tendsto_integral_of_dominated_convergence _
    (fun N => ((hρ N).mul hm).aestronglyMeasurable) hi (fun N => Eventually.of_forall fun z => ?_)
      (Eventually.of_forall fun z => ?_)
  · rw [norm_mul, Real.norm_of_nonneg (radialOuterRho_pos _ _ _ _ _ _).le]
    refine mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ?_)
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  · refine Tendsto.mul ?_ tendsto_const_nhds
    have h₀ : Tendsto (fun N : ℕ => q.ε ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one q.eps_pos.le q.eps_lt_one
    have h := (((h₀.mul_const (Real.exp ((1 - q.ε ^ 3) *
      radialXi q.α (q.ε ^ 2 * q.ℓ) (radialCut q.ε)))).pow 2).mul_const
        (‖(z.2 : Space) - ystar‖ ^ 2)).const_add 1 |>.inv₀ (by simp)
    have h₁ : (1 + (0 * Real.exp ((1 - q.ε ^ 3) * radialXi q.α (q.ε ^ 2 * q.ℓ)
        (radialCut q.ε))) ^ 2 * ‖(z.2 : Space) - ystar‖ ^ 2)⁻¹ = 1 := by simp
    rw [h₁] at h
    exact h

/-- Proposition 5.4 for the smooth joined fields of Section 5.1. For all small `ε`, all parameters
with the scale `ℓ`, `α ≤ ε ^ 5 / 100` and `|1 / α - ε² ℓ exp (1 / ε)| ≤ 1 / 2`, every localization
exponent `N₀ ≥ 4`, every weight (the localized ones with an arbitrary center and the weight one) and
every `z = (f, F)` in `q.fieldSpace`, the pairing of `L_x F` with the outer multiplier minus the
ball pairing is at most `-ℐ_b - ε ∫ ((7/30) F_x² + (λ/(5K)) (∂_Ω F)² + (λ/8) |∇_* F|²)`. The outer
integrals are taken in the measure of the outer slots of the joined norms. The clock `ξ` of the ball
is any function with the properties of `IsActualRadialClock` with `a₀ > 0`. -/
theorem eventually_joinedLinear_pairing_le {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α ≤ q.ε ^ 5 / 100 →
      |1 / q.α - q.ε ^ 2 * q.ℓ * Real.exp (1 / q.ε)| ≤ 1 / 2 → 4 ≤ q.N₀ →
      ∀ {a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ}, 0 < a₀ →
      ∀ (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc) (i : Option UnitSphere)
        (P₁ : Smooth) (τ : ℝ), ∀ z ∈ q.fieldSpace,
        (∫ w, (q.outerMultiplier z.2 : Outer → ℝ) w * ((q.calculus P₁ τ).L z.2 : Outer → ℝ) w
            ∂q.outerMeasure i) - ballPairing H i z.1 ≤
          -ballBulk H i z.1 - q.ε * ∫ w, (q.outerDensity z.2 : Outer → ℝ) w ∂q.outerMeasure i := by
  filter_upwards [eventually_smoothMatched_pairing_le hℓ] with ε hmain
  intro q hqε hqℓ hα hround hN a₀ Cρ rc ξ ϱ ha₀ H i P₁ τ z hz
  subst hqε hqℓ
  obtain ⟨L, hψ⟩ := isControlledBallCutoff_joinedBallCutoff
  let φ : Smooth := q.outerMultiplier z.2 * (q.calculus P₁ τ).L z.2
  have hφ : φ ∈ smallPeriodic := mul_mem (outerMultiplier_mem_smallPeriodic hz.2.1)
    (outerOperator_mem_smallPeriodic hz.2.1 P₁ τ)
  have hd := outerDensity_mem_smallPeriodic (q := q) hz.2.1
  let μ := joinedAngularArea q.S • outerTransverseMeasure
  let b := actualBallCoefficients q.α q.v ξ
  let p := fun (N : ℕ) (i : Option UnitSphere) (y : Z) =>
    joinedLinearBallWeights q.ε q.ℓ q.α q.v ξ rc N joinedBallCutoff i y.2
  have hball := isSmoothBallField H hz.1
  -- the inequality on the torus for every exponent and every center
  have hsome (N : ℕ) (hN : 4 ≤ N) (ystar : UnitSphere) :
      (∫ y : Z, (∫ x in q.left..q.right, radialOuterRho q.ε q.ℓ q.α N ystar y.2 *
          joinedLinearDescent φ x y.1 y.2) ∂μ) -
        (∫ r in 0..rc, ∫ y, b.multiplierPairing (ballFields H z.1 y) (p N (some ystar) y) r 0 ∂μ) ≤
      -(∫ r in 0..rc, ∫ y, b.multiplierBulk (ballFields H z.1 y) (p N (some ystar) y) r 0 ∂μ) -
        q.ε * (∫ y : Z, (∫ x in q.left..q.right, radialOuterRho q.ε q.ℓ q.α N ystar y.2 *
          joinedLinearDescent (q.outerDensity z.2) x y.1 y.2) ∂μ) := by
    have h := hmain q.α q.alpha_pos hα hround q.v q.slope ha₀ H hψ.toIsBallAngularCutoff N hN ystar
      q.Ω (q.isSmoothShellField hz) hball (fun θ y => clockField_seam H hz _) (fun θ y => by
        change _ = -(2 * q.coefficients.P q.right / q.ε) * _
        rw [principal_right H]
        exact radial_clockField_seam H hz _)
    have h₁ (y : Z) : (∫ x in q.left..q.right, radialOuterRho q.ε q.ℓ q.α N ystar y.2 *
        q.coefficients.multiplier (q.shellFields z.2 y) x 0 *
          q.coefficients.operator (q.shellFields z.2 y) x 0) =
        ∫ x in q.left..q.right, radialOuterRho q.ε q.ℓ q.α N ystar y.2 *
          joinedLinearDescent φ x y.1 y.2 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le q.left_lt_right.le] at hx
      change _ * _ * _ = _ * (joinedLinearDescent (q.outerMultiplier z.2) x y.1 y.2 *
        joinedLinearDescent ((q.calculus P₁ τ).L z.2) x y.1 y.2)
      rw [multiplier_shellFields, operator_shellFields y hz.2.1 P₁ τ hx.2, mul_assoc]
    simp only [← h₁, ← density_shellFields]
    exact h
  cases i with
  | some ystar =>
    have h := hsome q.N₀ hN ystar
    have h₁ := q.integral_outerMeasure (some ystar) hφ
    have h₂ := q.integral_outerMeasure (some ystar) hd
    exact h₁ ▸ h₂ ▸ h
  | none =>
    obtain ⟨ystar⟩ : Nonempty UnitSphere :=
      (NormedSpace.sphere_nonempty (E := Space) (x := 0).2 zero_le_one).to_subtype
    obtain ⟨hp, hb⟩ := tendsto_joinedLinearBall_integrals (ℓ := q.ℓ) q.eps_pos q.eps_lt_one ha₀
      q.slope H hψ.toIsBallAngularCutoff hball ystar (joinedAngularArea q.S) q.N₀
    exact le_of_tendsto_of_tendsto ((tendsto_outer q ystar hφ).sub hp)
      (hb.neg.sub ((tendsto_outer q ystar hd).const_mul q.ε))
        ((eventually_ge_atTop 4).mono fun N hN => hsome N hN ystar)

end JoinedParams

end NLW
