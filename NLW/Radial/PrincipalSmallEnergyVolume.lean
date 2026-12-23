module

public import NLW.Radial.PrincipalSmallEnergyPoint

import NLW.Radial.PrincipalSmallPairIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The volume of the outer line beyond the interface

Proposition 5.8, step 2 of the proof (the two representations on the overlap). The part `K ≤ κ < 1.7
K` of the outer line corresponds to an annulus of the ball. The integral over this part of a
nonnegative function on the ball at the corresponding points, with the weight `ρ_c` of a center, is
at most a constant times its integral for the weighted volume of the ball. The constant is a bound
of `(2 κ / ε) (J / (ε sinh ξ))²`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Z" => OuterTorus × UnitSphere

namespace JoinedParams

variable {q : JoinedParams} {a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ}
  (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)

/-- The point of the ball which corresponds to a point of the outer line. -/
@[expose] noncomputable def smallBallPoint (q : JoinedParams) (z : SmallLine) : Cell :=
  q.outerPoint (z.1, joinedLinearTorusRep z.2.1, z.2.2)

theorem measurable_smallBallPoint : Measurable q.smallBallPoint :=
  q.continuous_outerPoint.measurable.comp (measurable_fst.prodMk
    ((measurable_joinedLinearTorusRep.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_subtypeVal.comp (measurable_snd.comp measurable_snd))))

include H

theorem small_ballClockPoint {x : ℝ} (hx : x ∈ q.smallBeyond) (y : Z) :
    q.ballClockPoint rc ξ (q.smallClock x, y) = q.smallBallPoint (x, y) := by
  rw [smallBallPoint, outerPoint, small_phase_eq H hx, radius, small_xi_eq H hx]
  rfl

/-- The weight of a center on the ball is at least the weight at the interface. -/
theorem smallWeight_le_ballRho (i : Option UnitSphere) {r : ℝ} (hr : r ≤ rc) (y : UnitSphere) :
    q.smallWeight i y ≤ joinedLinearBallRho q.ε q.N₀ joinedBallCutoff ξ i r y := by
  cases i with
  | none => exact le_rfl
  | some ystar =>
    have hε := q.eps_pos
    have h₁ : ξ r ≤ q.xiCut := (H.strictMono.monotone hr).trans H.seam.le
    have h₂ : 0 ≤ 1 - q.ε ^ 3 := sub_nonneg.2 (pow_le_one₀ hε.le q.eps_lt_one.le)
    have h₃ := joinedBallCutoff_mem_Icc (ξ r)
    change (1 + (q.ε ^ q.N₀ * Real.exp ((1 - q.ε ^ 3) * q.xiCut)) ^ 2 * ‖(y : Space) - ystar‖ ^ 2)⁻¹ ≤
      (1 + q.ε ^ (2 * q.N₀) * ‖(y : Space) - ystar‖ ^ 2 * (joinedBallCutoff (ξ r) *
        Real.exp ((2 - 2 * q.ε ^ 3) * ξ r)))⁻¹
    have h₄ : 0 ≤ q.ε ^ (2 * q.N₀) * ‖(y : Space) - ystar‖ ^ 2 := by positivity
    refine inv_anti₀ (add_pos_of_pos_of_nonneg one_pos (mul_nonneg h₄
      (mul_nonneg h₃.1 (Real.exp_pos _).le))) (add_le_add le_rfl ?_)
    have h₅ : joinedBallCutoff (ξ r) * Real.exp ((2 - 2 * q.ε ^ 3) * ξ r) ≤
        Real.exp ((1 - q.ε ^ 3) * q.xiCut) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      refine (mul_le_of_le_one_left (Real.exp_pos _).le h₃.2).trans (Real.exp_le_exp.2 ?_)
      have h₆ := mul_le_mul_of_nonneg_left h₁ h₂
      push_cast
      linarith only [h₆]
    refine (mul_le_mul_of_nonneg_left h₅ h₄).trans (le_of_eq ?_)
    ring

/-- The weight at the interface in terms of the density of the ball in the clock. -/
theorem smallWeight_le_clockDensity (i : Option UnitSphere) {x M : ℝ} (hx : x ∈ q.smallBeyond)
    (hM : 2 * q.kappa x / q.ε * (q.S / q.radius x) ^ 2 ≤ M) (y : Z) :
    q.smallWeight i y.2 ≤
      M * (q.ε / (2 * q.coefficients.P x) * q.ballClockDensity ξ i (q.smallClock x, y)) := by
  have hε := q.eps_pos
  have hS := q.S_pos
  have hr := q.radius_pos x
  have hκ := q.kappa_pos x
  have hK := q.K_pos
  obtain ⟨h₁, h₂⟩ := mem_smallBeyond.1 hx
  have hPA : q.coefficients.P x = q.kappa x * radialA q.α (q.v (ξ (q.smallClock x))) := by
    rw [← small_xi_eq H hx, xi, q.kappa_eq (by linarith) h₂.le]
    exact (H.principal_ofShell q.slope q.eps_pos q.one_le_K q.ell_pos q.alpha_pos
      (smallBeyond_subset hx)).1
  have hA : 0 < radialA q.α (q.v (ξ (q.smallClock x))) := (H.coefficient _).2.1
  have hρ := smallWeight_le_ballRho H i (smallClock_mem H hx).2 y.2
  have hρ₀ : 0 < joinedLinearBallRho q.ε q.N₀ joinedBallCutoff ξ i (q.smallClock x) y.2 :=
    (q.smallWeight_pos i y.2).trans_le hρ
  have hrad : Real.sinh (ξ (q.smallClock x)) = q.radius x := by rw [radius, small_xi_eq H hx]
  rw [ballClockDensity, ballPhysicalDensity, hPA]
  dsimp only
  rw [hrad]
  set A := radialA q.α (q.v (ξ (q.smallClock x)))
  set ρ := joinedLinearBallRho q.ε q.N₀ joinedBallCutoff ξ i (q.smallClock x) y.2
  have hB : 0 ≤ q.ε / (2 * (q.kappa x * A)) * (ρ * q.radius x ^ 2 * A / q.S ^ 2) := by positivity
  refine le_trans (hρ.trans (le_of_eq ?_)) (mul_le_mul_of_nonneg_right hM hB)
  field_simp

/-- Proposition 5.8, step 2 of the proof (the two representations on the overlap). The integral over
the part `K ≤ κ < 1.7 K` of the outer line, the torus and the sphere of a nonnegative measurable
function `h` of period one in both angles at the corresponding points of the ball, with the weight
of a center at the interface, is at most `M` times the integral of `h` for the volume of the ball
with the weight of the same center. Here `M` is a bound of `(2 κ / ε) (J / (ε sinh ξ))²` on this
part, and an actual radial clock is assumed. -/
theorem small_lintegral_beyond_le (i : Option UnitSphere) {M : ℝ}
    (hM : ∀ x ∈ q.smallBeyond, 2 * q.kappa x / q.ε * (q.S / q.radius x) ^ 2 ≤ M)
    {h : Cell → ℝ≥0∞} (hm : Measurable h)
    (hper : ∀ Θ Θ' Y, joinedLinearTorusMk Θ = joinedLinearTorusMk Θ' → h (Θ, Y) = h (Θ', Y)) :
    ∫⁻ z in q.smallBeyond ×ˢ univ, ENNReal.ofReal (q.smallWeight i z.2.2) * h (q.smallBallPoint z)
        ∂smallLineMeasure q.S ≤ ENNReal.ofReal M * ∫⁻ y, h y ∂q.ballMeasure i := by
  let μ := joinedAngularArea q.S • outerTransverseMeasure
  let D : ℝ × Z → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (q.ballClockDensity ξ i z) * h (q.ballClockPoint rc ξ z)
  have hD : Measurable D :=
    (measurable_ballClockDensity H i).ennreal_ofReal.mul (hm.comp (measurable_ballClockPoint H))
  have hms : MeasurableSet q.smallBeyond := measurableSet_Ico
  have hw : Measurable fun z : SmallLine => ENNReal.ofReal (q.smallWeight i z.2.2) *
      h (q.smallBallPoint z) :=
    ((q.contDiff_smallWeight i).continuous.measurable.comp (measurable_subtypeVal.comp
      (measurable_snd.comp measurable_snd))).ennreal_ofReal.mul (hm.comp measurable_smallBallPoint)
  have hinner (y : Z) : ∫⁻ x in q.smallBeyond, ENNReal.ofReal (q.smallWeight i y.2) *
      h (q.smallBallPoint (x, y)) ≤ ENNReal.ofReal M * ∫⁻ r in Ioc 0 rc, D (r, y) := by
    have h₁ : ∫⁻ r in q.smallClock '' q.smallBeyond, D (r, y) ≤ ∫⁻ r in Ioc 0 rc, D (r, y) := by
      refine lintegral_mono_set ?_
      rintro _ ⟨x, hx, rfl⟩
      exact smallClock_mem H hx
    refine le_trans ?_ (mul_le_mul_right h₁ _)
    rw [lintegral_image_eq_lintegral_abs_deriv_mul hms
      (fun x hx => (hasDerivAt_smallClock H hx).2.hasDerivWithinAt) (smallClock_injOn H),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hms fun x hx => ?_
    have hP := (hasDerivAt_smallClock H hx).1
    have hd : 0 ≤ q.ε / (2 * q.coefficients.P x) := (div_pos q.eps_pos (by positivity)).le
    have hM₀ : 0 ≤ M := le_trans (mul_nonneg (div_pos (mul_pos two_pos (q.kappa_pos x))
      q.eps_pos).le (sq_nonneg _)) (hM x hx)
    rw [abs_neg, abs_of_nonneg hd, ← small_ballClockPoint H hx y]
    change _ ≤ _ * (_ * (_ * _))
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hM₀, ← ENNReal.ofReal_mul
      (mul_nonneg hM₀ hd), mul_assoc M]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (smallWeight_le_clockDensity H i hx (hM x hx) y)) _
  have hprod : (smallLineMeasure q.S).restrict (q.smallBeyond ×ˢ univ) =
      (volume.restrict q.smallBeyond).prod μ := by
    rw [smallLineMeasure, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [hprod, lintegral_prod_symm _ hw.aemeasurable, lintegral_ballMeasure H i hm hper]
  change _ ≤ _ * ∫⁻ z, D z ∂(volume.restrict (Ioc 0 rc)).prod μ
  rw [lintegral_prod_symm _ hD.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono hinner

end JoinedParams

end NLW
