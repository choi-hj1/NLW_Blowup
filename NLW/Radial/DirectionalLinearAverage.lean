module

public import NLW.Radial.DirectionalLinearOperator
public import NLW.Radial.JoinedLinearOrderAverage

import all NLW.Radial.SmallProductTangential
import all NLW.Radial.JoinedLinearOrderAverage
import NLW.Radial.JoinedLinearDefsPeriodic

/-! # The directional averages in the weighted norms

Section 5.4. The average along the direction `Ω` of the time, of any width, has norm at most one in
the weighted norms on the functions of period one in the two torus variables, for weights which do
not depend on these variables. So the tangential part of the directional average has the properties
of the tangential part of the average in all directions of the torus, with the same bound three. The
directional averages preserve the functions of period one.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

section Torus

variable {S : ℝ} {ρ : Cell → ℝ} {hρ : Continuous ρ}

private theorem shift_eq (Ω : ℝ × ℝ) (c : ℝ) (z : Outer) : z + c • directionalOuterUnit Ω =
    z + (c * Ω.1) • smallTorusUnit 0 + (c * Ω.2) • smallTorusUnit 1 := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_)
  · change z.1 + c * 0 = z.1 + c * Ω.1 * 0 + c * Ω.2 * 0
    ring
  · change z.2.1.1 + c * Ω.1 = z.2.1.1 + c * Ω.1 * 1 + c * Ω.2 * 0
    ring
  · change z.2.1.2 + c * Ω.2 = z.2.1.2 + c * Ω.1 * 0 + c * Ω.2 * 1
    ring
  · change z.2.2 + c • (0 : Space) = z.2.2 + (c * Ω.1) • (0 : Space) + (c * Ω.2) • (0 : Space)
    rw [smul_zero, smul_zero, smul_zero, add_zero, add_zero]

/-- The average along the direction `Ω` of the torus, of any width, is a tangential average with
bound one, for weights which do not depend on the torus variables. -/
theorem smallTangentialAverage_directional (hρΘ : ∀ Θ Θ' y, ρ (Θ, y) = ρ (Θ', y)) (Ω : ℝ × ℝ)
    (τ : ℝ) : SmallTangentialAverage S hρ (joinedSmoothAverage (directionalOuterUnit Ω) τ) 1 where
  radial u := joinedAffineDerivation_average _ rfl τ u
  letter j u := by
    cases j with
    | inl k => exact joinedAffineDerivation_average _ rfl τ u
    | inr k => exact joinedAffineDerivation_average _ (joinedOuterRotation_eq_zero S k rfl) τ u
  mul t ht u := Subtype.ext <| funext fun z => by
    change _ = t z.1 * (joinedSmoothAverage (directionalOuterUnit Ω) τ u : Outer → ℝ) z
    rw [joinedSmoothAverage_apply, joinedSmoothAverage_apply, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    change t (z.1 + (τ * (k : ℝ)) * 0) * _ = _
    rw [mul_zero, add_zero]
  periodic u hu := average_mem_smallPeriodic _ τ hu
  support X u hu z hz := by
    rw [joinedSmoothAverage_apply]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun k => hu _ ?_)
    change z.1 + (τ * (k : ℝ)) * 0 ∉ X
    rwa [mul_zero, add_zero]
  norm_le a b u hu := by
    refine smallSeminorm_average_le hρ (κ := joinedKernelMeasure)
      (Φ := fun k z => z + (τ * (k : ℝ)) • directionalOuterUnit Ω) (by fun_prop)
      (fun z => joinedSmoothAverage_apply _ _ _ _) zero_le_one
      (Filter.Eventually.of_forall fun k => ?_)
    rw [ENNReal.ofReal_one, ENNReal.one_rpow, one_mul]
    set c := τ * (k : ℝ)
    let φ : Outer → ℝ≥0∞ := fun z => ENNReal.ofReal (ρ z.2) * ‖(u : Outer → ℝ) z‖ₑ ^ (2 : ℝ)
    have hm : Measurable φ :=
      (hρ.comp continuous_snd).measurable.ennreal_ofReal.mul (measurable_smooth_sq u)
    have hρs (z : Outer) (i : Fin 2) (c : ℝ) : ρ (z + c • smallTorusUnit i).2 = ρ z.2 := by
      have h : (z + c • smallTorusUnit i).2.2 = z.2.2 := by
        change z.2.2 + c • (0 : Space) = z.2.2
        rw [smul_zero, add_zero]
      calc
        _ = ρ ((z + c • smallTorusUnit i).2.1, (z + c • smallTorusUnit i).2.2) := rfl
        _ = ρ (z.2.1, z.2.2) := by rw [h]; exact hρΘ _ _ _
    have hper (i : Fin 2) (z : Outer) : φ (z + smallTorusUnit i) = φ z := by
      have h₁ := hρs z i 1
      rw [one_smul] at h₁
      change ENNReal.ofReal (ρ (z + smallTorusUnit i).2) * _ = _
      rw [h₁, hu i z]
    have h₁ (z : Outer) : ENNReal.ofReal (ρ z.2) *
        ‖(u : Outer → ℝ) (z + c • directionalOuterUnit Ω)‖ₑ ^ (2 : ℝ) =
          φ (z + (c * Ω.1) • smallTorusUnit 0 + (c * Ω.2) • smallTorusUnit 1) := by
      change _ = ENNReal.ofReal (ρ (_ + _ + _ : Outer).2) * _
      rw [hρs, hρs, shift_eq]
    simp only [h₁]
    have h₂ := lintegral_torus_shift (S := S) 0 (c * Ω.1) a b
      (φ := fun z => φ (z + (c * Ω.2) • smallTorusUnit 1))
      (hm.comp (continuous_id.add continuous_const).measurable) fun z => by
        rw [add_right_comm, hper 0]
    have h₃ := lintegral_torus_shift (S := S) 1 (c * Ω.2) a b hm (hper 1)
    exact (h₂.trans h₃).le

end Torus

/-- The tangential part of the directional average has norm at most three on the periodic
functions in the weighted norm of every center, for every width. The parameters satisfy
`JoinedLinearOrderRange`. -/
theorem JoinedLinearOrderRange.directionalAverage {q : JoinedParams} (h : JoinedLinearOrderRange q)
    (i : Option UnitSphere) (τ : ℝ) : SmallTangentialAverage q.S (q.continuous_outerWeight i)
      (directionalTangentialAverage q.S q.Ω τ) 3 := by
  have hΘ : ∀ Θ Θ' y, q.outerWeight i (Θ, y) = q.outerWeight i (Θ', y) := by
    cases i <;> exact fun _ _ _ => rfl
  have h₁ := smallTangentialAverage_rotation (q.continuous_outerWeight i) (by norm_num)
    (h.weightBound i) (smallRotationFamily_joinedLinearWidth q.S_pos τ)
  have h₂ := (smallTangentialAverage_directional (S := q.S) (hρ := q.continuous_outerWeight i) hΘ
    q.Ω τ).comp h₁ zero_le_one
  rw [one_mul] at h₂
  exact h₂

/-- The directional average on the outer interval preserves the functions of period one. -/
theorem directionalOuterAverage_periodic (S : ℝ) (Ω : ℝ × ℝ) (τ : ℝ) {f : Smooth}
    (hf : f ∈ smallPeriodic) : directionalOuterAverage S Ω τ f ∈ smallPeriodic :=
  average_mem_smallPeriodic _ _ (average_mem_smallPeriodic _ _
    (joinedLinearRotationAverage_periodic S hf))

/-- The directional average on the ball preserves the functions of period one. -/
theorem directionalBallAverage_periodic (Ω : ℝ × ℝ) (τ : ℝ) {f : Ball}
    (hf : f ∈ joinedLinearBallPeriodic) : directionalBallAverage Ω τ f ∈ joinedLinearBallPeriodic := by
  have h₂ : joinedLinearBoostAverage τ f ∈ joinedLinearBallPeriodic := fun i y => by
    rw [joinedLinearBoostAverage_apply, joinedLinearBoostAverage_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    refine Eq.trans (congrArg (f : Cell → ℝ) ?_)
      (hf i (y.1, joinedHyperboloidBoost (τ • (w : Space)) (-y.2)))
    refine Prod.ext rfl ?_
    change joinedHyperboloidBoost _ (-(y.2 + 0)) = joinedHyperboloidBoost _ (-y.2) + 0
    rw [add_zero, add_zero]
  intro i y
  change (joinedSmoothAverage _ τ (joinedLinearBoostAverage τ f) : Cell → ℝ) _ =
    (joinedSmoothAverage _ τ (joinedLinearBoostAverage τ f) : Cell → ℝ) _
  rw [joinedSmoothAverage_apply, joinedSmoothAverage_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  change (joinedLinearBoostAverage τ f : Cell → ℝ) (y + joinedLinearTorusUnit i + _) =
    (joinedLinearBoostAverage τ f : Cell → ℝ) (y + _)
  rw [add_right_comm]
  exact h₂ i _

end NLW
