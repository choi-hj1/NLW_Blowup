module

public import NLW.Radial.PrincipalSmallEnergyBound
public import NLW.Radial.PrincipalSmallEnergyVolume

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first-order norm of the glued field beyond the interface

Proposition 5.7, step 4 of the proof (the square of the first-order norm is absorbed with a
polynomial loss). Let `(f, F)` be a smooth joined field and `χ` the radial cutoff which is one for
`1/8 ≤ κ ≤ 1.4 K` and zero for `κ ≤ 1/16` and `κ ≥ 1.45 K`. Assume a clock of the ball, a bound `M`
of the derivative of `Real.smoothTransition`, a bound `A` of the change of representation for `K ≤ κ
< 1.7 K`, and a bound `V` of `(2 κ / ε) (J / (ε sinh ξ))²` there. Then the square integrals beyond
the interface `x > x_c`, with the weight `ρ_c` of a center, of `χ F`, of its derivatives `∂ₓ`, `∂_Ω`
and of its scaled rotations are each at most `5 ((1 + 36 M) A)² V` times the weighted integral of
`f² + (∂_τ f)² + Σ (E_i f)²` over the ball. The estimate on the full extended line, with a
polynomial loss, is in `NLW.Radial.PrincipalSmallEnergyTotal`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

variable {q : JoinedParams}

theorem ballEnergyDensity_nonneg (f : Ball) (y : Cell) : 0 ≤ q.ballEnergyDensity f y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem measurable_ballEnergyDensity (f : Ball) : Measurable (q.ballEnergyDensity f) := by
  have hc : Continuous (q.ballEnergyDensity f) := continuous_finsetSum _ fun a _ =>
    (joinedSmoothAlgebra_contDiff (q.ballComponent a f)).continuous.pow 2
  exact hc.measurable

theorem integrable_ballEnergyDensity (i : Option UnitSphere) (f : Ball) :
    Integrable (q.ballEnergyDensity f) (q.ballMeasure i) :=
  integrable_finsetSum _ fun _ _ => integrable_joinedSmooth_sq (q.ballMeasure_memLp i) _

/-- Beyond the interface the components of the cut-off outer field are bounded by the components of
the field on the ball. -/
theorem small_component_beyond_sq_le {M A : ℝ} (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M)
    (hA : ∀ x ∈ q.smallBeyond, ∀ w : Cell, ‖w.2‖ = 1 → ∀ (a : Option SmallDirection) (f : Ball),
      |(q.smallComponent a (q.transition f) : Outer → ℝ) (x, w)| ≤
        A * q.smallBallSum f (q.outerPoint (x, w)))
    {z : Ball × Smooth} (hz : z ∈ q.fieldSpace) (a : Option SmallDirection) {w : SmallLine}
    (hw : w.1 ∈ q.smallBeyond) :
    smallLineFun (q.smallComponent a (q.smallPlateau * z.2)) w ^ 2 ≤
      5 * ((1 + 36 * M) * A) ^ 2 * q.ballEnergyDensity z.1 (q.smallBallPoint w) := by
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hK := q.K_pos
  obtain ⟨h₁, h₂⟩ := mem_smallBeyond.1 hw
  let v : Outer := (w.1, joinedLinearTorusRep w.2.1, w.2.2)
  have hrhs : 0 ≤ 5 * ((1 + 36 * M) * A) ^ 2 * q.ballEnergyDensity z.1 (q.smallBallPoint w) :=
    mul_nonneg (by positivity) (ballEnergyDensity_nonneg _ _)
  by_cases hκ : 29 / 20 * q.K < 1 + q.ε * w.1
  · have h₃ : smallLineFun (q.smallComponent a (q.smallPlateau * z.2)) w = 0 :=
      small_component_plateau_eq_zero a z.2 (z := v) (Or.inr hκ)
    rw [h₃, zero_pow two_ne_zero]
    exact hrhs
  rw [not_lt] at hκ
  have ho : v.1 ∈ q.overlap := q.mem_overlap.2 ⟨by linarith, by linarith⟩
  have hnear : (z.2 : Outer → ℝ) =ᶠ[𝓝 v] (q.transition z.1 : Outer → ℝ) := by
    filter_upwards [continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds ho)] with p hp
    exact sub_eq_zero.1 (hz.2.2.2 p (not_not_intro hp))
  have hsame (b : Option SmallDirection) : (q.smallComponent b z.2 : Outer → ℝ) v =
      (q.smallComponent b (q.transition z.1) : Outer → ℝ) v := by
    rcases b with - | k
    · exact hnear.self_of_nhds
    · exact (joinedLinearDerivation_congr (q.outerField k) hnear).self_of_nhds
  set s := q.smallBallSum z.1 (q.smallBallPoint w) with hs
  have hb (b : Option SmallDirection) : |(q.smallComponent b z.2 : Outer → ℝ) v| ≤ A * s := by
    rw [hsame b]
    exact hA w.1 hw (joinedLinearTorusRep w.2.1, w.2.2) (mem_sphere_zero_iff_norm.1 w.2.2.2) b z.1
  have h₄ : |smallLineFun (q.smallComponent a (q.smallPlateau * z.2)) w| ≤
      (1 + 36 * M) * A * s := by
    refine (small_abs_component_plateau_le hM a z.2 v).trans ?_
    have h₅ := mul_le_mul_of_nonneg_left (hb none) (show 0 ≤ 36 * M by positivity)
    change 36 * M * |(z.2 : Outer → ℝ) v| ≤ _ at h₅
    linarith [hb a]
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h₄ 2).trans ?_
  rw [mul_pow]
  have h₆ := mul_le_mul_of_nonneg_left (smallBallSum_sq_le (q := q) z.1 (q.smallBallPoint w))
    (sq_nonneg ((1 + 36 * M) * A))
  linarith

variable {a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ} (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)

include H

/-- The part beyond the interface of the weighted square integral of a component of the cut-off
field. The constant `A` bounds the change of representation at the points with `K ≤ κ < 1.7 K`, and
`V` is a bound of `(2 κ / ε) (J / (ε sinh ξ))²` there. -/
theorem small_integral_component_beyond_le {M A V : ℝ}
    (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M) (hV₀ : 0 ≤ V)
    (hA : ∀ x ∈ q.smallBeyond, ∀ w : Cell, ‖w.2‖ = 1 → ∀ (a : Option SmallDirection) (f : Ball),
      |(q.smallComponent a (q.transition f) : Outer → ℝ) (x, w)| ≤
        A * q.smallBallSum f (q.outerPoint (x, w)))
    (hV : ∀ x ∈ q.smallBeyond, 2 * q.kappa x / q.ε * (q.S / q.radius x) ^ 2 ≤ V)
    (i : Option UnitSphere) {z : Ball × Smooth} (hz : z ∈ q.fieldSpace) (a : Option SmallDirection) :
    ∫ w in Ioi q.right ×ˢ univ, q.smallWeight i w.2.2 *
        smallLineFun (q.smallComponent a (q.smallPlateau * z.2)) w ^ 2 ∂smallLineMeasure q.S ≤
      5 * ((1 + 36 * M) * A) ^ 2 * V * ∫ y, q.ballEnergyDensity z.1 y ∂q.ballMeasure i := by
  let g := smallLineFun (q.smallComponent a (q.smallPlateau * z.2))
  let B := 5 * ((1 + 36 * M) * A) ^ 2
  have hB : 0 ≤ B := by positivity
  have hE := ballEnergyDensity_nonneg (q := q) z.1
  have hEi : 0 ≤ ∫ y, q.ballEnergyDensity z.1 y ∂q.ballMeasure i := integral_nonneg hE
  have hg : Continuous g := continuous_smallLineFun
    (smallComponent_periodic (mul_mem q.smallPlateau_periodic hz.2.1) a)
  have hw : Continuous fun w : SmallLine => q.smallWeight i w.2.2 :=
    (q.contDiff_smallWeight i).continuous.comp
      (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))
  have hK := q.K_pos
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun w =>
    mul_nonneg (q.smallWeight_pos i _).le (sq_nonneg _))
      (hw.mul (hg.pow 2)).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg hB hV₀) hEi) ?_
  -- only the points with `κ < 1.7 K` contribute
  have h₁ : ∫⁻ w in Ioi q.right ×ˢ univ, ENNReal.ofReal (q.smallWeight i w.2.2 * g w ^ 2)
      ∂smallLineMeasure q.S ≤ ∫⁻ w in q.smallBeyond ×ˢ univ,
        ENNReal.ofReal (q.smallWeight i w.2.2 * g w ^ 2) ∂smallLineMeasure q.S := by
    have hm₁ : MeasurableSet (Ioi q.right ×ˢ (univ : Set (OuterTorus × UnitSphere))) :=
      measurableSet_Ioi.prod .univ
    have hm₂ : MeasurableSet (q.smallBeyond ×ˢ (univ : Set (OuterTorus × UnitSphere))) :=
      (measurableSet_Ico (a := q.right)).prod .univ
    rw [← lintegral_indicator hm₁, ← lintegral_indicator hm₂]
    refine lintegral_mono fun w => ?_
    by_cases hw₁ : w ∈ q.smallBeyond ×ˢ (univ : Set (OuterTorus × UnitSphere))
    · rw [indicator_of_mem hw₁]
      exact indicator_le_self _ _ _
    · refine le_of_eq_of_le ?_ zero_le
      by_cases hw₂ : w ∈ Ioi q.right ×ˢ (univ : Set (OuterTorus × UnitSphere))
      · rw [indicator_of_mem hw₂]
        have h₂ : 17 / 10 * q.K ≤ 1 + q.ε * w.1 := not_lt.1 fun h' => hw₁ ⟨mem_smallBeyond.2
          ⟨by
            have h₃ := (div_lt_iff₀ q.eps_pos).1 (show (q.K - 1) / q.ε < w.1 from hw₂.1)
            linarith, h'⟩, mem_univ _⟩
        have h₃ : g w = 0 := small_component_plateau_eq_zero a z.2
          (z := (w.1, joinedLinearTorusRep w.2.1, w.2.2)) (Or.inr (by
            change 29 / 20 * q.K < 1 + q.ε * w.1
            linarith))
        rw [h₃, zero_pow two_ne_zero, mul_zero, ENNReal.ofReal_zero]
      · exact indicator_of_notMem hw₂ _
  refine h₁.trans ?_
  have h₂ : ∫⁻ w in q.smallBeyond ×ˢ univ, ENNReal.ofReal (q.smallWeight i w.2.2 * g w ^ 2)
      ∂smallLineMeasure q.S ≤ ENNReal.ofReal B * ∫⁻ w in q.smallBeyond ×ˢ univ,
        ENNReal.ofReal (q.smallWeight i w.2.2) *
          ENNReal.ofReal (q.ballEnergyDensity z.1 (q.smallBallPoint w)) ∂smallLineMeasure q.S := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' ((measurableSet_Ico (a := q.right)).prod .univ) fun w hw₁ => ?_
    have hρ := (q.smallWeight_pos i w.2.2).le
    rw [← ENNReal.ofReal_mul hρ, ← ENNReal.ofReal_mul hB]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₃ := mul_le_mul_of_nonneg_left
      (small_component_beyond_sq_le hM hA hz a (w := w) hw₁.1) hρ
    refine h₃.trans (le_of_eq ?_)
    ring
  refine h₂.trans ?_
  have h₃ := small_lintegral_beyond_le H i hV
    (h := fun y => ENNReal.ofReal (q.ballEnergyDensity z.1 y))
    (measurable_ballEnergyDensity z.1).ennreal_ofReal fun Θ Θ' Y h =>
      congrArg ENNReal.ofReal (Finset.sum_congr rfl fun b _ => congrArg (· ^ 2)
        (joinedLinearBallPeriodic_eq_of_mk_eq (q.ballComponent_mem_periodic b hz.1) Θ Θ' Y h))
  refine (mul_le_mul_right h₃ _).trans (le_of_eq ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_ballEnergyDensity i z.1)
    (Eventually.of_forall hE), ← ENNReal.ofReal_mul hV₀, ← ENNReal.ofReal_mul hB]
  exact congrArg ENNReal.ofReal (by ring)

end JoinedParams

end NLW
