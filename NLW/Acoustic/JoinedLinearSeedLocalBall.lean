module

public import NLW.Acoustic.JoinedLinearShiftedVolume
public import NLW.Acoustic.JoinedLinearSeedLocalWeight
import NLW.Radial.JoinedLinearBallVolume
import NLW.Radial.BallEllipticParams
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Square integrals over a chart of the ball

Lemma 5.2(i). The integral of a periodic function over a ball of angles of radius `r ≤ 1 / 2` and
the part `κ ≥ K` of the hyperbolic ball of radius `r` about `c` is bounded by its integral in the
localized measure of the ball with center in the direction of `c`. The constant is numerical.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Cell" => Angles × Space

/-- The integral of a periodic function over a ball of angles of radius at most `1 / 2` is at most
its integral over the period cell. -/
theorem lintegral_closedBall_le_torus {g : Angles → ℝ≥0∞} (hg : Measurable g)
    (h : ∀ r s, g (r + 1, s) = g (r, s) ∧ g (r, s + 1) = g (r, s)) (θ : Angles) {r : ℝ}
    (hr : r ≤ 1 / 2) : ∫⁻ t in closedBall θ r, g t ≤ ∫⁻ t, g t ∂smallTorusMeasure := by
  let v : Angles := θ - (1 / 2, 1 / 2)
  have hinv : (volume : Measure Angles).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have h₁ : ∫⁻ t in (fun t => t + v) ⁻¹' closedBall θ r, g (t + v) = ∫⁻ t in closedBall θ r, g t :=
    (measurePreserving_add_right (volume : Measure Angles) v).setLIntegral_comp_preimage
      measurableSet_closedBall hg
  have h₂ : (fun t => t + v) ⁻¹' closedBall θ r ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    intro t ht
    have h₃ : ‖t + v - θ‖ ≤ r := mem_closedBall_iff_norm.1 ht
    have h₄ : t + v - θ = (t.1 - 1 / 2, t.2 - 1 / 2) := by
      refine Prod.ext ?_ ?_
      · change t.1 + (θ.1 - 1 / 2) - θ.1 = _
        ring
      · change t.2 + (θ.2 - 1 / 2) - θ.2 = _
        ring
    rw [h₄] at h₃
    have h₅ := abs_le.1 ((norm_fst_le (t.1 - 1 / 2, t.2 - 1 / 2)).trans h₃)
    have h₆ := abs_le.1 ((norm_snd_le (t.1 - 1 / 2, t.2 - 1 / 2)).trans h₃)
    dsimp only at h₅ h₆
    exact ⟨⟨by linarith only [h₅.1, hr], by linarith only [h₅.2, hr]⟩,
      by linarith only [h₆.1, hr], by linarith only [h₆.2, hr]⟩
  rw [← h₁, ← lintegral_smallTorusMeasure_add hg (fun r s => (h r s).1) (fun r s => (h r s).2) v,
    smallTorusMeasure, Measure.prod_restrict]
  exact lintegral_mono_set h₂

/-- The hyperbolic volume as a measure with a density. -/
private theorem sfinite_volume (A : Set Space) : SFinite (hyperbolicChartVolume.restrict A) := by
  unfold hyperbolicChartVolume
  infer_instance

/-- The integral over a ball of angles and a set of the ball is bounded by the integral over the
period cell and the set. -/
theorem lintegral_closedBall_prod_le {G : Cell → ℝ≥0∞} (hG : Measurable G)
    (hper : IsCellPeriodic fun Y Θ => G (Θ, Y)) (θ : Angles) {r : ℝ} (hr : r ≤ 1 / 2) (A : Set Space) :
    ∫⁻ t in closedBall θ r, ∫⁻ x in A, G (t, x) ∂hyperbolicChartVolume ≤
      ∫⁻ x in A, ∫⁻ t, G (t, x) ∂smallTorusMeasure ∂hyperbolicChartVolume := by
  have := sfinite_volume A
  rw [lintegral_lintegral_swap (f := fun t x => G (t, x)) hG.aemeasurable]
  exact lintegral_mono fun x => lintegral_closedBall_le_torus (hG.comp measurable_prodMk_right)
    (hper x) θ hr

namespace JoinedParams

variable (q : JoinedParams)

/-- The integral in the localized measure of the ball as an iterated integral. -/
private theorem lintegral_ballMeasure_eq (i : Option UnitSphere) {G : Cell → ℝ≥0∞}
    (hG : Measurable G) : ∫⁻ y, G y ∂q.ballMeasure i =
      ∫⁻ x in hyperbolicChartClosedBall 0 q.xiCut, ENNReal.ofReal (q.ballWeight i x) *
        ∫⁻ t, G (t, x) ∂smallTorusMeasure ∂hyperbolicChartVolume := by
  have hw : Measurable fun y : Cell => ENNReal.ofReal (q.ballWeight i y.2) :=
    ((q.measurable_ballWeight i).comp measurable_snd).ennreal_ofReal
  have := sfinite_volume (hyperbolicChartClosedBall 0 q.xiCut)
  rw [ballMeasure, lintegral_withDensity_eq_lintegral_mul _ hw hG]
  refine (lintegral_prod_symm' _ (hw.mul hG)).trans (lintegral_congr fun x => ?_)
  exact lintegral_const_mul (μ := smallTorusMeasure) (f := fun t : Angles => G (t, x))
    (ENNReal.ofReal (q.ballWeight i x)) (hG.comp measurable_prodMk_right)

/-- Lemma 5.2(i): the integral of a periodic function over the part `κ ≥ K` of a chart about `c` is
bounded by its integral in the localized measure with center in the direction of `c`.
-/
theorem lintegral_chart_ball_le (y₀ : UnitSphere) {G : Cell → ℝ≥0∞} (hG : Measurable G)
    (hper : IsCellPeriodic fun Y Θ => G (Θ, Y)) (θ : Angles) (c : Space) {r : ℝ} (hr : r ≤ 1 / 2) :
    ∫⁻ t in closedBall θ r, ∫⁻ x in hyperbolicChartClosedBall c r ∩ {x | q.K ≤ q.ballKappa x},
        G (t, x) ∂hyperbolicChartVolume ≤
      ENNReal.ofReal 3001 * ∫⁻ y, G y ∂q.ballMeasure (some (seedPole y₀ c)) := by
  set A := hyperbolicChartClosedBall c r ∩ {x | q.K ≤ q.ballKappa x} with hA
  have hmA : MeasurableSet A := (measurableSet_hyperbolicChartClosedBall _ _).inter
    (measurableSet_le measurable_const q.continuous_ballKappa.measurable)
  have hsub : A ⊆ hyperbolicChartClosedBall 0 q.xiCut := fun x hx =>
    mem_hyperbolicChartClosedBall_zero.2 (not_lt.1 fun h =>
      absurd ((q.ballKappa_lt_iff x).2 h) (not_lt.2 hx.2))
  refine (lintegral_closedBall_prod_le hG hper θ hr A).trans ?_
  rw [q.lintegral_ballMeasure_eq _ hG, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (lintegral_mono_set hsub)
  refine setLIntegral_mono' hmA fun x hx => ?_
  have hd : hyperbolicChartDist x c ≤ 1 := le_trans hx.1 (hr.trans (by norm_num))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  refine le_mul_of_one_le_left bot_le ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (q.one_le_mul_ballWeight_seedPole y₀ hd)

end JoinedParams

end NLW
