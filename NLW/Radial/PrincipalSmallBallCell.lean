module

public import NLW.Radial.PrincipalSmallBallTorus
public import NLW.Radial.SmallProductBallEnergy

import NLW.Radial.SmallProductBallAverage
import NLW.Radial.SmallProductBallBoost
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted square integrals of averages on the ball

Lemma B.1(iv) (the averages on the ball). The measure is the product of a period cell of the torus
and of the hyperbolic volume. For a weight which is comparable on hyperbolic distances at most one,
the averages in the angles and over small hyperbolic balls of a nonnegative continuous periodic
function are bounded in the weighted square integrals over a ball, with an increase of the radius by
the width. The pairing of two functions, one of them supported in the ball, is bounded by the square
integrals. -/

public section

open MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space

/-- The product of a period cell of the torus and of the hyperbolic volume. -/
@[expose] noncomputable def smallBallCell : Measure Cell := smallTorusMeasure.prod hyperbolicChartVolume

section Integrals

/-- A continuous function which vanishes outside a hyperbolic ball is integrable. -/
theorem integrable_smallBallCell {φ : Cell → ℝ} (hφ : Continuous φ) {R : ℝ}
    (h : ∀ z : Cell, R < hyperbolicChartDist z.2 0 → φ z = 0) : Integrable φ smallBallCell := by
  have hμ : smallBallCell = ((volume : Measure (ℝ × ℝ)).prod hyperbolicChartVolume).restrict
      ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ, smallBallCell, smallTorusMeasure,
      Measure.prod_restrict]
    rfl
  have h₁ : IntegrableOn φ ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ closedBall (0 : Space) (Real.sinh R))
      ((volume : Measure (ℝ × ℝ)).prod hyperbolicChartVolume) :=
    hφ.continuousOn.integrableOn_compact
      ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _))
  rw [hμ]
  refine h₁.of_forall_sdiff_eq_zero ((measurableSet_Icc.prod measurableSet_Icc).prod
    MeasurableSet.univ) fun z hz => h z ?_
  have h₂ : ¬ ‖z.2‖ ≤ Real.sinh R := fun h₂ =>
    hz.2 ⟨hz.1.1, mem_closedBall_zero_iff.2 h₂⟩
  rw [hyperbolicChartDist_zero, ← Real.sinh_lt_sinh, Real.sinh_arsinh]
  exact not_le.1 h₂

/-- The slices at fixed angles of a function which vanishes outside a hyperbolic ball have compact
support. -/
theorem hasCompactSupport_slice {φ : Cell → ℝ} {R : ℝ}
    (h : ∀ z : Cell, R < hyperbolicChartDist z.2 0 → φ z = 0) (θ : ℝ × ℝ) :
    HasCompactSupport fun x : Space => φ (θ, x) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Space) (Real.sinh R)) fun x hx => h _ <| by
    rw [hyperbolicChartDist_zero, ← Real.sinh_lt_sinh, Real.sinh_arsinh]
    exact not_le.1 fun h₂ => hx (mem_closedBall_zero_iff.2 h₂)

/-- A square integral over a ball is monotone in the radius and in the integrand. -/
theorem smallBallSq_le_of_le {w : Space → ℝ} {R R' : ℝ} (hR : R ≤ R') {F G : (ℝ × ℝ) → Space → ℝ≥0∞}
    (h : ∀ θ x, F θ x ≤ G θ x) : smallBallSq w R F ≤ smallBallSq w R' G :=
  (lintegral_mono_set fun _ hx => le_trans hx hR).trans
    (lintegral_mono fun x => mul_le_mul_right (lintegral_mono fun θ => h θ x) _)

/-- Let `ψ`, `G`, `P` and the weight `ρ ≥ 0` be continuous, let `ψ` vanish outside the hyperbolic
ball of radius `R`, and let `|ψ| ≤ β |G|`. If the weighted square integrals of `G` and `P` over this
ball are at most `X`, then the weighted integral of `|ψ| |P|` is at most `β X`. -/
theorem integral_abs_mul_le {ρ : Space → ℝ} (hρ : Continuous ρ) (hρ₀ : ∀ x, 0 ≤ ρ x)
    {ψ G P : Cell → ℝ} (hψ : Continuous ψ) (hG : Continuous G) (hP : Continuous P) {R β X : ℝ}
    (hs : ∀ z : Cell, R < hyperbolicChartDist z.2 0 → ψ z = 0) (hβ : 0 ≤ β)
    (h : ∀ z, |ψ z| ≤ β * |G z|) (hX : 0 ≤ X)
    (h₁ : smallBallSq ρ R (fun θ x => ENNReal.ofReal (G (θ, x) ^ 2)) ≤ ENNReal.ofReal X)
    (h₂ : smallBallSq ρ R (fun θ x => ENNReal.ofReal (P (θ, x) ^ 2)) ≤ ENNReal.ofReal X) :
    ∫ z, |ψ z| * (ρ z.2 * |P z|) ∂smallBallCell ≤ β * X := by
  have hρc : Continuous fun z : Cell => ρ z.2 := hρ.comp continuous_snd
  have hc : Continuous fun z : Cell => |ψ z| * (ρ z.2 * |P z|) := hψ.abs.mul (hρc.mul hP.abs)
  have hBm := measurableSet_hyperbolicChartClosedBall (0 : Space) R
  have hF {F : Cell → ℝ} (hF : Continuous F) : Measurable fun z : Cell => ENNReal.ofReal (F z ^ 2) :=
    (hF.pow 2).measurable.ennreal_ofReal
  have hFm {F : Cell → ℝ} (hF' : Continuous F) : Measurable fun x : Space =>
      ∫⁻ θ, ENNReal.ofReal (F (θ, x) ^ 2) ∂smallTorusMeasure := (hF hF').lintegral_prod_left'
  have hpoint (x : Space) : ∫⁻ θ, ENNReal.ofReal (|ψ (θ, x)| * (ρ x * |P (θ, x)|)) ∂smallTorusMeasure ≤
      (hyperbolicChartClosedBall (0 : Space) R).indicator (fun x => ENNReal.ofReal (β / 2) *
        (ENNReal.ofReal (ρ x) * (∫⁻ θ, ENNReal.ofReal (G (θ, x) ^ 2) ∂smallTorusMeasure) +
          ENNReal.ofReal (ρ x) * ∫⁻ θ, ENNReal.ofReal (P (θ, x) ^ 2) ∂smallTorusMeasure)) x := by
    by_cases hx : x ∈ hyperbolicChartClosedBall (0 : Space) R
    · have hGx : Measurable fun θ : ℝ × ℝ => ENNReal.ofReal (G (θ, x) ^ 2) :=
        (hF hG).comp measurable_prodMk_right
      rw [indicator_of_mem hx, ← mul_add, ← lintegral_add_left hGx,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun θ => ?_
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul (hρ₀ x),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h₃ : |G (θ, x)| * |P (θ, x)| ≤ (G (θ, x) ^ 2 + P (θ, x) ^ 2) / 2 := by
        have := sq_nonneg (|G (θ, x)| - |P (θ, x)|)
        rw [← sq_abs (G (θ, x)), ← sq_abs (P (θ, x))]
        linarith only [this, sub_sq |G (θ, x)| |P (θ, x)|]
      calc
        _ ≤ β * |G (θ, x)| * (ρ x * |P (θ, x)|) :=
          mul_le_mul_of_nonneg_right (h _) (mul_nonneg (hρ₀ x) (abs_nonneg _))
        _ = β * ρ x * (|G (θ, x)| * |P (θ, x)|) := by ring
        _ ≤ β * ρ x * ((G (θ, x) ^ 2 + P (θ, x) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left h₃ (mul_nonneg hβ (hρ₀ x))
        _ = _ := by ring
    · rw [indicator_of_notMem hx]
      refine le_of_eq (Eq.trans (lintegral_congr fun θ => ?_) lintegral_zero)
      rw [hs (θ, x) (not_le.1 hx), abs_zero, zero_mul, ENNReal.ofReal_zero]
  have hw : Measurable fun x => ENNReal.ofReal (ρ x) := hρ.measurable.ennreal_ofReal
  have hwG : Measurable fun x => ENNReal.ofReal (ρ x) *
      ∫⁻ θ, ENNReal.ofReal (G (θ, x) ^ 2) ∂smallTorusMeasure := hw.mul (hFm hG)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z =>
    mul_nonneg (abs_nonneg _) (mul_nonneg (hρ₀ _) (abs_nonneg _))) hc.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc
    ∫⁻ z, ENNReal.ofReal (|ψ z| * (ρ z.2 * |P z|)) ∂smallBallCell =
        ∫⁻ x, ∫⁻ θ, ENNReal.ofReal (|ψ (θ, x)| * (ρ x * |P (θ, x)|)) ∂smallTorusMeasure
          ∂hyperbolicChartVolume := lintegral_prod_symm _ hc.measurable.ennreal_ofReal.aemeasurable
    _ ≤ _ := lintegral_mono hpoint
    _ = ENNReal.ofReal (β / 2) * (smallBallSq ρ R (fun θ x => ENNReal.ofReal (G (θ, x) ^ 2)) +
        smallBallSq ρ R (fun θ x => ENNReal.ofReal (P (θ, x) ^ 2))) := by
      rw [lintegral_indicator hBm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left hwG]
      rfl
    _ ≤ ENNReal.ofReal (β / 2) * (ENNReal.ofReal X + ENNReal.ofReal X) := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_add hX hX, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end Integrals

/-- A continuous nonnegative function on the ball of period one in both angles. -/
structure SmallMajorant (G : Cell → ℝ) : Prop where
  continuous : Continuous G
  nonneg : ∀ z, 0 ≤ G z
  periodic : ∀ (i : Fin 2) (z : Cell), G (z + (smallCoordinates i, 0)) = G z

/-- The average in the angle `i` of a function on the ball. -/
@[expose] noncomputable def smallCellAngle (i : Fin 2) (σ : ℝ) (G : Cell → ℝ) (z : Cell) : ℝ :=
  smallAngleMean i σ (fun θ => G (θ, z.2)) z.1

/-- The average over small hyperbolic balls of a function on the ball. -/
@[expose] noncomputable def smallCellBoost (σ : ℝ) (G : Cell → ℝ) (z : Cell) : ℝ :=
  smallBoostMean σ (fun x => G (z.1, x)) z.2

namespace SmallMajorant

variable {G : Cell → ℝ} (hG : SmallMajorant G)

include hG

theorem angle (i : Fin 2) (σ : ℝ) : SmallMajorant (smallCellAngle i σ G) where
  continuous := by
    refine continuous_compact_integral (F := fun (z : Cell) (k : Icc (-1 : ℝ) 1) =>
      G (z.1 + (σ * (k : ℝ)) • smallCoordinates i, z.2)) (hG.continuous.comp ?_)
    exact (continuous_fst.fst.add ((continuous_const.mul (continuous_subtypeVal.comp
      continuous_snd)).smul continuous_const)).prodMk continuous_fst.snd
  nonneg z := integral_nonneg fun _ => hG.nonneg _
  periodic j z := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    have h := hG.periodic j (z.1 + (σ * (k : ℝ)) • smallCoordinates i, z.2)
    have h₁ : ((z + (smallCoordinates j, 0)).1 + (σ * (k : ℝ)) • smallCoordinates i,
        (z + (smallCoordinates j, 0)).2) = (z.1 + (σ * (k : ℝ)) • smallCoordinates i, z.2) +
          (smallCoordinates j, (0 : Space)) := Prod.ext (add_right_comm _ _ _) rfl
    exact (congrArg G h₁).trans h

theorem boost (σ : ℝ) : SmallMajorant (smallCellBoost σ G) where
  continuous := by
    have h₂ : Continuous fun p : Cell × closedBall (0 : Space) 1 => σ • (p.2 : Space) :=
      (continuous_subtypeVal.comp continuous_snd).const_smul σ
    have h₃ : Continuous fun p : Cell × closedBall (0 : Space) 1 =>
        joinedHyperboloidBoost (σ • (p.2 : Space)) (-p.1.2) :=
      contDiff_joinedHyperboloidBoost_pair.continuous.comp (h₂.prodMk continuous_fst.snd.neg)
    exact continuous_compact_integral (F := fun (z : Cell) (w : closedBall (0 : Space) 1) =>
      G (z.1, joinedHyperboloidBoost (σ • (w : Space)) (-z.2)))
        (hG.continuous.comp (continuous_fst.fst.prodMk h₃))
  nonneg z := integral_nonneg fun _ => hG.nonneg _
  periodic j z := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    have h := hG.periodic j (z.1, joinedHyperboloidBoost (σ • (w : Space)) (-z.2))
    have h₁ : ((z + (smallCoordinates j, 0)).1, joinedHyperboloidBoost (σ • (w : Space))
        (-(z + (smallCoordinates j, 0)).2)) = (z.1, joinedHyperboloidBoost (σ • (w : Space)) (-z.2)) +
          (smallCoordinates j, (0 : Space)) := by
      refine Prod.ext rfl ?_
      change joinedHyperboloidBoost (σ • (w : Space)) (-(z.2 + 0)) =
        joinedHyperboloidBoost (σ • (w : Space)) (-z.2) + 0
      rw [add_zero, add_zero]
    exact (congrArg G h₁).trans h

variable {w : Space → ℝ} (hw : Continuous w) (hw₀ : ∀ x, 0 ≤ w x) {W : ℝ} (hW₀ : 0 ≤ W)
  (hW : ∀ x x', hyperbolicChartDist x x' ≤ 1 → w x ≤ W * w x')

include hw hw₀ hW₀ hW

theorem angle_sq_le (i : Fin 2) (σ R : ℝ) :
    smallBallSq w R (fun θ x => ENNReal.ofReal (smallCellAngle i σ G (θ, x) ^ 2)) ≤
      ENNReal.ofReal W * smallBallSq w R (fun θ x => ENNReal.ofReal (G (θ, x) ^ 2)) := by
  have h := smallBallSq_average_le (smallBallKernel_torus (smallCoordinates i) σ) zero_le_one hw hW
    le_rfl hW₀ (C := 1) (hG.angle i σ).nonneg hG.continuous hw₀ hG.periodic (fun z => by
      rw [one_mul]
      refine le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun k => ?_))
      dsimp only
      rw [seedLocal_boost_pole]) R
  rwa [one_pow, one_mul, add_zero] at h

theorem boost_sq_le {σ : ℝ} (hσ : |σ| ≤ 1) (R : ℝ) :
    smallBallSq w R (fun θ x => ENNReal.ofReal (smallCellBoost σ G (θ, x) ^ 2)) ≤
      ENNReal.ofReal W * smallBallSq w (R + |σ|) (fun θ x => ENNReal.ofReal (G (θ, x) ^ 2)) := by
  have h := smallBallSq_average_le (smallBallKernel_boost σ) hσ hw hW
    le_rfl hW₀ (C := 1) (hG.boost σ).nonneg hG.continuous hw₀ hG.periodic (fun z => by
      rw [one_mul]
      refine le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun k => ?_))
      dsimp only
      rw [add_zero]) R
  rwa [one_pow, one_mul] at h

end SmallMajorant

end NLW
