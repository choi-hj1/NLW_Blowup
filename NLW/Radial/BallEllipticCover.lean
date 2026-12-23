module

public import NLW.Radial.BallEllipticLocal

import all NLW.Acoustic.BaseFamilySeedEstLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Square integrals over the ball from square integrals over charts

Section 5.5 (the elliptic part of (5.44)). A bound between square integrals over concentric chart
balls of small radius, uniform in the center, gives the bound over concentric balls about the center
of the ball. The charts have bounded overlap, and a weight that is comparable at distance at most
one passes through the sum.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace NLW

private noncomputable def boostHomeo (c : Space) : Space ≃ₜ Space where
  toFun y := joinedHyperboloidBoost y (-c)
  invFun x := joinedHyperboloidBoost x c
  left_inv y := boost_neg_right y c
  right_inv x := joinedHyperboloidBoost_neg_inverse x c
  continuous_toFun := (contDiff_joinedHyperboloidBoost_fixed (-c)).continuous
  continuous_invFun := (contDiff_joinedHyperboloidBoost_fixed c).continuous

private theorem measurePreserving_boostHomeo (c : Space) :
    MeasurePreserving (boostHomeo c) hyperbolicChartVolume hyperbolicChartVolume := by
  refine ⟨(boostHomeo c).continuous.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (boostHomeo c).continuous.measurable hs]
  have h := hyperbolicChartVolume_boost_image (-c) ((boostHomeo c).continuous.measurable hs)
  rw [← h]
  exact congrArg _ (image_preimage_eq s (boostHomeo c).surjective)

private theorem hyperbolicChartVolume_le : hyperbolicChartVolume ≤ volume := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [hyperbolicChartVolume, withDensity_apply _ hs, ← setLIntegral_one s]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le ?_))
  rw [one_pow]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The hyperbolic volume of a chart ball is at most Lebesgue measure in the chart. -/
theorem lintegral_hyperbolicChartClosedBall_le (c : Space) (r : ℝ) (F : Space → ℝ≥0∞) :
    ∫⁻ x in hyperbolicChartClosedBall c r, F x ∂hyperbolicChartVolume ≤
      ∫⁻ y in closedBall (0 : Space) (Real.sinh r), F (joinedHyperboloidBoost y (-c)) := by
  have hpre : boostHomeo c ⁻¹' hyperbolicChartClosedBall c r =
      closedBall (0 : Space) (Real.sinh r) := by
    ext y
    change Real.arsinh ‖joinedHyperboloidBoost (joinedHyperboloidBoost y (-c)) c‖ ≤ r ↔ _
    rw [boost_neg_right, mem_closedBall_zero_iff, ← Real.sinh_le_sinh, Real.sinh_arsinh]
  rw [← (measurePreserving_boostHomeo c).setLIntegral_comp_preimage_emb
    (boostHomeo c).measurableEmbedding, hpre]
  exact lintegral_mono' (Measure.restrict_mono_measure hyperbolicChartVolume_le _) le_rfl

/-- Lebesgue measure in the chart is at most a multiple of the hyperbolic volume. -/
theorem lintegral_chart_closedBall_le (c : Space) (r : ℝ) (F : Space → ℝ≥0∞) :
    ∫⁻ y in closedBall (0 : Space) (Real.sinh r), F (joinedHyperboloidBoost y (-c)) ≤
      ENNReal.ofReal (Real.cosh r) *
        ∫⁻ x in hyperbolicChartClosedBall c r, F x ∂hyperbolicChartVolume :=
  lintegral_boost_le c r F

private theorem sum_restrict_le {t : Finset Space} {r N : ℝ} {T : Set Space}
    (hsub : ∀ c : t, hyperbolicChartClosedBall c (2 * r) ⊆ T)
    (hN : ∀ x : Space, ∑ c : t, (hyperbolicChartClosedBall (c : Space) (2 * r)).indicator
      (fun _ => (1 : ℝ)) x ≤ N) (μ : Measure Space) :
    ∑ c : t, μ.restrict (hyperbolicChartClosedBall c (2 * r)) ≤ ENNReal.ofReal N • μ.restrict T := by
  refine Measure.le_iff.mpr fun A hA => ?_
  have hS (c : t) := measurableSet_hyperbolicChartClosedBall (c : Space) (2 * r)
  have h₁ (c : t) : μ.restrict (hyperbolicChartClosedBall c (2 * r)) A =
      ∫⁻ x in A ∩ T, (hyperbolicChartClosedBall (c : Space) (2 * r)).indicator (fun _ => 1) x ∂μ := by
    rw [Measure.restrict_apply hA, lintegral_indicator_const (hS c), one_mul,
      Measure.restrict_apply (hS c)]
    congr 1
    ext x
    exact ⟨fun h => ⟨h.2, h.1, hsub c h.2⟩, fun h => ⟨h.2.1, h.1⟩⟩
  rw [sum_apply, smul_apply, smul_eq_mul, Measure.restrict_apply hA,
    ← setLIntegral_const]
  simp only [h₁]
  rw [← lintegral_finsetSum _ fun c _ => measurable_const.indicator (hS c)]
  refine lintegral_mono fun x => ?_
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (hN x))
  rw [ENNReal.ofReal_sum_of_nonneg fun c _ => indicator_nonneg (fun _ _ => zero_le_one) x]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hx : x ∈ hyperbolicChartClosedBall (c : Space) (2 * r)
  · rw [indicator_of_mem hx, indicator_of_mem hx, ENNReal.ofReal_one]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.ofReal_zero]

/-- The sum over a cover by charts of bounded overlap. The bound over chart balls of
radius `r` and `2 r` and a weight comparable at distance at most one give
the weighted bound over the balls of radius `R` and `R'`. The constant `N₀` is
absolute. -/
theorem exists_weighted_sum_over_charts : ∃ N₀ : ℝ, 0 ≤ N₀ ∧ ∀ {R R' r W K : ℝ}
    {w : Space → ℝ} {F D : Space → ℝ≥0∞}, 0 < r → r ≤ 1 / 2 → R + 2 * r < R' → 0 ≤ W →
    (∀ x x', hyperbolicChartDist x x' ≤ 1 → w x ≤ W * w x') →
    (∀ c, hyperbolicChartDist c 0 ≤ R →
      ∫⁻ x in hyperbolicChartClosedBall c r, F x ∂hyperbolicChartVolume ≤ ENNReal.ofReal K *
        ∫⁻ x in hyperbolicChartClosedBall c (2 * r), D x ∂hyperbolicChartVolume) →
    ∫⁻ x in hyperbolicChartClosedBall 0 R, ENNReal.ofReal (w x) * F x ∂hyperbolicChartVolume ≤
      ENNReal.ofReal (N₀ * W ^ 2) * (ENNReal.ofReal K *
        ∫⁻ x in hyperbolicChartClosedBall 0 R', ENNReal.ofReal (w x) * D x ∂hyperbolicChartVolume) := by
  obtain ⟨N, hN⟩ := exists_hyperbolicChart_cover
  refine ⟨max N 0, le_max_right _ _, fun {R R' r W K w F D} hr hr₁ hR hW hw hloc => ?_⟩
  obtain ⟨t, ht, -, hcov, hsub, hover⟩ := hN 0 R R' r hr (by linarith) hR
  let μ := hyperbolicChartVolume
  let T := hyperbolicChartClosedBall 0 R'
  have hsub' (c : t) : hyperbolicChartClosedBall c (2 * r) ⊆ T := fun x hx =>
    (show hyperbolicChartDist x 0 < R' from hsub c hx).le
  have hchart (c : t) :
      ∫⁻ x in hyperbolicChartClosedBall c r, ENNReal.ofReal (w x) * F x ∂μ ≤
        ENNReal.ofReal (W ^ 2) * (ENNReal.ofReal K *
          ∫⁻ x in hyperbolicChartClosedBall c (2 * r), ENNReal.ofReal (w x) * D x ∂μ) := by
    have h₁ : ∫⁻ x in hyperbolicChartClosedBall c r, ENNReal.ofReal (w x) * F x ∂μ ≤
        ENNReal.ofReal (W * w c) * ∫⁻ x in hyperbolicChartClosedBall c r, F x ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (measurableSet_hyperbolicChartClosedBall _ _) fun x hx => ?_
      have hx' : hyperbolicChartDist x c ≤ r := hx
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hw x c (by linarith))) _
    have h₂ : ENNReal.ofReal (w c) * ∫⁻ x in hyperbolicChartClosedBall c (2 * r), D x ∂μ ≤
        ENNReal.ofReal W *
          ∫⁻ x in hyperbolicChartClosedBall c (2 * r), ENNReal.ofReal (w x) * D x ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (measurableSet_hyperbolicChartClosedBall _ _) fun x hx => ?_
      have hx' : hyperbolicChartDist x c ≤ 2 * r := hx
      rw [← mul_assoc, ← ENNReal.ofReal_mul hW]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (hw c x ?_)) _
      rw [hyperbolicChartDist_comm]
      linarith
    refine h₁.trans ((mul_le_mul_right (hloc c (ht c.2)) _).trans ?_)
    rw [ENNReal.ofReal_mul hW, ENNReal.ofReal_pow hW]
    calc
      _ = ENNReal.ofReal W * (ENNReal.ofReal K * (ENNReal.ofReal (w c) *
          ∫⁻ x in hyperbolicChartClosedBall c (2 * r), D x ∂μ)) := by ring
      _ ≤ ENNReal.ofReal W * (ENNReal.ofReal K * (ENNReal.ofReal W *
          ∫⁻ x in hyperbolicChartClosedBall c (2 * r), ENNReal.ofReal (w x) * D x ∂μ)) := by gcongr
      _ = _ := by ring
  have hcover : hyperbolicChartClosedBall 0 R ⊆ ⋃ c : t, hyperbolicChartClosedBall (c : Space) r := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := hcov x hx
    exact mem_iUnion.mpr ⟨⟨c, hc⟩, (show hyperbolicChartDist x c < r from hxc).le⟩
  calc
    _ ≤ ∫⁻ x in ⋃ c : t, hyperbolicChartClosedBall (c : Space) r, ENNReal.ofReal (w x) * F x ∂μ :=
      lintegral_mono_set hcover
    _ ≤ ∑ c : t, ∫⁻ x in hyperbolicChartClosedBall (c : Space) r, ENNReal.ofReal (w x) * F x ∂μ := by
      refine (lintegral_iUnion_le _ _).trans_eq ?_
      rw [tsum_fintype]
    _ ≤ ∑ c : t, ENNReal.ofReal (W ^ 2) * (ENNReal.ofReal K *
        ∫⁻ x in hyperbolicChartClosedBall c (2 * r), ENNReal.ofReal (w x) * D x ∂μ) :=
      Finset.sum_le_sum fun c _ => hchart c
    _ = ENNReal.ofReal (W ^ 2) * (ENNReal.ofReal K *
        ∫⁻ x, ENNReal.ofReal (w x) * D x
          ∂(∑ c : t, μ.restrict (hyperbolicChartClosedBall (c : Space) (2 * r)))) := by
      rw [lintegral_finsetSum_measure, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ENNReal.ofReal (W ^ 2) * (ENNReal.ofReal K *
        ∫⁻ x, ENNReal.ofReal (w x) * D x ∂(ENNReal.ofReal N • μ.restrict T)) := by
      gcongr
      exact sum_restrict_le hsub' hover μ
    _ ≤ _ := by
      rw [lintegral_smul_measure, smul_eq_mul, ENNReal.ofReal_mul (le_max_right _ _)]
      calc
        _ = ENNReal.ofReal N * ENNReal.ofReal (W ^ 2) * (ENNReal.ofReal K *
            ∫⁻ x in T, ENNReal.ofReal (w x) * D x ∂μ) := by ring
        _ ≤ _ := by
          gcongr
          exact le_max_left _ _

end NLW
