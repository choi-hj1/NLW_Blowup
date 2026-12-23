module

public import NLW.Radial.DirectionalLinearBallFamily
public import NLW.Radial.DirectionalLinearNorm
public import NLW.Radial.DirectionalLinearWidthNorm

import all NLW.Radial.JoinedLinearDefsKernel
import all NLW.Radial.SmallProductBallBoost
import NLW.Radial.SmallProductPeriod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The directional average on the ball in `L²`

Section 5.4 and Section 5.6. The norms are the `L²` norms with weight one over a period cell of the
torus times the hyperbolic ball of radius `r`. The derivatives are those along `D_a = ε⁻¹ Ω · ∂_Θ`
and the frame. At fixed parameters, for periodic functions and widths `0 ≤ τ ≤ s₀`, the average over
the ball of radius `r` is bounded by the function over the ball of radius `r + 2 s₀` in the norms of
all orders, uniformly in `τ`; it differs from the function by `O(τ)` with a loss of one derivative;
and for each fixed `τ > 0` all its derivatives are bounded by the function itself.
-/

public section

open Filter Finset MeasureTheory
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Param" => ℝ × Space

/-- The periods in the two torus variables of the functions on the ball. -/
@[expose] def lineBallPeriods : Set Cell := Set.range joinedLinearTorusUnit

theorem linePeriods_ball {u : Ball} : LinePeriods lineBallPeriods u ↔ u ∈ joinedLinearBallPeriodic := by
  constructor
  · exact fun h i z => h _ ⟨i, rfl⟩ z
  · rintro h - ⟨i, rfl⟩ z
    exact h i z

section Boost

/-- The average over the unit ball of parameters is bounded by the average with the density of the
regularization, of twice the width. The constant is numerical. -/
private theorem exists_lintegral_ball_le_kernel : ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : Space → ℝ≥0∞) (s : ℝ),
    Measurable h → ∫⁻ p in Metric.closedBall (0 : Space) 1, h (s • p) ≤
      ENNReal.ofReal C * ∫⁻ w : Metric.closedBall (0 : Space) 1, h ((2 * s) • (w : Space))
        ∂joinedLinearKernel := by
  set I : ℝ := ∫ w : Space, Real.smoothTransition (2 * (1 - ‖w‖ ^ 2)) with hI
  have hI₀ : 0 < I := integral_bump_pos
  have hdens (w : Space) (hw : w ∈ Metric.closedBall (0 : Space) (1 / 2)) :
      joinedLinearDensity w = I⁻¹ := by
    have h₁ := mem_closedBall_zero_iff.1 hw
    have h₂ : ‖w‖ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    rw [joinedLinearDensity, Real.smoothTransition.one_of_one_le (by linarith), one_div]
  refine ⟨8 * I, by positivity, fun h s hh => ?_⟩
  have hball : Measurable fun w : Space => h ((2 * s) • w) := hh.comp (measurable_const_smul _)
  -- the change of variables `p = 2 w`
  have h₁ : ∫⁻ p in Metric.closedBall (0 : Space) 1, h (s • p) =
      ENNReal.ofReal 8 * ∫⁻ w in Metric.closedBall (0 : Space) (1 / 2), h ((2 * s) • w) := by
    let G : Space → ℝ≥0∞ := (Metric.closedBall (0 : Space) 1).indicator fun p => h (s • p)
    have hG : Measurable G :=
      (hh.comp (measurable_const_smul s)).indicator Metric.isClosed_closedBall.measurableSet
    have h₂ : ∫⁻ w : Space, G ((2 : ℝ) • w) = ENNReal.ofReal |((2 : ℝ) ^ 3)⁻¹| * ∫⁻ p, G p := by
      rw [← lintegral_map hG (measurable_const_smul (2 : ℝ)),
        Measure.map_addHaar_smul _ (two_ne_zero (α := ℝ)), lintegral_smul_measure,
        finrank_euclideanSpace_fin]
      rfl
    have h₃ (w : Space) : G ((2 : ℝ) • w) =
        (Metric.closedBall (0 : Space) (1 / 2)).indicator (fun w => h ((2 * s) • w)) w := by
      have hmem : (2 : ℝ) • w ∈ Metric.closedBall (0 : Space) 1 ↔
          w ∈ Metric.closedBall (0 : Space) (1 / 2) := by
        rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg zero_le_two]
        constructor <;> intro h <;> linarith
      change (Metric.closedBall (0 : Space) 1).indicator (fun p => h (s • p)) ((2 : ℝ) • w) = _
      by_cases hw : w ∈ Metric.closedBall (0 : Space) (1 / 2)
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (hmem.2 hw), smul_smul, mul_comm s]
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem fun h => hw (hmem.1 h)]
    simp only [h₃] at h₂
    rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet,
      lintegral_indicator Metric.isClosed_closedBall.measurableSet] at h₂
    rw [h₂, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), show (8 : ℝ) * |((2 : ℝ) ^ 3)⁻¹| = 1 by
      rw [abs_of_pos (by norm_num)]
      norm_num, ENNReal.ofReal_one, one_mul]
  rw [h₁, lintegral_kernel (g := fun w => h ((2 * s) • w)), ENNReal.ofReal_mul (by norm_num), mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' Metric.isClosed_closedBall.measurableSet fun w hw => ?_).trans
    (setLIntegral_le_lintegral _ _)
  rw [hdens w hw, ← mul_assoc, ← ENNReal.ofReal_mul hI₀.le, mul_inv_cancel₀ hI₀.ne', ENNReal.ofReal_one,
    one_mul]

end Boost

/-- The measure with weight one on a period cell times the hyperbolic ball of radius `r`. -/
@[expose] noncomputable def lineBallMeasure (r : ℝ) : Measure Cell :=
  smallTorusMeasure.prod (hyperbolicChartVolume.restrict (hyperbolicChartClosedBall 0 r))

instance DirectionalLinearBallNorm.sFinite_chart : SFinite hyperbolicChartVolume := by
  unfold hyperbolicChartVolume
  infer_instance

private theorem chartVolume_lt_top (r : ℝ) :
    hyperbolicChartVolume (hyperbolicChartClosedBall 0 r) < (⊤ : ℝ≥0∞) := by
  have h : hyperbolicChartVolume ≤ (volume : Measure Space) := by
    rw [hyperbolicChartVolume]
    refine (withDensity_mono (g := 1) (ae_of_all _ fun x => ?_)).trans_eq withDensity_one
    rw [Pi.one_apply, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ ?_)
    rw [joinedHyperboloidTime]
    exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖x‖])
  exact (h _).trans_lt (isCompact_hyperbolicChartClosedBall 0 r).measure_lt_top

instance DirectionalLinearBallNorm.isFiniteMeasure_restrict (r : ℝ) :
    IsFiniteMeasure (hyperbolicChartVolume.restrict (hyperbolicChartClosedBall 0 r)) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact chartVolume_lt_top r⟩

instance DirectionalLinearBallNorm.isFiniteMeasure (r : ℝ) : IsFiniteMeasure (lineBallMeasure r) := by
  unfold lineBallMeasure
  infer_instance

theorem lineBallMeasure_ae_mem (r : ℝ) : ∀ᵐ y ∂lineBallMeasure r,
    y ∈ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ hyperbolicChartClosedBall 0 r := by
  have h₁ : ∀ᵐ y ∂lineBallMeasure r, y.1 ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    refine Measure.quasiMeasurePreserving_fst.ae ?_
    rw [smallTorusMeasure, Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have h₂ : ∀ᵐ y ∂lineBallMeasure r, y.2 ∈ hyperbolicChartClosedBall 0 r :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (measurableSet_hyperbolicChartClosedBall 0 _))
  filter_upwards [h₁, h₂] with y hy hy'
  exact ⟨hy, hy'⟩

theorem lineBallMeasure_isCompact (r : ℝ) : IsCompact
    ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ hyperbolicChartClosedBall 0 r : Set Cell) :=
  (isCompact_Icc.prod isCompact_Icc).prod (isCompact_hyperbolicChartClosedBall 0 r)

theorem lineBallMeasure_memLp (r : ℝ) (f : Ball) : MemLp (f : Cell → ℝ) 2 (lineBallMeasure r) :=
  joinedSmoothAlgebra_memLp (lineBallMeasure_isCompact r) (lineBallMeasure_ae_mem r) f

/-- The `L²` norm with weight one over the hyperbolic ball of radius `r`. -/
noncomputable abbrev lineBallRadiusNorm (r : ℝ) : Seminorm ℝ Ball :=
  joinedWeightedSeminorm (lineBallMeasure_memLp r)

/-- The norm of the joined fields on `{κ ≥ K}` with weight one is the norm over the ball of radius
`ξ(x_c)`. -/
theorem JoinedParams.orderBall_eq_radiusNorm (q : JoinedParams) :
    q.orderBall none = lineBallRadiusNorm q.xiCut := by
  have h : q.ballMeasure none = lineBallMeasure q.xiCut := by
    have h₁ : (fun y : Cell => ENNReal.ofReal (q.ballWeight none y.2)) = 1 :=
      funext fun _ => ENNReal.ofReal_one
    rw [JoinedParams.ballMeasure, h₁, withDensity_one]
    rfl
  refine Seminorm.ext fun f => ?_
  change joinedWeightedSeminorm (q.ballMeasure_memLp none) f = _
  rw [joinedWeightedSeminorm_apply, joinedWeightedSeminorm_apply, Lp.norm_toLp, Lp.norm_toLp, h]

/-- The norm over a ball increases with the radius. -/
theorem lineBallRadiusNorm_mono {r r' : ℝ} (h : r ≤ r') (f : Ball) :
    lineBallRadiusNorm r f ≤ lineBallRadiusNorm r' f := by
  refine lineKernel_le_of_sq _ (apply_nonneg _ _) ?_
  rw [lineKernel_ofReal_sq]
  refine lintegral_mono' (Measure.prod_mono le_rfl (Measure.restrict_mono ?_ le_rfl)) le_rfl
  exact fun x hx => le_trans hx h

private theorem lintegral_lineBallMeasure (r : ℝ) {H : Cell → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ y, H y ∂lineBallMeasure r = ∫⁻ x in hyperbolicChartClosedBall 0 r,
      ∫⁻ θ, H (θ, x) ∂smallTorusMeasure ∂hyperbolicChartVolume := by
  rw [lineBallMeasure, lintegral_prod_symm _ hH.aemeasurable]

/-- The family of the directional average on the ball has the window property, uniformly for the widths
`0 ≤ s ≤ s₀`, for all radii and all directions. The constant is numerical. -/
theorem exists_lineBallFamily_window : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (Ω : ℝ × ℝ) (r s₀ : ℝ),
    LineWidthWindow lineBallPeriods volume (lineBallFamily Ω) lineBallParameters
      (lineBallMeasure r) (lineBallMeasure (r + 2 * s₀)) s₀ C₀ := by
  obtain ⟨C, hC, hker⟩ := exists_lintegral_ball_le_kernel
  refine ⟨2 * C, by positivity, fun Ω r s₀ s hs H hH hper => ?_⟩
  have hc : Continuous fun x : (Cell × Space) × ℝ =>
      ((x.1.1.1 + (s * x.2) • Ω, joinedHyperboloidBoost (s • x.1.2) (-x.1.1.2)) : Cell) :=
    (contDiff_lineBallFamily Ω).continuous.comp ((continuous_snd.prodMk continuous_fst.snd).prodMk
      (continuous_const.prodMk continuous_fst.fst))
  have hper₁ (r t : ℝ) (Y : Space) : H ((r + 1, t), Y) = H ((r, t), Y) := by
    have h := hper _ ⟨0, rfl⟩ ((r, t), Y)
    refine Eq.trans (congrArg H (Prod.ext (Prod.ext ?_ ?_) ?_)) h
    · change r + 1 = r + 1
      rfl
    · change t = t + 0
      rw [add_zero]
    · change Y = Y + 0
      rw [add_zero]
  have hper₂ (r t : ℝ) (Y : Space) : H ((r, t + 1), Y) = H ((r, t), Y) := by
    have h := hper _ ⟨1, rfl⟩ ((r, t), Y)
    refine Eq.trans (congrArg H (Prod.ext (Prod.ext ?_ ?_) ?_)) h
    · change r = r + 0
      rw [add_zero]
    · change t + 1 = t + 1
      rfl
    · change Y = Y + 0
      rw [add_zero]
  -- the integral over the torus
  let G : Space → ℝ≥0∞ := fun Y => ∫⁻ θ, H (θ, Y) ∂smallTorusMeasure
  have hG : Measurable G := hH.lintegral_prod_left'
  have hshift (v : ℝ × ℝ) (Y : Space) : ∫⁻ θ, H (θ + v, Y) ∂smallTorusMeasure = G Y :=
    lintegral_smallTorusMeasure_add (φ := fun θ => H (θ, Y)) (hH.comp measurable_prodMk_right)
      (fun r t => hper₁ r t Y) (fun r t => hper₂ r t Y) v
  have hpoint (w : Cell) : ∫⁻ p in lineBallParameters, H (lineBallFamily Ω (p, (s, w))) =
      ∫⁻ v in Set.Icc (-1 : ℝ) 1, ∫⁻ p in Metric.closedBall (0 : Space) 1,
        H (w.1 + (s * v) • Ω, joinedHyperboloidBoost (s • p) (-w.2)) := by
    have hm : Measurable fun p : Param => H (lineBallFamily Ω (p, (s, w))) :=
      hH.comp ((contDiff_lineBallFamily Ω).continuous.comp (continuous_id.prodMk
        continuous_const)).measurable
    rw [lineBallParameters, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ hm.aemeasurable]
    rfl
  have hj : Measurable fun x : (Cell × Space) × ℝ => H (x.1.1.1 + (s * x.2) • Ω,
      joinedHyperboloidBoost (s • x.1.2) (-x.1.1.2)) := hH.comp hc.measurable
  have hj₁ : Measurable fun x : Cell × ℝ => ∫⁻ p in Metric.closedBall (0 : Space) 1,
      H (x.1.1 + (s * x.2) • Ω, joinedHyperboloidBoost (s • p) (-x.1.2)) :=
    Measurable.lintegral_prod_right' (f := fun x : (Cell × ℝ) × Space =>
      H (x.1.1.1 + (s * x.1.2) • Ω, joinedHyperboloidBoost (s • x.2) (-x.1.1.2)))
        (hj.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
          (measurable_snd.comp measurable_fst)))
  -- one value of the parameter of the torus
  have hone (v : ℝ) : ∫⁻ w, (∫⁻ p in Metric.closedBall (0 : Space) 1,
      H (w.1 + (s * v) • Ω, joinedHyperboloidBoost (s • p) (-w.2))) ∂lineBallMeasure r ≤
        ENNReal.ofReal C * ∫⁻ z, H z ∂lineBallMeasure (r + 2 * s₀) := by
    have hjv : Measurable fun x : Cell × Space =>
        H (x.1.1 + (s * v) • Ω, joinedHyperboloidBoost (s • x.2) (-x.1.2)) :=
      hj.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_lineBallMeasure r hjv.lintegral_prod_right', lintegral_lineBallMeasure _ hH]
    calc
      _ = ∫⁻ x in hyperbolicChartClosedBall 0 r, (∫⁻ p in Metric.closedBall (0 : Space) 1,
          G (joinedHyperboloidBoost (s • p) (-x))) ∂hyperbolicChartVolume := by
        refine lintegral_congr fun x => ?_
        have hjx : Measurable fun y : (ℝ × ℝ) × Space =>
            H (y.1 + (s * v) • Ω, joinedHyperboloidBoost (s • y.2) (-x)) :=
          hjv.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
        refine (lintegral_lintegral_swap hjx.aemeasurable).trans ?_
        exact lintegral_congr fun p => hshift ((s * v) • Ω) (joinedHyperboloidBoost (s • p) (-x))
      _ ≤ ∫⁻ x in hyperbolicChartClosedBall 0 r, ENNReal.ofReal C *
          ∫⁻ w : Metric.closedBall (0 : Space) 1, G (joinedHyperboloidBoost ((2 * s) • (w : Space)) (-x))
            ∂joinedLinearKernel ∂hyperbolicChartVolume := by
        refine lintegral_mono fun x => ?_
        exact hker (fun y => G (joinedHyperboloidBoost y (-x))) s (hG.comp
          (contDiff_joinedHyperboloidBoost_fixed (-x)).continuous.measurable)
      _ = ENNReal.ofReal C * ∫⁻ x in hyperbolicChartClosedBall 0 r,
          ∫⁻ w : Metric.closedBall (0 : Space) 1, G (joinedHyperboloidBoost ((2 * s) • (w : Space)) (-x))
            ∂joinedLinearKernel ∂hyperbolicChartVolume :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C * ∫⁻ x in hyperbolicChartClosedBall 0 (r + |2 * s|), G x
          ∂hyperbolicChartVolume :=
        mul_le_mul_right ((smallBallKernel_boost (2 * s)).schur r G hG) _
      _ ≤ _ := by
        have hle : r + |2 * s| ≤ r + 2 * s₀ := by
          rw [abs_of_nonneg (by linarith [hs.1])]
          linarith [hs.2]
        have hsub : hyperbolicChartClosedBall 0 (r + |2 * s|) ⊆
            hyperbolicChartClosedBall 0 (r + 2 * s₀) := fun x hx => le_trans hx hle
        exact mul_le_mul_right (lintegral_mono_set hsub) _
  simp only [hpoint]
  rw [lintegral_lintegral_swap hj₁.aemeasurable]
  refine (lintegral_mono fun v => hone v).trans (le_of_eq ?_)
  rw [setLIntegral_const, Real.volume_Icc, show (1 : ℝ) - -1 = 2 by norm_num,
    ENNReal.ofReal_mul zero_le_two]
  ring

namespace JoinedParams

variable (q : JoinedParams)

theorem ballField_mem_periodic (j : Option (Fin 3)) {u : Ball} (hu : u ∈ joinedLinearBallPeriodic) :
    q.ballField j u ∈ joinedLinearBallPeriodic := joinedLinearOrder_component_mem q (some j) hu

/-- Section 5.4: the directional average on the ball of periodic functions is bounded in the
directional norms of order `k`, uniformly for the widths `0 ≤ τ ≤ s₀`. -/
theorem exists_lineBall_jet_le (r s₀ : ℝ) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Set.Icc 0 s₀,
    ∀ u ∈ joinedLinearBallPeriodic,
      smallJet (lineBallRadiusNorm r) q.ballField k (directionalBallAverage q.Ω τ u) ≤
        C * smallJet (lineBallRadiusNorm (r + 2 * s₀)) q.ballField k u := by
  obtain ⟨κ, hκ, -, hA⟩ := exists_directionalBallAverage_eq q.Ω
  obtain ⟨C₀, hC₀, hW⟩ := exists_lineBallFamily_window
  obtain ⟨C, hC, h⟩ := exists_lineWidth_jet_le (T := lineBallPeriods) (π := volume)
    (contDiff_lineBallFamily q.Ω) isCompact_lineBallParameters (lineBallMeasure_memLp r)
    (lineBallMeasure_memLp (r + 2 * s₀)) (lineBallMeasure_isCompact r) (lineBallMeasure_ae_mem r) hC₀
    (hW q.Ω r s₀) (X := q.ballField) (fun j u hu => linePeriods_ball.2
      (q.ballField_mem_periodic j (linePeriods_ball.1 hu))) q.lineBallFamily_field k
    (n := fun x => κ x.1) (hκ.comp contDiff_fst)
  refine ⟨C, hC, fun τ hτ u hu => ?_⟩
  rw [hA τ]
  exact h τ hτ u (linePeriods_ball.2 hu)

/-- The limit `τ → 0` in Section 5.6, for the directional average on the ball: it differs from a
periodic function by `O(τ)` in the directional norm of order `k`, with a loss of one derivative, for
the widths `0 ≤ τ ≤ s₀`. -/
theorem exists_lineBall_sub_jet_le (r s₀ : ℝ) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Set.Icc 0 s₀,
    ∀ u ∈ joinedLinearBallPeriodic,
      smallJet (lineBallRadiusNorm r) q.ballField k (directionalBallAverage q.Ω τ u - u) ≤
        C * τ * smallJet (lineBallRadiusNorm (r + 2 * s₀)) q.ballField (k + 1) u := by
  obtain ⟨κ, hκ, -, hA⟩ := exists_directionalBallAverage_eq q.Ω
  obtain ⟨C₀, hC₀, hW⟩ := exists_lineBallFamily_window
  obtain ⟨C, hC, h⟩ := exists_lineWidth_sub_jet_le (T := lineBallPeriods) (π := volume)
    (contDiff_lineBallFamily q.Ω) isCompact_lineBallParameters (lineBallMeasure_memLp r)
    (lineBallMeasure_memLp (r + 2 * s₀)) (lineBallMeasure_isCompact r) (lineBallMeasure_ae_mem r) hC₀
    (hW q.Ω r s₀) (X := q.ballField) (fun j u hu => linePeriods_ball.2
      (q.ballField_mem_periodic j (linePeriods_ball.1 hu))) q.lineBallFamily_field
    q.lineBallFamily_width k (n := fun x => κ x.1) (hκ.comp contDiff_fst)
  refine ⟨C, hC, fun τ hτ u hu => ?_⟩
  have h₀ : directionalBallAverage q.Ω 0 u = u := by
    rw [directionalBallAverage_zero]
    rfl
  have h₁ := h τ hτ u (linePeriods_ball.2 hu)
  rwa [← hA τ, ← hA 0, h₀] at h₁

/-- Section 5.4, regularization, for the directional average on the ball: for a fixed width `0 < τ ≤
s₀` its directional derivatives of order at most `k` are bounded in `L²` by the function, if this is
periodic. -/
theorem exists_lineBall_smooth_le (r : ℝ) {s₀ : ℝ} (k : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 s₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ joinedLinearBallPeriodic,
      smallJet (lineBallRadiusNorm r) q.ballField k (directionalBallAverage q.Ω τ u) ≤
        C * lineBallRadiusNorm (r + 2 * s₀) u := by
  obtain ⟨κ, hκ, hκK, hA⟩ := exists_directionalBallAverage_eq q.Ω
  obtain ⟨C₀, hC₀, hW⟩ := exists_lineBallFamily_window
  have h₃ : (volume : Measure Param).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hin : ContDiff ℝ ∞ fun x : Param × Cell => ((x.1, (τ, x.2)) : Param × (ℝ × Cell)) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  obtain ⟨C, hC, h⟩ := exists_lineKernel_jet_le (T := lineBallPeriods) (π := volume)
    (lineBallMeasure_memLp r) (lineBallMeasure_memLp (r + 2 * s₀)) (lineBallMeasure_isCompact r)
    (lineBallMeasure_ae_mem r) ((contDiff_lineBallFamily q.Ω).comp hin) isCompact_lineBallParameters hC₀
    (hW q.Ω r s₀ τ ⟨hτ.1.le, hτ.2⟩) (q.lineBallFamily_lift hτ.1.ne') k (m := fun x => κ x.1)
    (hκ.comp contDiff_fst) fun p hp _ => hκK p hp
  refine ⟨C, hC, fun u hu => ?_⟩
  rw [hA τ]
  exact h u (linePeriods_ball.2 hu)

end JoinedParams

end NLW
