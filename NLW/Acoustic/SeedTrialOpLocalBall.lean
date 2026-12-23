module

public import NLW.Acoustic.SeedTrialOpLocalPoint
public import NLW.Radial.JoinedLinearOrderFrame
public import NLW.Radial.JoinedLinearDefsSpace
public import NLW.Radial.SmallProductBallCoefficient
import NLW.Acoustic.SeedTrialOpLocalCollar
import NLW.Acoustic.SeedTrialOpLocalOuter
import NLW.Radial.HyperbolicWeightedRegularization
import NLW.Radial.JoinedLinearBallVolume
import NLW.Radial.JoinedLinearOrderCollar
import NLW.Radial.SmallProductBallWeight
import NLW.Radial.SmallProductBoundEnergy
import NLW.Radial.SmallProductTransferWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The localized norms of a joined field in the charts of the ball

Lemma 5.2(i). Let the norms `𝒳_m` of a smooth joined field with the weights of all centers be at
most `r`. The square integral over the unit ball of a hyperbolic chart about any point, restricted
to `κ ≥ 0.91 K`, of the derivatives of order at most `m` in the centered charts of the field on the
ball, of its derivative along the clock and of its chart gradient is at most `(ε ^ (-c) r) ^ 2`. The
part `κ ≥ K` is bounded by the norm on the ball with the weight whose center is the direction of the
center of the chart, and the collar `0.91 K ≤ κ < K` by the outer norm.
-/

public section

open Finset MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

private theorem exists_pole (q : JoinedParams) (c : Space) : ∃ y : UnitSphere,
    q.ballWeight (some y) c = 1 := by
  have h₀ : joinedBallCutoff 0 = 0 :=
    isControlledBallCutoff_joinedBallCutoff.choose_spec.toIsBallAngularCutoff.zero 0 zero_le_one
  by_cases hc : c = 0
  · refine ⟨⟨smallAxis 0, mem_sphere_zero_iff_norm.2 (norm_smallAxis 0)⟩, ?_⟩
    change hyperbolicBallRho q.ε q.N₀ joinedBallCutoff _ c = 1
    rw [hyperbolicBallRho, hc, norm_zero, Real.arsinh_zero, h₀, mul_zero, zero_mul, zero_mul, add_zero, inv_one]
  · refine ⟨⟨‖c‖⁻¹ • c, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hc)⟩, ?_⟩
    change hyperbolicBallRho q.ε q.N₀ joinedBallCutoff (‖c‖⁻¹ • c) c = 1
    rw [hyperbolicBallRho, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, inv_one]

/-- Lemma 5.2(i): the integral over the unit ball of a chart about `c` in terms of the integral in
the hyperbolic volume with the weight whose center is the direction of `c`. -/
private theorem exists_lintegral_chart_le (q : JoinedParams) (c : Space) : ∃ y : UnitSphere,
    ∀ {G : Space → ℝ≥0∞}, Measurable G →
      ∫⁻ x in closedBall (0 : Space) 1, G (joinedHyperboloidBoost x (-c)) ≤
        ENNReal.ofReal (2 * ballWeightFactor) *
          ∫⁻ Y, ENNReal.ofReal (q.ballWeight (some y) Y) * G Y ∂hyperbolicChartVolume := by
  obtain ⟨y, hy⟩ := exists_pole q c
  refine ⟨y, fun {G} hG => ?_⟩
  have hF : 0 ≤ ballWeightFactor := zero_le_one.trans one_le_ballWeightFactor
  have hb : Continuous fun x : Space => joinedHyperboloidBoost x (-c) :=
    (contDiff_joinedHyperboloidBoost_fixed (-c)).continuous
  have hb' : Continuous fun x : Space => joinedHyperboloidBoost x c :=
    (contDiff_joinedHyperboloidBoost_fixed c).continuous
  have htime : Continuous joinedHyperboloidTime := by
    unfold joinedHyperboloidTime
    fun_prop
  have hdens : Measurable fun x : Space => ENNReal.ofReal (joinedHyperboloidTime x)⁻¹ :=
    htime.measurable.inv.ennreal_ofReal
  let D : Set Space := {Y | ‖joinedHyperboloidBoost Y c‖ ≤ 1}
  have hD : MeasurableSet D := (isClosed_le hb'.norm continuous_const).measurableSet
  have h₁ : ∫⁻ x in closedBall (0 : Space) 1, G (joinedHyperboloidBoost x (-c)) ≤
      2 * ∫⁻ x in closedBall (0 : Space) 1, G (joinedHyperboloidBoost x (-c)) ∂hyperbolicChartVolume := by
    have hGb : Measurable fun x : Space => G (joinedHyperboloidBoost x (-c)) := hG.comp hb.measurable
    have hm : Measurable fun x : Space => ENNReal.ofReal (joinedHyperboloidTime x)⁻¹ *
        G (joinedHyperboloidBoost x (-c)) := hdens.mul hGb
    have h : ∫⁻ x in closedBall (0 : Space) 1, G (joinedHyperboloidBoost x (-c)) ∂hyperbolicChartVolume =
        ∫⁻ x in closedBall (0 : Space) 1, ENNReal.ofReal (joinedHyperboloidTime x)⁻¹ *
          G (joinedHyperboloidBoost x (-c)) :=
      setLIntegral_withDensity_eq_setLIntegral_mul _ hdens hGb measurableSet_closedBall
    rw [h, ← lintegral_const_mul _ hm]
    refine setLIntegral_mono' measurableSet_closedBall fun x hx => ?_
    have hx' : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
    have ht : joinedHyperboloidTime x ≤ 2 := by
      rw [joinedHyperboloidTime]
      refine Real.sqrt_le_iff.2 ⟨zero_le_two, ?_⟩
      nlinarith [norm_nonneg x]
    have ht₀ : 0 < joinedHyperboloidTime x := by
      rw [joinedHyperboloidTime]
      positivity
    change G (joinedHyperboloidBoost x (-c)) ≤ 2 * (ENNReal.ofReal (joinedHyperboloidTime x)⁻¹ *
      G (joinedHyperboloidBoost x (-c)))
    rw [← mul_assoc]
    refine le_mul_of_one_le_left zero_le ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rwa [← div_eq_mul_inv, one_le_div ht₀]
  have h₂ : ∫⁻ x in closedBall (0 : Space) 1, G (joinedHyperboloidBoost x (-c)) ∂hyperbolicChartVolume =
      ∫⁻ Y, D.indicator G Y ∂hyperbolicChartVolume := by
    have h : ∫⁻ x, D.indicator G (joinedHyperboloidBoost x (-c)) ∂hyperbolicChartVolume =
        ∫⁻ Y, D.indicator G Y ∂hyperbolicChartVolume :=
      (measurePreserving_hyperbolicChartBoost (-c)).lintegral_comp (hG.indicator hD)
    rw [← h, ← lintegral_indicator measurableSet_closedBall]
    refine lintegral_congr fun x => ?_
    have h : joinedHyperboloidBoost (joinedHyperboloidBoost x (-c)) c = x := by
      simpa only [neg_neg] using joinedHyperboloidBoost_neg_inverse x (-c)
    by_cases hx : ‖x‖ ≤ 1
    · rw [indicator_of_mem (mem_closedBall_zero_iff.2 hx), indicator_of_mem]
      change ‖joinedHyperboloidBoost (joinedHyperboloidBoost x (-c)) c‖ ≤ 1
      rwa [h]
    · rw [indicator_of_notMem fun h' => hx (mem_closedBall_zero_iff.1 h'), indicator_of_notMem]
      intro h'
      change ‖joinedHyperboloidBoost (joinedHyperboloidBoost x (-c)) c‖ ≤ 1 at h'
      rw [h] at h'
      exact hx h'
  have hρ : Measurable fun Y => ENNReal.ofReal (q.ballWeight (some y) Y) :=
    (q.continuous_ballWeight (some y)).measurable.ennreal_ofReal
  have h₃ : ∫⁻ Y, D.indicator G Y ∂hyperbolicChartVolume ≤ ENNReal.ofReal ballWeightFactor *
      ∫⁻ Y, ENNReal.ofReal (q.ballWeight (some y) Y) * G Y ∂hyperbolicChartVolume := by
    have hm : Measurable fun Y => ENNReal.ofReal (q.ballWeight (some y) Y) * G Y := hρ.mul hG
    rw [← lintegral_const_mul _ hm]
    refine lintegral_mono fun Y => ?_
    by_cases hY : Y ∈ D
    · rw [indicator_of_mem hY, ← mul_assoc, ← ENNReal.ofReal_mul hF]
      refine le_mul_of_one_le_left zero_le ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have hd : hyperbolicChartDist Y c ≤ 1 := by
        change Real.arsinh ‖joinedHyperboloidBoost Y c‖ ≤ 1
        refine (Real.arsinh_le_arsinh.2 hY).trans ?_
        have h := Real.arsinh_le_arsinh.2 (Real.self_le_sinh_iff.2 (zero_le_one (α := ℝ)))
        rwa [Real.arsinh_sinh] at h
      rw [hyperbolicChartDist_comm] at hd
      exact hy.symm.le.trans (q.ballWeight_le_mul (some y) c Y hd)
    · rw [indicator_of_notMem hY]
      exact zero_le
  refine h₁.trans ?_
  rw [h₂]
  refine (mul_le_mul_right h₃ 2).trans_eq ?_
  rw [← mul_assoc, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

/-- The ball `κ ≥ b K`. -/
theorem le_ballKappa_iff_mem (q : JoinedParams) {b : ℝ} (hb : 0 < b) {Y : Space} :
    b * q.K ≤ q.ballKappa Y ↔ Y ∈ hyperbolicChartClosedBall 0 (q.orderXi b) := by
  have hαL := mul_pos q.alpha_pos q.L_pos
  have h : radialKappa q.α q.L (radialXi q.α q.L (b * q.K)) = b * q.K :=
    radialKappa_radialXi q.alpha_pos q.L_pos (mul_pos hb q.K_pos)
  have h₁ : ‖Y‖ ≤ Real.sinh (q.orderXi b) ↔ Real.arsinh ‖Y‖ ≤ radialXi q.α q.L (b * q.K) := by
    rw [← Real.arsinh_le_arsinh, Real.arsinh_sinh, JoinedParams.orderXi]
  conv_lhs => rw [← h]
  rw [mem_hyperbolicChartClosedBall_zero, h₁, JoinedParams.ballKappa, radialKappa, radialKappa,
    div_le_div_iff_of_pos_right hαL, Real.exp_le_exp]
  constructor <;> intro h <;> linarith

/-- Lemma 5.2(i). If the norms `𝒳_m` of a smooth joined field with the weights of all centers are at
most `r`, then for every point `c` of the ball the square integral over the unit ball of the chart
about `c`, restricted to `κ ≥ b K` with `0.9 < b ≤ 1`, of the derivatives of order at most `m` in
the centered charts of the field on the ball and of its first derivatives is at most `(ε ^ (-n) r) ^
2`. The exponent depends only on `m`. -/
theorem exists_lintegral_chart_centerFrameJet_le (m : ℕ) : ∃ n : ℕ, ∀ {Ω₀ : ℝ} {q : JoinedParams},
    JoinedLinearOrderSmall (m + 1) Ω₀ q → ∀ {b : ℝ}, 9 / 10 < b → b ≤ 1 → ∀ (i₀ : Option UnitSphere)
      (z : q.fieldSpace) {r : ℝ}, (∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) →
        ∀ c : Space, ∫⁻ x in closedBall (0 : Space) 1,
          (hyperbolicChartClosedBall 0 (q.orderXi b)).indicator (fun Y => ∫⁻ Θ, ENNReal.ofReal
            (smallCenterFrameJet smallCoordinates q.Ω m (z : Ball × Smooth).1 (Θ, Y) ^ 2)
              ∂smallTorusMeasure) (joinedHyperboloidBoost x (-c)) ≤
            ENNReal.ofReal ((q.ε⁻¹ ^ n * r) ^ 2) := by
  obtain ⟨C, hC, hball⟩ := exists_smallBallEnergy_le_fieldNorm m
  obtain ⟨a, ha⟩ := exists_lintegral_collar_centerFrameJet_le m
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (2 * ballWeightFactor * (C ^ 2 + 6))
  refine ⟨n₀ + a, fun {Ω₀ q} hq {b} hb hb₁ i₀ z {r} hr c => ?_⟩
  set f := (z : Ball × Smooth).1 with hf
  set F := (z : Ball × Smooth).2 with hF
  have h4 : 4 ≤ q.ε⁻¹ := (le_inv_comm₀ (by norm_num) q.eps_pos).2 (by
    have := hq.range.eps_le
    norm_num at this ⊢
    exact this)
  have h1 : 1 ≤ q.ε⁻¹ := by linarith only [h4]
  have h0 : 0 ≤ q.ε⁻¹ := by linarith only [h4]
  obtain ⟨y, hy⟩ := exists_lintegral_chart_le q c
  have hN₀ : 0 ≤ q.fieldNorm (some y) (q.fieldJet m i₀ z) := by
    rw [q.fieldNorm_eq]
    exact add_nonneg (sum_nonneg fun a _ => apply_nonneg _ _)
      (sum_nonneg fun a _ => smallJet_nonneg _ _ _ _)
  let G : Cell → ℝ≥0∞ := fun w => ENNReal.ofReal (smallCenterFrameJet smallCoordinates q.Ω m f w ^ 2)
  have hG : Measurable G := measurable_smallCenterFrameJet_sq smallCoordinates q.Ω m f
  let H : Space → ℝ≥0∞ := fun Y => ∫⁻ Θ, G (Θ, Y) ∂smallTorusMeasure
  have hH : Measurable H := hG.lintegral_prod_left'
  have hρ : Measurable fun Y => ENNReal.ofReal (q.ballWeight (some y) Y) :=
    (q.continuous_ballWeight (some y)).measurable.ennreal_ofReal
  have hT := measurableSet_hyperbolicChartClosedBall 0 (q.orderXi b)
  have hB := measurableSet_hyperbolicChartClosedBall 0 q.xiCut
  refine (hy (hH.indicator hT)).trans ?_
  -- the part `κ ≥ K` and the collar
  have h₁ : ∫⁻ Y, ENNReal.ofReal (q.ballWeight (some y) Y) *
        (hyperbolicChartClosedBall 0 (q.orderXi b)).indicator H Y ∂hyperbolicChartVolume ≤
      ∫⁻ Y in hyperbolicChartClosedBall 0 q.xiCut, ENNReal.ofReal (q.ballWeight (some y) Y) * H Y
          ∂hyperbolicChartVolume +
        ∫⁻ Y in q.orderCollar b, ENNReal.ofReal (q.ballWeight (some y) Y) * H Y
          ∂hyperbolicChartVolume := by
    have h : (fun Y => ENNReal.ofReal (q.ballWeight (some y) Y) *
        (hyperbolicChartClosedBall 0 (q.orderXi b)).indicator H Y) =
        (hyperbolicChartClosedBall 0 (q.orderXi b)).indicator
          fun Y => ENNReal.ofReal (q.ballWeight (some y) Y) * H Y := by
      funext Y
      by_cases hY : Y ∈ hyperbolicChartClosedBall 0 (q.orderXi b)
      · rw [indicator_of_mem hY, indicator_of_mem hY]
      · rw [indicator_of_notMem hY, indicator_of_notMem hY, mul_zero]
    rw [h, lintegral_indicator hT]
    refine (lintegral_mono_set (t := hyperbolicChartClosedBall 0 q.xiCut ∪ q.orderCollar b) ?_).trans
      (lintegral_union_le _ _ _)
    rw [JoinedParams.orderCollar, union_sdiff_self]
    exact subset_union_right
  have h₂ : ∫⁻ Y in hyperbolicChartClosedBall 0 q.xiCut, ENNReal.ofReal (q.ballWeight (some y) Y) * H Y
      ∂hyperbolicChartVolume ≤ ENNReal.ofReal ((C * r) ^ 2) := by
    have h := hball q i₀ (some y) z
    rw [smallBallEnergy_eq] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg hC hN₀)
      (mul_le_mul_of_nonneg_left (hr y) hC) 2))
  have hper (k : Fin 2) (w : Cell) : G (w + joinedLinearTorusUnit k) = G w := by
    have h := smallCenterFrameJet_periodic (t := smallCoordinates) q.Ω m (g := f) z.2.1 k w.1 w.2
    have hw : w + joinedLinearTorusUnit k = (w.1 + smallCoordinates k, w.2) :=
      Prod.ext rfl (add_zero _)
    change ENNReal.ofReal (smallCenterFrameJet smallCoordinates q.Ω m f _ ^ 2) = _
    rw [hw, h]
  have h₃ : ∫⁻ Y in q.orderCollar b, ENNReal.ofReal (q.ballWeight (some y) Y) * H Y
      ∂hyperbolicChartVolume ≤ ENNReal.ofReal (6 * (q.ε⁻¹ ^ a * r) ^ 2) := by
    have hS : SFinite (hyperbolicChartVolume.restrict (q.orderCollar b)) := by
      unfold hyperbolicChartVolume
      infer_instance
    have hswap : ∫⁻ Y in q.orderCollar b, ENNReal.ofReal (q.ballWeight (some y) Y) * H Y
        ∂hyperbolicChartVolume = ∫⁻ Θ, ∫⁻ Y in q.orderCollar b,
          ENNReal.ofReal (q.ballWeight (some y) Y) * G (Θ, Y) ∂hyperbolicChartVolume ∂ballTorusMeasure := by
      change _ = ∫⁻ Θ, ∫⁻ Y in q.orderCollar b,
          ENNReal.ofReal (q.ballWeight (some y) Y) * G (Θ, Y) ∂hyperbolicChartVolume ∂smallTorusMeasure
      have hm : Measurable fun p : Cell => ENNReal.ofReal (q.ballWeight (some y) p.2) * G p :=
        (hρ.comp measurable_snd).mul hG
      rw [lintegral_lintegral_swap hm.aemeasurable]
      refine lintegral_congr fun Y => ?_
      exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    rw [hswap]
    refine (JoinedParams.lintegral_orderCollar_le (by linarith only [hb]) hb₁ hq.range hq.two_le_xiCut (some y) hG
      hper).trans ?_
    exact ha hq hb i₀ z y (hr y)
  have hr₀ : 0 ≤ r := hN₀.trans (hr y)
  have hF₀ : 0 ≤ ballWeightFactor := zero_le_one.trans one_le_ballWeightFactor
  refine (mul_le_mul_right (h₁.trans (add_le_add h₂ h₃)) _).trans ?_
  rw [← ENNReal.ofReal_add (sq_nonneg _) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₄ : 1 ≤ q.ε⁻¹ ^ a := one_le_pow₀ h1
  have h₅ : 2 * ballWeightFactor * (C ^ 2 + 6) ≤ (q.ε⁻¹ ^ n₀) ^ 2 := by
    have h : (n₀ : ℝ) ≤ q.ε⁻¹ ^ n₀ := by
      have h := one_add_mul_le_pow (a := (3 : ℝ)) (by norm_num) n₀
      have h' : (4 : ℝ) ^ n₀ ≤ q.ε⁻¹ ^ n₀ := pow_le_pow_left₀ (by norm_num) h4 n₀
      norm_num at h
      nlinarith only [h, h', Nat.cast_nonneg (α := ℝ) n₀]
    have h' : 1 ≤ q.ε⁻¹ ^ n₀ := one_le_pow₀ h1
    nlinarith only [h, h', hn₀]
  have h₆ : (C * r) ^ 2 + 6 * (q.ε⁻¹ ^ a * r) ^ 2 ≤ (C ^ 2 + 6) * (q.ε⁻¹ ^ a * r) ^ 2 := by
    have h : r ^ 2 ≤ (q.ε⁻¹ ^ a * r) ^ 2 :=
      pow_le_pow_left₀ hr₀ (le_mul_of_one_le_left hr₀ h₄) 2
    nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg C)]
  calc 2 * ballWeightFactor * ((C * r) ^ 2 + 6 * (q.ε⁻¹ ^ a * r) ^ 2)
      ≤ 2 * ballWeightFactor * ((C ^ 2 + 6) * (q.ε⁻¹ ^ a * r) ^ 2) :=
        mul_le_mul_of_nonneg_left h₆ (by positivity)
    _ = 2 * ballWeightFactor * (C ^ 2 + 6) * (q.ε⁻¹ ^ a * r) ^ 2 := by ring
    _ ≤ (q.ε⁻¹ ^ n₀) ^ 2 * (q.ε⁻¹ ^ a * r) ^ 2 := mul_le_mul_of_nonneg_right h₅ (sq_nonneg _)
    _ = (q.ε⁻¹ ^ (n₀ + a) * r) ^ 2 := by ring

end NLW
