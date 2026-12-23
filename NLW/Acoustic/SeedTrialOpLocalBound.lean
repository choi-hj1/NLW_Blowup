module

public import NLW.Acoustic.SeedTrialOpLocalPoint
public import NLW.Acoustic.SeedTrialOpJet
public import NLW.Acoustic.BaseFamilySeedEstLocal
public import NLW.Radial.JoinedLinearDefsWave
public import NLW.Radial.JoinedLinearOrderFrame
public import NLW.Radial.SmallProductTransferWeight
import NLW.Acoustic.SeedTrialOpBallLocal
import NLW.Acoustic.SeedTrialOpLocalBall
import NLW.Acoustic.SeedTrialOpLocalWindow
import NLW.Acoustic.SeedTrialOpOuterLocal
import NLW.Radial.SmallProductTransferWindow
import NLW.Radial.JoinedLinearOrderNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniformly local bounds of coefficients from the localized norms

Lemma 5.2(i) and the proof of Lemma 6.2. Let the norms `𝒳_m` of a smooth joined field with the
weights of all centers be at most `r`, and let `J_m` be the sum of the derivatives of order at most
`m` in the centered charts of its function on the ball and of the first derivatives of this
function. If the derivatives of order at most `m` of a coefficient at every point are at most `Λ (a₀
+ J_m)`, and if the coefficient vanishes for `κ ≤ 0.91 K`, then it satisfies the uniformly local
bound of order `m` with the number `ε ^ (-c) Λ (a₀ + r)` on the ball
(`exists_ballLocalBound_of_center`). The bound on the outer interval has the conditions of
`exists_smallLocalBound_of_center`. The derivatives of the joined field enter only through square
integrals.
-/

public section

open Finset hiding univ
open MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Cell" => Angles × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- The derivatives in the chart centered at a point vanish if the function vanishes near the point. -/
theorem seedTrialOpJet_eq_zero {q : JoinedParams} {e : Ball} {b : ℝ}
    (he : ∀ y : Cell, q.ballKappa y.2 < b → (e : Cell → ℝ) y = 0) (m : ℕ) (θ : Angles) {x : Space}
    (hx : q.ballKappa x < b) : SeedTrialOpJet m (seedBoostField x (e : Cell → ℝ)) (θ, 0) 0 := by
  refine (SeedTrialOpJet.const (c := 0) (A := 0) abs_zero.le).congr ?_
  have hc : Continuous fun w : Cell => q.ballKappa (joinedHyperboloidBoost w.2 (-x)) :=
    q.continuous_ballKappa.comp
      ((contDiff_joinedHyperboloidBoost_fixed (-x)).continuous.comp continuous_snd)
  have h₀ : q.ballKappa (joinedHyperboloidBoost ((θ, 0) : Cell).2 (-x)) < b := by
    change q.ballKappa (joinedHyperboloidBoost 0 (-x)) < b
    rwa [seedLocal_boost_pole]
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h₀)] with w hw
  exact he (w.1, joinedHyperboloidBoost w.2 (-x)) hw

private theorem four_le {Ω₀ : ℝ} {k : ℕ} {q : JoinedParams} (hq : JoinedLinearOrderSmall k Ω₀ q) :
    4 ≤ q.ε⁻¹ :=
  (le_inv_comm₀ (by norm_num) q.eps_pos).2 (by
    have := hq.range.eps_le
    norm_num at this ⊢
    exact this)

private theorem sq_add_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- Sections 5.1 and 6.1: the uniformly local bound on the ball of a coefficient which vanishes for
`κ ≤ 0.91 K` and whose derivatives of order at most `m` are at every point at most `Λ (a₀ + J_m)`.
The exponent depends only on `m`. -/
theorem exists_ballLocalBound_of_center (m : ℕ) : ∃ c : ℕ, ∀ {Ω₀ : ℝ} {q : JoinedParams},
    JoinedLinearOrderSmall (m + 1) Ω₀ q → ∀ (i₀ : Option UnitSphere) (z : q.fieldSpace) {r : ℝ},
      (∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) → ∀ {a₀ Λ : ℝ}, 0 ≤ a₀ → 0 ≤ Λ →
        ∀ e : Ball, (∀ y : Cell, q.ballKappa y.2 ≤ 91 / 100 * q.K → (e : Cell → ℝ) y = 0) →
          (∀ (θ : Angles) (x : Space), SeedTrialOpJet m (seedBoostField x (e : Cell → ℝ)) (θ, 0)
            (Λ * (a₀ + smallCenterFrameJet smallCoordinates q.Ω m (z : Ball × Smooth).1 (θ, x)))) →
              JoinedLinearBallLocalBound m (q.ε⁻¹ ^ c * (Λ * (a₀ + r))) e := by
  obtain ⟨n, hn⟩ := exists_lintegral_chart_centerFrameJet_le m
  obtain ⟨C, hC₀, hC⟩ := exists_smallJet_chart_le (T := Fin 2) m 1
  set D : ℝ := C * 6 ^ m with hD
  have hD₀ : 0 ≤ D := by positivity
  let M : ℝ≥0∞ := volume (closedBall (0 : Space) 1)
  have hM : M < ⊤ := measure_closedBall_lt_top
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (2 * D ^ 2 * (M.toReal + 1))
  refine ⟨n₀ + n, fun {Ω₀ q} hq i₀ z {r} hr {a₀ Λ} ha₀ hΛ e he hjet c => ?_⟩
  set f := (z : Ball × Smooth).1 with hf
  have h4 := four_le hq
  have h1 : 1 ≤ q.ε⁻¹ := by linarith only [h4]
  have h0 : 0 ≤ q.ε⁻¹ := by linarith only [h4]
  have hK := q.K_pos
  have hr₀ : 0 ≤ r := by
    refine le_trans ?_ (hr ⟨smallAxis 0, mem_sphere_zero_iff_norm.2 (norm_smallAxis 0)⟩)
    rw [q.fieldNorm_eq]
    exact add_nonneg (sum_nonneg fun a _ => apply_nonneg _ _)
      (sum_nonneg fun a _ => smallJet_nonneg _ _ _ _)
  let T : Set Space := hyperbolicChartClosedBall 0 (q.orderXi (181 / 200))
  let H : Space → ℝ≥0∞ := fun Y => ∫⁻ Θ, ENNReal.ofReal
    (smallCenterFrameJet smallCoordinates q.Ω m f (Θ, Y) ^ 2) ∂smallTorusMeasure
  have hint := hn hq (b := 181 / 200) (by norm_num) (by norm_num) i₀ z hr c
  change ∫⁻ x in closedBall (0 : Space) 1, T.indicator H (joinedHyperboloidBoost x (-c)) ≤ _ at hint
  have hpoint (Θ : Angles) (w : Space) (hw : ‖w‖ ≤ 1) :
      smallJetSq smallCoordinates m (smallChart c e) (Θ, w) ≤
        ENNReal.ofReal (2 * (D * Λ) ^ 2 * a₀ ^ 2) + ENNReal.ofReal (2 * (D * Λ) ^ 2) *
          T.indicator (fun Y => ENNReal.ofReal
            (smallCenterFrameJet smallCoordinates q.Ω m f (Θ, Y) ^ 2)) (joinedHyperboloidBoost w (-c)) := by
    set Y := joinedHyperboloidBoost w (-c) with hY
    have hle {A : ℝ} (hA : SeedTrialOpJet m (seedBoostField Y (e : Cell → ℝ)) (Θ, 0) A) :
        smallJetSq smallCoordinates m (smallChart c e) (Θ, w) ≤ ENNReal.ofReal ((D * A) ^ 2) := by
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (smallJet_nonneg _ _ _ _) ?_ 2)
      refine (hC smallCoordinates Θ c w hw e).trans ?_
      rw [hD, mul_assoc]
      exact mul_le_mul_of_nonneg_left (smallJet_coordinates_le m (u := smallChart Y e) hA.le) hC₀
    by_cases hT : Y ∈ T
    · rw [indicator_of_mem hT, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine (hle (hjet Θ Y)).trans (ENNReal.ofReal_le_ofReal ?_)
      have h := mul_le_mul_of_nonneg_left (sq_add_le a₀
        (smallCenterFrameJet smallCoordinates q.Ω m f (Θ, Y))) (sq_nonneg (D * Λ))
      nlinarith only [h]
    · have hκ : q.ballKappa Y < 91 / 100 * q.K := by
        have h := mt (le_ballKappa_iff_mem q (by norm_num : (0 : ℝ) < 181 / 200)).1 hT
        linarith only [not_le.1 h, hK]
      refine (hle (seedTrialOpJet_eq_zero (fun y hy => he y hy.le) m Θ hκ)).trans ?_
      rw [mul_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
      exact zero_le
  have hfin : ∫⁻ y, smallJetSq smallCoordinates m (smallChart c e) y ∂smallChartMeasure 1 ≤
      ENNReal.ofReal (2 * (D * Λ) ^ 2 * a₀ ^ 2) * M +
        ENNReal.ofReal (2 * (D * Λ) ^ 2) * ENNReal.ofReal ((q.ε⁻¹ ^ n * r) ^ 2) := by
    rw [lintegral_smallChartMeasure _ (measurable_smallJetSq _ _ _)]
    have h₁ (w : Space) (hw : w ∈ closedBall (0 : Space) 1) :
        ∫⁻ Θ, smallJetSq smallCoordinates m (smallChart c e) (Θ, w) ∂smallTorusMeasure ≤
          ENNReal.ofReal (2 * (D * Λ) ^ 2 * a₀ ^ 2) + ENNReal.ofReal (2 * (D * Λ) ^ 2) *
            T.indicator H (joinedHyperboloidBoost w (-c)) := by
      refine (lintegral_mono fun Θ => hpoint Θ w (mem_closedBall_zero_iff.1 hw)).trans ?_
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine add_le_add le_rfl (mul_le_mul_right (le_of_eq ?_) _)
      by_cases hT : joinedHyperboloidBoost w (-c) ∈ T
      · simp only [indicator_of_mem hT]
        rfl
      · simp only [indicator_of_notMem hT, lintegral_zero]
    refine (setLIntegral_mono' measurableSet_closedBall h₁).trans ?_
    rw [lintegral_add_left measurable_const, setLIntegral_const,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact add_le_add le_rfl (mul_le_mul_right hint _)
  refine hfin.trans ?_
  have hM' : M = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal hM.ne).symm
  have hM₀ : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  rw [hM', ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcast : (n₀ : ℝ) ≤ q.ε⁻¹ ^ n₀ := by
    have h₁ : (n₀ : ℝ) ≤ 2 ^ n₀ := by exact_mod_cast Nat.lt_two_pow_self.le
    exact h₁.trans (pow_le_pow_left₀ zero_le_two (by linarith only [h4]) n₀)
  have hp₁ : 1 ≤ q.ε⁻¹ ^ n₀ := one_le_pow₀ h1
  have hp₂ : 1 ≤ q.ε⁻¹ ^ n := one_le_pow₀ h1
  have hs₁ : a₀ ^ 2 ≤ (q.ε⁻¹ ^ n * (a₀ + r)) ^ 2 := by
    refine pow_le_pow_left₀ ha₀ ?_ 2
    nlinarith only [mul_le_mul_of_nonneg_right hp₂ (add_nonneg ha₀ hr₀), hr₀]
  have hs₂ : (q.ε⁻¹ ^ n * r) ^ 2 ≤ (q.ε⁻¹ ^ n * (a₀ + r)) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity)) 2
    linarith only [ha₀]
  calc 2 * (D * Λ) ^ 2 * a₀ ^ 2 * M.toReal + 2 * (D * Λ) ^ 2 * (q.ε⁻¹ ^ n * r) ^ 2
      ≤ 2 * (D * Λ) ^ 2 * (q.ε⁻¹ ^ n * (a₀ + r)) ^ 2 * M.toReal +
          2 * (D * Λ) ^ 2 * (q.ε⁻¹ ^ n * (a₀ + r)) ^ 2 := by gcongr
    _ = 2 * D ^ 2 * (M.toReal + 1) * (Λ * (q.ε⁻¹ ^ n * (a₀ + r))) ^ 2 := by ring
    _ ≤ (q.ε⁻¹ ^ n₀) ^ 2 * (Λ * (q.ε⁻¹ ^ n * (a₀ + r))) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        nlinarith only [hn₀, hcast, hp₁]
    _ = (q.ε⁻¹ ^ (n₀ + n) * (Λ * (a₀ + r))) ^ 2 := by ring

/-- The measure of a unit box. -/
private theorem box_measure_le {S : ℝ} (hS : 2 ≤ S) (a : ℝ) {y : Space} (hy : y ∈ sphere (0 : Space) 1) :
    (volume : Measure ℝ).prod (smallCellMeasure S) (smallBox S a y) ≤ ENNReal.ofReal 9 := by
  have h := smallLocalBound_of_orderJet (m := 0) (e := 1) hS zero_le_one
    (fun z _ => (abs_one (α := ℝ)).le) 0 [] le_rfl a y hy
  have h₁ : ∀ z : Outer, ‖(derivationPower joinedSmoothRadial 0 (derivationWord (joinedSmoothLetter S) []
      (1 : Smooth)) : Outer → ℝ) z‖ₑ ^ (2 : ℝ) = 1 := fun z => by
    change ‖(1 : ℝ)‖ₑ ^ (2 : ℝ) = 1
    simp
  simp only [h₁, setLIntegral_const, one_mul] at h
  refine h.trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) zero_le_two, Real.rpow_two]
  norm_num

/-- Sections 5.1 and 6.1: the uniformly local bound on the outer interval of a coefficient which
vanishes outside `0.8 K < κ < 1.7 K` and whose derivatives of order at most `m` there are at most `Λ
(a₀ + J_m)`, where `J_m` is taken at the corresponding point of the ball and is absent for `κ <
0.905 K`. The exponent depends only on `m`. -/
theorem exists_smallLocalBound_of_center (m : ℕ) : ∃ c : ℕ, ∀ {Ω₀ : ℝ} {q : JoinedParams},
    JoinedLinearOrderSmall (m + 1) Ω₀ q → SmallTransferRange m q → 2 ≤ q.S →
      ∀ (i₀ : Option UnitSphere) (z : q.fieldSpace) {r : ℝ},
      (∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) → ∀ {a₀ Λ : ℝ}, 0 ≤ a₀ → 0 ≤ Λ →
        ∀ e : Smooth, (∀ w : Outer, w.1 ∉ q.clampInterval → (e : Outer → ℝ) w = 0) →
          (∀ w : Outer, w.1 ∈ q.clampInterval → ‖w.2.2‖ = 1 → q.orderJet w m e ≤ Λ * (a₀ +
            {w : Outer | w.1 ∈ Ico (q.orderPoint (181 / 200)) ((17 / 10 * q.K - 1) / q.ε)}.indicator
              (fun w => smallCenterFrameJet smallCoordinates q.Ω m (z : Ball × Smooth).1
                (q.outerPoint w)) w)) →
              SmallLocalBound q.S m (q.ε⁻¹ ^ c * (Λ * (a₀ + r))) e := by
  obtain ⟨n, hn⟩ := exists_lintegral_box_centerFrameJet_le m
  refine ⟨n + 2, fun {Ω₀ q} hq htr hS i₀ z {r} hr {a₀ Λ} ha₀ hΛ e he hjet i b hib a y hy => ?_⟩
  set f := (z : Ball × Smooth).1 with hf
  set T : Set Outer := {w | w.1 ∈ Ico (q.orderPoint (181 / 200)) ((17 / 10 * q.K - 1) / q.ε)} with hT
  have hTm : MeasurableSet T := measurable_fst measurableSet_Ico
  have h4 := four_le hq
  have h1 : 1 ≤ q.ε⁻¹ := by linarith only [h4]
  have h0 : 0 ≤ q.ε⁻¹ := by linarith only [h4]
  have hr₀ : 0 ≤ r := by
    refine le_trans ?_ (hr ⟨y, hy⟩)
    rw [q.fieldNorm_eq]
    exact add_nonneg (sum_nonneg fun a _ => apply_nonneg _ _)
      (sum_nonneg fun a _ => smallJet_nonneg _ _ _ _)
  have hint := hn hq htr (b := 181 / 200) (by norm_num) (by norm_num) i₀ z hr a hy
  let G : Outer → ℝ≥0∞ := fun w =>
    ENNReal.ofReal (smallCenterFrameJet smallCoordinates q.Ω m f (q.outerPoint w) ^ 2)
  let x₀ := (4 / 5 * q.K - 1) / q.ε
  let x₁ := (17 / 10 * q.K - 1) / q.ε
  have hne (x : ℝ) : ∀ᵐ w ∂(volume : Measure ℝ).prod (smallCellMeasure q.S), w.1 ≠ x :=
    Measure.quasiMeasurePreserving_fst.ae (compl_mem_ae_iff.2 (measure_singleton x))
  have hae : ∀ᵐ w ∂((volume : Measure ℝ).prod (smallCellMeasure q.S)).restrict (smallBox q.S a y),
      ‖(derivationPower joinedSmoothRadial i (derivationWord (joinedSmoothLetter q.S) b e) :
        Outer → ℝ) w‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (2 * Λ ^ 2 * a₀ ^ 2) +
          ENNReal.ofReal (2 * Λ ^ 2) * T.indicator G w := by
    refine ae_restrict_of_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_smallCellMeasure q.S), hne x₀, hne x₁]
      with w hw hw₀ hw₁
    have hw' : ‖w.2.2‖ = 1 := mem_sphere_zero_iff_norm.1 hw.2
    have h₁ : |(derivationPower joinedSmoothRadial i (derivationWord (joinedSmoothLetter q.S) b e) :
        Outer → ℝ) w| ≤ q.orderJet w m e :=
      ((seedTrialOp_power_le q.S w (derivationWord (joinedSmoothLetter q.S) b e) 0 i).trans
        (seedTrialOp_word_le q.S w e (0 + i) b)).trans (smallJet_mono _ _ (by omega) _)
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
      Real.rpow_two]
    refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) h₁ 2)).trans ?_
    by_cases hx : w.1 ∈ q.clampInterval
    · have h₂ := pow_le_pow_left₀ (smallJet_nonneg _ _ _ _) (hjet w hx hw') 2
      refine (ENNReal.ofReal_le_ofReal h₂).trans ?_
      by_cases hwT : w ∈ T
      · rw [indicator_of_mem hwT, indicator_of_mem hwT, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h := mul_le_mul_of_nonneg_left (sq_add_le a₀
          (smallCenterFrameJet smallCoordinates q.Ω m f (q.outerPoint w))) (sq_nonneg Λ)
        nlinarith only [h]
      · rw [indicator_of_notMem hwT, indicator_of_notMem hwT, mul_zero, add_zero, add_zero]
        exact ENNReal.ofReal_le_ofReal (by nlinarith only [sq_nonneg (Λ * a₀)])
    · have h₂ : q.orderJet w m e = 0 := by
        have h {U : Set ℝ} (hU : IsOpen U) (hwU : w.1 ∈ U) (hUc : ∀ t ∈ U, t ∉ q.clampInterval) :
            q.orderJet w m e = 0 :=
          (joinedLinearOrder_jet_congr hU ⟨hwU, hw'⟩ m (u' := 0) fun v hv =>
            he v (hUc v.1 hv.1)).trans (smallJet_zero _ _ _)
        rcases lt_or_gt_of_ne hw₀ with h₃ | h₃
        · exact h isOpen_Iio h₃ fun t ht h₄ => lt_asymm ht h₄.1
        · rcases lt_or_gt_of_ne hw₁ with h₄ | h₄
          · exact absurd ⟨h₃, h₄⟩ hx
          · exact h isOpen_Ioi h₄ fun t ht h₅ => lt_asymm ht h₅.2
      rw [h₂, zero_pow two_ne_zero, ENNReal.ofReal_zero]
      exact zero_le
  refine (lintegral_mono_ae hae).trans ?_
  have hG : Measurable G := (measurable_smallCenterFrameJet_sq smallCoordinates q.Ω m f).comp
    q.continuous_outerPoint.measurable
  rw [lintegral_add_left measurable_const, setLIntegral_const,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator hTm,
    Measure.restrict_restrict hTm, inter_comm]
  refine (add_le_add (mul_le_mul_right (box_measure_le hS a hy) _)
    (mul_le_mul_right hint _)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, Real.rpow_two]
  refine ENNReal.ofReal_le_ofReal ?_
  have hp₂ : 1 ≤ q.ε⁻¹ ^ n := one_le_pow₀ h1
  have hs₁ : a₀ ^ 2 ≤ (q.ε⁻¹ ^ n * a₀) ^ 2 :=
    pow_le_pow_left₀ ha₀ (le_mul_of_one_le_left ha₀ hp₂) 2
  calc 2 * Λ ^ 2 * a₀ ^ 2 * 9 + 2 * Λ ^ 2 * (q.ε⁻¹ ^ n * r) ^ 2
      ≤ 2 * Λ ^ 2 * (q.ε⁻¹ ^ n * a₀) ^ 2 * 9 + 2 * Λ ^ 2 * (q.ε⁻¹ ^ n * r) ^ 2 := by gcongr
    _ ≤ 5 ^ 2 * (Λ * (q.ε⁻¹ ^ n * (a₀ + r))) ^ 2 := by
        have h : 0 ≤ Λ ^ 2 * (q.ε⁻¹ ^ n) ^ 2 * (a₀ * r) := by positivity
        have h' : 0 ≤ Λ ^ 2 * (q.ε⁻¹ ^ n * r) ^ 2 := by positivity
        nlinarith only [h, h']
    _ ≤ (q.ε⁻¹ ^ 2) ^ 2 * (Λ * (q.ε⁻¹ ^ n * (a₀ + r))) ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by nlinarith only [h4]) 2) (sq_nonneg _)
    _ = (q.ε⁻¹ ^ (n + 2) * (Λ * (a₀ + r))) ^ 2 := by ring

end NLW
