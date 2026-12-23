module

public import NLW.Acoustic.SeedTrialOpLocalOuter
public import NLW.Radial.JoinedLinearDefsWave
import NLW.Acoustic.SeedTrialOpOuterLocal
import NLW.Radial.JoinedLinearOrderNorm
import NLW.Radial.SmallProductBoundActual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniformly local bounds on the outer interval from square integrals over boxes

Section 5.1. Let the derivatives of order at most `m` of a coefficient be at almost every point at
most `Λ (a₀ + J)`, where the square integral of `J` over every unit box is at most `B ^ 2`. Then the
coefficient satisfies the uniformly local bound of order `m` with the number `5 Λ (a₀ + B)`. For `J`
the derivatives of the components of the outer function of a joined field, `B` is `5 r` with the
bound `r` of the norms `𝒳_m` with the weights of all centers.
-/

public section

open Finset hiding univ
open MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

private theorem sq_add_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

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

/-- Section 5.1: the uniformly local bound from a bound of the derivatives by a function with
bounded square integrals over the unit boxes. -/
theorem smallLocalBound_of_lintegral {S : ℝ} (hS : 2 ≤ S) {m : ℕ} {Λ a₀ B : ℝ} (hΛ : 0 ≤ Λ)
    (ha₀ : 0 ≤ a₀) (hB : 0 ≤ B) {T : Set Outer} (hT : MeasurableSet T) {J : Outer → ℝ}
    (hint : ∀ (a : ℝ) (y : Space), y ∈ sphere (0 : Space) 1 → ∫⁻ w in smallBox S a y ∩ T,
      ENNReal.ofReal (J w ^ 2) ∂(volume : Measure ℝ).prod (smallCellMeasure S) ≤ ENNReal.ofReal (B ^ 2))
    {e : Smooth} (he : ∀ᵐ w : Outer ∂(volume : Measure ℝ).prod (smallCellMeasure S),
      smallJet (joinedLinearPoint w) (joinedLinearOrderLetter S) m e ≤ Λ * (a₀ + T.indicator J w)) :
    SmallLocalBound S m (5 * (Λ * (a₀ + B))) e := by
  intro i b hib a y hy
  let G : Outer → ℝ≥0∞ := fun w => ENNReal.ofReal (J w ^ 2)
  have hae : ∀ᵐ w ∂((volume : Measure ℝ).prod (smallCellMeasure S)).restrict (smallBox S a y),
      ‖(derivationPower joinedSmoothRadial i (derivationWord (joinedSmoothLetter S) b e) :
        Outer → ℝ) w‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (2 * Λ ^ 2 * a₀ ^ 2) +
          ENNReal.ofReal (2 * Λ ^ 2) * T.indicator G w := by
    refine ae_restrict_of_ae ?_
    filter_upwards [he] with w hw
    have h₁ : |(derivationPower joinedSmoothRadial i (derivationWord (joinedSmoothLetter S) b e) :
        Outer → ℝ) w| ≤ smallJet (joinedLinearPoint w) (joinedLinearOrderLetter S) m e :=
      ((seedTrialOp_power_le S w (derivationWord (joinedSmoothLetter S) b e) 0 i).trans
        (seedTrialOp_word_le S w e (0 + i) b)).trans (smallJet_mono _ _ (by omega) _)
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
      Real.rpow_two]
    refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (h₁.trans hw) 2)).trans ?_
    by_cases hwT : w ∈ T
    · rw [indicator_of_mem hwT, indicator_of_mem hwT, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h := mul_le_mul_of_nonneg_left (sq_add_le a₀ (J w)) (sq_nonneg Λ)
      nlinarith only [h]
    · rw [indicator_of_notMem hwT, indicator_of_notMem hwT, mul_zero, add_zero, add_zero]
      exact ENNReal.ofReal_le_ofReal (by nlinarith only [sq_nonneg (Λ * a₀)])
  refine (lintegral_mono_ae hae).trans ?_
  rw [lintegral_add_left measurable_const, setLIntegral_const,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator hT,
    Measure.restrict_restrict hT, inter_comm]
  refine (add_le_add (mul_le_mul_right (box_measure_le hS a hy) _)
    (mul_le_mul_right (hint a y hy) _)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, Real.rpow_two]
  refine ENNReal.ofReal_le_ofReal ?_
  have h : 0 ≤ Λ ^ 2 * (a₀ * B) := by positivity
  have h' : 0 ≤ Λ ^ 2 * B ^ 2 := by positivity
  have h'' : 0 ≤ Λ ^ 2 * a₀ ^ 2 := by positivity
  nlinarith only [h, h', h'']

/-- Sections 5.1 and 6.1: the uniformly local bound of a coefficient on the outer interval which
vanishes outside an interval inside the outer interval and whose derivatives of order at most `m`
there are at most `Λ (a₀ + J_m)`, with the derivatives `J_m` of order at most `m` of the components
of the outer function of a joined field. -/
theorem smallLocalBound_of_seedTrialOpFieldJet {q : JoinedParams} (hq : JoinedLinearOrderRange q) {m : ℕ}
    {i₀ : Option UnitSphere} {z : q.fieldSpace} {r : ℝ}
    (hr : ∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) {a₀ Λ : ℝ} (ha₀ : 0 ≤ a₀)
    (hΛ : 0 ≤ Λ) {x₀ x₁ : ℝ} (hx₀ : q.left ≤ x₀) (hx₁ : x₁ ≤ q.right) {e : Smooth}
    (he : ∀ w : Outer, w.1 ∉ Ioo x₀ x₁ → (e : Outer → ℝ) w = 0)
    (hjet : ∀ w : Outer, w.1 ∈ Ioo x₀ x₁ → ‖w.2.2‖ = 1 →
      q.orderJet w m e ≤ Λ * (a₀ + seedTrialOpFieldJet q m (z : Ball × Smooth).2 w)) :
    SmallLocalBound q.S m (25 * (Λ * (a₀ + r))) e := by
  have hr₀ : 0 ≤ r := by
    refine le_trans ?_ (hr ⟨smallAxis 0, mem_sphere_zero_iff_norm.2 (norm_smallAxis 0)⟩)
    rw [q.fieldNorm_eq]
    exact add_nonneg (sum_nonneg fun a _ => apply_nonneg _ _)
      (sum_nonneg fun a _ => smallJet_nonneg _ _ _ _)
  have hS : 2 ≤ q.S := by linarith only [hq.four_le_S]
  have hne (x : ℝ) : ∀ᵐ w ∂(volume : Measure ℝ).prod (smallCellMeasure q.S), w.1 ≠ x :=
    Measure.quasiMeasurePreserving_fst.ae (compl_mem_ae_iff.2 (measure_singleton x))
  have h := smallLocalBound_of_lintegral hS (m := m) (B := 5 * r) hΛ ha₀ (by positivity)
    (measurableSet_Icc.prod .univ) (J := seedTrialOpFieldJet q m (z : Ball × Smooth).2)
    (fun a y hy => lintegral_box_seedTrialOpFieldJet_le hq hr a hy) (e := e) ?_
  · intro i b hib a y hy
    refine (h i b hib a y hy).trans (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) zero_le_two)
    nlinarith only [mul_nonneg hΛ ha₀, mul_nonneg hΛ hr₀]
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_smallCellMeasure q.S), hne x₀, hne x₁]
    with w hw hw₀ hw₁
  have hw' : ‖w.2.2‖ = 1 := mem_sphere_zero_iff_norm.1 hw.2
  by_cases hx : w.1 ∈ Ioo x₀ x₁
  · rw [indicator_of_mem (show w ∈ Icc q.left q.right ×ˢ (univ : Set Cell) from
      ⟨⟨hx₀.trans hx.1.le, hx.2.le.trans hx₁⟩, mem_univ _⟩)]
    exact hjet w hx hw'
  · have h₂ : q.orderJet w m e = 0 := by
      have h {U : Set ℝ} (hU : IsOpen U) (hwU : w.1 ∈ U) (hUc : ∀ t ∈ U, t ∉ Ioo x₀ x₁) :
          q.orderJet w m e = 0 :=
        (joinedLinearOrder_jet_congr hU ⟨hwU, hw'⟩ m (u' := 0) fun v hv =>
          he v (hUc v.1 hv.1)).trans (smallJet_zero _ _ _)
      rcases lt_or_gt_of_ne hw₀ with h₃ | h₃
      · exact h isOpen_Iio h₃ fun t ht h₄ => lt_asymm ht h₄.1
      · rcases lt_or_gt_of_ne hw₁ with h₄ | h₄
        · exact absurd ⟨h₃, h₄⟩ hx
        · exact h isOpen_Ioi h₄ fun t ht h₅ => lt_asymm ht h₅.2
    refine h₂.le.trans (mul_nonneg hΛ (add_nonneg ha₀ (indicator_nonneg (fun w _ => ?_) w)))
    exact seedTrialOpFieldJet_nonneg _ _ _ _

end NLW
