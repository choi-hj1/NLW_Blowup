module

public import NLW.Acoustic.SeedTrialOpLocalPoint
public import NLW.Radial.JoinedLinearDefsSpace
public import NLW.Radial.SmallProductLocal
import NLW.Acoustic.SeedTrialOpOuterLocal
import NLW.Radial.JoinedLinearOrderAverage
import NLW.Radial.JoinedLinearOrderDirections
import NLW.Radial.JoinedLinearOrderFrame
import NLW.Radial.JoinedLinearOrderNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The localized norms of a joined field on unit boxes of the outer interval

Lemma 5.2(i). Let the norms `𝒳_m` of a smooth joined field with the weights of all centers be at
most `r`. On a unit box of the outer interval the weight centered in the box is bounded below, so
the square integral over the box of the derivatives of order at most `m` of the components of the
outer function is at most `(5 r) ^ 2`. The pointwise bound which follows from this is
`exists_seedTrialOpFieldJet_le` (`SeedTrialOpLocalSup`).
-/

public section

open Finset MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3
local notation "Frame" => Option (Option (Fin 3))

theorem continuous_seedTrialOpFieldJet (q : JoinedParams) (N : ℕ) (F : Smooth) :
    Continuous (seedTrialOpFieldJet q N F) := by
  have h (n : ℕ) (u : Smooth) : Continuous fun z : Outer => q.orderJet z n u := by
    have h₀ (u : Smooth) : Continuous fun z : Outer => joinedLinearPoint z u :=
      (joinedSmoothAlgebra_contDiff u).continuous.abs
    induction n generalizing u with
    | zero => exact h₀ u
    | succ n ih => exact (h₀ u).add (continuous_finsetSum _ fun j _ => ih _)
  exact continuous_finsetSum _ fun k _ => h N _

theorem measurable_seedTrialOpFieldJet_sq (q : JoinedParams) (N : ℕ) (F : Smooth) :
    Measurable fun z => ENNReal.ofReal (seedTrialOpFieldJet q N F z ^ 2) :=
  ((continuous_seedTrialOpFieldJet q N F).pow 2).measurable.ennreal_ofReal

/-- On a unit box the weight centered in the box is bounded below. -/
theorem lintegral_box_inter_le {q : JoinedParams} (hq : JoinedLinearOrderRange q) {G : Outer → ℝ≥0∞}
    (hG : Measurable G) (a : ℝ) (y : UnitSphere) {T : Set Outer} (hT : MeasurableSet T) :
    ∫⁻ w in smallBox q.S a (y : Space) ∩ T, G w ∂(volume : Measure ℝ).prod (smallCellMeasure q.S) ≤
      3 * ∫⁻ w in T, ENNReal.ofReal (q.outerWeight (some y) w.2) * G w
        ∂(volume : Measure ℝ).prod (smallCellMeasure q.S) := by
  have hw : Measurable fun w : Outer => q.outerWeight (some y) w.2 :=
    ((q.continuous_outerWeight (some y)).comp continuous_snd).measurable
  have hm : Measurable fun w : Outer => ENNReal.ofReal (q.outerWeight (some y) w.2) * G w :=
    hw.ennreal_ofReal.mul hG
  rw [← lintegral_const_mul _ hm]
  have hbox : MeasurableSet (smallBox q.S a (y : Space)) :=
    (measurable_fst measurableSet_Icc).inter
      ((measurable_snd.comp measurable_snd) (measurableSet_smallArcBall q.S y))
  refine le_trans ?_ (lintegral_mono_set (s := smallBox q.S a (y : Space) ∩ T) inter_subset_right)
  refine setLIntegral_mono_ae' (hbox.inter hT) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_smallCellMeasure q.S)] with w hw hwb
  have h₁ := hq.weightBound (some y) (w.2.1, (y : Space)) ⟨hw.1, y.2⟩ w.2 hw hwb.1.2
  have h₂ : q.outerWeight (some y) (w.2.1, (y : Space)) = 1 := by
    change (1 + _ * ‖(y : Space) - y‖ ^ 2)⁻¹ = 1
    rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, inv_one]
  rw [h₂] at h₁
  rw [← mul_assoc]
  refine le_mul_of_one_le_left zero_le ?_
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal h₁

private theorem lintegral_box_le {q : JoinedParams} (hq : JoinedLinearOrderRange q) {G : Outer → ℝ≥0∞}
    (hG : Measurable G) (a : ℝ) (y : UnitSphere) :
    ∫⁻ w in smallBox q.S a (y : Space) ∩ Icc q.left q.right ×ˢ univ, G w
        ∂(volume : Measure ℝ).prod (smallCellMeasure q.S) ≤
      3 * ∫⁻ w, G w ∂q.outerMeasure (some y) := by
  have hw : Measurable fun w : Outer => q.outerWeight (some y) w.2 :=
    ((q.continuous_outerWeight (some y)).comp continuous_snd).measurable
  rw [JoinedParams.outerMeasure, lintegral_joinedOuterMeasure _ _ hw hG]
  exact lintegral_box_inter_le hq hG a y (measurableSet_Icc.prod .univ)

/-- The square integral over the outer interval, with the weight of a center, of the derivatives of order at
most `m` of the components of the outer function of a joined field. -/
theorem lintegral_seedTrialOpFieldJet_le (q : JoinedParams) (m : ℕ) (i₀ i : Option UnitSphere)
    (z : q.fieldSpace) : ∫⁻ w, ENNReal.ofReal (seedTrialOpFieldJet q m (z : Ball × Smooth).2 w ^ 2)
        ∂q.outerMeasure i ≤ ENNReal.ofReal (6 * q.fieldNorm i (q.fieldJet m i₀ z) ^ 2) := by
  let n (k : Option Frame) : ℝ := smallJet (q.orderOuter i) (joinedLinearOrderLetter q.S) m
    (q.outerComponent k (z : Ball × Smooth).2)
  have hn (k : Option Frame) : 0 ≤ n k := smallJet_nonneg _ _ _ _
  have h₁ : ∑ k, n k ≤ q.fieldNorm i (q.fieldJet m i₀ z) := by
    rw [q.fieldNorm_eq]
    exact le_add_of_nonneg_left (sum_nonneg fun a _ => apply_nonneg _ _)
  have h₂ (w : Outer) : ENNReal.ofReal (seedTrialOpFieldJet q m (z : Ball × Smooth).2 w ^ 2) ≤
      6 * ∑ k, ENNReal.ofReal (q.orderJet w m (q.outerComponent k (z : Ball × Smooth).2) ^ 2) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => sq_nonneg _,
      show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Option Frame)) (fun _ => (1 : ℝ))
      fun k => q.orderJet w m (q.outerComponent k (z : Ball × Smooth).2)
    have hc : ((univ : Finset (Option Frame)).card : ℝ) = 6 := by simp
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hc] at h
    exact h
  have hm (k : Option Frame) : Measurable fun w =>
      ENNReal.ofReal (q.orderJet w m (q.outerComponent k (z : Ball × Smooth).2) ^ 2) := by
    have h (n : ℕ) (u : Smooth) : Continuous fun z : Outer => q.orderJet z n u := by
      have h₀ (u : Smooth) : Continuous fun z : Outer => joinedLinearPoint z u :=
        (joinedSmoothAlgebra_contDiff u).continuous.abs
      induction n generalizing u with
      | zero => exact h₀ u
      | succ n ih => exact (h₀ u).add (continuous_finsetSum _ fun j _ => ih _)
    exact ((h m _).pow 2).measurable.ennreal_ofReal
  refine (lintegral_mono h₂).trans ?_
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun k _ => hm k), lintegral_finsetSum _ fun k _ => hm k]
  have h₃ : ∑ k, ∫⁻ w, ENNReal.ofReal (q.orderJet w m (q.outerComponent k (z : Ball × Smooth).2) ^ 2)
      ∂q.outerMeasure i ≤ ∑ k, ENNReal.ofReal (n k ^ 2) :=
    sum_le_sum fun k _ => lintegral_orderJet_sq_le (q.outerMeasure_memLp i) q.S m _
  refine (mul_le_mul_right h₃ 6).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => sq_nonneg _,
    show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact (Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => hn k).trans
    (pow_le_pow_left₀ (sum_nonneg fun k _ => hn k) h₁ 2)

/-- Lemma 5.2(i). If the norms `𝒳_m` of a smooth joined field with the weights of all centers are at
most `r`, the square integral over a unit box in the outer interval of the derivatives of order at
most `m` of the components of the outer function is at most `(5 r) ^ 2`. -/
theorem lintegral_box_seedTrialOpFieldJet_le {q : JoinedParams} (hq : JoinedLinearOrderRange q) {m : ℕ}
    {i₀ : Option UnitSphere} {z : q.fieldSpace} {r : ℝ}
    (hr : ∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) (a : ℝ) {y : Space}
    (hy : y ∈ Metric.sphere (0 : Space) 1) :
    ∫⁻ w in smallBox q.S a y ∩ Icc q.left q.right ×ˢ univ,
      ENNReal.ofReal (seedTrialOpFieldJet q m (z : Ball × Smooth).2 w ^ 2)
        ∂(volume : Measure ℝ).prod (smallCellMeasure q.S) ≤ ENNReal.ofReal ((5 * r) ^ 2) := by
  have h₀ : 0 ≤ q.fieldNorm (some ⟨y, hy⟩) (q.fieldJet m i₀ z) := by
    rw [q.fieldNorm_eq]
    exact add_nonneg (sum_nonneg fun a _ => apply_nonneg _ _)
      (sum_nonneg fun a _ => smallJet_nonneg _ _ _ _)
  refine (lintegral_box_le hq (measurable_seedTrialOpFieldJet_sq q m _) a ⟨y, hy⟩).trans ?_
  refine (mul_le_mul_right (lintegral_seedTrialOpFieldJet_le q m i₀ (some ⟨y, hy⟩) z) 3).trans ?_
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₁ := pow_le_pow_left₀ h₀ (hr ⟨y, hy⟩) 2
  nlinarith [sq_nonneg r]

end NLW
