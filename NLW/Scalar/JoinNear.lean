module

public import NLW.Scalar.JoinLogLipschitz
public import NLW.Scalar.JoinedSchedule
public import NLW.Scalar.BackwardCommutators

import NLW.Scalar.JoinOrderGain
import NLW.Scalar.FieldIntegrability
import NLW.Scalar.NonproductSource
import NLW.Scalar.SliceMeasurable

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparable-frequency joining commutators

The logarithmic difference gives an absolute first Fourier moment bound for each spatial coefficient
in the joining commutator, for the proof of Lemma 9.7.
-/

public section

namespace NLW

open MeasureTheory Filter Set
open scoped ENNReal

variable {h δ a γ s : ℝ} {A t K : ℕ → ℝ}

local notation "Scale[" h "," δ "]" => sourceScheduleScale h δ
local notation "Log[" h "," δ "," a "]" => Real.log (Scale[h, δ] a)⁻¹
local notation "lam" => japaneseBracket
local notation "Level[" γ "," δ "," A "," t "]" => smoothLevelLimit γ (δ / 32) A t
local notation "Start[" A "]" => (fun i ↦ A i - Real.sqrt (A i))
local notation "Weight[" h "," δ "," γ "," A "," t "," K "," hB "," s "]" =>
  sourcePlusWeight (sourceActiveLevels Start[A] hB) K (smoothStageIncrement A t δ)
    (fun a ↦ γ * a) Scale[h, δ] (s : ℝ)⁻¹

private theorem join_inv_scale_ge_two (hh : 0 < h) (hL : 1 ≤ Log[h, δ, a]) :
    2 ≤ (Scale[h, δ] a)⁻¹ := by
  have hpos : 0 < Scale[h, δ] a := mul_pos hh (Real.exp_pos _)
  rw [← Real.exp_log (inv_pos.mpr hpos)]
  linarith only [Real.add_one_le_exp Log[h, δ, a], hL]

/-- The enlarged transition lies above the source projection and has
bounded fourth-order output weight. The temporal multiplier is comparable
to the spatial bracket throughout this band. -/
theorem join_enlarged_transition_weight_bounds (hh : 0 < h) (hL : 1 ≤ Log[h, δ, a])
    {ξ : Space} (hlo : (Scale[h, δ] a ^ 4)⁻¹ / 2 ≤ lam ξ)
    (hhi : lam ξ ≤ 2 * (Scale[h, δ] a ^ 5)⁻¹) :
    (Scale[h, δ] a)⁻¹ ^ (3 : ℕ) ≤ lam ξ ∧ (a, ξ) ∈ sourceHighSet Scale[h, δ] ∧
      lam ξ + (Scale[h, δ] a)⁻¹ ≤ 2 * lam ξ ∧ d4 (Scale[h, δ] a) (lam ξ) ≤ 17 := by
  have hp : 0 < Scale[h, δ] a := mul_pos hh (Real.exp_pos _)
  have htwo := join_inv_scale_ge_two hh hL
  have hone : 1 ≤ (Scale[h, δ] a)⁻¹ := by linarith only [htwo]
  have h3 : (Scale[h, δ] a)⁻¹ ^ (3 : ℕ) ≤ lam ξ := by
    refine le_trans ?_ hlo
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), ← inv_pow, pow_succ _ 3]
    exact mul_le_mul_of_nonneg_left htwo (by positivity)
  have h1 : (Scale[h, δ] a)⁻¹ ≤ lam ξ := by
    simpa only [pow_one] using (pow_le_pow_right₀ hone (show 1 ≤ 3 by decide)).trans h3
  refine ⟨h3, ?_, by linarith only [h1], ?_⟩
  · change (Scale[h, δ] a ^ 2)⁻¹ ≤ lam ξ
    rw [← inv_pow]
    exact (pow_le_pow_right₀ hone (by decide)).trans h3
  · have ht := mul_le_mul_of_nonneg_left hhi (pow_nonneg hp.le 5)
    rw [mul_left_comm, mul_inv_cancel₀ (pow_ne_zero 5 hp.ne'), mul_one] at ht
    unfold d4
    have hd := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hp.le _) (japaneseBracket_pos ξ).le)
      ht 4
    norm_num at hd ⊢
    linarith only [hd]

/-- The localized temporal weight with threshold factor `s` equals
the full exponential throughout the enlarged transition. -/
theorem sourcePlusWeight_smooth_eq_exp_on_join_enlarged_transition
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hB : Tendsto Start[A] atTop atTop)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hs : 0 < s)
    (hdelay : ∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ Start[A] i)
    {ξ : Space} (ha : 0 ≤ a) (hL : 1 ≤ Log[h, δ, a]) (hsH : s ≤ (Scale[h, δ] a)⁻¹)
    (hlo : (Scale[h, δ] a ^ 4)⁻¹ / 2 ≤ lam ξ)
    (hhi : lam ξ ≤ 2 * (Scale[h, δ] a ^ 5)⁻¹) :
    Weight[h, δ, γ, A, t, K, hB, s] (a, ξ) = Real.exp (Level[γ, δ, A, t] a) := by
  have hp : 0 < Scale[h, δ] a := mul_pos hh (Real.exp_pos _)
  have hi : 1 ≤ (Scale[h, δ] a)⁻¹ := by linarith only [join_inv_scale_ge_two hh hL]
  have hH₁ := (one_le_inv₀ hp).mp hi
  have hlow := (join_enlarged_transition_weight_bounds hh hL hlo hhi).1
  rw [← sourceFullExponent_eq_smoothLevelLimit ht hB]
  apply thresholdWeightPlus_eq_exp_of_all_le
  intro i hi'
  have hK : K i ≤ (Scale[h, δ] a)⁻¹ := by
    simpa only [inv_one, one_mul] using source_threshold_le_inv_of_le_log_rpow (C := 1)
      le_rfl hp hH₁ ((smooth_schedule_active_bounds ht hA hB hh hh₁ hδ ha hdelay i hi').2.2.2)
  rw [inv_inv]
  calc
    s * K i ≤ s * (Scale[h, δ] a)⁻¹ := mul_le_mul_of_nonneg_left hK hs.le
    _ ≤ (Scale[h, δ] a)⁻¹ ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hsH (inv_nonneg.mpr hp.le)
    _ = Scale[h, δ] a * (Scale[h, δ] a)⁻¹ ^ (3 : ℕ) := by field_simp
    _ ≤ Scale[h, δ] a * lam ξ := mul_le_mul_of_nonneg_left hlow hp.le

/-- The comparable-frequency part of the shift symbol for the commutator
of a spatial term with the join. The derivative acts at the input frequency. -/
@[expose] noncomputable def joinNearShift (h δ a : ℝ) (p : Space → ℂ)
    (ξ η : Space) : ℂ :=
  if lam η / 2 ≤ lam ξ ∧ lam ξ ≤ 2 * lam η then
    p η * (↑(joinSymbol h δ (a, η) - joinSymbol h δ (a, ξ)) : ℂ)
  else 0

private theorem measurable_joinNearShift {p : Space → ℂ} (hp : Measurable p) :
    Measurable (Function.uncurry (joinNearShift h δ a p)) := by
  have hb : Measurable (japaneseBracket : Space → ℝ) :=
    lipschitzWith_japaneseBracket.continuous.measurable
  have hj : Measurable (fun ξ : Space ↦ joinSymbol h δ (a, ξ)) := by
    unfold joinSymbol
    exact contDiff_joinCutoff.continuous.measurable.comp
      (((Real.measurable_log.comp hb).div_const Log[h, δ, a]).sub_const 4)
  exact Measurable.ite
    ((measurableSet_le ((hb.comp measurable_snd).div_const 2) (hb.comp measurable_fst)).inter
      (measurableSet_le (hb.comp measurable_fst) ((hb.comp measurable_snd).const_mul 2)))
    ((hp.comp measurable_snd).mul (Complex.continuous_ofReal.measurable.comp
      ((hj.comp measurable_snd).sub (hj.comp measurable_fst)))) measurable_const

local notation "degree[" j "]" => (Bool.rec (motive := fun _ ↦ ℕ) 2 1 j)
local notation "input[" h "," δ "," a "," j "," η "]" => (Bool.rec (motive := fun _ ↦ ℝ) 1 (lam η + (Scale[h, δ] a)⁻¹)⁻¹ j)

/-- Weighted kernel ratios for both spatial brackets. The Boolean selects
the first-order term on the time derivative or the second-order term on
the field. The time weight changes the logarithmic gain to power -3/4. -/
theorem exists_joinNearShift_weighted_ratios :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h δ a : ℝ}, 0 < h → 1 ≤ Log[h, δ, a] →
      ∀ (j : Bool) {p : Space → ℂ} {ξ η : Space}, ‖p η‖ ≤ lam η ^ degree[j] →
      sourceTimeWeight Scale[h, δ] a * (lam ξ)⁻¹ * d4 (Scale[h, δ] a) (lam ξ) *
          ‖joinNearShift h δ a p ξ η‖ ≤
        (C * Log[h, δ, a] ^ (-(3 / 4) : ℝ) * ‖ξ - η‖) * input[h, δ, a, j, η] := by
  obtain ⟨M, hM, hdiff⟩ := exists_joinSymbol_log_lipschitz_of_bracket_le
  refine ⟨68 * M, by positivity, fun {h δ a} hh hL j {p ξ η} hp ↦ ?_⟩
  have hL₀ : 0 < Log[h, δ, a] := zero_lt_one.trans_le hL
  have hx := japaneseBracket_pos ξ
  have hy := japaneseBracket_pos η
  have hH : 0 < Scale[h, δ] a := mul_pos hh (Real.exp_pos _)
  have hμ₀ : 0 < lam η + (Scale[h, δ] a)⁻¹ := add_pos hy (inv_pos.mpr hH)
  have hin₀ : 0 ≤ input[h, δ, a, j, η] := by
    cases j
    · exact zero_le_one
    · exact inv_nonneg.mpr hμ₀.le
  by_cases hnear : lam η / 2 ≤ lam ξ ∧ lam ξ ≤ 2 * lam η
  · rw [joinNearShift, ite_eq_left hnear]
    by_cases hne : joinSymbol h δ (a, ξ) = joinSymbol h δ (a, η)
    · rw [hne, sub_self, Complex.ofReal_zero, mul_zero, norm_zero, mul_zero]
      positivity
    obtain ⟨hxband, hyband⟩ :=
      bracket_mem_enlarged_transition_of_joinSymbol_ne hh hL₀ hnear.1 hnear.2 hne
    have hd := (join_enlarged_transition_weight_bounds hh hL hxband.1.le hxband.2.le).2.2.2
    have hμ := (join_enlarged_transition_weight_bounds hh hL hyband.1.le hyband.2.le).2.2.1
    have hi : (lam ξ)⁻¹ ≤ 2 * (lam η)⁻¹ := by
      calc
        _ ≤ (lam η / 2)⁻¹ := inv_anti₀ (by positivity) hnear.1
        _ = _ := inv_div _ _
    have htime :
        sourceTimeWeight Scale[h, δ] a * |joinSymbol h δ (a, η) - joinSymbol h δ (a, ξ)| ≤
          (M * Log[h, δ, a] ^ (-(3 / 4) : ℝ) * ‖ξ - η‖) * (lam η)⁻¹ := by
      rw [abs_sub_comm]
      refine (mul_le_mul_of_nonneg_left (hdiff hL₀ hnear.1) (Real.rpow_nonneg hL₀.le _)).trans_eq ?_
      rw [show (-(3 / 4) : ℝ) = 1 / 4 - 1 by norm_num, Real.rpow_sub hL₀, Real.rpow_one]
      ring
    have hfrequency :
        (lam ξ)⁻¹ * d4 (Scale[h, δ] a) (lam ξ) * ‖p η‖ * (lam η)⁻¹ ≤ 68 * input[h, δ, a, j, η] := by
      have hbase : (lam ξ)⁻¹ * d4 (Scale[h, δ] a) (lam ξ) ≤ 34 * (lam η)⁻¹ := by
        refine (mul_le_mul hi hd ?_ (by positivity)).trans_eq (by ring)
        unfold d4
        positivity
      have hg := mul_le_mul_of_nonneg_right
        (mul_le_mul hbase hp (norm_nonneg _) (by positivity)) (inv_nonneg.mpr hy.le)
      refine hg.trans ?_
      cases j
      · change 34 * (lam η)⁻¹ * lam η ^ (2 : ℕ) * (lam η)⁻¹ ≤ 68 * 1
        rw [show 34 * (lam η)⁻¹ * lam η ^ (2 : ℕ) * (lam η)⁻¹ = 34 by field_simp]
        norm_num
      · change 34 * (lam η)⁻¹ * lam η ^ (1 : ℕ) * (lam η)⁻¹ ≤
          68 * (lam η + (Scale[h, δ] a)⁻¹)⁻¹
        rw [show 34 * (lam η)⁻¹ * lam η ^ (1 : ℕ) * (lam η)⁻¹ = 34 * (lam η)⁻¹ by field_simp]
        have hm := (div_le_div_iff₀ hy hμ₀).2 (show 34 * (lam η + (Scale[h, δ] a)⁻¹) ≤
          68 * lam η by linarith only [hμ])
        simpa only [div_eq_mul_inv] using hm
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ = (sourceTimeWeight Scale[h, δ] a * |joinSymbol h δ (a, η) - joinSymbol h δ (a, ξ)|) *
          ((lam ξ)⁻¹ * d4 (Scale[h, δ] a) (lam ξ) * ‖p η‖) := by ring
      _ ≤ ((M * Log[h, δ, a] ^ (-(3 / 4) : ℝ) * ‖ξ - η‖) * (lam η)⁻¹) *
          ((lam ξ)⁻¹ * d4 (Scale[h, δ] a) (lam ξ) * ‖p η‖) := by
        apply mul_le_mul_of_nonneg_right htime
        unfold d4
        positivity
      _ = (M * Log[h, δ, a] ^ (-(3 / 4) : ℝ) * ‖ξ - η‖) *
          ((lam ξ)⁻¹ * d4 (Scale[h, δ] a) (lam ξ) * ‖p η‖ * (lam η)⁻¹) := by ring
      _ ≤ (M * Log[h, δ, a] ^ (-(3 / 4) : ℝ) * ‖ξ - η‖) * (68 * input[h, δ, a, j, η]) :=
        mul_le_mul_of_nonneg_left hfrequency (by positivity)
      _ = _ := by ring
  · rw [joinNearShift, ite_eq_right hnear, norm_zero, mul_zero]
    exact mul_nonneg (by positivity) hin₀

/-- Before the time weight is applied, the two output-to-input multiplier
ratios gain one inverse logarithm times the absolute coefficient shift. -/
theorem exists_joinNearShift_spatial_ratios :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h δ a : ℝ}, 0 < h → 1 ≤ Log[h, δ, a] →
      ∀ (j : Bool) {p : Space → ℂ} {ξ η : Space}, ‖p η‖ ≤ lam η ^ degree[j] →
      (lam ξ)⁻¹ * d4 (Scale[h, δ] a) (lam ξ) * ‖joinNearShift h δ a p ξ η‖ ≤
        (C * (‖ξ - η‖ / Log[h, δ, a])) * input[h, δ, a, j, η] := by
  obtain ⟨C, hC, hratio⟩ := exists_joinNearShift_weighted_ratios
  refine ⟨C, hC, fun {h δ a} hh hL j {p ξ η} hp ↦ ?_⟩
  have hL₀ : 0 < Log[h, δ, a] := zero_lt_one.trans_le hL
  have htime : 0 < sourceTimeWeight Scale[h, δ] a := Real.rpow_pos_of_pos hL₀ _
  apply le_of_mul_le_mul_left _ htime
  have hr := hratio hh hL j hp (ξ := ξ)
  conv_lhs => rw [← mul_assoc, ← mul_assoc]
  refine hr.trans_eq ?_
  change _ = Log[h, δ, a] ^ (1 / 4 : ℝ) * _
  rw [show (-(3 / 4) : ℝ) = 1 / 4 - 1 by norm_num, Real.rpow_sub hL₀, Real.rpow_one]
  ring

/-- The coordinate Fourier symbols for one or two spatial derivatives meet
the order bounds in the near-shift estimates. -/
theorem norm_join_spatial_derivative_symbols_le (ξ : Space) (i k : Fin 3) :
    ‖Complex.I * (ξ i : ℂ)‖ ≤ lam ξ ∧
      ‖(Complex.I * (ξ i : ℂ)) * (Complex.I * (ξ k : ℂ))‖ ≤ lam ξ ^ (2 : ℕ) := by
  have h (l : Fin 3) : ‖Complex.I * (ξ l : ℂ)‖ ≤ lam ξ := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    exact (PiLp.norm_apply_le ξ l).trans (norm_le_japaneseBracket ξ)
  exact ⟨h i, by
    rw [norm_mul, pow_two]
    exact mul_le_mul (h i) (h k) (norm_nonneg _) (japaneseBracket_pos ξ).le⟩

/-- A nonzero comparable-frequency kernel has both brackets in the
enlarged join transition. -/
theorem joinNearShift_support (hh : 0 < h) (hL : 0 < Log[h, δ, a])
    {p : Space → ℂ} {ξ η : Space} (hn : joinNearShift h δ a p ξ η ≠ 0) :
    lam ξ ∈ Ioo ((Scale[h, δ] a ^ 4)⁻¹ / 2) (2 * (Scale[h, δ] a ^ 5)⁻¹) ∧
      lam η ∈ Ioo ((Scale[h, δ] a ^ 4)⁻¹ / 2) (2 * (Scale[h, δ] a ^ 5)⁻¹) := by
  by_cases hc : lam η / 2 ≤ lam ξ ∧ lam ξ ≤ 2 * lam η
  · refine bracket_mem_enlarged_transition_of_joinSymbol_ne hh hL hc.1 hc.2 ?_
    intro he
    exact hn (by rw [joinNearShift, ite_eq_left hc, he, sub_self, Complex.ofReal_zero, mul_zero])
  · exact False.elim (hn (ite_eq_right hc))

/-- An absolute first Fourier moment controls one spatial coefficient term
of the near commutator on a time slice. The input is weighted by the
scheduled temporal-estimate weight, including its inverse temporal multiplier
for a term acting on the time derivative. -/
theorem exists_joinNearShift_weighted_slice_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h δ γ s : ℝ} {A t K : ℕ → ℝ},
      (∀ i, 0 < t i) → (∀ i, 0 ≤ A i) → ∀ (hB : Tendsto Start[A] atTop atTop),
      0 < h → h ≤ 1 → 0 < δ → 0 < s →
      (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ Start[A] i) →
      ∀ {a : ℝ}, 0 ≤ a → 1 ≤ Log[h, δ, a] → s ≤ (Scale[h, δ] a)⁻¹ →
      ∀ (j : Bool) {p c u : Space → ℂ},
      Measurable p → AEStronglyMeasurable c volume → AEStronglyMeasurable u volume →
      (∀ η, ‖p η‖ ≤ lam η ^ degree[j]) →
      Integrable (fun z ↦ ‖z‖ * ‖c z‖) volume →
      let g := fun η ↦ (Weight[h, δ, γ, A, t, K, hB, s] (a, η) * input[h, δ, a, j, η]) • u η
      let v := fun ξ ↦
        sourceTimeWeight Scale[h, δ] a • (Real.exp (Level[γ, δ, A, t] a) * d4 (Scale[h, δ] a) (lam ξ)) •
          (lam ξ)⁻¹ • backwardFourierShift volume c (joinNearShift h δ a p) u ξ
      MemLp g 2 volume →
        MemLp v 2 volume ∧ lpNorm v 2 volume ≤
          (C * Log[h, δ, a] ^ (-(3 / 4) : ℝ) * (∫ z, ‖z‖ * ‖c z‖)) * lpNorm g 2 volume := by
  obtain ⟨C, hC, hratio⟩ := exists_joinNearShift_weighted_ratios
  refine ⟨C, hC, ?_⟩
  intro h δ γ s A t K ht hA hB hh hh₁ hδ hs hdelay a ha hL hsH j p c u hp hc hu hpB hm g v hg
  let w (ξ : Space) := sourceTimeWeight Scale[h, δ] a * (lam ξ)⁻¹ *
    d4 (Scale[h, δ] a) (lam ξ) * Real.exp (Level[γ, δ, A, t] a)
  let kernel (ξ z : Space) :=
    w ξ • (joinNearShift h δ a p ξ (ξ - z) * (c z * u (ξ - z)))
  let major (z : Space) := (C * Log[h, δ, a] ^ (-(3 / 4) : ℝ)) * (‖z‖ * ‖c z‖)
  have hL₀ : 0 < Log[h, δ, a] := zero_lt_one.trans_le hL
  have hH : 0 < Scale[h, δ] a := mul_pos hh (Real.exp_pos _)
  have hw : Continuous w := by
    have hb : Continuous (japaneseBracket : Space → ℝ) := lipschitzWith_japaneseBracket.continuous
    unfold w d4
    exact ((continuous_const.mul (hb.inv₀ fun ξ ↦ (japaneseBracket_pos ξ).ne')).mul
      (continuous_const.add ((continuous_const.mul hb).pow 4))).mul continuous_const
  have hw₀ (ξ : Space) : 0 ≤ w ξ := by
    have hd : 0 ≤ d4 (Scale[h, δ] a) (lam ξ) := by unfold d4; positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hL₀.le _)
      (inv_nonneg.mpr (japaneseBracket_pos ξ).le)) hd) (Real.exp_nonneg _)
  have hsub : QuasiMeasurePreserving (fun x : Space × Space ↦ x.1 - x.2)
      ((volume : Measure Space).prod volume) volume :=
    Measure.quasiMeasurePreserving_fst.comp
      (measurePreserving_sub_prod volume volume).quasiMeasurePreserving
  have hkernel : AEStronglyMeasurable (Function.uncurry kernel)
      ((volume : Measure Space).prod volume) :=
    (hw.measurable.comp measurable_fst).aestronglyMeasurable.smul
      (((measurable_joinNearShift hp).comp
        (measurable_fst.prodMk (measurable_fst.sub measurable_snd))).aestronglyMeasurable.mul
        ((hc.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
          (hu.comp_quasiMeasurePreserving hsub)))
  have hmajor (z : Space) : 0 ≤ major z := by unfold major; positivity
  have hdom (ξ z : Space) : ‖kernel ξ z‖ ≤ major z * ‖g (ξ - z)‖ := by
    by_cases hn : joinNearShift h δ a p ξ (ξ - z) = 0
    · simp only [kernel, hn, zero_mul, smul_zero, norm_zero]
      exact mul_nonneg (hmajor z) (norm_nonneg _)
    have hband := (joinNearShift_support hh hL₀ hn).2
    have hsat := sourcePlusWeight_smooth_eq_exp_on_join_enlarged_transition
      ht hA hB hh hh₁ hδ hs hdelay ha hL hsH hband.1.le hband.2.le (γ := γ)
    have hi : 0 ≤ input[h, δ, a, j, ξ - z] := by
      cases j
      · exact zero_le_one
      · exact inv_nonneg.mpr (add_nonneg (japaneseBracket_pos _).le (inv_nonneg.mpr hH.le))
    have hr := hratio hh hL j (hpB (ξ - z)) (ξ := ξ)
    rw [sub_sub_cancel] at hr
    simp only [kernel, norm_smul, Real.norm_of_nonneg (hw₀ ξ), norm_mul, g, hsat,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hi)]
    calc
      _ = (sourceTimeWeight Scale[h, δ] a * (lam ξ)⁻¹ * d4 (Scale[h, δ] a) (lam ξ) *
          ‖joinNearShift h δ a p ξ (ξ - z)‖) * (Real.exp (Level[γ, δ, A, t] a) * ‖c z‖ * ‖u (ξ - z)‖) := by
        dsimp only [w]
        ring
      _ ≤ (C * Log[h, δ, a] ^ (-(3 / 4) : ℝ) * ‖z‖ * input[h, δ, a, j, ξ - z]) *
          (Real.exp (Level[γ, δ, A, t] a) * ‖c z‖ * ‖u (ξ - z)‖) :=
        mul_le_mul_of_nonneg_right hr (by positivity)
      _ = _ := by dsimp only [major]; ring
  obtain ⟨_, hm₁, hn₁⟩ := memLp_integral_of_norm_le_shift hkernel
    (hm.const_mul _) (.of_forall hmajor) hg (.of_forall fun ξ ↦ .of_forall (hdom ξ))
  have heq : (fun ξ ↦ ∫ z, kernel ξ z) = v := by
    funext ξ
    simp only [kernel, integral_smul, backwardFourierShift, v, w, smul_smul]
    congr 1
    ring
  rw [integral_const_mul] at hn₁
  exact ⟨heq ▸ hm₁, heq ▸ hn₁⟩

private theorem measurable_join_near_time_shift {p : Space → ℂ} (hp : Measurable p) :
    Measurable (fun x : (ℝ × Space) × Space ↦ joinNearShift h δ x.1.1 p x.1.2 x.2) := by
  have hH : Measurable (Scale[h, δ]) := by
    unfold sourceScheduleScale
    fun_prop
  have hb : Measurable (japaneseBracket : Space → ℝ) :=
    lipschitzWith_japaneseBracket.continuous.measurable
  have hj : Measurable (joinSymbol h δ) := by
    unfold joinSymbol
    exact contDiff_joinCutoff.continuous.measurable.comp
      ((((Real.measurable_log.comp (hb.comp measurable_snd)).div
        (Real.measurable_log.comp (hH.comp measurable_fst).inv))).sub_const 4)
  have hξ := hb.comp (measurable_fst.snd : Measurable fun x : (ℝ × Space) × Space ↦ x.1.2)
  have hη := hb.comp (measurable_snd : Measurable fun x : (ℝ × Space) × Space ↦ x.2)
  exact Measurable.ite
    ((measurableSet_le (hη.div_const 2) hξ).inter (measurableSet_le hξ (hη.const_mul 2)))
    ((hp.comp measurable_snd).mul (Complex.continuous_ofReal.measurable.comp
      ((hj.comp (measurable_fst.fst.prodMk measurable_snd)).sub (hj.comp measurable_fst))))
    measurable_const

/-- A spatial coefficient in either near commutator contributes to the
actual source norm with a factor `L(aStar)^(-3/4)` on every sufficiently
late half-line. Its constant is uniform in the starting time, the input
field, and the coefficient. The first absolute Fourier moment is explicit. -/
theorem eventually_memLp_sourceX_joinNearShift
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hB : Tendsto Start[A] atTop atTop)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hs : 0 < s)
    (hdelay : ∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ Start[A] i)
    (γ : ℝ) {Cplus : ℝ} (hCplus : 1 ≤ Cplus) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ aStar in atTop,
      ∀ (j : Bool) {p : Space → ℂ} {c u : ℝ × Space → ℂ} {M : ℝ},
      Measurable p → Measurable c → Measurable u → 0 ≤ M →
      (∀ η, ‖p η‖ ≤ lam η ^ degree[j]) →
      (∀ᵐ a ∂(volume.restrict (Ioi aStar)), Integrable (fun z ↦ ‖z‖ * ‖c (a, z)‖) volume ∧
        (∫ z, ‖z‖ * ‖c (a, z)‖) ≤ M) →
      let μ := (volume.restrict (Ioi aStar)).prod (volume : Measure Space)
      let g := fun x : ℝ × Space ↦
        (Weight[h, δ, γ, A, t, K, hB, s] x * input[h, δ, x.1, j, x.2]) • u x
      let F := fun x : ℝ × Space ↦ backwardFourierShift volume (fun z ↦ c (x.1, z))
        (joinNearShift h δ x.1 p) (fun η ↦ u (x.1, η)) x.2
      let W := sourcePlusWeight (sourceActiveLevels Start[A] hB) K (smoothStageIncrement A t δ)
        (fun a ↦ γ * a) Scale[h, δ] Cplus
      MemLp g 2 μ →
        MemLp (sourceX0Profile Scale[h, δ] W F) 2 μ ∧
        MemLp (sourceHighProfile Scale[h, δ] Level[γ, δ, A, t] F) 2 μ ∧
        sourceX μ Scale[h, δ] Level[γ, δ, A, t] W F ≤
          (C * Log[h, δ, aStar] ^ (-(3 / 4) : ℝ) * M) * lpNorm g 2 μ := by
  obtain ⟨D, hD, hslice⟩ := exists_joinNearShift_weighted_slice_bound
  refine ⟨2 * D, by positivity, ?_⟩
  filter_upwards [eventually_join_order_gain_tail hh hδ hs] with aStar haStar
  intro j p c u M hp hc hu hM hpB hmoment μ g F W hg
  let τ : Measure ℝ := volume.restrict (Ioi aStar)
  let v : ℝ × Space → ℂ := sourceD4Profile Scale[h, δ] (fun x ↦ Real.exp (Level[γ, δ, A, t] x.1))
    (fun x ↦ (lam x.2)⁻¹ • F x)
  have hH : Measurable (Scale[h, δ]) := by unfold sourceScheduleScale; fun_prop
  have hb : Measurable (japaneseBracket : Space → ℝ) :=
    lipschitzWith_japaneseBracket.continuous.measurable
  have hgₘ : Measurable g := by
    have hW := (measurable_pos_smooth_schedule_thresholdWeight ht hB K γ h δ s).1
    have hi : Measurable (fun x : ℝ × Space ↦ input[h, δ, x.1, j, x.2]) := by
      cases j
      · exact measurable_const
      · exact ((hb.comp measurable_snd).add (hH.comp measurable_fst).inv).inv
    have hw : Measurable (Weight[h, δ, γ, A, t, K, hB, s]) := by
      change Measurable (fun x ↦ Weight[h, δ, γ, A, t, K, hB, s] x)
      simpa only [sourcePlusWeight, thresholdWeightPlus, inv_inv] using hW
    exact (hw.mul hi).smul hu
  have hF : Measurable F := by
    have hshift := measurable_fst.snd.sub (measurable_snd :
      Measurable fun x : (ℝ × Space) × Space ↦ x.2)
    have hk := (measurable_join_near_time_shift (h := h) (δ := δ) hp).comp
      (measurable_fst.prodMk hshift)
    exact (hk.mul ((hc.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hu.comp (measurable_fst.fst.prodMk hshift)))).stronglyMeasurable.integral_prod_right'.measurable
  have hfreq := hb.comp (measurable_snd : Measurable (Prod.snd : ℝ × Space → Space))
  have htime : Measurable (fun x : ℝ × Space ↦ sourceTimeWeight Scale[h, δ] x.1) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).measurable.comp
      (Real.measurable_log.comp (hH.comp measurable_fst).inv)
  have hf : Measurable (Level[γ, δ, A, t]) := by
    rw [← funext (sourceFullExponent_eq_smoothLevelLimit ht hB γ δ)]
    exact measurable_sourceFullExponent _ (measurable_smoothStageIncrement_active ht hB δ)
      (measurable_const.mul measurable_id)
  have he : Measurable (fun x : ℝ × Space ↦ Real.exp (Level[γ, δ, A, t] x.1)) :=
    Real.continuous_exp.measurable.comp (hf.comp measurable_fst)
  have hvₘ : Measurable v := by
    have hd : Measurable (fun x : ℝ × Space ↦ d4 (Scale[h, δ] x.1) (lam x.2)) := by
      unfold d4
      exact measurable_const.add ((((hH.comp measurable_fst).pow_const (5 : ℕ)).mul hfreq).pow_const (4 : ℕ))
    exact htime.smul ((he.mul hd).smul (hfreq.inv.smul hF))
  have ha (a : ℝ) (ha : aStar ≤ a) :
      0 ≤ a ∧ Log[h, δ, aStar] ≤ Log[h, δ, a] ∧ s ≤ (Scale[h, δ] a)⁻¹ := by
    refine ⟨haStar.1.trans ha, ?_, haStar.2.2.trans ?_⟩
    · simp only [log_inv_sourceScheduleScale hh]
      exact add_le_add_left (mul_le_mul_of_nonneg_left ha hδ.le) _
    · apply inv_anti₀ (mul_pos hh (Real.exp_pos _))
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ha (neg_nonpos.mpr hδ.le))) hh.le
  obtain ⟨hgSlice, hgTime, hgNorm⟩ := memLp_slice_two_and_lpNorm_eq_of_prod hgₘ hg
  let cost := D * Log[h, δ, aStar] ^ (-(3 / 4) : ℝ) * M
  have hcost : 0 ≤ cost :=
    mul_nonneg (mul_nonneg hD (Real.rpow_nonneg (zero_le_one.trans haStar.2.1) _)) hM
  have hsp : ∀ᵐ a ∂τ, MemLp (fun ξ ↦ v (a, ξ)) 2 volume ∧
      lpNorm (fun ξ ↦ v (a, ξ)) 2 volume ≤ cost * lpNorm (fun ξ ↦ g (a, ξ)) 2 volume := by
    filter_upwards [hgSlice, hmoment, ae_restrict_mem measurableSet_Ioi] with a hga hm haz
    have hlate := ha a haz.le
    have hs' := hslice ht hA hB hh hh₁ hδ hs hdelay hlate.1 (haStar.2.1.trans hlate.2.1) hlate.2.2 j hp
      (hc.comp measurable_prodMk_left).aestronglyMeasurable
      (hu.comp measurable_prodMk_left).aestronglyMeasurable hpB hm.1 hga
    refine ⟨hs'.1, hs'.2.trans ?_⟩
    have hpow := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le haStar.2.1) hlate.2.1
      (by norm_num : (-(3 / 4) : ℝ) ≤ 0)
    have hmass : 0 ≤ ∫ z, ‖z‖ * ‖c (a, z)‖ := integral_nonneg fun _ ↦ by positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hpow hD) hm.2 hmass
        (mul_nonneg hD (Real.rpow_nonneg (zero_le_one.trans haStar.2.1) _))) lpNorm_nonneg
  let gn := fun a ↦ lpNorm (fun ξ ↦ g (a, ξ)) 2 volume
  let vn := fun a ↦ lpNorm (fun ξ ↦ v (a, ξ)) 2 volume
  have hmajor := hgTime.const_smul cost
  have hcmp : ∀ᵐ a ∂τ, ‖vn a‖ ≤ ‖(cost • gn) a‖ := hsp.mono fun a hx ↦ by
    simpa only [vn, gn, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hcost,
      Real.norm_of_nonneg lpNorm_nonneg] using hx.2
  have hvTime := hmajor.of_le
    (measurable_lpNorm_slice (f := fun a ξ ↦ v (a, ξ)) hvₘ 2).aestronglyMeasurable hcmp
  obtain ⟨hv, hvNorm⟩ := memLp_prod_two_and_lpNorm_eq_of_slice hvₘ
    (hsp.mono fun _ hx ↦ hx.1) hvTime
  have hn : lpNorm v 2 μ ≤ cost * lpNorm g 2 μ := by
    rw [hvNorm, ← hgNorm]
    calc
      _ ≤ lpNorm (cost • gn) 2 τ :=
        ENNReal.toReal_mono hmajor.eLpNorm_ne_top (eLpNorm_mono_ae hvTime.aestronglyMeasurable hcmp)
      _ = _ := by rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hcost]
  have hsrc₀ : Measurable (sourceX0Profile Scale[h, δ] W F) :=
    htime.smul (((measurable_pos_smooth_schedule_thresholdWeight ht hB K γ h δ Cplus⁻¹).1.mul
      hfreq.inv).smul hF)
  have hsrc₁ : Measurable (sourceHighProfile Scale[h, δ] Level[γ, δ, A, t] F) :=
    (htime.smul ((he.mul (((hH.comp measurable_fst).pow_const (20 : ℕ)).mul
      (hfreq.pow_const (3 : ℕ)))).smul hF)).indicator (measurableSet_sourceHighSet hH)
  have hdom : ∀ᵐ x ∂μ, ‖sourceX0Profile Scale[h, δ] W F x‖ ≤ ‖v x‖ ∧
      ‖sourceHighProfile Scale[h, δ] Level[γ, δ, A, t] F x‖ ≤ ‖v x‖ := by
    filter_upwards [ae_time_gt_on_late_product (volume : Measure ℝ)
      (volume : Measure Space) aStar] with x hx
    have hlate := ha x.1 hx.le
    have hL := haStar.2.1.trans hlate.2.1
    have hH₀ : 0 < Scale[h, δ] x.1 := mul_pos hh (Real.exp_pos _)
    have hH₁ : Scale[h, δ] x.1 ≤ 1 := (one_le_inv₀ hH₀).mp
      (by linarith only [join_inv_scale_ge_two hh hL])
    by_cases hx' : x ∈ sourceHighSet Scale[h, δ]
    · have hw : W x = Real.exp (Level[γ, δ, A, t] x.1) :=
        sourcePlusWeight_smooth_eq_exp_on_highSet (γ := γ)
          ht hA hB hh hh₁ hδ hCplus hdelay hlate.1 hH₁ hx'
      have hfreqPos := japaneseBracket_pos x.2
      have hd : 1 ≤ d4 (Scale[h, δ] x.1) (lam x.2) := by
        unfold d4
        exact le_add_of_nonneg_right (by positivity)
      have hcube : Scale[h, δ] x.1 ^ 20 * lam x.2 ^ 3 ≤
          d4 (Scale[h, δ] x.1) (lam x.2) * (lam x.2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hfreqPos, d4]
        calc
          _ = (Scale[h, δ] x.1 ^ 5 * lam x.2) ^ 4 := by ring
          _ ≤ _ := le_add_of_nonneg_left zero_le_one
      constructor
      · simp only [sourceX0Profile, v, sourceD4Profile, hw, norm_smul, norm_mul]
        have hd' : 1 ≤ ‖d4 (Scale[h, δ] x.1) (lam x.2)‖ :=
          hd.trans (by rw [Real.norm_eq_abs]; exact le_abs_self _)
        nlinarith only [mul_le_mul_of_nonneg_right hd'
          (show 0 ≤ ‖sourceTimeWeight Scale[h, δ] x.1‖ *
            ‖Real.exp (Level[γ, δ, A, t] x.1)‖ * ‖(lam x.2)⁻¹‖ * ‖F x‖ by positivity)]
      · rw [sourceHighProfile, indicator_of_mem hx']
        simp only [v, sourceD4Profile, norm_smul, norm_mul]
        have hcube' : ‖Scale[h, δ] x.1 ^ 20 * lam x.2 ^ 3‖ ≤
            ‖d4 (Scale[h, δ] x.1) (lam x.2)‖ * ‖(lam x.2)⁻¹‖ := by
          rw [Real.norm_of_nonneg (by positivity)]
          exact hcube.trans (mul_le_mul (by rw [Real.norm_eq_abs]; exact le_abs_self _)
            (by rw [Real.norm_eq_abs]; exact le_abs_self _)
            (inv_nonneg.mpr hfreqPos.le) (norm_nonneg _))
        simp only [norm_mul] at hcube'
        nlinarith only [mul_le_mul_of_nonneg_right hcube'
          (show 0 ≤ ‖sourceTimeWeight Scale[h, δ] x.1‖ *
            ‖Real.exp (Level[γ, δ, A, t] x.1)‖ * ‖F x‖ by positivity)]
    · have hz (z : Space) : joinNearShift h δ x.1 p x.2 (x.2 - z) = 0 := by
        by_contra hn
        have hb := (joinNearShift_support hh (zero_lt_one.trans_le hL) hn).1
        exact hx' (join_enlarged_transition_weight_bounds hh hL hb.1.le hb.2.le).2.1
      have hf0 : F x = 0 := by
        simp only [F, backwardFourierShift, hz, zero_mul, integral_zero]
      simp only [sourceX0Profile, sourceHighProfile, indicator_of_notMem hx', hf0, smul_zero,
        norm_zero]
      exact ⟨norm_nonneg _, norm_nonneg _⟩
  have h₀ := hdom.mono fun _ hx ↦ hx.1
  have h₁ := hdom.mono fun _ hx ↦ hx.2
  have hm₀ := hv.of_le hsrc₀.aestronglyMeasurable h₀
  have hm₁ := hv.of_le hsrc₁.aestronglyMeasurable h₁
  refine ⟨hm₀, hm₁, ?_⟩
  unfold sourceX sourceX0 sourceXHigh
  calc
    _ ≤ lpNorm v 2 μ + lpNorm v 2 μ :=
      add_le_add
        (ENNReal.toReal_mono hv.eLpNorm_ne_top (eLpNorm_mono_ae hm₀.aestronglyMeasurable h₀))
        (ENNReal.toReal_mono hv.eLpNorm_ne_top (eLpNorm_mono_ae hm₁.aestronglyMeasurable h₁))
    _ ≤ cost * lpNorm g 2 μ + cost * lpNorm g 2 μ := add_le_add hn hn
    _ = _ := by unfold cost; ring

end NLW
