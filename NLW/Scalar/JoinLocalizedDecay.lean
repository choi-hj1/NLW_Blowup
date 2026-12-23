module

public import NLW.Scalar.EncodedResidual
public import NLW.Scalar.TemporalMovingCell
public import NLW.Scalar.TerminalTail

import NLW.Scalar.LevelTerminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Decay and integrability of the localized join input

The temporal field and velocity estimates give the unweighted field, rapid
time decay of its high-frequency part, and the velocity in spatial order minus one.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ENNReal

local notation "ST" => ℝ × Space
local notation "λ₀" => japaneseBracket

variable {A t K : ℕ → ℝ} {h δ b C_b : ℝ}

local notation "H" => sourceScheduleScale h δ
local notation "γ₀" => (100 * δ)
local notation "L" => (fun a : ℝ ↦ Real.log (H a)⁻¹)

private theorem join_scale_pos (hh : 0 < h) (a : ℝ) : 0 < H a :=
  mul_pos hh (Real.exp_pos _)

private theorem join_weight_ge_baseline
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hδ : 0 ≤ δ) (s a freq : ℝ) :
    Real.exp (γ₀ * a) ≤ smoothScheduleWeight hB t K γ₀ h δ s a freq := by
  apply Real.exp_le_exp.mpr
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (div_nonneg hδ (by norm_num)) (levelActivation_nonneg (ht i) _)

private theorem join_ae_time (b : ℝ) :
    ∀ᵐ x ∂sourceTailMeasure b, b < x.1 :=
  Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi)

/-- The cap on active centers makes every active threshold eventually
reachable throughout the joining high-frequency region. -/
theorem eventually_smoothScheduleWeight_eq_exp_on_join_high
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hh : 0 < h) (hδ : 0 < δ) {s : ℝ} (hs : 0 ≤ s)
    (hcap : ∀ i a, A i - Real.sqrt (A i) ≤ a → K i ≤ L a ^ (1 / 16 : ℝ)) :
    ∀ᶠ a in atTop, ∀ ξ : Space, (H a ^ 2)⁻¹ / 2 ≤ λ₀ ξ →
      smoothScheduleWeight hB t K γ₀ h δ s a (λ₀ ξ) =
        Real.exp (smoothLevelLimit γ₀ (δ / 32) A t a) := by
  let M : ℝ := max 1 (4 * s)
  apply eventually_atTop.mpr
  refine ⟨(M - Real.log h⁻¹) / δ, ?_⟩
  intro a ha ξ hξ
  have hM : M ≤ L a := by
    change M ≤ Real.log (H a)⁻¹
    rw [log_inv_sourceScheduleScale hh]
    have hm := (div_le_iff₀ hδ).mp ha
    linarith only [hm]
  have hL : 1 ≤ L a := (le_max_left _ _).trans hM
  have hLs : 4 * s ≤ L a := (le_max_right _ _).trans hM
  have hH := join_scale_pos (δ := δ) hh a
  have hfreq : (H a)⁻¹ / 2 ≤ H a * λ₀ ξ := by
    calc
      _ = H a * ((H a ^ 2)⁻¹ / 2) := by
        rw [← mul_div_assoc, ← inv_pow, pow_two, ← mul_assoc, mul_inv_cancel₀ hH.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hξ hH.le
  have he : s * L a ≤ (H a)⁻¹ / 2 := by
    have hx := mul_nonneg (sub_nonneg.mpr hLs) (zero_le_one.trans hL)
    have hquad := Real.quadratic_le_exp_of_nonneg (zero_le_one.trans hL)
    change 1 + L a + L a ^ 2 / 2 ≤ Real.exp (Real.log (H a)⁻¹) at hquad
    rw [Real.exp_log (inv_pos.mpr hH)] at hquad
    nlinarith only [hx, hquad, hL]
  let S := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB a
  have hlevels : thresholdLevels S K s (H a * λ₀ ξ) = S := by
    ext i
    rw [mem_thresholdLevels]
    refine ⟨And.left, fun hi ↦ ⟨hi, ?_⟩⟩
    have hk := hcap i a (mem_sourceActiveLevels.mp hi)
    exact (mul_le_mul_of_nonneg_left
      (hk.trans (Real.rpow_le_self_of_one_le hL (by norm_num))) hs).trans (he.trans hfreq)
  rw [← sourceFullExponent_eq_smoothLevelLimit ht hB]
  change Real.exp (γ₀ * a + ∑ i ∈ thresholdLevels S K s (H a * λ₀ ξ),
      smoothStageIncrement A t δ i a) =
    Real.exp (γ₀ * a + ∑ i ∈ S, smoothStageIncrement A t δ i a)
  rw [hlevels]

/-- At threshold 2 times the base threshold, the temporal field estimate
gives the unweighted join field on the whole starting tail. -/
theorem memLp_join_localized_field
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hδ : 0 ≤ δ) (hb : 0 ≤ b)
    {w : ST → ℂ} (hw : Measurable w)
    (hwL : MemLp (sourceTemporalWeightedProfile hB t K γ₀ h δ (2 * C_b) 0 w)
      2 (sourceTailMeasure b)) :
    MemLp w 2 (sourceTailMeasure b) := by
  apply hwL.of_le hw.aestronglyMeasurable
  filter_upwards [join_ae_time b] with x hx
  have ha := hb.trans hx.le
  have hW := (Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) hδ) ha)).trans
    (join_weight_ge_baseline (K := K) (h := h) hB ht hδ (2 * C_b) x.1 (λ₀ x.2))
  rw [sourceTemporalWeightedProfile, pow_zero, mul_one, norm_smul,
    Real.norm_of_nonneg (zero_le_one.trans hW)]
  exact le_mul_of_one_le_left (norm_nonneg _) hW

/-- The temporal field bound at the join threshold gives order-zero rapid
decay above half the inverse squared scale on the whole starting tail.
The inverse scale power has a uniform bound on the bounded initial slab. -/
theorem scalar_tail_decay_join_localized_high
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hh : 0 < h) (hδ : 0 < δ) (hb : 0 ≤ b) (hC : 0 ≤ C_b)
    (hcap : ∀ i a, A i - Real.sqrt (A i) ≤ a → K i ≤ L a ^ (1 / 16 : ℝ))
    {w : ST → ℂ} (hw : Measurable w)
    (hwL : MemLp (sourceTemporalWeightedProfile hB t K γ₀ h δ (2 * C_b) 0 w)
      2 (sourceTailMeasure b)) :
    scalarTailDecay H λ₀ 0 b volume ({x : ST | (H x.1 ^ 2)⁻¹ / 2 ≤ λ₀ x.2}.indicator w) := by
  intro m hm
  let S : Set ST := {x : ST | (H x.1 ^ 2)⁻¹ / 2 ≤ λ₀ x.2}
  have hA : Tendsto A atTop atTop := tendsto_atTop.mpr fun r ↦
    (hB.eventually_ge_atTop r).mono fun i hi ↦ hi.trans (sub_le_self _ (Real.sqrt_nonneg _))
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((eventually_smoothScheduleWeight_eq_exp_on_join_high hB ht hh hδ
      (mul_nonneg zero_le_two hC) hcap).and
      (eventually_rpow_mul_inv_scale_rpow_le_exp_smoothLevelLimit (δ := δ) (γ := γ₀) (ν := δ / 32)
        hh (div_pos hδ (by norm_num)) ht hA 0 m 0))
  have hscale : Continuous H := by
    unfold sourceScheduleScale
    fun_prop
  have hH := hscale.measurable.comp (measurable_fst : Measurable (Prod.fst : ST → ℝ))
  have hbr := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp
    (measurable_snd : Measurable (Prod.snd : ST → Space))
  have hhigh : MeasurableSet S := measurableSet_le ((hH.pow_const (2 : ℕ)).inv.div_const 2) hbr
  have hmeas := (hH.pow_const (-m)).smul (hw.indicator hhigh)
  simp only [pow_zero, mul_one]
  apply hwL.of_le_mul (c := max 1 (H T ^ (-m))) hmeas.aestronglyMeasurable
  filter_upwards [join_ae_time b] with x hx
  let W := smoothScheduleWeight hB t K γ₀ h δ (2 * C_b) x.1 (λ₀ x.2)
  have hW : 1 ≤ W :=
    (smoothScheduleWeight_mem_Icc hB ht (mul_nonneg (by norm_num) hδ.le)
      hδ.le (hb.trans hx.le)).1
  have hD : 0 ≤ max 1 (H T ^ (-m)) := zero_le_one.trans (le_max_left _ _)
  rw [sourceTemporalWeightedProfile, pow_zero, mul_one]
  change ‖H x.1 ^ (-m) • S.indicator w x‖ ≤ max 1 (H T ^ (-m)) * ‖W • w x‖
  by_cases hf : x ∈ S
  · rw [indicator_of_mem hf, norm_smul, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (join_scale_pos hh x.1).le _),
      Real.norm_of_nonneg (zero_le_one.trans hW), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    by_cases hTx : T ≤ x.1
    · have hhx := (hT x.1 hTx).2
      rw [Real.rpow_zero, one_mul, zero_mul, sub_zero, ← Real.rpow_neg_eq_inv_rpow] at hhx
      exact (hhx.trans_eq ((hT x.1 hTx).1 x.2 hf).symm).trans
        (le_mul_of_one_le_left (zero_le_one.trans hW) (le_max_left _ _))
    · have hmon : H x.1 ^ (-m) ≤ H T ^ (-m) := by
        rw [Real.rpow_def_of_pos (join_scale_pos hh x.1), Real.rpow_def_of_pos (join_scale_pos hh T)]
        apply Real.exp_le_exp.mpr
        have hl : Real.log (H x.1)⁻¹ ≤ Real.log (H T)⁻¹ := by
          rw [log_inv_sourceScheduleScale hh, log_inv_sourceScheduleScale hh]
          exact add_le_add (mul_le_mul_of_nonneg_left (le_of_not_ge hTx) hδ.le) le_rfl
        rw [Real.log_inv, Real.log_inv] at hl
        simpa only [neg_mul, mul_neg] using mul_le_mul_of_nonneg_right hl hm.le
      exact (hmon.trans (le_max_right _ _)).trans (le_mul_of_one_le_right hD hW)
  · rw [indicator_of_notMem hf, smul_zero, norm_zero]
    exact mul_nonneg hD (norm_nonneg _)

/-- One inverse spatial bracket puts the localized velocity in L² on the
whole time tail. The baseline exponential absorbs the inverse source scale
lost in replacing the temporal denominator by the spatial bracket. -/
theorem memLp_join_localized_velocity
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hh : 0 < h) (hδ : 0 ≤ δ) (hb : 0 ≤ b)
    {dw : ST → ℂ} (hdw : Measurable dw)
    (hdwL : MemLp (sourceTemporalWeightedProfile hB t K γ₀ h δ (2 * C_b) 1 dw)
      2 (sourceTailMeasure b)) :
    MemLp (fun x : ST ↦ (λ₀ x.2)⁻¹ • dw x) 2 (sourceTailMeasure b) := by
  have hbr := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp
    (measurable_snd : Measurable (Prod.snd : ST → Space))
  apply hdwL.of_le_mul (c := 1 + h⁻¹) (hbr.inv.smul hdw).aestronglyMeasurable
  filter_upwards [join_ae_time b] with x hx
  let W := smoothScheduleWeight hB t K γ₀ h δ (2 * C_b) x.1 (λ₀ x.2)
  have hbr₀ := japaneseBracket_pos x.2
  have hH := join_scale_pos (δ := δ) hh x.1
  have hμ : 0 < λ₀ x.2 + (H x.1)⁻¹ := add_pos hbr₀ (inv_pos.mpr hH)
  have hδa := mul_nonneg hδ (hb.trans hx.le)
  have hWe : Real.exp (δ * x.1) ≤ W :=
    (Real.exp_le_exp.mpr (by linarith only [hδa] : δ * x.1 ≤ γ₀ * x.1)).trans
      (join_weight_ge_baseline (K := K) (h := h) hB ht hδ _ _ _)
  have hW := (Real.one_le_exp hδa).trans hWe
  have hscale : (H x.1)⁻¹ ≤ h⁻¹ * W := by
    rw [sourceScheduleScale, mul_inv, neg_mul, Real.exp_neg, inv_inv]
    exact mul_le_mul_of_nonneg_left hWe (inv_nonneg.mpr hh.le)
  have hcoef : (λ₀ x.2)⁻¹ ≤ (1 + h⁻¹) * (W * (λ₀ x.2 + (H x.1)⁻¹)⁻¹) := by
    rw [← mul_assoc, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hbr₀ hμ, one_mul]
    calc
      _ ≤ W * λ₀ x.2 + (h⁻¹ * W) * λ₀ x.2 :=
        add_le_add (le_mul_of_one_le_left hbr₀.le hW)
          (hscale.trans (le_mul_of_one_le_right
            (mul_nonneg (inv_nonneg.mpr hh.le) (zero_le_one.trans hW)) (one_le_japaneseBracket _)))
      _ = _ := by ring
  rw [sourceTemporalWeightedProfile, pow_one, sourceTemporalMultiplier]
  change ‖(λ₀ x.2)⁻¹ • dw x‖ ≤ (1 + h⁻¹) * ‖(W * (λ₀ x.2 + (H x.1)⁻¹)⁻¹) • dw x‖
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbr₀.le),
    Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans hW) (inv_nonneg.mpr hμ.le)), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)

/-- The localized velocity has the spatial order-minus-one bound on every
compact time slab inside the starting tail. -/
theorem memLp_join_localized_velocity_on_compact
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hh : 0 < h) (hδ : 0 ≤ δ) (hb : 0 ≤ b)
    {dw : ST → ℂ} (hdw : Measurable dw)
    (hdwL : MemLp (sourceTemporalWeightedProfile hB t K γ₀ h δ (2 * C_b) 1 dw)
      2 (sourceTailMeasure b)) :
    ∀ J : Set ℝ, J ⊆ Ioi b → IsCompact J →
      MemLp (fun x : ST ↦ (λ₀ x.2)⁻¹ • dw x) 2 ((volume.restrict J).prod volume) := by
  intro J hJ _
  exact (memLp_join_localized_velocity hB ht hh hδ hb hdw hdwL).mono_measure
    (Measure.prod_mono (Measure.restrict_mono_set _ hJ) le_rfl)

end NLW
