module

public import NLW.Scalar.JoinedSchedule

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Time-derivative terms of the logarithmic join

The temporal estimate (9.27) controls the two pure time terms of the commutator (9.34) in the source
space. The actual symbol derivatives are restricted to the band where the input and output weights
saturate.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NLW

variable {h δ γ C s : ℝ} {A t K : ℕ → ℝ}

local notation "ST" => ℝ × Space
local notation "H" => sourceScheduleScale h δ
local notation "L" => (fun a : ℝ ↦ Real.log (H a)⁻¹)
local notation "Scale[" h "," δ "]" => sourceScheduleScale h δ
local notation "Log[" h "," δ "]" => (fun a : ℝ ↦ Real.log (sourceScheduleScale h δ a)⁻¹)
local notation "lam" => japaneseBracket
local notation "f" => smoothLevelLimit γ (δ / 32) A t
local notation "B" => (fun i ↦ A i - Real.sqrt (A i))
local notation "W[" hB "," c "]" =>
  sourcePlusWeight (sourceActiveLevels B hB) K (smoothStageIncrement A t δ)
    (fun a ↦ γ * a) H c

private theorem join_scale_lt_one {x : ℝ} (hx : 0 < Real.log x⁻¹) (hx₀ : 0 < x) :
    x < 1 := (one_lt_inv₀ hx₀).1 ((Real.log_pos_iff (inv_nonneg.mpr hx₀.le)).1 hx)

/-- In the closed logarithmic transition band the source projection is active,
the adjoint factor is one,
and the temporal multiplier and fourth-order weight have uniform bounds. -/
theorem join_transition_weight_bounds {a : ℝ} {ξ : Space}
    (hH₀ : 0 < H a) (hH₁ : H a ≤ 1)
    (hlow : (H a ^ 4)⁻¹ ≤ lam ξ) (hhigh : lam ξ ≤ (H a ^ 5)⁻¹) :
    (a, ξ) ∈ sourceHighSet H ∧ min 1 (H a * lam ξ) = 1 ∧
      lam ξ + (H a)⁻¹ ≤ 2 * lam ξ ∧ d4 (H a) (lam ξ) ≤ 2 := by
  have hi : 1 ≤ (H a)⁻¹ := (one_le_inv₀ hH₀).2 hH₁
  have hp (n : ℕ) (hn : n ≤ 4) : (H a)⁻¹ ^ n ≤ lam ξ := by
    apply (pow_le_pow_right₀ hi hn).trans
    rwa [inv_pow]
  have hlam : (H a)⁻¹ ≤ lam ξ := by simpa only [pow_one] using hp 1 (by norm_num)
  have hprod : 1 ≤ H a * lam ξ := by
    rw [← mul_inv_cancel₀ hH₀.ne']
    exact mul_le_mul_of_nonneg_left hlam hH₀.le
  have htop : H a ^ 5 * lam ξ ≤ 1 := by
    have ht := mul_le_mul_of_nonneg_left hhigh (pow_nonneg hH₀.le 5)
    rwa [mul_inv_cancel₀ (pow_ne_zero 5 hH₀.ne')] at ht
  refine ⟨?_, min_eq_left hprod, ?_, ?_⟩
  · change (H a ^ 2)⁻¹ ≤ lam ξ
    rw [← inv_pow]
    exact hp 2 (by norm_num)
  · linarith only [hlam]
  · unfold d4
    have hx : 0 ≤ H a ^ 5 * lam ξ := mul_nonneg (pow_nonneg hH₀.le _)
      (japaneseBracket_pos ξ).le
    simpa only [one_add_one_eq_two] using add_le_add_right (pow_le_one₀ hx htop (n := 4)) 1

/-- The weight with any fixed positive threshold factor saturates on the join
band once that factor is at most the inverse scale. This applies to the
localized temporal weight with threshold factor twice the plus constant. -/
theorem sourcePlusWeight_smooth_eq_exp_on_join_transition
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hB : Tendsto B atTop atTop)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hs : 0 < s)
    (hdelay : ∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ B i)
    {a : ℝ} {ξ : Space} (ha : 0 ≤ a) (hH₁ : H a ≤ 1) (hsH : s ≤ (H a)⁻¹)
    (hlow : (H a ^ 4)⁻¹ ≤ lam ξ) :
    W[hB, s⁻¹] (a, ξ) = Real.exp (f a) := by
  have hH₀ : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hi : 1 ≤ (H a)⁻¹ := (one_le_inv₀ hH₀).2 hH₁
  rw [← sourceFullExponent_eq_smoothLevelLimit ht hB]
  apply thresholdWeightPlus_eq_exp_of_all_le
  intro i hi'
  have hK := (smooth_schedule_active_bounds ht hA hB hh hh₁ hδ ha hdelay i hi').2.2.2
  have hK' : K i ≤ (H a)⁻¹ := by
    simpa only [inv_one, one_mul] using
      source_threshold_le_inv_of_le_log_rpow (C := 1) le_rfl hH₀ hH₁ hK
  rw [inv_inv]
  calc
    s * K i ≤ s * (H a)⁻¹ := mul_le_mul_of_nonneg_left hK' hs.le
    _ ≤ (H a)⁻¹ ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hsH (inv_nonneg.mpr hH₀.le)
    _ ≤ (H a)⁻¹ ^ 3 := pow_le_pow_right₀ hi (by norm_num)
    _ = H a * (H a ^ 4)⁻¹ := by
      calc
        _ = (H a)⁻¹ ^ 3 * (H a * (H a)⁻¹) := by rw [mul_inv_cancel₀ hH₀.ne', mul_one]
        _ = _ := by rw [← inv_pow, pow_succ ((H a)⁻¹) 3]; ring
    _ ≤ H a * lam ξ := mul_le_mul_of_nonneg_left hlow hH₀.le

private theorem join_time_factor {l D d : ℝ} (hl : 0 < l) (hd : d ≤ D / l) :
    l ^ (1 / 4 : ℝ) * d ≤ D * l ^ (-(3 / 4) : ℝ) := by
  calc
    _ ≤ l ^ (1 / 4 : ℝ) * (D / l) :=
      mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg hl.le _)
    _ = D * l ^ (-(3 / 4) : ℝ) := by
      rw [show (-(3 / 4) : ℝ) = 1 / 4 - 1 by norm_num, Real.rpow_sub hl, Real.rpow_one]
      ring

/-- Pointwise ratios of the two time-commutator multipliers in the
fourth-order comparison profile. The first ratio divides by the actual
temporal input multiplier `(lam + H⁻¹)⁻¹`, retaining the factor two from
the product rule. The second ratio uses the undifferentiated input. -/
theorem join_time_derivative_multiplier_ratios (rate : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ scale : ℝ, 0 < scale → ∀ z : ST, 1 ≤ Log[scale, rate] z.1 →
      sourceTimeWeight Scale[scale, rate] z.1 * (lam z.2)⁻¹ * d4 (Scale[scale, rate] z.1) (lam z.2) *
          ‖2 * joinSymbolDt scale rate z‖ ≤
        (8 * D * Log[scale, rate] z.1 ^ (-(3 / 4) : ℝ)) * (lam z.2 + (Scale[scale, rate] z.1)⁻¹)⁻¹ ∧
      sourceTimeWeight Scale[scale, rate] z.1 * (lam z.2)⁻¹ * d4 (Scale[scale, rate] z.1) (lam z.2) *
          ‖joinSymbolDtt scale rate z‖ ≤ 2 * D * Log[scale, rate] z.1 ^ (-(3 / 4) : ℝ) := by
  obtain ⟨D, hD, hderiv⟩ := exists_joinSymbol_time_derivative_bounds rate
  refine ⟨D, hD, fun scale hh z hL ↦ ?_⟩
  have hl : 0 < Log[scale, rate] z.1 := zero_lt_one.trans_le hL
  have hH₀ : 0 < Scale[scale, rate] z.1 := mul_pos hh (Real.exp_pos _)
  have hH₁ := (join_scale_lt_one hl hH₀).le
  have hrate : 0 ≤ Log[scale, rate] z.1 ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg hl.le _
  by_cases hband : (Scale[scale, rate] z.1 ^ 4)⁻¹ ≤ lam z.2 ∧ lam z.2 ≤ (Scale[scale, rate] z.1 ^ 5)⁻¹
  · have ⟨_, _, hμ, hd4⟩ := join_transition_weight_bounds hH₀ hH₁ hband.1 hband.2
    obtain ⟨hd, hdd⟩ := hderiv scale hh z hL
    have hlam := japaneseBracket_pos z.2
    have hμ₀ : 0 < lam z.2 + (Scale[scale, rate] z.1)⁻¹ := add_pos hlam (inv_pos.mpr hH₀)
    have hlow : (lam z.2)⁻¹ ≤ 2 * (lam z.2 + (Scale[scale, rate] z.1)⁻¹)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hμ₀]
      calc
        _ ≤ (lam z.2)⁻¹ * (2 * lam z.2) :=
          mul_le_mul_of_nonneg_left hμ (inv_nonneg.mpr hlam.le)
        _ = 2 := by rw [mul_left_comm, inv_mul_cancel₀ hlam.ne', mul_one]
    have hlam₁ : (lam z.2)⁻¹ ≤ 1 := (inv_le_one₀ hlam).2 (one_le_japaneseBracket z.2)
    have htime (d : ℝ) (hd : d ≤ D / Log[scale, rate] z.1) :
        sourceTimeWeight Scale[scale, rate] z.1 * d ≤ D * Log[scale, rate] z.1 ^ (-(3 / 4) : ℝ) :=
      join_time_factor hl hd
    have hfour : 0 ≤ d4 (Scale[scale, rate] z.1) (lam z.2) := by unfold d4; positivity
    refine ⟨?_, ?_⟩
    · rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        _ = (sourceTimeWeight Scale[scale, rate] z.1 * ‖joinSymbolDt scale rate z‖) *
            (2 * ((lam z.2)⁻¹ * d4 (Scale[scale, rate] z.1) (lam z.2))) := by ring
        _ ≤ (D * Log[scale, rate] z.1 ^ (-(3 / 4) : ℝ)) *
            (2 * ((2 * (lam z.2 + (Scale[scale, rate] z.1)⁻¹)⁻¹) * 2)) := by
          apply mul_le_mul (htime _ hd) _ (by positivity) (mul_nonneg hD hrate)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hlow hd4 hfour (by positivity)) (by norm_num)
        _ = _ := by ring
    · calc
        _ = (sourceTimeWeight Scale[scale, rate] z.1 * ‖joinSymbolDtt scale rate z‖) *
            ((lam z.2)⁻¹ * d4 (Scale[scale, rate] z.1) (lam z.2)) := by ring
        _ ≤ (D * Log[scale, rate] z.1 ^ (-(3 / 4) : ℝ)) * (1 * 2) :=
          mul_le_mul (htime _ hdd) (mul_le_mul hlam₁ hd4 hfour zero_le_one)
            (by positivity) (mul_nonneg hD hrate)
        _ = _ := by ring
  · have hout : lam z.2 < (Scale[scale, rate] z.1 ^ 4)⁻¹ ∨ (Scale[scale, rate] z.1 ^ 5)⁻¹ < lam z.2 := by
      by_contra! hn
      exact hband hn
    obtain ⟨hd, hdd⟩ := joinSymbol_time_derivatives_eq_zero hh hl hout
    simp only [hd, hdd, mul_zero, norm_zero]
    have hsum : 0 ≤ lam z.2 + (Scale[scale, rate] z.1)⁻¹ :=
      add_nonneg (japaneseBracket_pos z.2).le (inv_nonneg.mpr hH₀.le)
    exact ⟨mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD) hrate)
      (inv_nonneg.mpr hsum), mul_nonneg (mul_nonneg (by norm_num) hD) hrate⟩

private theorem measurable_join_scale (h δ : ℝ) : Measurable (sourceScheduleScale h δ) :=
  (show Continuous (sourceScheduleScale h δ) by unfold sourceScheduleScale; fun_prop).measurable

private theorem measurable_join_frequency : Measurable (fun z : ST ↦ lam z.2) :=
  lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd

private theorem aestronglyMeasurable_join_time_derivatives {μ : Measure ST}
    (hh : 0 < h) (hL : ∀ᵐ z ∂μ, 0 < L z.1) :
    AEStronglyMeasurable (joinSymbolDt h δ) μ ∧
      AEStronglyMeasurable (joinSymbolDtt h δ) μ := by
  have hl : Measurable (fun z : ST ↦ L z.1) := Real.measurable_log.comp ((measurable_join_scale h δ).comp measurable_fst).inv
  have hu := Real.measurable_log.comp measurable_join_frequency
  have hq := (hu.div hl).sub (measurable_const (a := (4 : ℝ)))
  have hv := (hu.mul_const δ).neg.div (hl.pow_const (2 : ℕ))
  have hw := ((hu.const_mul 2).mul_const (δ ^ 2)).div (hl.pow_const (3 : ℕ))
  have hd := ((measurable_deriv joinCutoff).comp hq).mul hv
  have hdd := (((measurable_deriv (deriv joinCutoff)).comp hq).mul
    (hv.pow_const (2 : ℕ))).add (((measurable_deriv joinCutoff).comp hq).mul hw)
  exact ⟨(aestronglyMeasurable_congr
    (hL.mono fun z hz ↦ joinSymbolDt_eq hh hz.ne')).mpr hd.aestronglyMeasurable,
    (aestronglyMeasurable_congr
      (hL.mono fun z hz ↦ joinSymbolDtt_eq hh hz.ne')).mpr hdd.aestronglyMeasurable⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "DProfile" =>
  (fun (F : ST → E) z ↦ sourceD4Profile H (fun y : ST ↦ Real.exp (f (Prod.fst y)))
    (fun y : ST ↦ (lam (Prod.snd y))⁻¹ • F y) z)

private theorem norm_join_comparison_le {z : ST} {b c m : ℝ} {v : E} {F : ST → E}
    (hF : F z = m • v) (hb : 0 ≤ b) (hL : 0 ≤ L z.1)
    (hm : sourceTimeWeight H z.1 * (lam z.2)⁻¹ * d4 (H z.1) (lam z.2) * ‖m‖ ≤ c * b) :
    ‖DProfile F z‖ ≤ c * ‖(Real.exp (f z.1) * b) • v‖ := by
  have ht : 0 ≤ sourceTimeWeight H z.1 := Real.rpow_nonneg hL _
  have hd : 0 ≤ d4 (H z.1) (lam z.2) := by unfold d4; positivity
  have hi : 0 ≤ (lam z.2)⁻¹ := inv_nonneg.mpr (japaneseBracket_pos z.2).le
  simp only [sourceD4Profile, hF, norm_smul]
  rw [Real.norm_of_nonneg ht, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hd),
    Real.norm_of_nonneg hi, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hb)]
  calc
    _ = (sourceTimeWeight H z.1 * (lam z.2)⁻¹ * d4 (H z.1) (lam z.2) * ‖m‖) *
        (Real.exp (f z.1) * ‖v‖) := by ring
    _ ≤ (c * b) * (Real.exp (f z.1) * ‖v‖) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by ring

private theorem norm_source_profiles_le_join_comparison {W : ST → ℝ}
    (F : ST → E) (z : ST) (hW₀ : 0 ≤ W z) (hW : W z ≤ Real.exp (f z.1)) :
    ‖sourceX0Profile H W F z‖ ≤ ‖DProfile F z‖ ∧
      ‖sourceHighProfile H f F z‖ ≤ ‖DProfile F z‖ := by
  have hi : 0 ≤ (lam z.2)⁻¹ := inv_nonneg.mpr (japaneseBracket_pos z.2).le
  have hd : 1 ≤ d4 (H z.1) (lam z.2) := by
    unfold d4
    exact le_add_of_nonneg_right (by positivity)
  have hmul : 0 ≤ Real.exp (f z.1) * d4 (H z.1) (lam z.2) := by positivity
  constructor
  · simp only [sourceX0Profile, sourceD4Profile, norm_smul]
    rw [Real.norm_of_nonneg (mul_nonneg hW₀ hi), Real.norm_of_nonneg hmul,
      Real.norm_of_nonneg hi]
    have hc : W z ≤ Real.exp (f z.1) * d4 (H z.1) (lam z.2) :=
      hW.trans (le_mul_of_one_le_right (Real.exp_nonneg _) hd)
    calc
      _ = ‖sourceTimeWeight H z.1‖ * (W z * (lam z.2)⁻¹ * ‖F z‖) := by ring
      _ ≤ ‖sourceTimeWeight H z.1‖ *
          ((Real.exp (f z.1) * d4 (H z.1) (lam z.2)) * (lam z.2)⁻¹ * ‖F z‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hi) (norm_nonneg _))
          (norm_nonneg _)
      _ = _ := by ring
  · by_cases hz : z ∈ sourceHighSet H
    · rw [sourceHighProfile, indicator_of_mem hz]
      have hp : 0 ≤ H z.1 ^ 20 * lam z.2 ^ 3 :=
        mul_nonneg ((show Even (20 : ℕ) from ⟨10, rfl⟩).pow_nonneg _)
          (pow_nonneg (japaneseBracket_pos z.2).le _)
      have hc : H z.1 ^ 20 * lam z.2 ^ 3 ≤ d4 (H z.1) (lam z.2) * (lam z.2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (japaneseBracket_pos z.2), d4]
        calc
          _ = (H z.1 ^ 5 * lam z.2) ^ 4 := by ring
          _ ≤ _ := le_add_of_nonneg_left zero_le_one
      simp only [sourceD4Profile, norm_smul]
      rw [Real.norm_of_nonneg hmul, Real.norm_of_nonneg hi,
        Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hp)]
      calc
        _ = (‖sourceTimeWeight H z.1‖ * (Real.exp (f z.1) * ‖F z‖)) *
            (H z.1 ^ 20 * lam z.2 ^ 3) := by ring
        _ ≤ (‖sourceTimeWeight H z.1‖ * (Real.exp (f z.1) * ‖F z‖)) *
            (d4 (H z.1) (lam z.2) * (lam z.2)⁻¹) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
        _ = _ := by ring
    · rw [sourceHighProfile, indicator_of_notMem hz, norm_zero]
      exact norm_nonneg _

private theorem memLp_and_lpNorm_le_of_norm_le {μ : Measure ST} {U V : ST → E} {c : ℝ}
    (hc : 0 ≤ c) (hU : AEStronglyMeasurable U μ) (hV : MemLp V 2 μ)
    (h : ∀ᵐ z ∂μ, ‖U z‖ ≤ c * ‖V z‖) :
    MemLp U 2 μ ∧ lpNorm U 2 μ ≤ c * lpNorm V 2 μ := by
  have hmajor := hV.const_smul c
  have hcmp : ∀ᵐ z ∂μ, ‖U z‖ ≤ ‖(c • V) z‖ := by
    filter_upwards [h] with z hz
    simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc] using hz
  refine ⟨hmajor.of_le hU hcmp, ?_⟩
  calc
    _ ≤ lpNorm (c • V) 2 μ := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono hmajor.eLpNorm_ne_top (eLpNorm_mono_ae hU hcmp)
    _ = _ := by rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hc]

private theorem sourceX_le_of_join_comparison {μ : Measure ST} {W : ST → ℝ}
    {F V : ST → E} {c : ℝ} (hc : 0 ≤ c) (hW : Measurable W) (hf : Measurable f)
    (hF : AEStronglyMeasurable F μ) (hV : MemLp V 2 μ)
    (hWle : ∀ᵐ z ∂μ, 0 ≤ W z ∧ W z ≤ Real.exp (f z.1))
    (hcmp : ∀ᵐ z ∂μ, ‖DProfile F z‖ ≤ c * ‖V z‖) :
    MemLp (sourceX0Profile H W F) 2 μ ∧ MemLp (sourceHighProfile H f F) 2 μ ∧
      sourceX μ H f W F ≤ (2 * c) * lpNorm V 2 μ := by
  have hH := measurable_join_scale h δ
  have htime : Measurable (fun z : ST ↦ sourceTimeWeight H z.1) :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 4 : ℝ))).measurable.comp
      (Real.measurable_log.comp (hH.comp measurable_fst).inv)
  have h0 : AEStronglyMeasurable (sourceX0Profile H W F) μ :=
    htime.aestronglyMeasurable.smul
      ((hW.mul measurable_join_frequency.inv).aestronglyMeasurable.smul hF)
  have hHigh : AEStronglyMeasurable (sourceHighProfile H f F) μ := by
    have hcoef := (Real.continuous_exp.measurable.comp (hf.comp measurable_fst)).mul
      (((hH.comp measurable_fst).pow_const (20 : ℕ)).mul
        (measurable_join_frequency.pow_const (3 : ℕ)))
    exact (htime.aestronglyMeasurable.smul (hcoef.aestronglyMeasurable.smul hF)).indicator
      (measurableSet_sourceHighSet hH)
  have hboth : ∀ᵐ z ∂μ, ‖sourceX0Profile H W F z‖ ≤ c * ‖V z‖ ∧
      ‖sourceHighProfile H f F z‖ ≤ c * ‖V z‖ := by
    filter_upwards [hWle, hcmp] with z hw hz
    obtain ⟨h₀, h₁⟩ := norm_source_profiles_le_join_comparison F z hw.1 hw.2
    exact ⟨h₀.trans hz, h₁.trans hz⟩
  obtain ⟨hm₀, hn₀⟩ := memLp_and_lpNorm_le_of_norm_le hc h0 hV (hboth.mono fun _ hz ↦ hz.1)
  obtain ⟨hm₁, hn₁⟩ := memLp_and_lpNorm_le_of_norm_le hc hHigh hV (hboth.mono fun _ hz ↦ hz.2)
  refine ⟨hm₀, hm₁, ?_⟩
  unfold sourceX sourceX0 sourceXHigh
  rw [mul_assoc, two_mul]
  exact add_le_add hn₀ hn₁

private theorem memLp_sourceX_add_le {μ : Measure ST} {scale exponent : ℝ → ℝ} {W : ST → ℝ}
    {u v : ST → E} (h₀ : MemLp (sourceX0Profile scale W u) 2 μ)
    (h₁ : MemLp (sourceHighProfile scale exponent u) 2 μ)
    (hv₀ : MemLp (sourceX0Profile scale W v) 2 μ)
    (hv₁ : MemLp (sourceHighProfile scale exponent v) 2 μ) :
    MemLp (sourceX0Profile scale W (u + v)) 2 μ ∧
      MemLp (sourceHighProfile scale exponent (u + v)) 2 μ ∧
      sourceX μ scale exponent W (u + v) ≤ sourceX μ scale exponent W u + sourceX μ scale exponent W v := by
  have hlow : sourceX0Profile scale W (u + v) = sourceX0Profile scale W u + sourceX0Profile scale W v := by
    funext z
    simp only [sourceX0Profile, Pi.add_apply, smul_add]
  have hhigh : sourceHighProfile scale exponent (u + v) =
      sourceHighProfile scale exponent u + sourceHighProfile scale exponent v := by
    funext z
    by_cases hz : z ∈ sourceHighSet scale
    · simp only [sourceHighProfile, indicator_of_mem hz, Pi.add_apply, smul_add]
    · simp only [sourceHighProfile, indicator_of_notMem hz, Pi.add_apply, add_zero]
  refine ⟨hlow ▸ h₀.add hv₀, hhigh ▸ h₁.add hv₁, ?_⟩
  unfold sourceX sourceX0 sourceXHigh
  rw [hlow, hhigh]
  calc
    _ ≤ (lpNorm (sourceX0Profile scale W u) 2 μ + lpNorm (sourceX0Profile scale W v) 2 μ) +
        (lpNorm (sourceHighProfile scale exponent u) 2 μ + lpNorm (sourceHighProfile scale exponent v) 2 μ) :=
      add_le_add (lpNorm_add_le h₀ (by norm_num)) (lpNorm_add_le h₁ (by norm_num))
    _ = _ := by ring

/-- The logarithmic and threshold requirements for the time commutator hold
at every sufficiently late starting time of the exponential schedule. -/
theorem eventually_join_order_gain_tail (hh : 0 < h) (hδ : 0 < δ) (hs : 0 < s) :
    ∀ᶠ a in atTop, 0 ≤ a ∧ 1 ≤ L a ∧ s ≤ (H a)⁻¹ := by
  filter_upwards [eventually_ge_atTop
    (max 0 ((max 1 (Real.log s) - Real.log h⁻¹) / δ))] with a ha
  have ha₀ := (le_max_left _ _).trans ha
  have harg := (div_le_iff₀ hδ).1 ((le_max_right _ _).trans ha)
  have hlog : max 1 (Real.log s) ≤ L a := by
    change max 1 (Real.log s) ≤ Real.log (H a)⁻¹
    rw [log_inv_sourceScheduleScale hh, mul_comm δ a]
    linarith only [harg]
  have hp : 0 < (H a)⁻¹ := inv_pos.mpr (mul_pos hh (Real.exp_pos _))
  exact ⟨ha₀, (le_max_left _ _).trans hlog,
    (Real.strictMonoOn_log.le_iff_le hs hp).1 ((le_max_right _ _).trans hlog)⟩

/-- The two pure time commutator terms are in the actual source space and gain `L(aStar)^(-3/4)`
from the localized temporal estimates (9.27). The input threshold factor `s` can be chosen as twice
the plus constant. The constant is independent of the starting time and of both input profiles. -/
theorem memLp_sourceX_join_time_terms
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hlim : Tendsto A atTop atTop)
    (hB : Tendsto B atTop atTop)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hs : 0 < s)
    (hdelay : ∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ B i) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {aStar : ℝ} {μ : Measure ST},
      0 ≤ aStar → 1 ≤ L aStar → s ≤ (H aStar)⁻¹ → (∀ᵐ z ∂μ, aStar ≤ z.1) →
      ∀ {w wDt : ST → E}, AEStronglyMeasurable w μ → AEStronglyMeasurable wDt μ →
      let V := fun z ↦ W[hB, s⁻¹] z • w z
      let VDt := fun z ↦ (W[hB, s⁻¹] z * (lam z.2 + (H z.1)⁻¹)⁻¹) • wDt z
      MemLp V 2 μ → MemLp VDt 2 μ →
      let G := fun z ↦ (2 * joinSymbolDt h δ z) • wDt z
      let J := fun z ↦ joinSymbolDtt h δ z • w z
      (MemLp (sourceX0Profile H W[hB, C] G) 2 μ ∧
        MemLp (sourceHighProfile H f G) 2 μ ∧
        sourceX μ H f W[hB, C] G ≤ (D * L aStar ^ (-(3 / 4) : ℝ)) * lpNorm VDt 2 μ) ∧
      (MemLp (sourceX0Profile H W[hB, C] J) 2 μ ∧
        MemLp (sourceHighProfile H f J) 2 μ ∧
        sourceX μ H f W[hB, C] J ≤ (D * L aStar ^ (-(3 / 4) : ℝ)) * lpNorm V 2 μ) ∧
      (MemLp (sourceX0Profile H W[hB, C] (G + J)) 2 μ ∧
        MemLp (sourceHighProfile H f (G + J)) 2 μ ∧
        sourceX μ H f W[hB, C] (G + J) ≤
          (D * L aStar ^ (-(3 / 4) : ℝ)) * (lpNorm V 2 μ + lpNorm VDt 2 μ)) := by
  obtain ⟨D, hD, hratio⟩ := join_time_derivative_multiplier_ratios δ
  refine ⟨16 * D, mul_nonneg (by norm_num) hD, ?_⟩
  intro aStar μ haStar hlStar hsStar ha w wDt hw hwDt V VDt hV hVDt G J
  have hLle : ∀ᵐ z ∂μ, L aStar ≤ L z.1 := by
    filter_upwards [ha] with z hz
    simp only [log_inv_sourceScheduleScale hh]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hz hδ.le) _
  have hL : ∀ᵐ z ∂μ, 0 < L z.1 :=
    hLle.mono fun _ hz ↦ zero_lt_one.trans_le (hlStar.trans hz)
  have hH₀ (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hW := measurable_pos_smooth_schedule_thresholdWeight ht hB K γ h δ C⁻¹
  have hf : Measurable f :=
    (contDiff_smoothLevelLimit γ (δ / 32) ht hlim).continuous.measurable
  have hWle : ∀ᵐ z ∂μ, 0 ≤ W[hB, C] z ∧ W[hB, C] z ≤ Real.exp (f z.1) :=
    ha.mono fun z hz ↦ ⟨(hW.2 z).le,
      sourcePlusWeight_smooth_le_exp ht hA hB hδ.le z (haStar.trans hz)⟩
  obtain ⟨hm, hdd⟩ := aestronglyMeasurable_join_time_derivatives hh hL
  have hG : AEStronglyMeasurable G μ := hm.const_mul 2 |>.smul hwDt
  have hJ : AEStronglyMeasurable J μ := hdd.smul hw
  let c := 8 * D * L aStar ^ (-(3 / 4) : ℝ)
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (by norm_num) hD)
    (Real.rpow_nonneg (zero_le_one.trans hlStar) _)
  have hcmp : ∀ᵐ z ∂μ, ‖DProfile G z‖ ≤ c * ‖VDt z‖ ∧ ‖DProfile J z‖ ≤ c * ‖V z‖ := by
    filter_upwards [ha, hLle] with z haz hlz
    have hl : 0 < L z.1 := zero_lt_one.trans_le (hlStar.trans hlz)
    have hscale := (join_scale_lt_one hl (hH₀ _)).le
    have hμ : 0 ≤ (lam z.2 + (H z.1)⁻¹)⁻¹ := inv_nonneg.mpr
      (add_nonneg (japaneseBracket_pos _).le (inv_nonneg.mpr (hH₀ _).le))
    by_cases hb : (H z.1 ^ 4)⁻¹ ≤ lam z.2 ∧ lam z.2 ≤ (H z.1 ^ 5)⁻¹
    · have hHa : H z.1 ≤ H aStar := by
        apply mul_le_mul_of_nonneg_left _ hh.le
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left haz (neg_nonpos.mpr hδ.le))
      have hsH := hsStar.trans (inv_anti₀ (hH₀ _) hHa)
      have hsat := sourcePlusWeight_smooth_eq_exp_on_join_transition (γ := γ)
        ht hA hB hh hh₁ hδ hs hdelay (haStar.trans haz) hscale hsH hb.1
      have hdec := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hlStar) hlz
        (by norm_num : (-(3 / 4) : ℝ) ≤ 0)
      have hcz : 8 * D * L z.1 ^ (-(3 / 4) : ℝ) ≤ c :=
        mul_le_mul_of_nonneg_left hdec (mul_nonneg (by norm_num) hD)
      obtain ⟨hfirst, hsecond⟩ := hratio h hh z (hlStar.trans hlz)
      have hsecond' : 2 * D * L z.1 ^ (-(3 / 4) : ℝ) ≤ c :=
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 8) hD)
          (Real.rpow_nonneg hl.le _)).trans hcz
      have hGz := norm_join_comparison_le (γ := γ) (A := A) (t := t) (v := wDt z) (F := G) (m := 2 * joinSymbolDt h δ z)
        rfl hμ hl.le (hfirst.trans (mul_le_mul_of_nonneg_right hcz hμ))
      have hJz := norm_join_comparison_le (γ := γ) (A := A) (t := t) (v := w z) (c := c) (F := J) (m := joinSymbolDtt h δ z)
        rfl zero_le_one hl.le (hsecond.trans (by simpa only [mul_one] using hsecond'))
      change ‖DProfile G z‖ ≤ c * ‖(W[hB, s⁻¹] z * _) • wDt z‖ ∧
        ‖DProfile J z‖ ≤ c * ‖W[hB, s⁻¹] z • w z‖
      rw [hsat]
      rw [mul_one] at hJz
      exact ⟨hGz, hJz⟩
    · have hout : lam z.2 < (H z.1 ^ 4)⁻¹ ∨ (H z.1 ^ 5)⁻¹ < lam z.2 := by
        by_contra! hn
        exact hb hn
      obtain ⟨hg, hj⟩ := joinSymbol_time_derivatives_eq_zero hh hl hout
      simp only [G, J, sourceD4Profile, hg, hj, mul_zero, zero_smul, smul_zero, norm_zero]
      exact ⟨mul_nonneg hc (norm_nonneg _), mul_nonneg hc (norm_nonneg _)⟩
  obtain ⟨hG₀, hG₁, hGn⟩ := sourceX_le_of_join_comparison hc hW.1 hf hG hVDt hWle
    (hcmp.mono fun _ hz ↦ hz.1)
  obtain ⟨hJ₀, hJ₁, hJn⟩ := sourceX_le_of_join_comparison hc hW.1 hf hJ hV hWle
    (hcmp.mono fun _ hz ↦ hz.2)
  have hc' : 2 * c = 16 * D * L aStar ^ (-(3 / 4) : ℝ) := by dsimp only [c]; ring
  rw [hc'] at hGn hJn
  obtain ⟨hS₀, hS₁, hSn⟩ := memLp_sourceX_add_le hG₀ hG₁ hJ₀ hJ₁
  refine ⟨⟨hG₀, hG₁, hGn⟩, ⟨hJ₀, hJ₁, hJn⟩, hS₀, hS₁, hSn.trans ?_⟩
  rw [mul_add, add_comm (16 * D * L aStar ^ (-(3 / 4) : ℝ) * lpNorm V 2 μ)]
  exact add_le_add hGn hJn

end NLW
