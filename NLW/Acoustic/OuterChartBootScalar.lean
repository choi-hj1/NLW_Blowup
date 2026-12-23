module

public import NLW.Acoustic.OutgoingTwoLevelBootstrap

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrals of logarithmic powers in the outgoing bootstrap

Proposition 4.6, Steps 4 and 5 of the proof: the integrals from `s₀ = ε² R₀` of powers of `L_s = 1 +
log (s / s₀)` against the weights occurring for the known sources and for the quadratic products.
The latter are bounded uniformly since `R₀^(1/4) / √R₀ ≤ 1`.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped Topology

section Log

variable {ε R₀ s t : ℝ}

theorem one_le_outgoingLog (hε : 0 < ε) (hR : 0 < R₀) (ht : ε ^ 2 * R₀ ≤ t) :
    1 ≤ outgoingBootstrapLog ε R₀ t := by
  have h := Real.log_nonneg ((one_le_div (mul_pos (sq_pos_of_pos hε) hR)).mpr ht)
  unfold outgoingBootstrapLog
  linarith only [h]

theorem outgoingLog_mono (hε : 0 < ε) (hR : 0 < R₀) (ht : ε ^ 2 * R₀ ≤ t) (hts : t ≤ s) :
    outgoingBootstrapLog ε R₀ t ≤ outgoingBootstrapLog ε R₀ s := by
  have h₀ := mul_pos (sq_pos_of_pos hε) hR
  have h := Real.log_le_log (div_pos (h₀.trans_le ht) h₀) (div_le_div_of_nonneg_right hts h₀.le)
  unfold outgoingBootstrapLog
  linarith only [h]

theorem continuousOn_outgoingLog (hε : 0 < ε) (hR : 0 < R₀) (s : ℝ) :
    ContinuousOn (outgoingBootstrapLog ε R₀) (Icc (ε ^ 2 * R₀) s) := by
  have h₀ := mul_pos (sq_pos_of_pos hε) hR
  exact continuousOn_const.add ((continuousOn_id.div_const _).log fun t ht ↦
    (div_pos (h₀.trans_le ht.1) h₀).ne')

theorem continuousOn_outgoingCap (j : ℕ) (hε : 0 < ε) (hR : 0 < R₀) (s : ℝ) :
    ContinuousOn (outgoingBootstrapCap j ε R₀) (Icc (ε ^ 2 * R₀) s) :=
  continuousOn_const.mul ((continuousOn_outgoingLog hε hR s).pow _)

theorem outgoingCap_pos (j : ℕ) (hε : 0 < ε) (hR : 0 < R₀) (ht : ε ^ 2 * R₀ ≤ t) :
    0 < outgoingBootstrapCap j ε R₀ t :=
  mul_pos (Real.rpow_pos_of_pos hR _) (pow_pos (zero_lt_one.trans_le (one_le_outgoingLog hε hR ht)) _)

/-- The known source integrates to one more logarithm. -/
theorem integral_outgoingLog_pow_div_le (n : ℕ) (hε : 0 < ε) (hR : 0 < R₀) (hs : ε ^ 2 * R₀ ≤ s) :
    IntervalIntegrable (fun t ↦ outgoingBootstrapLog ε R₀ t ^ n / t) volume (ε ^ 2 * R₀) s ∧
      (∫ t in (ε ^ 2 * R₀)..s, outgoingBootstrapLog ε R₀ t ^ n / t) ≤
        outgoingBootstrapLog ε R₀ s ^ (n + 1) := by
  have h₀ := mul_pos (sq_pos_of_pos hε) hR
  have hc : ContinuousOn (fun t ↦ outgoingBootstrapLog ε R₀ t ^ n / t) (Icc (ε ^ 2 * R₀) s) :=
    ((continuousOn_outgoingLog hε hR s).pow n).div continuousOn_id fun t ht ↦ (h₀.trans_le ht.1).ne'
  have hi : IntervalIntegrable (fun t ↦ outgoingBootstrapLog ε R₀ t ^ n / t) volume
      (ε ^ 2 * R₀) s := (hc.mono (uIcc_of_le hs).le).intervalIntegrable
  refine ⟨hi, ?_⟩
  have hd (t : ℝ) (ht : t ∈ uIcc (ε ^ 2 * R₀) s) :
      HasDerivAt (fun t ↦ outgoingBootstrapLog ε R₀ t ^ (n + 1) / (n + 1))
        (outgoingBootstrapLog ε R₀ t ^ n / t) t := by
    rw [uIcc_of_le hs] at ht
    have htp := h₀.trans_le ht.1
    have hl : HasDerivAt (outgoingBootstrapLog ε R₀) (1 / t) t := by
      have h := (((hasDerivAt_id' t).div_const (ε ^ 2 * R₀)).log
        (div_pos htp h₀).ne').const_add 1
      refine h.congr_deriv ?_
      field_simp
    refine ((hl.fun_pow (n + 1)).div_const (n + 1 : ℝ)).congr_deriv ?_
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have h₁ := one_le_outgoingLog hε hR le_rfl
  have h₂ := one_le_outgoingLog hε hR hs
  have h₃ : 0 ≤ outgoingBootstrapLog ε R₀ (ε ^ 2 * R₀) ^ (n + 1) / ((n : ℝ) + 1) := by positivity
  have h₄ : outgoingBootstrapLog ε R₀ s ^ (n + 1) / ((n : ℝ) + 1) ≤
      outgoingBootstrapLog ε R₀ s ^ (n + 1) :=
    div_le_self (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg n))
  linarith only [h₃, h₄]

end Log

private theorem integral_rpow_decay {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : 0 < p) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (-p - 1)) volume a b ∧
      (∫ t in a..b, t ^ (-p - 1)) ≤ a ^ (-p) / p := by
  have h0 : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]
    exact fun h ↦ (ha.trans_le h.1).ne rfl
  refine ⟨intervalIntegral.intervalIntegrable_rpow (Or.inr h0), ?_⟩
  rw [integral_rpow (Or.inr ⟨by linarith only [hp], h0⟩), sub_add_cancel]
  have h₁ : 0 ≤ b ^ (-p) := Real.rpow_nonneg (ha.le.trans hab) _
  rw [div_neg, ← neg_div, neg_sub]
  exact div_le_div_of_nonneg_right (by linarith only [h₁]) hp.le

/-- The size of the bootstrap allowance in powers of time. -/
@[expose] noncomputable def outgoingCapConstant (j : ℕ) : ℝ :=
  1 + ((2 * (j + 3) ^ 2).factorial : ℝ) / (1 / 8) ^ (2 * (j + 3) ^ 2) * Real.exp (1 / 8)

theorem one_le_outgoingCapConstant (j : ℕ) : 1 ≤ outgoingCapConstant j :=
  le_add_of_nonneg_right (by positivity)

variable {ε R₀ s t : ℝ}

private theorem cap_le (j : ℕ) (hε : 0 < ε) (hR : 1 ≤ R₀) (ht : ε ^ 2 * R₀ ≤ t) :
    outgoingBootstrapCap j ε R₀ t ≤
      R₀ ^ (1 / 8 : ℝ) * outgoingCapConstant j * (t / (ε ^ 2 * R₀)) ^ (1 / 8 : ℝ) := by
  have h₀ := mul_pos (sq_pos_of_pos hε) (zero_lt_one.trans_le hR)
  refine (outgoingBootstrapCap_le_rpow j (θ := 1 / 8) hε hR ht (by norm_num)).trans ?_
  have h₁ : 0 ≤ (t / (ε ^ 2 * R₀)) ^ (1 / 8 : ℝ) :=
    Real.rpow_nonneg (div_nonneg (h₀.le.trans ht) h₀.le) _
  have h₂ : 0 ≤ R₀ ^ (1 / 8 : ℝ) := Real.rpow_nonneg (zero_le_one.trans hR) _
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ h₂) h₁
  exact le_add_of_nonneg_left zero_le_one

/-- `R₀^(1/4) ε ∫ L^(2D) t^(-3/2) dt` is bounded. -/
theorem integral_outgoingCap_sq_le (j : ℕ) (hε : 0 < ε) (hR : 1 ≤ R₀) (hs : ε ^ 2 * R₀ ≤ s) :
    IntervalIntegrable (fun t ↦ ε * outgoingBootstrapCap j ε R₀ t ^ 2 / (t * √t)) volume
        (ε ^ 2 * R₀) s ∧
      (∫ t in (ε ^ 2 * R₀)..s, ε * outgoingBootstrapCap j ε R₀ t ^ 2 / (t * √t)) ≤
        4 * outgoingCapConstant j ^ 2 := by
  have hRp := zero_lt_one.trans_le hR
  have h₀ := mul_pos (sq_pos_of_pos hε) hRp
  set a := ε ^ 2 * R₀ with ha
  set Q := outgoingCapConstant j
  have hc : ContinuousOn (fun t ↦ ε * outgoingBootstrapCap j ε R₀ t ^ 2 / (t * √t)) (Icc a s) :=
    (continuousOn_const.mul ((continuousOn_outgoingCap j hε hRp s).pow 2)).div
      (continuousOn_id.mul Real.continuous_sqrt.continuousOn) fun t ht ↦
        (mul_pos (h₀.trans_le ht.1) (Real.sqrt_pos.mpr (h₀.trans_le ht.1))).ne'
  have hi := (hc.mono (uIcc_of_le hs).le).intervalIntegrable (μ := volume)
  refine ⟨hi, ?_⟩
  obtain ⟨hj, hle⟩ := integral_rpow_decay (p := 1 / 4) h₀ hs (by norm_num)
  let B := ε * (R₀ ^ (1 / 4 : ℝ) * Q ^ 2) * a ^ (-(1 / 4) : ℝ)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hpt (t : ℝ) (ht : t ∈ Icc a s) : ε * outgoingBootstrapCap j ε R₀ t ^ 2 / (t * √t) ≤
      B * t ^ (-(1 / 4) - 1 : ℝ) := by
    have htp := h₀.trans_le ht.1
    have h₁ := pow_le_pow_left₀ (outgoingCap_pos j hε hRp ht.1).le (cap_le j hε hR ht.1) 2
    have e₁ : (R₀ ^ (1 / 8 : ℝ) * Q * (t / a) ^ (1 / 8 : ℝ)) ^ 2 =
        R₀ ^ (1 / 4 : ℝ) * Q ^ 2 * (t ^ (1 / 4 : ℝ) * a ^ (-(1 / 4) : ℝ)) := by
      have p₁ : (R₀ ^ (1 / 8 : ℝ)) ^ 2 = R₀ ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hRp.le]
        norm_num
      have p₂ : ((t / a) ^ (1 / 8 : ℝ)) ^ 2 = t ^ (1 / 4 : ℝ) * a ^ (-(1 / 4) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos htp h₀).le,
          Real.div_rpow htp.le h₀.le, Real.rpow_neg h₀.le, div_eq_mul_inv]
        norm_num
      rw [mul_pow, mul_pow, p₁, p₂]
    rw [e₁] at h₁
    have e₂ : t * √t = t ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      nth_rw 1 [← Real.rpow_one t]
      rw [← Real.rpow_add htp]
      norm_num
    have e₃ : t ^ (1 / 4 : ℝ) / t ^ (3 / 2 : ℝ) = t ^ (-(1 / 4) - 1 : ℝ) := by
      rw [← Real.rpow_sub htp]
      norm_num
    rw [e₂, div_le_iff₀ (Real.rpow_pos_of_pos htp _)]
    have e₄ : B * t ^ (-(1 / 4) - 1 : ℝ) * t ^ (3 / 2 : ℝ) =
        ε * (R₀ ^ (1 / 4 : ℝ) * Q ^ 2 * (t ^ (1 / 4 : ℝ) * a ^ (-(1 / 4) : ℝ))) := by
      rw [← e₃]
      have := (Real.rpow_pos_of_pos htp (3 / 2 : ℝ)).ne'
      dsimp only [B]
      field_simp
    rw [e₄]
    exact mul_le_mul_of_nonneg_left h₁ hε.le
  refine (intervalIntegral.integral_mono_on hs hi (hj.const_mul B) hpt).trans ?_
  rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hle hB).trans ?_
  have e₅ : B * (a ^ (-(1 / 4) : ℝ) / (1 / 4)) =
      4 * Q ^ 2 * (R₀ ^ (1 / 4 : ℝ) * (ε * (a ^ (-(1 / 4) : ℝ) * a ^ (-(1 / 4) : ℝ)))) := by
    dsimp only [B]
    ring
  have e₆ : ε * (a ^ (-(1 / 4) : ℝ) * a ^ (-(1 / 4) : ℝ)) = R₀ ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_add h₀, ha, Real.mul_rpow (sq_nonneg ε) hRp.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hε.le]
    have : ((2 : ℕ) : ℝ) * (-(1 / 4) + -(1 / 4)) = -1 := by norm_num
    rw [this, Real.rpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
    norm_num
  rw [e₅, e₆, ← Real.rpow_add hRp]
  have h₂ : R₀ ^ (1 / 4 + -(1 / 2) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num)
  exact mul_le_of_le_one_right (by positivity) h₂

/-- `R₀^(1/2) ε² ∫ L^(4D) t^(-2) dt` is bounded. -/
theorem integral_outgoingCap_four_le (j : ℕ) (hε : 0 < ε) (hR : 1 ≤ R₀) (hs : ε ^ 2 * R₀ ≤ s) :
    IntervalIntegrable (fun t ↦ (outgoingBootstrapCap j ε R₀ t ^ 2 * ε / t) ^ 2) volume
        (ε ^ 2 * R₀) s ∧
      (∫ t in (ε ^ 2 * R₀)..s, (outgoingBootstrapCap j ε R₀ t ^ 2 * ε / t) ^ 2) ≤
        2 * outgoingCapConstant j ^ 4 := by
  have hRp := zero_lt_one.trans_le hR
  have h₀ := mul_pos (sq_pos_of_pos hε) hRp
  set a := ε ^ 2 * R₀ with ha
  set Q := outgoingCapConstant j
  have hc : ContinuousOn (fun t ↦ (outgoingBootstrapCap j ε R₀ t ^ 2 * ε / t) ^ 2) (Icc a s) :=
    ((((continuousOn_outgoingCap j hε hRp s).pow 2).mul continuousOn_const).div
      continuousOn_id fun t ht ↦ (h₀.trans_le ht.1).ne').pow 2
  have hi := (hc.mono (uIcc_of_le hs).le).intervalIntegrable (μ := volume)
  refine ⟨hi, ?_⟩
  obtain ⟨hj, hle⟩ := integral_rpow_decay (p := 1 / 2) h₀ hs (by norm_num)
  let B := ε ^ 2 * (R₀ ^ (1 / 2 : ℝ) * Q ^ 4) * a ^ (-(1 / 2) : ℝ)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hpt (t : ℝ) (ht : t ∈ Icc a s) : (outgoingBootstrapCap j ε R₀ t ^ 2 * ε / t) ^ 2 ≤
      B * t ^ (-(1 / 2) - 1 : ℝ) := by
    have htp := h₀.trans_le ht.1
    have h₁ := pow_le_pow_left₀ (outgoingCap_pos j hε hRp ht.1).le (cap_le j hε hR ht.1) 4
    have e₁ : (R₀ ^ (1 / 8 : ℝ) * Q * (t / a) ^ (1 / 8 : ℝ)) ^ 4 =
        R₀ ^ (1 / 2 : ℝ) * Q ^ 4 * (t ^ (1 / 2 : ℝ) * a ^ (-(1 / 2) : ℝ)) := by
      have p₁ : (R₀ ^ (1 / 8 : ℝ)) ^ 4 = R₀ ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hRp.le]
        norm_num
      have p₂ : ((t / a) ^ (1 / 8 : ℝ)) ^ 4 = t ^ (1 / 2 : ℝ) * a ^ (-(1 / 2) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos htp h₀).le,
          Real.div_rpow htp.le h₀.le, Real.rpow_neg h₀.le, div_eq_mul_inv]
        norm_num
      rw [mul_pow, mul_pow, p₁, p₂]
    rw [e₁] at h₁
    have e₃ : t ^ (1 / 2 : ℝ) / t ^ 2 = t ^ (-(1 / 2) - 1 : ℝ) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_sub htp]
      norm_num
    have e₂ : (outgoingBootstrapCap j ε R₀ t ^ 2 * ε / t) ^ 2 =
        ε ^ 2 * outgoingBootstrapCap j ε R₀ t ^ 4 / t ^ 2 := by
      rw [div_pow]
      ring
    rw [e₂, div_le_iff₀ (pow_pos htp 2)]
    have e₄ : B * t ^ (-(1 / 2) - 1 : ℝ) * t ^ 2 =
        ε ^ 2 * (R₀ ^ (1 / 2 : ℝ) * Q ^ 4 * (t ^ (1 / 2 : ℝ) * a ^ (-(1 / 2) : ℝ))) := by
      rw [← e₃]
      have := (pow_pos htp 2).ne'
      dsimp only [B]
      field_simp
    rw [e₄]
    exact mul_le_mul_of_nonneg_left h₁ (sq_nonneg ε)
  refine (intervalIntegral.integral_mono_on hs hi (hj.const_mul B) hpt).trans ?_
  rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hle hB).trans ?_
  have e₅ : B * (a ^ (-(1 / 2) : ℝ) / (1 / 2)) =
      2 * Q ^ 4 * (R₀ ^ (1 / 2 : ℝ) * (ε ^ 2 * (a ^ (-(1 / 2) : ℝ) * a ^ (-(1 / 2) : ℝ)))) := by
    dsimp only [B]
    ring
  have e₆ : ε ^ 2 * (a ^ (-(1 / 2) : ℝ) * a ^ (-(1 / 2) : ℝ)) = R₀ ^ (-1 : ℝ) := by
    rw [← Real.rpow_add h₀, show (-(1 / 2) + -(1 / 2) : ℝ) = -1 by norm_num, Real.rpow_neg_one,
      Real.rpow_neg_one, ha]
    have := (sq_pos_of_pos hε).ne'
    field_simp
  rw [e₅, e₆, ← Real.rpow_add hRp]
  have h₂ : R₀ ^ (1 / 2 + -1 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num)
  exact mul_le_of_le_one_right (by positivity) h₂

/-- `R₀^(1/8) ε L^D / √t` is bounded. -/
theorem outgoingCap_div_sqrt_le (j : ℕ) (hε : 0 < ε) (hR : 1 ≤ R₀) (ht : ε ^ 2 * R₀ ≤ t) :
    ε * outgoingBootstrapCap j ε R₀ t / √t ≤
      Real.exp (1 / 2) * 2 ^ (2 * (j + 3) ^ 2) * ((2 * (j + 3) ^ 2).factorial : ℝ) := by
  refine (outgoingBootstrapCap_scaled_time_le j hε hR ht).trans ?_
  exact mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num))

end NLW
