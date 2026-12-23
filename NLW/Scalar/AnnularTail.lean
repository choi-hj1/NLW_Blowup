module

public import NLW.Statement
public import NLW.Scalar.Thresholds
public import NLW.Scalar.ShiftWeight
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import NLW.Scalar.LowCoefficient
import NLW.Scalar.ThresholdMonotone
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Reweighting separated annular errors

The fixed-time comparison in Section 9.2 uses the finite-level threshold cap to convert the
unweighted separated error into the norms of the weighted estimate.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace NLW

local notation "norm₂" => (fun f : Space → ℂ ↦ lpNorm f 2 volume)

/-- The multiplier `L^(-1/4) W₊⁻¹` on the displacement component. -/
@[expose] noncomputable def annularTailPlus (levels : Finset ℕ) (K Δ : ℕ → ℝ)
    (F₀ C H : ℝ) (ξ : Space) : ℝ :=
  (Real.log H⁻¹ ^ (1 / 4 : ℝ))⁻¹ *
    (thresholdWeightPlus levels K Δ F₀ C H (japaneseBracket ξ))⁻¹

/-- The multiplier `L^(-1/4) W₊⁻¹ r` on the velocity component. -/
@[expose] noncomputable def annularTailVelocity (levels : Finset ℕ) (K Δ : ℕ → ℝ)
    (F₀ C H : ℝ) (ξ : Space) : ℝ :=
  annularTailPlus levels K Δ F₀ C H ξ * min 1 (H * japaneseBracket ξ)

/-- The multiplier `W₋⁻¹` on the source. -/
@[expose] noncomputable def annularTailMinus (levels : Finset ℕ) (K Δ : ℕ → ℝ)
    (F₀ C H : ℝ) (ξ : Space) : ℝ :=
  (thresholdWeightMinus levels K Δ F₀ C H (japaneseBracket ξ))⁻¹

/-- The Euclidean norm of the two weighted spatial L² norms at a fixed time. -/
@[expose] noncomputable def annularTailX (levels : Finset ℕ) (K Δ : ℕ → ℝ)
    (F₀ C H : ℝ) (w w' : Space → ℂ) : ℝ :=
  Real.sqrt
    (norm₂ (fun ξ ↦ annularTailPlus levels K Δ F₀ C H ξ • (japaneseBracket ξ • w ξ)) ^ 2 +
     norm₂ (fun ξ ↦ annularTailVelocity levels K Δ F₀ C H ξ • w' ξ) ^ 2)

/-- The weighted source norm at a fixed time. -/
@[expose] noncomputable def annularTailY (levels : Finset ℕ) (K Δ : ℕ → ℝ)
    (F₀ C H : ℝ) (U : Space → ℂ) : ℝ :=
  norm₂ (fun ξ ↦ annularTailMinus levels K Δ F₀ C H ξ • U ξ)

/-- The sum of the three unweighted spatial L² norms in the separated error. -/
@[expose] noncomputable def annularTailMass (w w' U : Space → ℂ) : ℝ :=
  norm₂ (fun ξ ↦ japaneseBracket ξ • w ξ) + norm₂ w' + norm₂ U

private theorem one_le_annularTail_log {H : ℝ} (hH : 0 < H) (hsmall : H ≤ Real.exp (-1)) :
    1 ≤ Real.log H⁻¹ := by
  have h := Real.log_le_log hH hsmall
  rw [Real.log_exp] at h
  rw [Real.log_inv]
  linarith only [h]

private theorem annularTail_scale_le {levels : Finset ℕ} {K Δ : ℕ → ℝ}
    {F₀ F H s freq r : ℝ} (hH : 0 < H) (hsmall : H ≤ Real.exp (-1)) (hF : F₀ ≤ F)
    (hΔ : ∀ i ∈ levels, Δ i ≤ Real.log H⁻¹ / 32) (hr : H ≤ r) :
    Real.exp (-F) * H ^ (levels.card + 2) ≤
      (Real.log H⁻¹ ^ (1 / 4 : ℝ))⁻¹ *
        (thresholdWeight levels K Δ F₀ s H freq)⁻¹ * r := by
  let W := thresholdWeight levels K Δ F₀ s H freq
  let L := Real.log H⁻¹
  have hW : 0 < W := Real.exp_pos _
  have hL : 1 ≤ L := one_le_annularTail_log hH hsmall
  have hH₁ : H ≤ 1 := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hquarter : 0 < L ^ (1 / 4 : ℝ) :=
    Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  have hlog : L ≤ H⁻¹ := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hH)
    linarith only [h]
  have hlogH : L ^ (1 / 4 : ℝ) * H ≤ 1 := by
    calc
      _ ≤ L * H :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hL (by norm_num)) hH.le
      _ ≤ H⁻¹ * H := mul_le_mul_of_nonneg_right hlog hH.le
      _ = 1 := inv_mul_cancel₀ hH.ne'
  have hweight : H ^ levels.card * W ≤ Real.exp F₀ := by
    have h := thresholdWeight_le_exp_mul_rpow (s := s) (freq := freq) (K := K)
      (F₀ := F₀) hH hH₁ hΔ
    have hexp : -(levels.card : ℝ) ≤ -(levels.card : ℝ) / 32 := by
      have hc : 0 ≤ (levels.card : ℝ) := Nat.cast_nonneg _
      linarith only [hc]
    have hp := Real.rpow_le_rpow_of_exponent_ge hH hH₁ hexp
    have hb : W ≤ Real.exp F₀ * (H ^ levels.card)⁻¹ := by
      refine h.trans ((mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le).trans_eq ?_)
      rw [Real.rpow_neg hH.le, Real.rpow_natCast]
    rwa [mul_comm, ← le_div_iff₀ (pow_pos hH _), div_eq_mul_inv]
  have htime : Real.exp (-F) * Real.exp F₀ ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    linarith only [hF]
  change Real.exp (-F) * H ^ (levels.card + 2) ≤ (L ^ (1 / 4 : ℝ))⁻¹ * W⁻¹ * r
  rw [show (L ^ (1 / 4 : ℝ))⁻¹ * W⁻¹ * r = r / (L ^ (1 / 4 : ℝ) * W) by
    field_simp [hquarter.ne', hW.ne'], le_div_iff₀ (mul_pos hquarter hW)]
  calc
    _ = (Real.exp (-F) * (H ^ levels.card * W)) * (L ^ (1 / 4 : ℝ) * H) * H := by
      rw [pow_add, pow_two]
      ring
    _ ≤ 1 * 1 * H :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul
          ((mul_le_mul_of_nonneg_left hweight (Real.exp_pos _).le).trans htime)
          hlogH (mul_nonneg hquarter.le hH.le) zero_le_one) hH.le
    _ = H := by ring
    _ ≤ r := hr

private theorem annularTail_memLp_and_norm {c : ℝ} {m : Space → ℝ} {f : Space → ℂ}
    (hc : 0 < c) (hm : Measurable m) (hle : ∀ ξ, c ≤ m ξ)
    (hf : MemLp (fun ξ ↦ m ξ • f ξ) 2 volume) :
    MemLp f 2 volume ∧ c * norm₂ f ≤ norm₂ (fun ξ ↦ m ξ • f ξ) := by
  have hrecover : (fun ξ ↦ (m ξ)⁻¹ • (m ξ • f ξ)) = f := by
    funext ξ
    rw [smul_smul, inv_mul_cancel₀ (hc.trans_le (hle ξ)).ne', one_smul]
  have hmeas : AEStronglyMeasurable f volume := by
    rw [← hrecover]
    exact hm.inv.aestronglyMeasurable.smul hf.aestronglyMeasurable
  have hnorm (ξ : Space) : ‖(c • f) ξ‖ ≤ ‖m ξ • f ξ‖ := by
    change ‖c • f ξ‖ ≤ ‖m ξ • f ξ‖
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hc.le,
      Real.norm_of_nonneg (hc.le.trans (hle ξ))]
    exact mul_le_mul_of_nonneg_right (hle ξ) (norm_nonneg _)
  have hscaled : MemLp (c • f) 2 volume :=
    hf.mono (hmeas.const_smul c) (Filter.Eventually.of_forall hnorm)
  refine ⟨?_, ?_⟩
  · have hinv := hscaled.const_smul c⁻¹
    rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hinv
  · have h := lpNorm_mono_real hf.norm hnorm
    rw [lpNorm_const_smul, lpNorm_norm hf.aestronglyMeasurable, coe_nnNorm,
      Real.norm_of_nonneg hc.le] at h
    exact h

section FixedTime

variable {levels : Finset ℕ} {K Δ : ℕ → ℝ} {F₀ F G C H : ℝ} {w w' U : Space → ℂ}

local notation "W" => (fun ξ : Space ↦ japaneseBracket ξ • w ξ)
local notation "pW" => (fun ξ : Space ↦ annularTailPlus levels K Δ F₀ C H ξ • W ξ)
local notation "pV" => (fun ξ : Space ↦ annularTailVelocity levels K Δ F₀ C H ξ • w' ξ)
local notation "mU" => (fun ξ : Space ↦ annularTailMinus levels K Δ F₀ C H ξ • U ξ)
local notation "X" => (annularTailX levels K Δ F₀ C H w w')
local notation "Y" => (annularTailY levels K Δ F₀ C H U)
local notation "M" => (annularTailMass w w' U)

/-- The weighted data give unweighted L² membership and pay for the scale
loss of the active thresholds, the logarithm, and the velocity saturation.
An additional `k` powers of `H` remain available on the right. -/
theorem annular_tail_reweight (k : ℕ) (hH : 0 < H) (hsmall : H ≤ Real.exp (-1))
    (hF : F₀ ≤ F) (hΔ : ∀ i ∈ levels, Δ i ≤ Real.log H⁻¹ / 32)
    (hw : MemLp pW 2 volume) (hv : MemLp pV 2 volume) (hU : MemLp mU 2 volume) :
    MemLp W 2 volume ∧ MemLp w' 2 volume ∧ MemLp U 2 volume ∧
      Real.exp (-F) * H ^ (levels.card + 2 + k) * M ≤ 2 * H ^ k * (X + Y) := by
  let c := Real.exp (-F) * H ^ (levels.card + 2)
  have hc : 0 < c := mul_pos (Real.exp_pos _) (pow_pos hH _)
  have hH₁ : H ≤ 1 := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hbracket : Measurable (japaneseBracket : Space → ℝ) :=
    lipschitzWith_japaneseBracket.continuous.measurable
  have hplus : Measurable (annularTailPlus levels K Δ F₀ C H) :=
    measurable_const.mul
      ((measurable_thresholdWeight levels K Δ F₀ C⁻¹ H).comp hbracket).inv
  have hvel : Measurable (annularTailVelocity levels K Δ F₀ C H) :=
    hplus.mul (measurable_const.min (measurable_const.mul hbracket))
  have hminus : Measurable (annularTailMinus levels K Δ F₀ C H) :=
    ((measurable_thresholdWeight levels K Δ F₀ C H).comp hbracket).inv
  obtain ⟨hw₂, hwle⟩ := annularTail_memLp_and_norm hc hplus (fun ξ ↦ by
    simpa only [annularTailPlus, thresholdWeightPlus, mul_one] using
      annularTail_scale_le (K := K) (s := C⁻¹) (freq := japaneseBracket ξ) hH hsmall hF hΔ hH₁) hw
  obtain ⟨hv₂, hvle⟩ := annularTail_memLp_and_norm hc hvel (fun ξ ↦ by
    have hr : H ≤ min 1 (H * japaneseBracket ξ) :=
      le_min hH₁ (le_mul_of_one_le_right hH.le (one_le_japaneseBracket ξ))
    exact annularTail_scale_le hH hsmall hF hΔ hr) hv
  obtain ⟨hU₂, hUle⟩ := annularTail_memLp_and_norm hc hminus (fun ξ ↦ by
    have hlog : 1 ≤ Real.log H⁻¹ ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (one_le_annularTail_log hH hsmall) (by norm_num)
    have h := annularTail_scale_le (K := K) (s := C) (freq := japaneseBracket ξ)
      hH hsmall hF hΔ hH₁
    rw [mul_one] at h
    exact h.trans (mul_le_of_le_one_left (inv_nonneg.mpr (Real.exp_pos _).le)
      ((inv_le_one₀ (zero_lt_one.trans_le hlog)).2 hlog))) hU
  have hx₁ : norm₂ pW ≤ X := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hx₂ : norm₂ pV ≤ X := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  have hy : 0 ≤ Y := lpNorm_nonneg
  have hbase : c * M ≤ 2 * (X + Y) := by
    unfold annularTailMass
    rw [mul_add, mul_add]
    have h := add_le_add (add_le_add (hwle.trans hx₁) (hvle.trans hx₂)) hUle
    change (c * norm₂ W + c * norm₂ w') + c * norm₂ U ≤ (X + X) + Y at h
    linarith only [h, hy]
  refine ⟨hw₂, hv₂, hU₂, ?_⟩
  calc
    _ = H ^ k * (c * M) := by rw [pow_add]; unfold c; ring
    _ ≤ H ^ k * (2 * (X + Y)) := mul_le_mul_of_nonneg_left hbase (pow_nonneg hH.le _)
    _ = _ := by ring

/-- The stage-`n` separated error after one time weight costs at most
`2 H³ (Xₐ + Yₐ)`, uniformly in the number `n` of active levels. -/
theorem annular_tail_weighted (hH : 0 < H) (hsmall : H ≤ Real.exp (-1))
    (hF : F₀ ≤ F) (hΔ : ∀ i ∈ levels, Δ i ≤ Real.log H⁻¹ / 32)
    (hw : MemLp pW 2 volume) (hv : MemLp pV 2 volume) (hU : MemLp mU 2 volume) :
    Real.exp (-F) * H ^ (levels.card + 5) * M ≤ 2 * H ^ 3 * (X + Y) :=
  (annular_tail_reweight 3 hH hsmall hF hΔ hw hv hU).2.2.2

/-- Two time weights and a reciprocal loss `H⁻ˡᵒˢˢ` cost at most
`8 H² (Xₐ² + Yₐ²)` when the available order covers both factors and the loss.
In particular order `2n + 20` covers losses through order fourteen. -/
theorem annular_tail_weighted_quadratic_of_order {order loss : ℕ}
    (horder : (levels.card + 3) + (levels.card + 3) + loss ≤ order)
    (hH : 0 < H) (hsmall : H ≤ Real.exp (-1))
    (hF : F₀ ≤ F) (hG : F₀ ≤ G) (hΔ : ∀ i ∈ levels, Δ i ≤ Real.log H⁻¹ / 32)
    (hw : MemLp pW 2 volume) (hv : MemLp pV 2 volume) (hU : MemLp mU 2 volume) :
    Real.exp (-F) * Real.exp (-G) * H ^ order * (H ^ loss)⁻¹ * M ^ 2 ≤
      8 * H ^ 2 * (X ^ 2 + Y ^ 2) := by
  have hH₁ : H ≤ 1 := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hM : 0 ≤ M := add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg) lpNorm_nonneg
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hY : 0 ≤ Y := lpNorm_nonneg
  have h1 := (annular_tail_reweight 1 hH hsmall hF hΔ hw hv hU).2.2.2
  have h2 := (annular_tail_reweight 1 hH hsmall hG hΔ hw hv hU).2.2.2
  simp only [pow_one] at h1 h2
  have hpow : H ^ order * (H ^ loss)⁻¹ ≤ H ^ (levels.card + 3) * H ^ (levels.card + 3) := by
    rw [mul_inv_le_iff₀ (pow_pos hH _), ← pow_add, ← pow_add]
    exact pow_le_pow_of_le_one hH.le hH₁ horder
  calc
    _ ≤ Real.exp (-F) * Real.exp (-G) *
          (H ^ (levels.card + 3) * H ^ (levels.card + 3)) * M ^ 2 := by
      rw [mul_assoc (Real.exp (-F) * Real.exp (-G))]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
        (sq_nonneg _)
    _ = (Real.exp (-F) * H ^ (levels.card + 3) * M) *
          (Real.exp (-G) * H ^ (levels.card + 3) * M) := by ring
    _ ≤ (2 * H * (X + Y)) * (2 * H * (X + Y)) :=
      mul_le_mul h1 h2 (mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hH.le _)) hM)
        (mul_nonneg (mul_nonneg (by norm_num) hH.le) (add_nonneg hX hY))
    _ = (4 * H ^ 2) * (X + Y) ^ 2 := by ring
    _ ≤ _ := by
      calc
        _ ≤ (4 * H ^ 2) * (2 * (X ^ 2 + Y ^ 2)) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (X - Y)])
            (mul_nonneg (by norm_num) (sq_nonneg _))
        _ = _ := by ring

/-- The order `2n + 20` used for (9.18) allows two time weights and reciprocal powers through `H⁻¹⁴`
with a uniform `H²` gain. -/
theorem annular_tail_weighted_quadratic {loss : ℕ} (hloss : loss ≤ 14)
    (hH : 0 < H) (hsmall : H ≤ Real.exp (-1))
    (hF : F₀ ≤ F) (hG : F₀ ≤ G) (hΔ : ∀ i ∈ levels, Δ i ≤ Real.log H⁻¹ / 32)
    (hw : MemLp pW 2 volume) (hv : MemLp pV 2 volume) (hU : MemLp mU 2 volume) :
    Real.exp (-F) * Real.exp (-G) * H ^ (2 * levels.card + 20) * (H ^ loss)⁻¹ * M ^ 2 ≤
      8 * H ^ 2 * (X ^ 2 + Y ^ 2) :=
  annular_tail_weighted_quadratic_of_order (by omega) hH hsmall hF hG hΔ hw hv hU

end FixedTime

end NLW
