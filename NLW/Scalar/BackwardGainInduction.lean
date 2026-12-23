module

public import NLW.Scalar.BackwardGain
public import NLW.Scalar.BackwardKernel

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted backward induction for scalar slice norms

The order-zero backward estimate has only a source term. At a successor
order the time integral and the current slice both use the preceding order
with an increased inverse-scale exponent.
-/

public section

namespace NLW

open Filter MeasureTheory Set

local notation "timeMeasure" => (fun b : ℝ ↦ volume.restrict (Ioi b))

variable {h δ b : ℝ}

local notation "H" => (sourceScheduleScale h δ)
local notation "W" => (fun (a : ℝ) (f : ℝ → ℝ) (t : ℝ) ↦ H t ^ (-a) * f t)
local notation "N" => (fun (a : ℝ) (f : ℝ → ℝ) ↦ lpNorm (W a f) 2 (timeMeasure b))

private theorem scale_pos (hh : 0 < h) (t : ℝ) : 0 < H t :=
  mul_pos hh (Real.exp_pos _)

private theorem continuous_scale_pow (hh : 0 < h) (a : ℝ) :
    Continuous (fun t ↦ H t ^ a) :=
  (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).rpow_const
    (fun t ↦ Or.inl (scale_pos hh t).ne')

private theorem hasDerivAt_log_scale_weight (hh : 0 < h) (a t : ℝ) :
    HasDerivAt (fun s ↦ Real.log (H s ^ (-a))) (a * δ) t := by
  have heq : (fun s ↦ Real.log (H s ^ (-a))) =
      fun s ↦ (a * δ) * s + (-a) * Real.log h := by
    funext s
    rw [Real.log_rpow (scale_pos hh s), sourceScheduleScale,
      Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [heq]
  simpa only [mul_one, id_eq] using
    ((hasDerivAt_id t).const_mul (a * δ)).add_const ((-a) * Real.log h)

private theorem lpNorm_const_mul_nonneg {d : ℝ} (hd : 0 ≤ d) (f : ℝ → ℝ) :
    lpNorm (fun t ↦ d * f t) 2 (timeMeasure b) = d * lpNorm f 2 (timeMeasure b) := by
  change lpNorm (d • f) 2 (timeMeasure b) = _
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hd]

private theorem lpNorm_le_of_ae_le {f q : ℝ → ℝ} (hq : MemLp q 2 (timeMeasure b))
    (hf : AEStronglyMeasurable f (timeMeasure b))
    (hle : ∀ᵐ t ∂timeMeasure b, ‖f t‖ ≤ q t) :
    lpNorm f 2 (timeMeasure b) ≤ lpNorm q 2 (timeMeasure b) :=
  ENNReal.toReal_mono hq.eLpNorm_ne_top (eLpNorm_mono_ae_real hf hle)

/-- Quantitative comparison of inverse-scale weights on the time half-line. -/
theorem lpNorm_sourceScheduleScale_inv_rpow_of_le (hh : 0 < h) (hδ : 0 ≤ δ)
    {A B : ℝ} (hAB : A ≤ B) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (timeMeasure b))
    (hB : MemLp (W B f) 2 (timeMeasure b)) :
    N A f ≤ H b ^ (B - A) * N B f := by
  let d := H b ^ (B - A)
  have hd : 0 ≤ d := Real.rpow_nonneg (scale_pos hh b).le _
  have hdom : ∀ᵐ t ∂timeMeasure b, ‖W A f t‖ ≤ d * ‖W B f t‖ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    have hscale : H t ≤ H b :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (show b ≤ t from (mem_Ioi.mp ht).le) (neg_nonpos.mpr hδ))) hh.le
    have hsplit : H t ^ (-A) = H t ^ (B - A) * H t ^ (-B) := by
      rw [← Real.rpow_add (scale_pos hh t)]
      congr 1
      ring
    change ‖H t ^ (-A) * f t‖ ≤ d * ‖H t ^ (-B) * f t‖
    simp only [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (scale_pos hh t).le _)]
    rw [hsplit, mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (scale_pos hh t).le hscale (sub_nonneg.mpr hAB))
      (mul_nonneg (Real.rpow_nonneg (scale_pos hh t).le _) (norm_nonneg (f t)))
  calc
    _ ≤ lpNorm (fun t ↦ d * ‖W B f t‖) 2 (timeMeasure b) :=
      lpNorm_le_of_ae_le (hB.norm.const_smul d)
        ((continuous_scale_pow hh (-A)).aestronglyMeasurable.mul hf) hdom
    _ = _ := by rw [lpNorm_const_mul_nonneg hd, lpNorm_norm hB.aestronglyMeasurable]

/-- A scalar slice bounded by a backward integral and a current error is in
weighted time `L²` when the weighted source and current error are in `L²`.
The logarithmic slope condition pays for the growing kernel. -/
theorem weighted_backward_scalar_slice_memLp
    (hh : 0 < h) {C A : ℝ} (hC : 0 ≤ C) (hslope : C + 1 ≤ A * δ)
    {E g q : ℝ → ℝ} (hE : AEStronglyMeasurable E (timeMeasure b))
    (hg : AEStronglyMeasurable g (timeMeasure b))
    (hE0 : ∀ t ∈ Ioi b, 0 ≤ E t) (hg0 : ∀ t ∈ Ioi b, 0 ≤ g t)
    (hgw : MemLp (W A g) 2 (timeMeasure b)) (hqw : MemLp (W A q) 2 (timeMeasure b))
    (hback : ∀ᵐ t ∂timeMeasure b, E t ≤
      C * (∫ s in Ioi t, Real.exp (C * (s - t)) * g s) + C * q t) :
    MemLp (W A E) 2 (timeMeasure b) ∧ N A E ≤ C * (N A g + N A q) := by
  have hU (t : ℝ) (_ : t ∈ Ioi b) : 0 < H t ^ (-A) :=
    Real.rpow_pos_of_pos (scale_pos hh t) _
  have hd : DifferentiableOn ℝ (fun t ↦ Real.log (H t ^ (-A))) (Ioi b) :=
    fun t _ ↦ (hasDerivAt_log_scale_weight hh A t).differentiableAt.differentiableWithinAt
  have hs (t : ℝ) (_ : t ∈ Ioi b) : C + 1 ≤ deriv (fun s ↦ Real.log (H s ^ (-A))) t := by
    rw [(hasDerivAt_log_scale_weight hh A t).deriv]
    exact hslope
  obtain ⟨_, hK, hKn⟩ := memLp_backwardExpIntegral hgw
  let Q := backwardExpIntegral (W A g) + W A q
  have hQ : MemLp Q 2 (timeMeasure b) := hK.add hqw
  have hCm : MemLp (fun t ↦ C * Q t) 2 (timeMeasure b) := hQ.const_smul C
  have hdom : ∀ᵐ t ∂timeMeasure b, ‖W A E t‖ ≤ C * Q t := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi, hback]
      with t ht hb
    have hi := (weighted_backward_integral_le hU hd hs hg0 hg hgw ht).2
    change ‖H t ^ (-A) * E t‖ ≤ C * (backwardExpIntegral (W A g) t + H t ^ (-A) * q t)
    rw [Real.norm_of_nonneg (mul_nonneg (hU t ht).le (hE0 t ht))]
    calc
      _ ≤ H t ^ (-A) *
          (C * (∫ s in Ioi t, Real.exp (C * (s - t)) * g s) + C * q t) :=
        mul_le_mul_of_nonneg_left hb (hU t ht).le
      _ = C * (H t ^ (-A) * (∫ s in Ioi t, Real.exp (C * (s - t)) * g s) +
          H t ^ (-A) * q t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) hC
  have hm : AEStronglyMeasurable (W A E) (timeMeasure b) :=
    (continuous_scale_pow hh (-A)).aestronglyMeasurable.mul hE
  refine ⟨hCm.mono' hm hdom, (lpNorm_le_of_ae_le hCm hm hdom).trans ?_⟩
  rw [lpNorm_const_mul_nonneg hC]
  exact mul_le_mul_of_nonneg_left
    ((lpNorm_add_le hK (g := W A q) (by norm_num)).trans (add_le_add hKn le_rfl)) hC

/-- The order-zero backward estimate gives the weighted norm with coefficient
`C` once the inverse-scale exponent has slope at least `C + 1`. -/
theorem weighted_backward_scalar_slice_zero
    (hh : 0 < h) {C A : ℝ} (hC : 0 ≤ C) (hslope : C + 1 ≤ A * δ)
    {E g : ℝ → ℝ} (hE : AEStronglyMeasurable E (timeMeasure b))
    (hg : AEStronglyMeasurable g (timeMeasure b))
    (hE0 : ∀ t ∈ Ioi b, 0 ≤ E t) (hg0 : ∀ t ∈ Ioi b, 0 ≤ g t)
    (hgw : MemLp (W A g) 2 (timeMeasure b))
    (hback : ∀ᵐ t ∂timeMeasure b,
      E t ≤ C * ∫ s in Ioi t, Real.exp (C * (s - t)) * g s) :
    MemLp (W A E) 2 (timeMeasure b) ∧ N A E ≤ C * N A g := by
  have hq : W A (fun _ ↦ 0) = 0 := funext fun _ ↦ mul_zero _
  have hqw : MemLp (W A (fun _ ↦ 0)) 2 (timeMeasure b) := hq.symm ▸ MemLp.zero
  simpa only [hq, lpNorm_zero, add_zero] using
    weighted_backward_scalar_slice_memLp hh hC hslope hE hg hE0 hg0 hgw hqw
      (q := fun _ ↦ 0) (by simpa only [mul_zero, add_zero] using hback)

/-- A successor estimate uses the preceding slice at exponent `A + K`.
This shift accounts for the coefficient in both the integral and the current slice. -/
theorem weighted_backward_scalar_slice_succ
    (hh : 0 < h) {C A K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hslope : C + 1 ≤ A * δ)
    {E P g : ℝ → ℝ} (hE : AEStronglyMeasurable E (timeMeasure b))
    (hP : AEStronglyMeasurable P (timeMeasure b))
    (hg : AEStronglyMeasurable g (timeMeasure b))
    (hE0 : ∀ t ∈ Ioi b, 0 ≤ E t) (hP0 : ∀ t ∈ Ioi b, 0 ≤ P t) (hg0 : ∀ t ∈ Ioi b, 0 ≤ g t)
    (hgw : MemLp (W A g) 2 (timeMeasure b)) (hPw : MemLp (W (A + K) P) 2 (timeMeasure b))
    (hback : ∀ᵐ t ∂timeMeasure b, E t ≤
      C * (∫ s in Ioi t, Real.exp (C * (s - t)) * (g s + K * (H s ^ (-K) * P s))) +
        C * (H t ^ (-K) * P t)) :
    MemLp (W A E) 2 (timeMeasure b) ∧ N A E ≤ C * (N A g + (K + 1) * N (A + K) P) := by
  let q := W K P
  let G := fun t ↦ g t + K * q t
  have hshift : W A q = W (A + K) P := by
    funext t
    change H t ^ (-A) * (H t ^ (-K) * P t) = H t ^ (-(A + K)) * P t
    rw [← mul_assoc, ← Real.rpow_add (scale_pos hh t), neg_add]
  have hadd : W A G = W A g + K • W (A + K) P := by
    funext t
    change H t ^ (-A) * (g t + K * q t) = H t ^ (-A) * g t + K * W (A + K) P t
    rw [← hshift]
    change H t ^ (-A) * (g t + K * q t) = H t ^ (-A) * g t + K * (H t ^ (-A) * q t)
    ring
  have hG : AEStronglyMeasurable G (timeMeasure b) :=
    hg.add (((continuous_scale_pow hh (-K)).aestronglyMeasurable.mul hP).const_smul K)
  have hGw : MemLp (W A G) 2 (timeMeasure b) := hadd.symm ▸ hgw.add (hPw.const_smul K)
  obtain ⟨hm, hn⟩ := weighted_backward_scalar_slice_memLp hh hC hslope hE hG hE0
    (fun t ht ↦ add_nonneg (hg0 t ht)
      (mul_nonneg hK (mul_nonneg (Real.rpow_nonneg (scale_pos hh t).le _) (hP0 t ht))))
    hGw (hshift.symm ▸ hPw) hback
  have hGn : N A G ≤ N A g + K * N (A + K) P := by
    change lpNorm (W A G) 2 (timeMeasure b) ≤ N A g + K * N (A + K) P
    rw [hadd]
    refine (lpNorm_add_le hgw (by norm_num)).trans_eq ?_
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hK]
  refine ⟨hm, hn.trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  change N A G + lpNorm (W A q) 2 (timeMeasure b) ≤ N A g + (K + 1) * N (A + K) P
  rw [hshift]
  exact (add_le_add hGn le_rfl).trans_eq (by ring)

/-- A backward hierarchy with nonnegative coefficients has a uniform weighted
time `L²` bound at each finite order. The exponent and the constant are chosen
from the schedule, endpoint, requested exponent, and coefficient sequences
before the slice functions are supplied. At order zero the exponent is
`max A ((C 0 + 1) / δ)`. At order `k + 1`, set
`a = max A ((C (k + 1) + 1) / δ)` and use the preceding order at
`a + K (k + 1)`. Its source exponent also controls the new source at `a`. -/
theorem weighted_backward_scalar_slice_induction
    (hh : 0 < h) (hδ : 0 < δ) (C K : ℕ → ℝ)
    (hC : ∀ i, 0 ≤ C i) (hK : ∀ i, 0 ≤ K i) (k : ℕ) (A : ℝ) :
    ∃ B : ℝ, A ≤ B ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ (E g : ℕ → ℝ → ℝ),
        (∀ i, i ≤ k → AEStronglyMeasurable (E i) (timeMeasure b)) →
        (∀ i, i ≤ k → AEStronglyMeasurable (g i) (timeMeasure b)) →
        (∀ i, i ≤ k → ∀ t ∈ Ioi b, 0 ≤ E i t) →
        (∀ i, i ≤ k → ∀ t ∈ Ioi b, 0 ≤ g i t) →
        (∀ i, i ≤ k → MemLp (W B (g i)) 2 (timeMeasure b)) →
        (∀ᵐ t ∂timeMeasure b,
          E 0 t ≤ C 0 * ∫ s in Ioi t, Real.exp (C 0 * (s - t)) * g 0 s) →
        (∀ j, j < k → ∀ᵐ t ∂timeMeasure b,
          E (j + 1) t ≤
            C (j + 1) * (∫ s in Ioi t, Real.exp (C (j + 1) * (s - t)) *
              (g (j + 1) s + K (j + 1) * (H s ^ (-K (j + 1)) * E j s))) +
            C (j + 1) * (H t ^ (-K (j + 1)) * E j t)) →
        MemLp (W A (E k)) 2 (timeMeasure b) ∧
          N A (E k) ≤ M * ∑ i ∈ Finset.range (k + 1), N B (g i) := by
  have raise (X : ℝ) (i : ℕ) : C i + 1 ≤ max X ((C i + 1) / δ) * δ :=
    (div_le_iff₀ hδ).mp (le_max_right _ _)
  induction k generalizing A with
  | zero =>
    let B := max A ((C 0 + 1) / δ)
    have hAB : A ≤ B := le_max_left _ _
    let d := H b ^ (B - A)
    have hd : 0 ≤ d := Real.rpow_nonneg (scale_pos hh b).le _
    refine ⟨B, hAB, d * C 0, mul_nonneg hd (hC 0), ?_⟩
    intro E g hE hg hE0 hg0 hgw hbase _
    obtain ⟨hm, hn⟩ := weighted_backward_scalar_slice_zero hh (hC 0) (raise A 0)
      (hE 0 le_rfl) (hg 0 le_rfl) (hE0 0 le_rfl) (hg0 0 le_rfl) (hgw 0 le_rfl) hbase
    refine ⟨memLp_sourceScheduleScale_inv_rpow_of_le hh hδ.le hAB (hE 0 le_rfl) hm, ?_⟩
    calc
      _ ≤ d * N B (E 0) :=
        lpNorm_sourceScheduleScale_inv_rpow_of_le hh hδ.le hAB (hE 0 le_rfl) hm
      _ ≤ d * (C 0 * N B (g 0)) := mul_le_mul_of_nonneg_left hn hd
      _ = _ := by rw [Finset.sum_range_one, mul_assoc]
  | succ k ih =>
    let a := max A ((C (k + 1) + 1) / δ)
    have hAa : A ≤ a := le_max_left _ _
    obtain ⟨D, haD, L, hL, hprev⟩ := ih (a + K (k + 1))
    have haD' : a ≤ D := (le_add_of_nonneg_right (hK _)).trans haD
    let d := H b ^ (a - A)
    let e := H b ^ (D - a)
    have hd : 0 ≤ d := Real.rpow_nonneg (scale_pos hh b).le _
    have he : 0 ≤ e := Real.rpow_nonneg (scale_pos hh b).le _
    let m := max ((K (k + 1) + 1) * L) e
    have hm : 0 ≤ m := he.trans (le_max_right _ _)
    refine ⟨D, hAa.trans haD', d * C (k + 1) * m,
      mul_nonneg (mul_nonneg hd (hC _)) hm, ?_⟩
    intro E g hE hg hE0 hg0 hgw hbase hstep
    obtain ⟨hPm, hPn⟩ := hprev E g
      (fun i hi ↦ hE i (hi.trans (Nat.le_succ k)))
      (fun i hi ↦ hg i (hi.trans (Nat.le_succ k)))
      (fun i hi ↦ hE0 i (hi.trans (Nat.le_succ k)))
      (fun i hi ↦ hg0 i (hi.trans (Nat.le_succ k)))
      (fun i hi ↦ hgw i (hi.trans (Nat.le_succ k))) hbase
      (fun i hi ↦ hstep i (hi.trans (Nat.lt_succ_self k)))
    have hga := memLp_sourceScheduleScale_inv_rpow_of_le hh hδ.le haD'
      (hg (k + 1) le_rfl) (hgw (k + 1) le_rfl)
    have hgan : N a (g (k + 1)) ≤ e * N D (g (k + 1)) :=
      lpNorm_sourceScheduleScale_inv_rpow_of_le hh hδ.le haD'
        (hg (k + 1) le_rfl) (hgw (k + 1) le_rfl)
    obtain ⟨hEa, hEan⟩ := weighted_backward_scalar_slice_succ hh (hC (k + 1))
      (hK (k + 1)) (raise A (k + 1)) (hE (k + 1) le_rfl) (hE k (Nat.le_succ k))
      (hg (k + 1) le_rfl) (hE0 (k + 1) le_rfl) (hE0 k (Nat.le_succ k))
      (hg0 (k + 1) le_rfl) hga hPm (hstep k (Nat.lt_succ_self k))
    refine ⟨memLp_sourceScheduleScale_inv_rpow_of_le hh hδ.le hAa (hE (k + 1) le_rfl) hEa, ?_⟩
    let S := ∑ i ∈ Finset.range (k + 1), N D (g i)
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ lpNorm_nonneg
    have hK1 : 0 ≤ K (k + 1) + 1 := add_nonneg (hK _) zero_le_one
    have hlow : (K (k + 1) + 1) * N (a + K (k + 1)) (E k) ≤ m * S := by
      calc
        _ ≤ (K (k + 1) + 1) * (L * S) := mul_le_mul_of_nonneg_left hPn hK1
        _ = ((K (k + 1) + 1) * L) * S := by rw [mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hS
    have htop : N a (g (k + 1)) ≤ m * N D (g (k + 1)) :=
      hgan.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) lpNorm_nonneg)
    calc
      _ ≤ d * N a (E (k + 1)) :=
        lpNorm_sourceScheduleScale_inv_rpow_of_le hh hδ.le hAa (hE (k + 1) le_rfl) hEa
      _ ≤ d * (C (k + 1) * (N a (g (k + 1)) + (K (k + 1) + 1) * N (a + K (k + 1)) (E k))) :=
        mul_le_mul_of_nonneg_left hEan hd
      _ ≤ d * (C (k + 1) * (m * N D (g (k + 1)) + m * S)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add htop hlow) (hC _)) hd
      _ = _ := by
        rw [Finset.sum_range_succ]
        change _ = d * C (k + 1) * m * (S + N D (g (k + 1)))
        ring

end NLW
