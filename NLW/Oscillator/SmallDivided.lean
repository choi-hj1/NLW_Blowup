module

public import NLW.Oscillator.LowTransferSmooth
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Divided differences for the small-frequency Hill transfer

Dividing the off-diagonal entries and half-diagonal difference by frequency
extends smoothly across zero. Entrywise derivative errors against rotation
give uniform bounds for the extended factors and the half-trace.
-/

public section

open Set
open scoped ContDiff Interval Matrix

namespace NLW

/-- The half-trace of a real two-dimensional transfer family. -/
@[expose] noncomputable def smallTransferTrace (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (k : ℝ) : ℝ :=
  (M k 0 0 + M k 1 1) / 2

/-- The half-diagonal difference of a real two-dimensional transfer family. -/
@[expose] noncomputable def smallTransferDelta (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (k : ℝ) : ℝ :=
  (M k 0 0 - M k 1 1) / 2

/-- The divided upper-right transfer entry. -/
@[expose] noncomputable def smallTransferB (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) : ℝ → ℝ :=
  dslope (fun k => M k 0 1) 0

/-- The divided negative lower-left transfer entry. -/
@[expose] noncomputable def smallTransferC (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) : ℝ → ℝ :=
  dslope (fun k => -M k 1 0) 0

/-- The divided half-diagonal difference of the transfer. -/
@[expose] noncomputable def smallTransferD (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) : ℝ → ℝ :=
  dslope (smallTransferDelta M) 0

/-- The rotation's divided sine, with value `π` at zero. -/
@[expose] noncomputable def smallRotationSlope : ℝ → ℝ :=
  dslope (fun k => Real.sin (Real.pi * k)) 0

private theorem contDiff_rotation_sin : ContDiff ℝ ∞ (fun k => Real.sin (Real.pi * k)) :=
  Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

private theorem contDiff_rotation_cos : ContDiff ℝ ∞ (fun k => Real.cos (Real.pi * k)) :=
  Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

private theorem deriv_rotation_sin (k : ℝ) :
    deriv (fun x => Real.sin (Real.pi * x)) k = Real.pi * Real.cos (Real.pi * k) := by
  simpa only [id_eq, mul_one, mul_comm (Real.cos (Real.pi * k)) Real.pi] using
    ((hasDerivAt_id k).const_mul Real.pi).sin.deriv

private theorem deriv_rotation_cos (k : ℝ) :
    deriv (fun x => Real.cos (Real.pi * x)) k = -(Real.pi * Real.sin (Real.pi * k)) := by
  simpa only [id_eq, mul_one, neg_mul, mul_comm (Real.sin (Real.pi * k)) Real.pi] using
    ((hasDerivAt_id k).const_mul Real.pi).cos.deriv

private theorem mul_dslope_zero (f : ℝ → ℝ) (k : ℝ) :
    k * dslope f 0 k = f k - f 0 := by
  simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope f 0 k

private theorem mul_mem_Icc_zero {k r : ℝ} (hk : 0 ≤ k) (hr : r ∈ Icc (0 : ℝ) 1) :
    r * k ∈ Icc 0 k :=
  ⟨mul_nonneg hr.1 hk, mul_le_of_le_one_left hk hr.2⟩

/-- A derivative error on the segment from zero controls the error between the
divided differences, including at the origin. -/
theorem abs_dslope_zero_sub_le_of_deriv_sub_le {f g : ℝ → ℝ} {k ε : ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hk : 0 ≤ k)
    (h : ∀ x ∈ Icc 0 k, |deriv f x - deriv g x| ≤ ε) :
    |dslope f 0 k - dslope g 0 k| ≤ ε := by
  have hk' : Continuous (fun r : ℝ => r * k) := continuous_id.mul continuous_const
  have hf' : IntervalIntegrable (fun r => deriv f (r * k)) MeasureTheory.volume 0 1 :=
    ((hf.continuous_deriv le_rfl).comp hk').intervalIntegrable 0 1
  have hg' : IntervalIntegrable (fun r => deriv g (r * k)) MeasureTheory.volume 0 1 :=
    ((hg.continuous_deriv le_rfl).comp hk').intervalIntegrable 0 1
  rw [dslope_zero_eq_intervalIntegral hf, dslope_zero_eq_intervalIntegral hg,
    ← intervalIntegral.integral_sub hf' hg']
  have hInt := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := ε) (f := fun r => deriv f (r * k) - deriv g (r * k))
    (by
      intro r hr
      rw [uIoc_of_le zero_le_one] at hr
      rw [Real.norm_eq_abs]
      exact h _ (mul_mem_Icc_zero hk ⟨hr.1.le, hr.2⟩))
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hInt

/-- The divided rotation sine is smooth on the full line. -/
theorem contDiff_small_rotation_slope : ContDiff ℝ ∞ smallRotationSlope :=
  contDiff_dslope_zero contDiff_rotation_sin

/-- The divided rotation sine is the segment average of the rotation derivative. -/
theorem small_rotation_slope_eq_integral (k : ℝ) :
    smallRotationSlope k = ∫ r in (0 : ℝ)..1, Real.pi * Real.cos (Real.pi * (r * k)) := by
  rw [smallRotationSlope, dslope_zero_eq_intervalIntegral (contDiff_rotation_sin.of_le (by simp))]
  simp_rw [deriv_rotation_sin]

/-- Multiplying the divided rotation sine by frequency recovers the rotation sine. -/
theorem mul_small_rotation_slope (k : ℝ) :
    k * smallRotationSlope k = Real.sin (Real.pi * k) := by
  simpa only [smallRotationSlope, mul_zero, Real.sin_zero, sub_zero] using
    mul_dslope_zero (fun x => Real.sin (Real.pi * x)) k

/-- The divided rotation sine at zero equals the derivative of the sine entry. -/
@[simp] theorem small_rotation_slope_zero : smallRotationSlope 0 = Real.pi := by
  simp only [smallRotationSlope, dslope_same, deriv_rotation_sin, mul_zero, Real.cos_zero, mul_one]

/-- On the closed small-frequency interval the rotation cosine lies in `[3/4, 1]`. -/
theorem small_rotation_cos_bounds {k : ℝ} (hk : k ∈ Icc (0 : ℝ) (1 / 8)) :
    3 / 4 ≤ Real.cos (Real.pi * k) ∧ Real.cos (Real.pi * k) ≤ 1 := by
  refine ⟨?_, Real.cos_le_one _⟩
  have h := Real.one_sub_mul_le_cos (mul_nonneg Real.pi_nonneg hk.1)
    (show Real.pi * k ≤ Real.pi / 2 from
      (mul_le_mul_of_nonneg_left hk.2 Real.pi_nonneg).trans (by linarith [Real.pi_pos]))
  rw [← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at h
  linarith only [h, hk.2]

/-- On the closed small-frequency interval the divided rotation sine lies in `[2, 4]`. -/
theorem small_rotation_slope_bounds {k : ℝ} (hk : k ∈ Icc (0 : ℝ) (1 / 8)) :
    2 ≤ smallRotationSlope k ∧ smallRotationSlope k ≤ 4 := by
  have hπ : (8 / 3 : ℝ) ≤ Real.pi := by
    by_contra! h
    have hcos := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 2)
    rw [Real.cos_pi_div_two] at hcos
    nlinarith only [hcos, mul_nonneg (sub_nonneg.mpr h.le)
      (show 0 ≤ (8 / 3 : ℝ) + Real.pi by linarith [Real.pi_pos])]
  rw [small_rotation_slope_eq_integral]
  have hcont : Continuous (fun r : ℝ => Real.pi * Real.cos (Real.pi * (r * k))) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul
      (continuous_id.mul continuous_const)))
  have hpoint (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :=
    small_rotation_cos_bounds ⟨(mul_mem_Icc_zero hk.1 hr).1,
      (mul_mem_Icc_zero hk.1 hr).2.trans hk.2⟩
  have hlo := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (continuous_const.intervalIntegrable 0 1) (hcont.intervalIntegrable 0 1)
    (fun r hr => (show (2 : ℝ) ≤ Real.pi * (3 / 4) by linarith only [hπ]).trans
      (mul_le_mul_of_nonneg_left (hpoint r hr).1 Real.pi_nonneg))
  have hhi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (hcont.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)
    (fun r hr => (mul_le_mul_of_nonneg_left (hpoint r hr).2 Real.pi_nonneg).trans
      (by simpa only [mul_one] using Real.pi_le_four))
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using And.intro hlo hhi

section Transfer

variable {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}

/-- The three divided factors and the half-trace inherit entrywise smoothness. -/
theorem contDiff_small_transfer_factors (hM : ∀ i j, ContDiff ℝ ∞ (fun k => M k i j)) :
    ContDiff ℝ ∞ (smallTransferB M) ∧ ContDiff ℝ ∞ (smallTransferC M) ∧
      ContDiff ℝ ∞ (smallTransferD M) ∧ ContDiff ℝ ∞ (smallTransferTrace M) := by
  exact ⟨contDiff_dslope_zero (hM 0 1), contDiff_dslope_zero (hM 1 0).neg,
    contDiff_dslope_zero (((hM 0 0).sub (hM 1 1)).div_const 2),
    ((hM 0 0).add (hM 1 1)).div_const 2⟩

/-- The off-diagonal entries and half-diagonal difference factor by frequency. -/
theorem small_transfer_factorization (h₀ : M 0 = 1) (k : ℝ) :
    M k 0 1 = k * smallTransferB M k ∧ M k 1 0 = -(k * smallTransferC M k) ∧
      smallTransferDelta M k = k * smallTransferD M k := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [smallTransferB, h₀, Matrix.one_apply] using
      (mul_dslope_zero (fun x => M x 0 1) k).symm
  · have h := mul_dslope_zero (fun x => -M x 1 0) k
    simp [smallTransferC, h₀] at h ⊢
    exact (neg_eq_iff_eq_neg.mp h.symm)
  · simpa [smallTransferD, smallTransferDelta, h₀, Matrix.one_apply] using
      (mul_dslope_zero (smallTransferDelta M) k).symm

private theorem small_transfer_trace_zero (h₀ : M 0 = 1) : smallTransferTrace M 0 = 1 := by
  norm_num [smallTransferTrace, h₀, Matrix.one_apply]

private theorem deriv_small_transfer_delta {k : ℝ}
    (ha : DifferentiableAt ℝ (fun x => M x 0 0) k)
    (hd : DifferentiableAt ℝ (fun x => M x 1 1) k) :
    deriv (smallTransferDelta M) k =
      (deriv (fun x => M x 0 0) k - deriv (fun x => M x 1 1) k) / 2 :=
  ((ha.hasDerivAt.fun_sub hd.hasDerivAt).div_const 2).deriv

/-- The divided factors at zero read off the first derivative of the transfer. -/
theorem small_transfer_factors_zero {α : ℝ} (h₀ : M 0 = 1)
    (hM : ∀ i j, ContDiff ℝ ∞ (fun k => M k i j))
    (hjet : ∀ i j, deriv (fun x => M x i j) 0 =
      (!![0, Real.pi; -(Real.pi / (1 + 2 * α)), 0] : Matrix (Fin 2) (Fin 2) ℝ) i j) :
    smallTransferB M 0 = Real.pi ∧ smallTransferC M 0 = Real.pi / (1 + 2 * α) ∧
      smallTransferD M 0 = 0 ∧ smallTransferTrace M 0 = 1 := by
  have hdiff (i j : Fin 2) := (hM i j).differentiable (by simp) (0 : ℝ)
  refine ⟨?_, ?_, ?_, small_transfer_trace_zero h₀⟩
  · simpa [smallTransferB] using hjet 0 1
  · simp [smallTransferC, hjet]
  · rw [show smallTransferD M 0 = deriv (smallTransferDelta M) 0 from dslope_same _ _,
      deriv_small_transfer_delta (hdiff 0 0) (hdiff 1 1), hjet 0 0, hjet 1 1]
    simp

private theorem abs_half_add_le {a b ε : ℝ} (ha : |a| ≤ ε) (hb : |b| ≤ ε) :
    |(a + b) / 2| ≤ ε := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (div_le_iff₀ (by norm_num)).2 ((abs_add_le a b).trans (by linarith only [ha, hb]))

/-- Entrywise first-derivative control against rotation gives the uniform errors
for the three divided factors, the half-trace and the derivatives used in the
phase estimate. -/
theorem small_transfer_factor_bounds (h₀ : M 0 = 1)
    (hM : ∀ i j, ContDiff ℝ ∞ (fun k => M k i j)) {k ε : ℝ}
    (hk : k ∈ Icc (0 : ℝ) (1 / 8))
    (hε : ∀ x ∈ Icc (0 : ℝ) (1 / 8), ∀ i j,
      |deriv (fun y => M y i j) x -
        (!![-(Real.pi * Real.sin (Real.pi * x)), Real.pi * Real.cos (Real.pi * x);
            -(Real.pi * Real.cos (Real.pi * x)), -(Real.pi * Real.sin (Real.pi * x))] :
          Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ ε) :
    |smallTransferB M k - smallRotationSlope k| ≤ ε ∧
    |smallTransferC M k - smallRotationSlope k| ≤ ε ∧
    |smallTransferD M k| ≤ ε ∧
    |smallTransferTrace M k - Real.cos (Real.pi * k)| ≤ k * ε ∧
    |smallTransferTrace M k - Real.cos (Real.pi * k)| ≤ ε / 8 ∧
    |deriv (fun x => M x 0 1) k - Real.pi * Real.cos (Real.pi * k)| ≤ ε ∧
    |-deriv (fun x => M x 1 0) k - Real.pi * Real.cos (Real.pi * k)| ≤ ε ∧
    |deriv (smallTransferDelta M) k| ≤ ε := by
  obtain ⟨_, _, _, ht⟩ := contDiff_small_transfer_factors hM
  have hd (i j : Fin 2) (x : ℝ) := (hM i j).differentiable (by simp) x
  have hB' x (hx : x ∈ Icc 0 k) :
      |deriv (fun y => M y 0 1) x - Real.pi * Real.cos (Real.pi * x)| ≤ ε := by
    simpa using hε x ⟨hx.1, hx.2.trans hk.2⟩ 0 1
  have hC' x (hx : x ∈ Icc 0 k) :
      |-deriv (fun y => M y 1 0) x - Real.pi * Real.cos (Real.pi * x)| ≤ ε := by
    have h : |deriv (fun y => M y 1 0) x - -(Real.pi * Real.cos (Real.pi * x))| ≤ ε := by
      simpa using hε x ⟨hx.1, hx.2.trans hk.2⟩ 1 0
    rwa [show -deriv (fun y => M y 1 0) x - Real.pi * Real.cos (Real.pi * x) =
      -(deriv (fun y => M y 1 0) x - -(Real.pi * Real.cos (Real.pi * x))) by ring, abs_neg]
  have hdiag x (hx : x ∈ Icc 0 k) (i : Fin 2) :
      |deriv (fun y => M y i i) x - -(Real.pi * Real.sin (Real.pi * x))| ≤ ε := by
    have hi := hε x ⟨hx.1, hx.2.trans hk.2⟩ i i
    fin_cases i <;> simpa using hi
  have hD' x (hx : x ∈ Icc 0 k) : |deriv (smallTransferDelta M) x| ≤ ε := by
    rw [deriv_small_transfer_delta (hd 0 0 x) (hd 1 1 x)]
    have h := abs_half_add_le (hdiag x hx 0)
      (show |-(deriv (fun y => M y 1 1) x - -(Real.pi * Real.sin (Real.pi * x)))| ≤ ε by
        rw [abs_neg]; exact hdiag x hx 1)
    convert h using 2
    ring
  have ht' x (hx : x ∈ Icc 0 k) :
      |deriv (smallTransferTrace M) x - deriv (fun y => Real.cos (Real.pi * y)) x| ≤ ε := by
    have hsum : deriv (smallTransferTrace M) x =
        (deriv (fun y => M y 0 0) x + deriv (fun y => M y 1 1) x) / 2 :=
      (((hd 0 0 x).hasDerivAt.fun_add (hd 1 1 x).hasDerivAt).div_const 2).deriv
    rw [hsum, deriv_rotation_cos]
    convert abs_half_add_le (hdiag x hx 0) (hdiag x hx 1) using 2
    ring
  have hs : ContDiff ℝ 1 (fun x => Real.sin (Real.pi * x)) :=
    contDiff_rotation_sin.of_le (by simp)
  have hbc := abs_dslope_zero_sub_le_of_deriv_sub_le (hf := (hM 0 1).of_le (by simp)) hs hk.1
    (fun x hx => by rw [deriv_rotation_sin]; exact hB' x hx)
  have hcc := abs_dslope_zero_sub_le_of_deriv_sub_le (hf := (hM 1 0).neg.of_le (by simp)) hs hk.1
    (fun x hx => by
      rw [(hd 1 0 x).hasDerivAt.fun_neg.deriv, deriv_rotation_sin]
      exact hC' x hx)
  have hdc := abs_dslope_zero_sub_le_of_deriv_sub_le
    (f := smallTransferDelta M)
    (hf := (((hM 0 0).sub (hM 1 1)).div_const 2).of_le (by simp))
    (hg := contDiff_const (c := (0 : ℝ))) hk.1
    (fun x hx => by simpa only [deriv_const, sub_zero] using hD' x hx)
  have hz : dslope (fun _ : ℝ => (0 : ℝ)) 0 k = 0 := by
    rw [dslope_zero_eq_intervalIntegral contDiff_const]
    simp only [deriv_const, intervalIntegral.integral_zero]
  rw [hz, sub_zero] at hdc
  have htc := abs_dslope_zero_sub_le_of_deriv_sub_le (ht.of_le (by simp))
    (contDiff_rotation_cos.of_le (by simp)) hk.1 ht'
  have htrace : smallTransferTrace M k - Real.cos (Real.pi * k) =
      k * (dslope (smallTransferTrace M) 0 k - dslope (fun x => Real.cos (Real.pi * x)) 0 k) := by
    rw [mul_sub, mul_dslope_zero, mul_dslope_zero, small_transfer_trace_zero h₀,
      mul_zero, Real.cos_zero]
    ring
  have ht_bound : |smallTransferTrace M k - Real.cos (Real.pi * k)| ≤ k * ε := by
    rw [htrace, abs_mul, abs_of_nonneg hk.1]
    exact mul_le_mul_of_nonneg_left htc hk.1
  have hDk := hD' k ⟨hk.1, le_rfl⟩
  have hε₀ := (abs_nonneg _).trans hDk
  have ht_uniform := ht_bound.trans (mul_le_mul_of_nonneg_right hk.2 hε₀)
  refine ⟨hbc, hcc, hdc, ht_bound, ?_, hB' k ⟨hk.1, le_rfl⟩, hC' k ⟨hk.1, le_rfl⟩, hDk⟩
  simpa only [div_eq_inv_mul, mul_one] using ht_uniform

end Transfer

end NLW
