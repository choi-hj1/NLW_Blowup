module

public import NLW.Oscillator.HillUniform
public import NLW.Oscillator.PeriodTranslation

import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Uniform frequency derivatives of the centered periodic Hill form

On one centered period the form is a polynomial in forward and backward transfers,
with angle-dependent coefficients bounded on the closed period. Periodicity then
gives the same estimates on the real line.
-/

public section

open Set Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

private noncomputable def matrixMulCLM : Mat →L[ℝ] Mat →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul ℝ Mat))

private noncomputable def matrixTransposeCLM : Mat →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toLinearMap

private theorem contDiffOn_matrix_mul {f g : ℝ → Mat}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hg : ContDiffOn ℝ ∞ g (Ioi 0)) :
    ContDiffOn ℝ ∞ (fun k => f k * g k) (Ioi 0) := by
  change ContDiffOn ℝ ∞ (fun k => matrixMulCLM (f k) (g k)) (Ioi 0)
  exact (matrixMulCLM.contDiff.comp_contDiffOn hf).clm_apply hg

private theorem contDiffOn_matrix_transpose {f : ℝ → Mat}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    ContDiffOn ℝ ∞ (fun k => (f k)ᵀ) (Ioi 0) :=
  matrixTransposeCLM.contDiff.comp_contDiffOn hf

private theorem iteratedDeriv_matrix_transpose {f : ℝ → Mat} {k : ℝ}
    (hf : ContDiffAt ℝ ∞ f k) (n : ℕ) :
    iteratedDeriv n (fun v => (f v)ᵀ) k = (iteratedDeriv n f k)ᵀ := by
  have h := congrArg (fun B : ℝ [×n]→L[ℝ] Mat => B fun _ => 1)
    (matrixTransposeCLM.iteratedFDeriv_comp_left hf (show (n : ℕ∞ω) ≤ ∞ by simp))
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
  exact h

/-- The entrywise maximum norm of a frequency derivative of a matrix product
is bounded by the binomial convolution of the two derivative bounds. -/
theorem norm_iteratedDeriv_matrix_mul_le {f g : ℝ → Mat} {k : ℝ} (hk : 0 < k)
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hg : ContDiffOn ℝ ∞ g (Ioi 0))
    {A B : ℕ → ℝ} (hA : ∀ n, ‖iteratedDeriv n f k‖ ≤ A n)
    (hB : ∀ n, ‖iteratedDeriv n g k‖ ≤ B n) (n : ℕ) :
    ‖iteratedDeriv n (fun v => f v * g v) k‖ ≤
      2 * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A i * B (n - i) := by
  have hk' : k ∈ Ioi (0 : ℝ) := hk
  have h := matrixMulCLM.norm_iteratedFDerivWithin_le_of_bilinear hf hg
    isOpen_Ioi.uniqueDiffOn hk' (show (n : ℕ∞ω) ≤ ∞ by simp)
  simp only [iteratedFDerivWithin_of_isOpen _ isOpen_Ioi hk',
    norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  refine h.trans (mul_le_mul ?_ ?_ (by positivity) (by norm_num))
  · apply ContinuousLinearMap.opNorm_le_bound _ (show (0 : ℝ) ≤ 2 by norm_num)
    intro A
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro B
    change ‖A * B‖ ≤ 2 * ‖A‖ * ‖B‖
    apply (Matrix.norm_le_iff (by positivity)).mpr
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    calc
      _ ≤ ‖A i 0 * B 0 j‖ + ‖A i 1 * B 1 j‖ := norm_add_le _ _
      _ ≤ ‖A‖ * ‖B‖ + ‖A‖ * ‖B‖ := by
        simp only [norm_mul]
        exact add_le_add
          (mul_le_mul (Matrix.norm_apply_le_norm _) (Matrix.norm_apply_le_norm _)
            (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul (Matrix.norm_apply_le_norm _) (Matrix.norm_apply_le_norm _)
            (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  · apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hA i) (Nat.cast_nonneg _)) (hB _)
      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hA i)))

private theorem norm_iteratedDeriv_const_le {A : Mat} {C k : ℝ}
    (hA : ‖A‖ ≤ C) (n : ℕ) : ‖iteratedDeriv n (fun _ : ℝ => A) k‖ ≤ C := by
  cases n with
  | zero => simpa only [iteratedDeriv_zero] using hA
  | succ n =>
    rw [iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero _), norm_zero]
    exact (norm_nonneg _).trans hA

private theorem norm_signedSwap_le {σ : ℝ} (hσ : |σ| = 1) : ‖signedSwap σ‖ ≤ 1 := by
  apply (Matrix.norm_le_iff zero_le_one).mpr
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [signedSwap, Real.norm_eq_abs, hσ]

private theorem norm_gap_affine_le {σ h t : ℝ} (hσ : |σ| = 1)
    (hh : 0 ≤ h) (hh' : h ≤ 1 / 10) (ht : |t| ≤ Real.pi) :
    ‖signedSwap σ + (h / 40 * t) • (1 : Mat)‖ ≤ 1 + Real.pi := by
  refine (norm_add_le _ _).trans (add_le_add (norm_signedSwap_le hσ) ?_)
  rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (div_nonneg hh (by norm_num))]
  calc
    _ ≤ 1 * Real.pi := mul_le_mul (by linarith) ht (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- On the closed centered period, the actual periodic form is pulled back by
backward evolution from the angle to the left endpoint. -/
theorem centered_periodic_hill_form_eq_backward {V : ℝ → ℝ} {k σ h θ : ℝ}
    (hV : Continuous V) (hk : k ≠ 0) (hper : Function.Periodic V Real.pi)
    (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    centeredPeriodicHillForm k σ h hV θ =
      gapPullback (normalizedHillTransfer k hV θ (-(Real.pi / 2)))
        (gapMatrix σ h (normalizedHillTransfer k hV (-(Real.pi / 2)) (Real.pi / 2))
          (θ + Real.pi / 2)) := by
  rw [centered_periodic_hill_form_eq hV hk hper hθ, inv_normalized_hill_transfer hV hk]

private theorem exists_centered_angle {V : ℝ → ℝ} (hV : Continuous V) (θ : ℝ) :
    ∃ t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), ∀ k σ h,
      centeredPeriodicHillForm k σ h hV θ = centeredPeriodicHillForm k σ h hV t := by
  let n := toIcoDiv Real.pi_pos (-(Real.pi / 2)) θ
  refine ⟨θ - n • Real.pi, ?_, fun k σ h => ?_⟩
  · rw [self_sub_toIcoDiv_zsmul]
    apply Ico_subset_Icc_self
    simpa only [show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] using
      toIcoMod_mem_Ico Real.pi_pos (-(Real.pi / 2)) θ
  · exact ((periodic_centeredPeriodicHillForm k σ h hV).sub_zsmul_eq n (x := θ)).symm

private theorem contDiffOn_gapMatrix_frequency {M : ℝ → Mat}
    (hM : ContDiffOn ℝ ∞ M (Ioi 0)) (σ h t : ℝ) :
    ContDiffOn ℝ ∞ (fun k => gapMatrix σ h (M k) t) (Ioi 0) := by
  simp only [gapMatrix, gapPullback]
  exact (contDiffOn_const.const_smul _).add
    ((contDiffOn_matrix_mul
      (contDiffOn_matrix_mul (contDiffOn_matrix_transpose hM) contDiffOn_const) hM).const_smul _)

/-- At every fixed angle the centered periodic Hill form is smooth on the
positive frequency axis, with the sign and height held constant. -/
theorem contDiffOn_centeredPeriodicHillForm {V : ℝ → ℝ}
    (hV : Continuous V) (hper : Function.Periodic V Real.pi) (σ h θ : ℝ) :
    ContDiffOn ℝ ∞ (fun k => centeredPeriodicHillForm k σ h hV θ) (Ioi 0) := by
  obtain ⟨t, ht, hθ⟩ := exists_centered_angle hV θ
  let P := fun k => normalizedHillTransfer k hV t (-(Real.pi / 2))
  let M := fun k => normalizedHillTransfer k hV (-(Real.pi / 2)) (Real.pi / 2)
  have hP : ContDiffOn ℝ ∞ P (Ioi 0) := contDiffOn_normalizedHillTransfer hV _ _
  have hM : ContDiffOn ℝ ∞ M (Ioi 0) := contDiffOn_normalizedHillTransfer hV _ _
  have hR := contDiffOn_gapMatrix_frequency hM σ h (t + Real.pi / 2)
  refine (contDiffOn_matrix_mul
    (contDiffOn_matrix_mul (contDiffOn_matrix_transpose hP) hR) hP).congr ?_
  intro k hk
  exact (hθ k σ h).trans (centered_periodic_hill_form_eq_backward hV
    (mem_Ioi.mp hk).ne' hper ht)

private noncomputable def matrixProductBound (A B : ℕ → ℝ) (n : ℕ) : ℝ :=
  2 * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A i * B (n - i)

private theorem norm_iteratedDeriv_gapMatrix_frequency_le {M : ℝ → Mat} {k σ h t : ℝ}
    (hk : 0 < k) (hM : ContDiffOn ℝ ∞ M (Ioi 0)) (hσ : |σ| = 1)
    (hh : 0 ≤ h) (hh' : h ≤ 1 / 10) (ht : t ∈ Icc 0 Real.pi) {B : ℕ → ℝ}
    (hB : ∀ n, ‖iteratedDeriv n M k‖ ≤ B n) (n : ℕ) :
    ‖iteratedDeriv n (fun v => gapMatrix σ h (M v) t) k‖ ≤
      (1 + Real.pi) + matrixProductBound
        (matrixProductBound B (fun _ => 1 + Real.pi)) B n := by
  let A₀ : Mat := signedSwap σ + (h / 40 * t) • (1 : Mat)
  let A₁ : Mat := signedSwap σ + (h / 40 * (t - Real.pi)) • (1 : Mat)
  let G : ℝ → Mat := fun v => (M v)ᵀ * A₁ * M v
  let c := gapInterpolationCutoff t
  have hc : c ∈ Icc (0 : ℝ) 1 := gapInterpolationCutoff_mem_Icc t
  have hA₀ : ‖A₀‖ ≤ 1 + Real.pi := norm_gap_affine_le hσ hh hh'
    (by rw [abs_of_nonneg ht.1]; exact ht.2)
  have hA₁ : ‖A₁‖ ≤ 1 + Real.pi := norm_gap_affine_le hσ hh hh'
    (by rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]; linarith only [ht.1])
  have hT := contDiffOn_matrix_transpose hM
  have hTA : ContDiffOn ℝ ∞ (fun v => (M v)ᵀ * A₁) (Ioi 0) :=
    contDiffOn_matrix_mul hT contDiffOn_const
  have hG : ContDiffOn ℝ ∞ G (Ioi 0) := contDiffOn_matrix_mul hTA hM
  have hMt (j : ℕ) : ‖iteratedDeriv j (fun v => (M v)ᵀ) k‖ ≤ B j := by
    rw [iteratedDeriv_matrix_transpose (hM.contDiffAt (isOpen_Ioi.mem_nhds hk)),
      Matrix.norm_transpose]
    exact hB j
  have hGbound : ‖iteratedDeriv n G k‖ ≤
      matrixProductBound (matrixProductBound B (fun _ => 1 + Real.pi)) B n :=
    norm_iteratedDeriv_matrix_mul_le hk hTA hM
      (norm_iteratedDeriv_matrix_mul_le hk hT contDiffOn_const hMt
        (norm_iteratedDeriv_const_le hA₁)) hB n
  have hGk : ContDiffAt ℝ (n : ℕ∞ω) G k :=
    (hG.contDiffAt (isOpen_Ioi.mem_nhds hk)).of_le (by simp)
  have h₀ : ContDiffAt ℝ (n : ℕ∞ω) (fun _ : ℝ => A₀) k := contDiffAt_const
  change ‖iteratedDeriv n (fun v => (1 - c) • A₀ + c • G v) k‖ ≤ _
  rw [iteratedDeriv_fun_add (h₀.const_smul _) (hGk.const_smul _),
    iteratedDeriv_fun_const_smul h₀, iteratedDeriv_fun_const_smul hGk]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hc.2)]
    calc
      _ ≤ 1 * (1 + Real.pi) := mul_le_mul (sub_le_self _ hc.1)
        (norm_iteratedDeriv_const_le hA₀ n) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.1]
    calc
      _ ≤ 1 * _ := mul_le_mul hc.2 hGbound (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

/-- For each derivative order and positive lower frequency cutoff, the centered
periodic Hill form has a uniform frequency derivative bound. The constant is
chosen before the frequency, angle, sign and gap height. The norm is the
entrywise maximum norm. -/
theorem exists_norm_iteratedDeriv_centeredPeriodicHillForm_le {V : ℝ → ℝ}
    (hV : Continuous V) (hper : Function.Periodic V Real.pi) {κ : ℝ} (hκ : 0 < κ)
    (n : ℕ) : ∃ C > (0 : ℝ), ∀ (k σ h θ : ℝ), κ ≤ k → |σ| = 1 →
      0 ≤ h → h ≤ 1 / 10 →
      ‖iteratedDeriv n (fun v => centeredPeriodicHillForm v σ h hV θ) k‖ ≤ C := by
  let a := -(Real.pi / 2)
  let b := Real.pi / 2
  let S := hillPotentialSup V a b
  let B := hillUniformDerivativeBound (Real.exp (S / κ * (b - a))) (b - a) S κ
  let R := fun j => (1 + Real.pi) + matrixProductBound
    (matrixProductBound B (fun _ => 1 + Real.pi)) B j
  let C := matrixProductBound (matrixProductBound B R) B n
  refine ⟨|C| + 1, by positivity, ?_⟩
  intro k σ h θ hk hσ hh hh'
  have hk₀ : 0 < k := hκ.trans_le hk
  obtain ⟨t, ht, hθ⟩ := exists_centered_angle hV θ
  have hab : a ≤ b := by dsimp [a, b]; linarith only [Real.pi_pos]
  let P := fun v => normalizedHillTransfer v hV t a
  let M := fun v => normalizedHillTransfer v hV a b
  let G := fun v => gapMatrix σ h (M v) (t + Real.pi / 2)
  have hP : ContDiffOn ℝ ∞ P (Ioi 0) := contDiffOn_normalizedHillTransfer hV _ _
  have hM : ContDiffOn ℝ ∞ M (Ioi 0) := contDiffOn_normalizedHillTransfer hV _ _
  have hG : ContDiffOn ℝ ∞ G (Ioi 0) := contDiffOn_gapMatrix_frequency hM _ _ _
  have ht' : t + Real.pi / 2 ∈ Icc 0 Real.pi :=
    ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  have hPB (j : ℕ) : ‖iteratedDeriv j P k‖ ≤ B j :=
    norm_iteratedDeriv_normalizedHillTransfer_le hV hκ hk ht ⟨le_rfl, hab⟩ j
  have hMB (j : ℕ) : ‖iteratedDeriv j M k‖ ≤ B j :=
    norm_iteratedDeriv_normalizedHillTransfer_le hV hκ hk ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ j
  have hPTB (j : ℕ) : ‖iteratedDeriv j (fun v => (P v)ᵀ) k‖ ≤ B j := by
    rw [iteratedDeriv_matrix_transpose (hP.contDiffAt (isOpen_Ioi.mem_nhds hk₀)),
      Matrix.norm_transpose]
    exact hPB j
  have hGB (j : ℕ) : ‖iteratedDeriv j G k‖ ≤ R j :=
    norm_iteratedDeriv_gapMatrix_frequency_le hk₀ hM hσ hh hh' ht' hMB j
  have hEq : (fun v => centeredPeriodicHillForm v σ h hV θ) =ᶠ[𝓝 k]
      (fun v => (P v)ᵀ * G v * P v) := by
    filter_upwards [Ioi_mem_nhds hk₀] with v hv
    exact (hθ v σ h).trans
      (centered_periodic_hill_form_eq_backward hV (mem_Ioi.mp hv).ne' hper ht)
  rw [(hEq.iteratedDeriv n).eq_of_nhds]
  have hPT := contDiffOn_matrix_transpose hP
  have hC : ‖iteratedDeriv n (fun v => (P v)ᵀ * G v * P v) k‖ ≤ C :=
    norm_iteratedDeriv_matrix_mul_le hk₀ (contDiffOn_matrix_mul hPT hG) hP
      (norm_iteratedDeriv_matrix_mul_le hk₀ hPT hG hPTB hGB) hPB n
  exact hC.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

end NLW
