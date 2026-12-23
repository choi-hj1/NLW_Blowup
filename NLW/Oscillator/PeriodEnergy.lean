module

public import NLW.Oscillator.PeriodicForm
public import NLW.Oscillator.HillEnergy

import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Energy estimates for the periodic Hill form

The scaled Hill energy controls the loss of coercivity under inverse transfer.
The periodicity of the form and generator propagates the resulting estimate to
all real times.
-/

public section

open Set WithLp
open scoped Matrix Matrix.Norms.Elementwise

namespace NLW

variable {V : ℝ → ℝ} {k σ h C s t : ℝ}

/-- The two constructions of the frequency-normalized Hill transfer agree. -/
theorem normalized_hill_transfer_eq_scaled_fundamental_matrix (hV : Continuous V)
    (hk : k ≠ 0) :
    normalizedHillTransfer k hV s t = hillScaledFundamentalMatrix k hV s t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normalizedHillTransfer, hillScaledFundamentalMatrix, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two, div_eq_inv_mul]
  · exact mul_comm _ _
  · rw [mul_comm k⁻¹ _, mul_assoc, inv_mul_cancel₀ hk, mul_one]

private theorem hill_potential_sup_le (hC : ∀ r, |V r| ≤ C) :
    hillPotentialSup V 0 Real.pi ≤ C := by
  have h₀ : (0 : ℝ) ∈ Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  exact csSup_le ⟨|V 0|, mem_image_of_mem (fun r => |V r|) h₀⟩ (by
    rintro _ ⟨r, _, rfl⟩
    exact hC r)

/-- On the closed period the squared Euclidean norm of the transfer is bounded
by the potential bound, uniformly for frequencies at least one half. -/
theorem normalized_hill_transfer_norm_sq_le_on_period (hV : Continuous V)
    (hk : 1 / 2 ≤ k) (hC : ∀ r, |V r| ≤ C)
    (hs : s ∈ Icc 0 Real.pi) (ht : t ∈ Icc 0 Real.pi) (x : Fin 2 → ℝ) :
    ‖toLp 2 (normalizedHillTransfer k hV s t *ᵥ x)‖ ^ 2 ≤
      Real.exp (4 * Real.pi * C) * ‖toLp 2 x‖ ^ 2 := by
  rw [normalized_hill_transfer_eq_scaled_fundamental_matrix hV
    (ne_of_gt (lt_of_lt_of_le (by norm_num) hk))]
  refine (hill_scaled_fundamental_matrix_norm_sq_le hV (by norm_num) hk hs ht x).trans ?_
  apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) (sq_nonneg _)
  have hd := hill_potential_sup_le hC
  have hp := mul_le_mul_of_nonneg_left hd (show 0 ≤ 4 * Real.pi by positivity)
  linarith only [hp]

/-- The inverse transfer cannot shrink a squared Euclidean norm by more than
the reciprocal of the forward energy bound. -/
theorem normalized_hill_transfer_inv_norm_sq_lower_bound_on_period (hV : Continuous V)
    (hk : 1 / 2 ≤ k) (hC : ∀ r, |V r| ≤ C)
    (hs : s ∈ Icc 0 Real.pi) (ht : t ∈ Icc 0 Real.pi) (x : Fin 2 → ℝ) :
    ‖toLp 2 x‖ ^ 2 / Real.exp (4 * Real.pi * C) ≤
      ‖toLp 2 ((normalizedHillTransfer k hV s t)⁻¹ *ᵥ x)‖ ^ 2 := by
  have hk₀ : k ≠ 0 := (show 0 < k from lt_of_lt_of_le (by norm_num) hk).ne'
  have hbound := normalized_hill_transfer_norm_sq_le_on_period hV hk hC hs ht
    ((normalizedHillTransfer k hV s t)⁻¹ *ᵥ x)
  rw [Matrix.mulVec_mulVec, inv_normalized_hill_transfer hV hk₀,
    normalized_hill_transfer_mul hV hk₀, normalized_hill_transfer_initial hV hk₀,
    Matrix.one_mulVec] at hbound
  rw [inv_normalized_hill_transfer hV hk₀]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr (by rwa [mul_comm])

/-- The covariant derivative of the periodic form is itself periodic. -/
theorem periodic_deriv_periodic_hill_form_add (hV : Continuous V)
    (hper : Function.Periodic V Real.pi) :
    Function.Periodic (fun t =>
      deriv (periodicHillForm k σ h hV) t +
        (scaledHillGenerator k (V t))ᵀ * periodicHillForm k σ h hV t +
        periodicHillForm k σ h hV t * scaledHillGenerator k (V t)) Real.pi := by
  have hS := periodic_periodicHillForm k σ h hV
  have hd : Function.Periodic (deriv (periodicHillForm k σ h hV)) Real.pi := by
    intro t
    have heq : (fun u => periodicHillForm k σ h hV (u + Real.pi)) =
        periodicHillForm k σ h hV := funext hS
    calc
      _ = deriv (fun u => periodicHillForm k σ h hV (u + Real.pi)) t :=
        (deriv_comp_add_const (periodicHillForm k σ h hV) Real.pi t).symm
      _ = _ := by rw [heq]
  intro t
  dsimp only
  rw [hd t, hS t, hper t]

/-- The quantitative gap gives coercivity of the covariant derivative on the
closed period, including both endpoints. -/
theorem periodic_hill_form_covariant_quadratic_lower_bound_on_period
    (hV : Continuous V) (hper : Function.Periodic V Real.pi)
    (hk : 1 / 2 ≤ k) (hC : ∀ r, |V r| ≤ C) (hh : 0 < h)
    (hgap : ∀ y : Fin 2 → ℝ, h / 2 * ‖toLp 2 y‖ ^ 2 ≤
      y ⬝ᵥ (gapForm σ (normalizedHillTransfer k hV 0 Real.pi) *ᵥ y))
    (hlo : ∀ y : Fin 2 → ℝ, ‖toLp 2 y‖ ^ 2 / 4 ≤
      ‖toLp 2 (normalizedHillTransfer k hV 0 Real.pi *ᵥ y)‖ ^ 2)
    (hhi : ∀ y : Fin 2 → ℝ, ‖toLp 2 (normalizedHillTransfer k hV 0 Real.pi *ᵥ y)‖ ^ 2 ≤
      4 * ‖toLp 2 y‖ ^ 2)
    (ht : t ∈ Icc 0 Real.pi) (x : Fin 2 → ℝ) :
    h / (160 * Real.exp (4 * Real.pi * C)) * ‖toLp 2 x‖ ^ 2 ≤
      x ⬝ᵥ ((deriv (periodicHillForm k σ h hV) t +
        (scaledHillGenerator k (V t))ᵀ * periodicHillForm k σ h hV t +
        periodicHillForm k σ h hV t * scaledHillGenerator k (V t)) *ᵥ x) := by
  have hk₀ : k ≠ 0 := (show 0 < k from lt_of_lt_of_le (by norm_num) hk).ne'
  have h₀ : (0 : ℝ) ∈ Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  calc
    _ = (h / 160) * (‖toLp 2 x‖ ^ 2 / Real.exp (4 * Real.pi * C)) := by ring
    _ ≤ (h / 160) * ‖toLp 2 ((normalizedHillTransfer k hV 0 t)⁻¹ *ᵥ x)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left
        (normalized_hill_transfer_inv_norm_sq_lower_bound_on_period hV hk hC h₀ ht x)
        (by positivity)
    _ ≤ _ := deriv_periodic_hill_form_quadratic_lower_bound hV hk₀ hper hh hgap hlo hhi ht x

/-- The same coercivity estimate holds at every real time by periodicity. -/
theorem periodic_hill_form_covariant_quadratic_lower_bound
    (hV : Continuous V) (hper : Function.Periodic V Real.pi)
    (hk : 1 / 2 ≤ k) (hC : ∀ r, |V r| ≤ C) (hh : 0 < h)
    (hgap : ∀ y : Fin 2 → ℝ, h / 2 * ‖toLp 2 y‖ ^ 2 ≤
      y ⬝ᵥ (gapForm σ (normalizedHillTransfer k hV 0 Real.pi) *ᵥ y))
    (hlo : ∀ y : Fin 2 → ℝ, ‖toLp 2 y‖ ^ 2 / 4 ≤
      ‖toLp 2 (normalizedHillTransfer k hV 0 Real.pi *ᵥ y)‖ ^ 2)
    (hhi : ∀ y : Fin 2 → ℝ, ‖toLp 2 (normalizedHillTransfer k hV 0 Real.pi *ᵥ y)‖ ^ 2 ≤
      4 * ‖toLp 2 y‖ ^ 2)
    (t : ℝ) (x : Fin 2 → ℝ) :
    h / (160 * Real.exp (4 * Real.pi * C)) * ‖toLp 2 x‖ ^ 2 ≤
      x ⬝ᵥ ((deriv (periodicHillForm k σ h hV) t +
        (scaledHillGenerator k (V t))ᵀ * periodicHillForm k σ h hV t +
        periodicHillForm k σ h hV t * scaledHillGenerator k (V t)) *ᵥ x) := by
  let n := toIcoDiv Real.pi_pos 0 t
  have ht : t - n • Real.pi ∈ Ico 0 Real.pi := by
    rw [self_sub_toIcoDiv_zsmul Real.pi_pos 0 t]
    exact toIcoMod_mem_Ico' Real.pi_pos t
  have hbound := periodic_hill_form_covariant_quadratic_lower_bound_on_period
    hV hper hk hC hh hgap hlo hhi ⟨ht.1, ht.2.le⟩ x
  rwa [(periodic_deriv_periodic_hill_form_add hV hper (k := k) (σ := σ) (h := h)).sub_zsmul_eq
    n (x := t)] at hbound

/-- Each normalized transfer entry on the closed period is bounded uniformly
by the potential bound. -/
theorem abs_normalized_hill_transfer_apply_le_on_period (hV : Continuous V)
    (hk : 1 / 2 ≤ k) (hC : ∀ r, |V r| ≤ C)
    (hs : s ∈ Icc 0 Real.pi) (ht : t ∈ Icc 0 Real.pi) (i j : Fin 2) :
    |normalizedHillTransfer k hV s t i j| ≤ Real.exp (2 * Real.pi * C) := by
  rw [normalized_hill_transfer_eq_scaled_fundamental_matrix hV
    (ne_of_gt (lt_of_lt_of_le (by norm_num) hk))]
  refine (abs_hill_scaled_fundamental_matrix_apply_le hV (by norm_num) hk hs ht i j).trans ?_
  apply Real.exp_le_exp.mpr
  have hp := mul_le_mul_of_nonneg_left (hill_potential_sup_le hC)
    (show 0 ≤ 2 * Real.pi by positivity)
  linarith only [hp]

private theorem abs_matrix_mul_apply_le {A B : Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (ha : ∀ i j, |A i j| ≤ a) (hb : ∀ i j, |B i j| ≤ b)
    (i j : Fin 2) : |(A * B) i j| ≤ 2 * a * b := by
  have hab (l : Fin 2) : |A i l * B l j| ≤ a * b := by
    rw [abs_mul]
    exact mul_le_mul (ha i l) (hb l j) (abs_nonneg _) ((abs_nonneg _).trans (ha i l))
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  refine (abs_add_le ..).trans ?_
  linarith only [hab 0, hab 1]

private theorem abs_gap_pullback_apply_le {P R : Matrix (Fin 2) (Fin 2) ℝ} {p : ℝ}
    (hP : ∀ i j, |P i j| ≤ p) (hR : ∀ i j, |R i j| ≤ 2)
    (i j : Fin 2) : |gapPullback P R i j| ≤ 8 * p ^ 2 := by
  have hP' : ∀ i j, |Pᵀ i j| ≤ p := fun i j => hP j i
  have hmul := abs_matrix_mul_apply_le (abs_matrix_mul_apply_le hP' hR) hP i j
  change |gapPullback P R i j| ≤ _ at hmul
  exact hmul.trans_eq (by ring)

private theorem abs_affine_swap_apply_le (hσ : |σ| = 1) (hh : 0 ≤ h) (hsmall : h ≤ 1 / 10)
    {u : ℝ} (hu : |u| ≤ Real.pi) (i j : Fin 2) :
    |(signedSwap σ + (h / 40 * u) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j| ≤ 2 := by
  have hc : |h / 40 * u| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ h / 40)]
    have hp : (h / 40) * |u| ≤ (1 / 400 : ℝ) * 4 :=
      mul_le_mul (by linarith only [hsmall]) (hu.trans Real.pi_le_four)
        (abs_nonneg _) (by norm_num)
    linarith only [hp]
  have hs : |signedSwap σ i j| ≤ 1 := by
    fin_cases i <;> fin_cases j <;> simp [signedSwap, hσ]
  have hid : |(1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  have hp := mul_le_mul hc hid (abs_nonneg _) zero_le_one
  linarith only [hs, hp]

/-- For either sign and gap size between zero and one tenth, every entry of
the periodic form is bounded by `8 * exp (4 * π * C)` at all real times. The
entry estimate uses only the potential bound and the size of the affine terms. -/
theorem abs_periodic_hill_form_apply_le (hV : Continuous V)
    (hper : Function.Periodic V Real.pi) (hk : 1 / 2 ≤ k) (hC : ∀ r, |V r| ≤ C)
    (hσ : |σ| = 1) (hh : 0 ≤ h) (hsmall : h ≤ 1 / 10)
    (t : ℝ) (i j : Fin 2) :
    |periodicHillForm k σ h hV t i j| ≤ 8 * Real.exp (4 * Real.pi * C) := by
  have hk₀ : k ≠ 0 := (show 0 < k from lt_of_lt_of_le (by norm_num) hk).ne'
  let n := toIcoDiv Real.pi_pos 0 t
  let u := t - n • Real.pi
  have hu : u ∈ Icc 0 Real.pi := by
    have hu' : u ∈ Ico 0 Real.pi := by
      dsimp only [u, n]
      rw [self_sub_toIcoDiv_zsmul Real.pi_pos 0 t]
      exact toIcoMod_mem_Ico' Real.pi_pos t
    exact ⟨hu'.1, hu'.2.le⟩
  rw [← (periodic_periodicHillForm k σ h hV).sub_zsmul_eq n (x := t)]
  change |periodicHillForm k σ h hV u i j| ≤ _
  rw [(periodic_hill_form_eventuallyEq (σ := σ) (h := h) hV hk₀ hper hu).eq_of_nhds]
  let P := normalizedHillTransfer k hV u 0
  let Q := normalizedHillTransfer k hV u Real.pi
  let R₀ := signedSwap σ + (h / 40 * u) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let R₁ := signedSwap σ + (h / 40 * (u - Real.pi)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let χ := gapInterpolationCutoff u
  have hdecomp : hillGapPullback k σ h hV u =
      (1 - χ) • gapPullback P R₀ + χ • gapPullback Q R₁ := by
    have hcomp : normalizedHillTransfer k hV 0 Real.pi * P = Q :=
      normalized_hill_transfer_mul hV hk₀ u 0 Real.pi
    simp only [hillGapPullback, inv_normalized_hill_transfer hV hk₀]
    change gapPullback P ((1 - χ) • R₀ +
      χ • gapPullback (normalizedHillTransfer k hV 0 Real.pi) R₁) = _
    rw [← hcomp]
    simp only [gapPullback, Matrix.transpose_mul, mul_add, add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have h₀ : (0 : ℝ) ∈ Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hπ : Real.pi ∈ Icc 0 Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
  have hP := abs_normalized_hill_transfer_apply_le_on_period hV hk hC hu h₀
  have hQ := abs_normalized_hill_transfer_apply_le_on_period hV hk hC hu hπ
  have hR₀ : ∀ i j, |R₀ i j| ≤ 2 :=
    abs_affine_swap_apply_le hσ hh hsmall (by rw [abs_of_nonneg hu.1]; exact hu.2)
  have hR₁ : ∀ i j, |R₁ i j| ≤ 2 :=
    abs_affine_swap_apply_le hσ hh hsmall (by
      rw [abs_of_nonpos (sub_nonpos.mpr hu.2)]
      linarith only [hu.1])
  have hχ : χ ∈ Icc 0 1 := gapInterpolationCutoff_mem_Icc u
  have hχ' := sub_nonneg.mpr hχ.2
  rw [hdecomp]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hχ', abs_of_nonneg hχ.1]
  calc
    _ ≤ (1 - χ) * (8 * Real.exp (2 * Real.pi * C) ^ 2) +
          χ * (8 * Real.exp (2 * Real.pi * C) ^ 2) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (abs_gap_pullback_apply_le hP hR₀ i j) hχ')
        (mul_le_mul_of_nonneg_left (abs_gap_pullback_apply_le hQ hR₁ i j) hχ.1)
    _ = 8 * Real.exp (4 * Real.pi * C) := by
      rw [← add_mul, sub_add_cancel, one_mul, pow_two, ← Real.exp_add]
      congr 2
      ring

end NLW
