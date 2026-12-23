module

public import NLW.Statement
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

import NLW.Angular.FourierMoment
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # First absolute moments of dyadically rescaled Fourier kernels -/

public section

namespace NLW

open MeasureTheory
open scoped FourierTransform SchwartzMap LineDeriv InnerProductSpace

private theorem schwartz_norm_toLp_two (f : 𝓢(Space, ℂ)) :
    ‖f.toLp 2‖ = Real.sqrt (∫ x : Space, ‖f x‖ ^ 2) := by
  rw [SchwartzMap.norm_toLp' (by norm_num) (by norm_num), Real.sqrt_eq_rpow]
  norm_num [Real.rpow_two]

private theorem sqrt_add_sum_le {a : ℝ} (ha : 0 ≤ a) (b : Fin 3 → ℝ)
    (hb : ∀ i, 0 ≤ b i) :
    Real.sqrt (a + ∑ i, b i) ≤ Real.sqrt a + ∑ i, Real.sqrt (b i) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hsum : (∑ i, b i) ≤ (∑ i, Real.sqrt (b i)) ^ 2 := by
    simpa only [Real.sq_sqrt (hb _)] using
      (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        (f := fun i ↦ Real.sqrt (b i)) (fun i _ ↦ Real.sqrt_nonneg (b i)))
  have hcross : 0 ≤ Real.sqrt a * ∑ i, Real.sqrt (b i) := by positivity
  nlinarith only [hsum, hcross, Real.sq_sqrt ha]

/-- The first absolute moment of a Schwartz kernel is controlled by the L² norms
of its Fourier transform and the three pure third coordinate derivatives. -/
theorem schwartz_first_moment_le_fourier_derivatives (K : 𝓢(Space, ℂ)) :
    (∫ x : Space, ‖x‖ * ‖K x‖) ≤
      (27 * Real.sqrt (∫ x : Space, ((1 + ‖x‖) ^ (4 : ℕ))⁻¹)) *
        (‖(𝓕 K).toLp 2‖ + ∑ i : Fin 3,
          ‖(∂^{fun _ : Fin 3 ↦ EuclideanSpace.single i (1 : ℝ)} (𝓕 K)).toLp 2‖) := by
  let f : 𝓢(Space, ℂ) := 𝓕 K
  let a : ℝ := ∫ x : Space, ‖f x‖ ^ 2
  let b : Fin 3 → ℝ := fun i ↦
    ∫ x : Space, ‖(∂^{fun _ : Fin 3 ↦ EuclideanSpace.single i (1 : ℝ)} f) x‖ ^ 2
  have hreflection (x : Space) : 𝓕 (f : Space → ℂ) x = K (-x) := by
    have h : (𝓕⁻ f) (-x) = K (-x) :=
      congrArg (fun g : 𝓢(Space, ℂ) ↦ g (-x)) (FourierTransform.fourierInv_fourier_eq K)
    simpa only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg] using h
  have hm : Integrable (fun x : Space ↦ ‖x‖ * ‖K x‖) := by
    simpa only [pow_one] using K.integrable_pow_mul volume 1
  have hle : (∫ x : Space, ‖x‖ * ‖K x‖) ≤
      ∫ x : Space, (1 + ‖x‖) ^ (1 : ℕ) * ‖𝓕 (f : Space → ℂ) x‖ := by
    rw [← integral_neg_eq_self (fun x : Space ↦ ‖x‖ * ‖K x‖)]
    refine integral_mono ?_ (schwartz_fourier_moment_le f 1).1 ?_
    · simpa only [neg_one_smul] using hm.comp_smul (R := (-1 : ℝ)) (by norm_num)
    · intro x
      simp only [norm_neg, hreflection, pow_one]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
  have hw := schwartz_fourier_weighted_sq_le_derivatives f 3
  change _ ≤ (3 : ℝ) ^ (3 * 2 : ℕ) * (a + ∑ i, b i) at hw
  have ha : 0 ≤ a := integral_nonneg fun _ ↦ sq_nonneg _
  have hb (i : Fin 3) : 0 ≤ b i := integral_nonneg fun _ ↦ sq_nonneg _
  refine hle.trans ((schwartz_fourier_moment_le f 1).2.trans ?_)
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hw) (Real.sqrt_nonneg _)).trans ?_
  rw [show (3 : ℝ) ^ (3 * 2 : ℕ) = 27 ^ 2 by norm_num, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 27)]
  simp only [schwartz_norm_toLp_two]
  rw [← mul_assoc, mul_comm (Real.sqrt _) (27 : ℝ)]
  exact mul_le_mul_of_nonneg_left (sqrt_add_sum_le ha b hb) (by positivity)

/-- Inverse Fourier transformation of a dilated symbol with amplitude a.
In three dimensions the spatial amplitude includes the factor r³. -/
theorem fourierInv_dilate_apply (b : Space → ℂ) (a r : ℝ) (hr : 0 < r) (x : Space) :
    𝓕⁻ (fun ξ : Space ↦ a • b (r⁻¹ • ξ)) x = (a * r ^ 3) • (𝓕⁻ b (r • x)) := by
  simp only [Real.fourierInv_eq]
  have h (ξ : Space) :
      Real.fourierChar (inner ℝ ξ x) • (a • b (r⁻¹ • ξ)) =
        a • (Real.fourierChar (inner ℝ (r⁻¹ • ξ) (r • x)) • b (r⁻¹ • ξ)) := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hr.ne',
      one_mul, smul_comm]
  simp_rw [h, integral_smul]
  rw [Measure.integral_comp_inv_smul volume
    (fun ξ : Space ↦ Real.fourierChar (inner ℝ ξ (r • x)) • b ξ),
    finrank_euclideanSpace_fin, abs_of_pos (pow_pos hr _), smul_smul]

/-- Dilating a kernel in space by r and multiplying its amplitude by a r³
multiplies its first absolute moment by a/r. -/
theorem first_moment_dilate (K : Space → ℂ) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    (∫ x : Space, ‖x‖ * ‖(a * r ^ 3) • K (r • x)‖) =
      (a / r) * ∫ x : Space, ‖x‖ * ‖K x‖ := by
  have h (x : Space) : ‖x‖ * ‖(a * r ^ 3) • K (r • x)‖ =
      (a * r ^ 3 / r) * (‖r • x‖ * ‖K (r • x)‖) := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg (mul_nonneg ha (pow_nonneg hr.le _))]
    field_simp [hr.ne']
  simp_rw [h, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume
    (fun x : Space ↦ ‖x‖ * ‖K x‖) r (hR := hr.le), finrank_euclideanSpace_fin, smul_eq_mul]
  field_simp [hr.ne']

/-- For the rescaled symbol 2^(m*d) b(2^(-m) ξ), its inverse Fourier kernel
has first absolute moment exactly 2^(m*(d-1)) times that of the original kernel. -/
theorem first_moment_fourierInv_dyadic (b : 𝓢(Space, ℂ)) (m d : ℝ) :
    (∫ x : Space, ‖x‖ *
        ‖𝓕⁻ (fun ξ : Space ↦ (2 : ℝ) ^ (m * d) • b (((2 : ℝ) ^ (-m)) • ξ)) x‖) =
      (2 : ℝ) ^ (m * (d - 1)) * ∫ x : Space, ‖x‖ * ‖𝓕⁻ (b : Space → ℂ) x‖ := by
  have hscale : 0 < (2 : ℝ) ^ m := Real.rpow_pos_of_pos (by norm_num) _
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  simp_rw [fourierInv_dilate_apply (b : Space → ℂ) ((2 : ℝ) ^ (m * d)) _ hscale]
  rw [first_moment_dilate (𝓕⁻ (b : Space → ℂ)) (by positivity) (by positivity),
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_sub_one hscale.ne',
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]

end NLW
