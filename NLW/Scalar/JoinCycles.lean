module

public import NLW.Scalar.AbsoluteConvolution
public import NLW.Scalar.BackwardCommutators
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.Ring
import NLW.Angular.FourierMoment

/-! # Spatial joining in cycles frequencies

For a Schwartz coefficient, each spatial derivative contributes a factor
of `2 * Real.pi` to the coefficient profile supplied to the joining shift.
The input symbols and the coefficient moment weights use the same cycles
frequency variable throughout.
-/

public section

namespace NLW

open MeasureTheory
open scoped FourierTransform SchwartzMap LineDeriv InnerProductSpace

/-- The Fourier transform of the pointwise product of two Schwartz functions
is their Fourier convolution, with Mathlib's volume measure. -/
theorem fourier_schwartz_mul_eq_complexConvolution (c u : 𝓢(Space, ℂ)) (ξ : Space) :
    𝓕 (fun x ↦ c x * u x) ξ =
      complexConvolution (𝓕 (c : Space → ℂ)) (𝓕 (u : Space → ℂ)) ξ := by
  let B := ContinuousLinearMap.mul ℂ ℂ
  let w := SchwartzMap.convolution B (𝓕 c) (𝓕 u)
  have hw : (w : Space → ℂ) =
      complexConvolution (𝓕 (c : Space → ℂ)) (𝓕 (u : Space → ℂ)) := by
    funext x
    rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe, complexConvolution_eq]
    exact SchwartzMap.convolution_apply B (𝓕 c) (𝓕 u) x
  have hprod : (fun x ↦ c x * u x) =
      (𝓕⁻ w : 𝓢(Space, ℂ)) := by
    funext x
    rw [SchwartzMap.fourierInv_coe, hw, fourierInv_complexConvolution]
    · simp only [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
        FourierTransform.fourierInv_fourier_eq]
    · exact (𝓕 c : 𝓢(Space, ℂ)).integrable
    · exact (𝓕 u : 𝓢(Space, ℂ)).integrable
  rw [hprod, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  exact congrFun hw ξ

/-- The coordinate line derivative has multiplier `2π i ηᵢ` in cycles. -/
theorem fourier_schwartz_coord_deriv_apply (u : 𝓢(Space, ℂ)) (i : Fin 3) (η : Space) :
    𝓕 (∂_{EuclideanSpace.single i (1 : ℝ)} u) η =
      (2 * Real.pi : ℝ) • ((Complex.I * (η i : ℂ)) * 𝓕 u η) := by
  let e : Space := EuclideanSpace.single i (1 : ℝ)
  have hg : (inner ℝ · e).HasTemperateGrowth := ((innerSL ℝ).flip e).hasTemperateGrowth
  have hi : inner ℝ η e = η i := by
    simp [e, EuclideanSpace.inner_single_right]
  change 𝓕 (∂_{e} u) η = _
  rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply hg, hi]
  simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

private theorem fourier_schwartz_mul_eq_scaled_shift (c u v : 𝓢(Space, ℂ)) (b : ℝ)
    (p : Space → ℂ) (hv : ∀ η, 𝓕 v η = b • (p η * 𝓕 u η)) (ξ : Space) :
    𝓕 (fun x ↦ c x * v x) ξ =
      backwardFourierShift volume (fun z ↦ b • 𝓕 c z) (fun _ η ↦ p η)
        (𝓕 (u : Space → ℂ)) ξ := by
  rw [fourier_schwartz_mul_eq_complexConvolution, complexConvolution, backwardFourierShift]
  apply integral_congr_ae
  refine .of_forall fun z ↦ ?_
  change 𝓕 c z * 𝓕 v (ξ - z) = p (ξ - z) * (b • 𝓕 c z * 𝓕 u (ξ - z))
  rw [hv]
  simp only [Complex.real_smul]
  ring

/-- A zeroth-order Schwartz coefficient enters the joining shift with its
cycles Fourier transform and the constant symbol one. -/
theorem fourier_schwartz_mul_eq_backwardFourierShift (c u : 𝓢(Space, ℂ)) (ξ : Space) :
    𝓕 (fun x ↦ c x * u x) ξ =
      backwardFourierShift volume (𝓕 (c : Space → ℂ)) (fun _ _ ↦ 1) (𝓕 (u : Space → ℂ)) ξ := by
  rw [fourier_schwartz_mul_eq_complexConvolution, complexConvolution, backwardFourierShift]
  simp only [one_mul]

/-- A first-order term enters the joining shift with the coefficient's Fourier
transform scaled by `2π` and symbol `i ηᵢ`. -/
theorem fourier_schwartz_mul_coord_deriv_eq_backwardFourierShift
    (c u : 𝓢(Space, ℂ)) (i : Fin 3) (ξ : Space) :
    𝓕 (fun x ↦ c x * (∂_{EuclideanSpace.single i (1 : ℝ)} u) x) ξ =
      backwardFourierShift volume (fun z ↦ (2 * Real.pi : ℝ) • 𝓕 c z)
        (fun _ η ↦ Complex.I * (η i : ℂ)) (𝓕 (u : Space → ℂ)) ξ :=
  fourier_schwartz_mul_eq_scaled_shift c u _ _ _
    (fourier_schwartz_coord_deriv_apply u i) ξ

/-- A second-order term enters the joining shift with the coefficient's Fourier
transform scaled by `(2π)^2` and symbol `(i ηᵢ)(i ηₖ)`.
The indices may coincide. -/
theorem fourier_schwartz_mul_coord_deriv_coord_deriv_eq_backwardFourierShift
    (c u : 𝓢(Space, ℂ)) (i k : Fin 3) (ξ : Space) :
    𝓕 (fun x ↦ c x *
      (∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{EuclideanSpace.single k (1 : ℝ)} u)) x) ξ =
      backwardFourierShift volume (fun z ↦ (2 * Real.pi : ℝ) ^ (2 : ℕ) • 𝓕 c z)
        (fun _ η ↦ (Complex.I * (η i : ℂ)) * (Complex.I * (η k : ℂ)))
        (𝓕 (u : Space → ℂ)) ξ := by
  apply fourier_schwartz_mul_eq_scaled_shift
  intro η
  rw [fourier_schwartz_coord_deriv_apply, fourier_schwartz_coord_deriv_apply]
  simp only [Complex.real_smul, Complex.ofReal_pow]
  ring

private theorem join_cycles_moment_integrand (c : Space → ℂ) (j m : ℕ) (z : Space) :
    japaneseBracket z ^ m * ‖(2 * Real.pi : ℝ) ^ j • c z‖ =
      |2 * Real.pi| ^ j * (japaneseBracket z ^ m * ‖c z‖) := by
  rw [norm_smul, norm_pow, Real.norm_eq_abs, mul_left_comm]

/-- A finite coefficient moment stays integrable after inserting the
derivative normalization into the coefficient profile. -/
theorem integrable_join_cycles_coeff_moment {c : Space → ℂ} (j : ℕ) {m : ℕ}
    (hc : Integrable (fun z ↦ japaneseBracket z ^ m * ‖c z‖)) :
    Integrable (fun z ↦ japaneseBracket z ^ m * ‖(2 * Real.pi : ℝ) ^ j • c z‖) := by
  simpa only [join_cycles_moment_integrand] using hc.const_mul (|2 * Real.pi| ^ j)

/-- Every absolute bracket moment of the scaled Fourier profile of a
Schwartz coefficient is finite. -/
theorem integrable_join_cycles_schwartz_coeff_moment (c : 𝓢(Space, ℂ)) (j m : ℕ) :
    Integrable (fun z ↦ japaneseBracket z ^ m * ‖(2 * Real.pi : ℝ) ^ j • 𝓕 c z‖) := by
  apply integrable_join_cycles_coeff_moment j
  have hm : Continuous (fun z : Space ↦ japaneseBracket z ^ m * ‖𝓕 c z‖) :=
    (lipschitzWith_japaneseBracket.continuous.pow m).mul (𝓕 c).continuous.norm
  refine (schwartz_fourier_moment_le c m).1.mono'
    hm.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (japaneseBracket_pos z).le (sqrt_one_add_norm_sq_le z) m) (norm_nonneg _)

/-- Inserting the normalization multiplies the absolute coefficient moment
by `|2π|^j`, with the bracket evaluated at the same frequency. -/
theorem integral_join_cycles_coeff_moment (c : Space → ℂ) (j m : ℕ) :
    (∫ z, japaneseBracket z ^ m * ‖(2 * Real.pi : ℝ) ^ j • c z‖) =
      |2 * Real.pi| ^ j * ∫ z, japaneseBracket z ^ m * ‖c z‖ := by
  simp_rw [join_cycles_moment_integrand]
  exact integral_const_mul _ _

/-- An upper bound on the absolute coefficient moment scales by
`|2π|^j` when the derivative normalization is inserted. -/
theorem integral_join_cycles_coeff_moment_le {c : Space → ℂ} (j : ℕ) {m : ℕ} {M : ℝ}
    (hc : (∫ z, japaneseBracket z ^ m * ‖c z‖) ≤ M) :
    (∫ z, japaneseBracket z ^ m * ‖(2 * Real.pi : ℝ) ^ j • c z‖) ≤ |2 * Real.pi| ^ j * M := by
  rw [integral_join_cycles_coeff_moment]
  exact mul_le_mul_of_nonneg_left hc (pow_nonneg (abs_nonneg _) _)

end NLW
