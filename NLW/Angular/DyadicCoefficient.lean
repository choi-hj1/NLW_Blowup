module

public import NLW.Statement
public import Mathlib.Analysis.Distribution.FourierMultiplier

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # High-frequency coefficient bounds in three dimensions -/

public section

namespace NLW

open MeasureTheory FourierTransform
open scoped SchwartzMap FourierTransform Laplacian Convolution

/-- The negative Laplacian acting on complex-valued Schwartz functions on real three-space. -/
@[expose] noncomputable def schwartzNegLaplacian (f : 𝓢(Space, ℂ)) : 𝓢(Space, ℂ) :=
  - Δ f

/-- Iterating the Schwartz operator agrees with iterating the classical negative Laplacian. -/
theorem coe_iterate_schwartzNegLaplacian (n : ℕ) (f : 𝓢(Space, ℂ)) :
    (((schwartzNegLaplacian^[n]) f : 𝓢(Space, ℂ)) : Space → ℂ) =
      ((fun g : Space → ℂ ↦ - Δ g)^[n]) (f : Space → ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    funext x
    simp only [schwartzNegLaplacian, neg_apply, Pi.neg_apply,
      SchwartzMap.laplacian_apply]

private noncomputable def dilateSymbol (r : ℝ) (hr : r ≠ 0) (f : 𝓢(Space, ℂ)) :
    𝓢(Space, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 r hr)) f

private theorem dilateSymbol_apply (r : ℝ) (hr : r ≠ 0) (f : 𝓢(Space, ℂ)) (x : Space) :
    dilateSymbol r hr f x = f (r • x) := rfl

private theorem dilated_symbol_hasTemperateGrowth (f : 𝓢(Space, ℂ)) {r : ℝ} (hr : r ≠ 0) :
    (fun x : Space ↦ f (r • x)).HasTemperateGrowth := by
  simpa only [← dilateSymbol_apply r hr f] using (dilateSymbol r hr f).hasTemperateGrowth

/-- The Fourier multiplier with fixed symbol evaluated at frequency divided by the scale. -/
@[expose] noncomputable def scaledSchwartzMultiplier (r : ℝ) (f a : 𝓢(Space, ℂ)) :
    𝓢(Space, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ f (r⁻¹ • ξ)) a

private theorem fourier_multiplier_apply {g : Space → ℂ} (hg : g.HasTemperateGrowth)
    (a : 𝓢(Space, ℂ)) (ξ : Space) :
    𝓕 (SchwartzMap.fourierMultiplierCLM ℂ g a) ξ = g ξ * 𝓕 a ξ := by
  rw [SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]

/-- Under Mathlib's Fourier convention, iterating the negative Laplacian multiplies
by the corresponding power of the symbol (2π‖ξ‖)². -/
theorem fourier_iterate_schwartzNegLaplacian (n : ℕ) (a : 𝓢(Space, ℂ)) (ξ : Space) :
    𝓕 ((schwartzNegLaplacian^[n]) a) ξ =
      ((2 * Real.pi * ‖ξ‖) ^ (2 * n)) • 𝓕 a ξ := by
  have hstep (b : 𝓢(Space, ℂ)) :
      𝓕 (schwartzNegLaplacian b) ξ = ((2 * Real.pi * ‖ξ‖) ^ 2) • 𝓕 b ξ := by
    have hg : (fun z : Space ↦ ‖z‖ ^ (2 : ℕ)).HasTemperateGrowth := by fun_prop
    rw [schwartzNegLaplacian, SchwartzMap.laplacian_eq_fourierMultiplierCLM, neg_smul,
      neg_neg, fourier_smul, smul_apply, SchwartzMap.fourierMultiplierCLM_apply,
      fourier_fourierInv_eq, SchwartzMap.smulLeftCLM_apply_apply hg, smul_smul]
    simp only [mul_pow]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', hstep, ih, smul_smul, ← pow_add]
    congr 2
    omega

/-- The Fourier transform of a scaled multiplier is the corresponding pointwise product. -/
theorem fourier_scaledSchwartzMultiplier_apply {r : ℝ} (hr : r ≠ 0)
    (f a : 𝓢(Space, ℂ)) (ξ : Space) :
    𝓕 (scaledSchwartzMultiplier r f a) ξ = f (r⁻¹ • ξ) * 𝓕 a ξ :=
  fourier_multiplier_apply (dilated_symbol_hasTemperateGrowth f (inv_ne_zero hr)) a ξ

/-- The inverse Fourier transform of the dilated symbol scales with the cubic Jacobian. -/
theorem fourierInv_dilated_symbol {r : ℝ} (hr : 0 < r) (f : 𝓢(Space, ℂ)) (x : Space) :
    𝓕⁻ (fun ξ : Space ↦ f (r⁻¹ • ξ)) x = r ^ 3 • 𝓕⁻ f (r • x) := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, Real.fourierInv_eq]
  let integrand : Space → ℂ := fun ξ ↦ Real.fourierChar (inner ℝ ξ (r • x)) • f ξ
  have hdim : Module.finrank ℝ Space = 3 := by simp [Space, finrank_euclideanSpace]
  rw [← show (∫ ξ, integrand (r⁻¹ • ξ)) = r ^ 3 • ∫ ξ, integrand ξ by
    rw [Measure.integral_comp_inv_smul_of_nonneg volume integrand hr.le, hdim]]
  apply integral_congr_ae
  filter_upwards with ξ
  dsimp [integrand]
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]

/-- The scaled multiplier is convolution with the scaled inverse Fourier transform
of its fixed Schwartz symbol. -/
theorem scaledSchwartzMultiplier_apply_eq_integral {r : ℝ} (hr : 0 < r)
    (f a : 𝓢(Space, ℂ)) (x : Space) :
    scaledSchwartzMultiplier r f a x =
      ∫ y : Space, (r ^ 3 • 𝓕⁻ f (r • y)) * a (x - y) := by
  let k : 𝓢(Space, ℂ) := 𝓕⁻ (dilateSymbol r⁻¹ (inv_ne_zero hr.ne') f)
  have hk : ∀ y, k y = r ^ 3 • 𝓕⁻ f (r • y) := fun y ↦ by
    change 𝓕⁻ (dilateSymbol r⁻¹ (inv_ne_zero hr.ne') f) y = _
    rw [SchwartzMap.fourierInv_coe]
    exact fourierInv_dilated_symbol hr f y
  let B := ContinuousLinearMap.mul ℂ ℂ
  have hconv : scaledSchwartzMultiplier r f a = SchwartzMap.convolution B k a := by
    apply (fourierEquiv ℂ 𝓢(Space, ℂ) (F := 𝓢(Space, ℂ))).injective
    apply SchwartzMap.ext
    intro ξ
    change 𝓕 (scaledSchwartzMultiplier r f a) ξ = 𝓕 (SchwartzMap.convolution B k a) ξ
    rw [fourier_scaledSchwartzMultiplier_apply hr.ne', SchwartzMap.fourier_convolution,
      SchwartzMap.pairing_apply_apply]
    change f (r⁻¹ • ξ) * 𝓕 a ξ = B (𝓕 (𝓕⁻ (dilateSymbol r⁻¹ (inv_ne_zero hr.ne') f)) ξ) (𝓕 a ξ)
    rw [fourier_fourierInv_eq, dilateSymbol_apply]
    rfl
  rw [hconv, SchwartzMap.convolution_apply]
  change (↑k ⋆[ContinuousLinearMap.mul ℂ ℂ] ↑a) x = _
  rw [convolution_mul]
  simp_rw [hk]

/-- Dilating a three-dimensional convolution kernel with the cubic Jacobian preserves
its integral of the norm. -/
theorem integral_norm_scaled_kernel {r : ℝ} (hr : 0 < r) (k : Space → ℂ) :
    (∫ y : Space, ‖r ^ 3 • k (r • y)‖) = ∫ y : Space, ‖k y‖ := by
  have hdim : Module.finrank ℝ Space = 3 := by simp [Space, finrank_euclideanSpace]
  simp_rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.le 3)]
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun y : Space ↦ ‖k y‖) r (hR := hr.le),
    hdim, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

/-- A scaled multiplier is bounded pointwise by the fixed inverse symbol's kernel mass
times a uniform bound on the input. -/
theorem norm_scaledSchwartzMultiplier_le {r : ℝ} (hr : 0 < r)
    (f a : 𝓢(Space, ℂ)) {A : ℝ} (ha : ∀ x, ‖a x‖ ≤ A) (x : Space) :
    ‖scaledSchwartzMultiplier r f a x‖ ≤ (∫ y : Space, ‖𝓕⁻ f y‖) * A := by
  let k : Space → ℂ := fun y ↦ r ^ 3 • 𝓕⁻ f (r • y)
  have hk : Integrable k :=
    (((𝓕⁻ f : 𝓢(Space, ℂ)).integrable (μ := volume)).comp_smul hr.ne').smul (r ^ 3)
  rw [scaledSchwartzMultiplier_apply_eq_integral hr]
  change ‖∫ y : Space, k y * a (x - y)‖ ≤ _
  calc
    _ ≤ ∫ y : Space, ‖k y‖ * A := by
      refine norm_integral_le_of_norm_le (hk.norm.mul_const A) (ae_of_all _ fun y ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ha _) (norm_nonneg _)
    _ = _ := by rw [integral_mul_const, integral_norm_scaled_kernel hr]

/-- Factoring the fixed symbol as the tenth radial power times a Schwartz symbol transfers
ten derivatives onto the coefficient. Mathlib's Fourier convention contributes the inverse
of 2π for each derivative. -/
theorem scaledSchwartzMultiplier_eq_negLaplacian_five {r : ℝ} (hr : 0 < r)
    (θ φ a : 𝓢(Space, ℂ)) (hθ : ∀ ξ, θ ξ = (‖ξ‖ ^ (10 : ℕ)) • φ ξ) :
    scaledSchwartzMultiplier r θ a =
      ((2 * Real.pi * r) ^ (10 : ℕ))⁻¹ •
        scaledSchwartzMultiplier r φ ((schwartzNegLaplacian^[5]) a) := by
  apply (fourierEquiv ℂ 𝓢(Space, ℂ) (F := 𝓢(Space, ℂ))).injective
  apply SchwartzMap.ext
  intro ξ
  change 𝓕 (scaledSchwartzMultiplier r θ a) ξ =
    𝓕 (((2 * Real.pi * r) ^ (10 : ℕ))⁻¹ •
      scaledSchwartzMultiplier r φ ((schwartzNegLaplacian^[5]) a)) ξ
  rw [fourier_smul, smul_apply, fourier_scaledSchwartzMultiplier_apply hr.ne',
    fourier_scaledSchwartzMultiplier_apply hr.ne', fourier_iterate_schwartzNegLaplacian,
    hθ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le),
    smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring

/-- A dyadic coefficient estimate using a fixed Schwartz kernel and ten derivatives.
The constant is independent of the dyadic index and the spatial support of the coefficient. -/
theorem norm_dyadic_coefficient_le (m : ℕ) (θ φ a : 𝓢(Space, ℂ))
    (hθ : ∀ ξ, θ ξ = (‖ξ‖ ^ (10 : ℕ)) • φ ξ)
    {A : ℝ} (ha : ∀ x, ‖(schwartzNegLaplacian^[5]) a x‖ ≤ A) (x : Space) :
    ‖scaledSchwartzMultiplier ((2 : ℝ) ^ m) θ a x‖ ≤
      (((2 * Real.pi) ^ (10 : ℕ))⁻¹ * ∫ y : Space, ‖𝓕⁻ φ y‖) *
        (((2 : ℝ) ^ m) ^ (10 : ℕ))⁻¹ * A := by
  have hr : 0 < (2 : ℝ) ^ m := by positivity
  rw [scaledSchwartzMultiplier_eq_negLaplacian_five hr θ φ a hθ, smul_apply,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((2 * Real.pi * (2 : ℝ) ^ m) ^ (10 : ℕ))⁻¹ *
        ((∫ y : Space, ‖𝓕⁻ φ y‖) * A) :=
      mul_le_mul_of_nonneg_left (norm_scaledSchwartzMultiplier_le hr φ _ ha x) (by positivity)
    _ = _ := by rw [mul_pow, mul_inv]; ring

/-- The supremum norm of the dyadic coefficient decays by ten powers of its frequency scale
relative to the supremum norm of the fifth negative Laplacian. -/
theorem sup_norm_dyadic_coefficient_le (m : ℕ) (θ φ a : 𝓢(Space, ℂ))
    (hθ : ∀ ξ, θ ξ = (‖ξ‖ ^ (10 : ℕ)) • φ ξ) :
    ‖(scaledSchwartzMultiplier ((2 : ℝ) ^ m) θ a).toBoundedContinuousFunction‖ ≤
      (((2 * Real.pi) ^ (10 : ℕ))⁻¹ * ∫ y : Space, ‖𝓕⁻ φ y‖) *
        (((2 : ℝ) ^ m) ^ (10 : ℕ))⁻¹ *
          ‖((schwartzNegLaplacian^[5]) a).toBoundedContinuousFunction‖ := by
  have hmass : 0 ≤ ∫ y : Space, ‖𝓕⁻ φ y‖ := integral_nonneg fun _ ↦ norm_nonneg _
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro x
  exact norm_dyadic_coefficient_le m θ φ a hθ
    ((schwartzNegLaplacian^[5]) a).toBoundedContinuousFunction.norm_coe_le_norm x

end NLW
