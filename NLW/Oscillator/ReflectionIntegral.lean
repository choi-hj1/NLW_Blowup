module

public import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier evaluation of the reflection integral -/

public section

open Complex Filter MeasureTheory Set
open scoped FourierTransform Topology

namespace NLW

private theorem norm_laplace_moment (a : ℂ) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ‖(t : ℂ) ^ n * Complex.exp (-(a * t))‖ = t ^ n * Real.exp (-(a.re * t)) := by
  simp [norm_pow, Complex.norm_exp, Complex.mul_re, Real.norm_eq_abs, abs_of_nonneg ht]

/-- Every polynomial moment of a decaying complex exponential is absolutely integrable. -/
theorem integrableOn_pow_mul_cexp_neg_mul {a : ℂ} (ha : 0 < a.re) (n : ℕ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ n * Complex.exp (-(a * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := 1) (s := (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n]) zero_lt_one ha
  simp only [Real.rpow_one, Real.rpow_natCast] at h
  apply h.mono' (by fun_prop)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  simpa only [neg_mul] using (norm_laplace_moment a n t ht.le).le

private theorem tendsto_laplace_moment {a : ℂ} (ha : 0 < a.re) (n : ℕ) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ n * Complex.exp (-(a * t))) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) a.re ha).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [norm_laplace_moment a n t ht, Real.rpow_natCast, neg_mul]

private theorem hasDerivAt_cexp_neg_mul (a : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.exp (-(a * u))) (-a * Complex.exp (-(a * t))) t := by
  simpa [mul_comm] using (((hasDerivAt_id t).ofReal_comp.const_mul a).neg.cexp)

/-- The complex Laplace moment on the right half-plane equals a factorial divided by a power. -/
theorem integral_Ioi_pow_mul_cexp_neg_mul {a : ℂ} (ha : 0 < a.re) (n : ℕ) :
    (∫ t : ℝ in Ioi 0, (t : ℂ) ^ n * Complex.exp (-(a * t))) =
      (n.factorial : ℂ) / a ^ (n + 1) := by
  have ha₀ : a ≠ 0 := by
    rintro rfl
    simp at ha
  induction n with
  | zero =>
    have hInt : IntegrableOn (fun t : ℝ => -a * Complex.exp (-(a * t))) (Ioi 0) := by
      simpa only [IntegrableOn, pow_zero, one_mul] using (integrableOn_pow_mul_cexp_neg_mul ha 0).const_mul (-a)
    have hLim : Tendsto (fun t : ℝ => Complex.exp (-(a * t))) atTop (𝓝 0) := by
      simpa only [pow_zero, one_mul] using tendsto_laplace_moment ha 0
    have h := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t _ => hasDerivAt_cexp_neg_mul a t) hInt hLim
    simp only [integral_const_mul, ofReal_zero, mul_zero, neg_zero, Complex.exp_zero,
      zero_sub] at h
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    rw [eq_div_iff ha₀]
    linear_combination -h
  | succ n ih =>
    have hPow (t : ℝ) : HasDerivAt (fun u : ℝ => (u : ℂ) ^ (n + 1))
        (((n + 1 : ℕ) : ℂ) * (t : ℂ) ^ n) t := by
      have hCast : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
        simpa only [id_eq, Complex.ofReal_one] using (hasDerivAt_id t).ofReal_comp
      have hFun : ((fun u : ℝ => (u : ℂ)) ^ (n + 1)) = (fun u : ℝ => (u : ℂ) ^ (n + 1)) :=
        funext (fun u => Pi.pow_apply _ _ u)
      have h := hCast.pow (n + 1)
      rw [hFun] at h
      simpa only [Nat.add_sub_cancel, mul_one] using h
    have hInt₁ := (integrableOn_pow_mul_cexp_neg_mul ha n).const_mul (((n + 1 : ℕ) : ℂ))
    have hInt₂ := (integrableOn_pow_mul_cexp_neg_mul ha (n + 1)).const_mul (-a)
    have hDeriv (t : ℝ) : HasDerivAt (fun u : ℝ => (u : ℂ) ^ (n + 1) * Complex.exp (-(a * u)))
        (((n + 1 : ℕ) : ℂ) * ((t : ℂ) ^ n * Complex.exp (-(a * t))) +
          -a * ((t : ℂ) ^ (n + 1) * Complex.exp (-(a * t)))) t := by
      convert (hPow t).mul (hasDerivAt_cexp_neg_mul a t) using 1
      ring
    have h := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t _ => hDeriv t) (hInt₁.add hInt₂) (tendsto_laplace_moment ha (n + 1))
    rw [integral_add hInt₁ hInt₂] at h
    simp only [integral_const_mul, ih, ofReal_zero, zero_pow (Nat.succ_ne_zero n), zero_mul,
      sub_zero] at h
    field_simp [ha₀] at h
    have hRec : (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (n + 1) * Complex.exp (-(a * t))) *
        (a ^ (n + 1) * a) = ((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ) := by
      linear_combination -h
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact (eq_div_iff (mul_ne_zero (pow_ne_zero _ ha₀) ha₀)).2 hRec

private noncomputable def reflectionPolynomial (t : ℝ) : ℂ :=
  -(t : ℂ) + (t : ℂ) ^ 2 - (t : ℂ) ^ 3 / 6

/-- The continuous one-sided Laplace kernel for the rational reflection factor. -/
@[expose] noncomputable def reflectionKernel (t : ℝ) : ℂ :=
  (Ioi (0 : ℝ)).indicator
    (fun u : ℝ => Complex.exp (-(u : ℂ)) * (-(u : ℂ) + (u : ℂ) ^ 2 - (u : ℂ) ^ 3 / 6)) t

/-- The zero extension of the reflection kernel is continuous, including at zero. -/
theorem continuous_reflectionKernel : Continuous reflectionKernel := by
  show Continuous ((Ioi (0 : ℝ)).piecewise
    (fun t => Complex.exp (-(t : ℂ)) * reflectionPolynomial t) fun _ => (0 : ℂ))
  apply Continuous.piecewise
  · intro t ht
    have ht₀ : t = 0 := by simpa [frontier_Ioi] using ht
    subst t
    simp [reflectionPolynomial]
  · unfold reflectionPolynomial
    fun_prop
  · exact continuous_const

private theorem integrableOn_reflectionPolynomial_mul_cexp {a : ℂ} (ha : 0 < a.re) :
    IntegrableOn (fun t : ℝ => reflectionPolynomial t * Complex.exp (-(a * t))) (Ioi 0) := by
  have h := ((integrableOn_pow_mul_cexp_neg_mul ha 1).neg.add
    (integrableOn_pow_mul_cexp_neg_mul ha 2)).sub
      ((integrableOn_pow_mul_cexp_neg_mul ha 3).const_mul (1 / 6))
  convert h using 1
  ext t
  simp only [reflectionPolynomial, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, pow_one]
  ring

/-- The reflection kernel is absolutely integrable on the real line. -/
theorem integrable_reflectionKernel : Integrable reflectionKernel := by
  unfold reflectionKernel
  rw [integrable_indicator_iff measurableSet_Ioi]
  simpa only [reflectionPolynomial, one_mul, mul_comm (Complex.exp _)] using
    (integrableOn_reflectionPolynomial_mul_cexp (a := 1) (by simp))

private theorem reflection_pole_ne_zero (x : ℝ) : (x : ℂ) - I ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp at him

/-- The Fourier transform of the reflection kernel in angular frequency is rational. -/
theorem integral_reflectionKernel_mul_cexp (x : ℝ) :
    (∫ t : ℝ, reflectionKernel t * Complex.exp (-(I * (x : ℂ) * t))) =
      (x : ℂ) ^ 2 / ((x : ℂ) - I) ^ 4 := by
  let a : ℂ := 1 + I * x
  have ha : 0 < a.re := by simp [a, Complex.add_re, Complex.mul_re]
  have ha₀ : a ≠ 0 := by
    rintro h
    rw [h] at ha
    simp at ha
  have hInd : (fun t : ℝ => reflectionKernel t * Complex.exp (-(I * (x : ℂ) * t))) =
      (Ioi (0 : ℝ)).indicator (fun t : ℝ => reflectionPolynomial t * Complex.exp (-(a * t))) := by
    ext t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp only [reflectionKernel, indicator_of_mem ht, reflectionPolynomial]
      rw [show -(a * (t : ℂ)) = -(t : ℂ) + -(I * (x : ℂ) * t) by dsimp [a]; ring, Complex.exp_add]
      ring
    · simp only [reflectionKernel, indicator_of_notMem ht, zero_mul]
  rw [hInd, integral_indicator measurableSet_Ioi]
  have h₁ := integrableOn_pow_mul_cexp_neg_mul ha 1
  have h₂ := integrableOn_pow_mul_cexp_neg_mul ha 2
  have h₃ := integrableOn_pow_mul_cexp_neg_mul ha 3
  have hSplit : (fun t : ℝ => reflectionPolynomial t * Complex.exp (-(a * t))) =
      (fun t : ℝ => (-((t : ℂ) ^ 1 * Complex.exp (-(a * t))) +
        (t : ℂ) ^ 2 * Complex.exp (-(a * t))) -
        (1 / 6 : ℂ) * ((t : ℂ) ^ 3 * Complex.exp (-(a * t)))) := by
    ext t
    simp only [reflectionPolynomial, pow_one]
    ring
  have h₁neg : IntegrableOn (fun t : ℝ => -((t : ℂ) ^ 1 * Complex.exp (-(a * t)))) (Ioi 0) :=
    h₁.neg
  have h₁₂ : IntegrableOn (fun t : ℝ => -((t : ℂ) ^ 1 * Complex.exp (-(a * t))) +
      (t : ℂ) ^ 2 * Complex.exp (-(a * t))) (Ioi 0) := h₁neg.add h₂
  rw [hSplit, integral_sub h₁₂ (h₃.const_mul _), integral_add h₁neg h₂,
    integral_neg, integral_const_mul]
  rw [integral_Ioi_pow_mul_cexp_neg_mul ha, integral_Ioi_pow_mul_cexp_neg_mul ha,
    integral_Ioi_pow_mul_cexp_neg_mul ha]
  norm_num [Nat.factorial]
  have haEq : a = I * ((x : ℂ) - I) := by
    dsimp only [a]
    rw [mul_sub, I_mul_I]
    ring
  have h₄ : a ^ 4 = ((x : ℂ) - I) ^ 4 := by
    have hI : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_two I, I_mul_I]; norm_num
    rw [haEq, mul_pow, hI, one_mul]
  rw [← h₄]
  field_simp [ha₀]
  have hSq : a ^ 2 = 1 + 2 * I * x - (x : ℂ) ^ 2 := by
    dsimp only [a]
    rw [add_sq, mul_pow, pow_two I, I_mul_I]
    ring
  linear_combination -hSq

private theorem continuous_reflectionRational :
    Continuous (fun x : ℝ => (x : ℂ) ^ 2 / ((x : ℂ) - I) ^ 4) :=
  (continuous_ofReal.pow 2).div ((continuous_ofReal.sub continuous_const).pow 4)
    (fun x => pow_ne_zero _ (reflection_pole_ne_zero x))

private theorem integrable_reflectionRational :
    Integrable (fun x : ℝ => (x : ℂ) ^ 2 / ((x : ℂ) - I) ^ 4) := by
  apply integrable_inv_one_add_sq.mono' continuous_reflectionRational.aestronglyMeasurable
  filter_upwards with x
  have hs : ‖(x : ℂ) - I‖ ^ 2 = 1 + x ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.sub_re, Complex.sub_im]
    ring
  rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    show ‖(x : ℂ) - I‖ ^ 4 = (‖(x : ℂ) - I‖ ^ 2) ^ 2 by ring, hs]
  exact (div_le_iff₀ (by positivity)).2 (by field_simp; nlinarith)

/-- The rational reflection integrand is absolutely integrable at every angular frequency. -/
theorem integrable_cexp_mul_reflectionRational (s : ℝ) :
    Integrable (fun x : ℝ => Complex.exp ((s : ℂ) * x * I) *
      ((x : ℂ) ^ 2 / ((x : ℂ) - I) ^ 4)) := by
  apply integrable_reflectionRational.norm.mono' (by fun_prop)
  filter_upwards with x
  simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]

/-- Fourier inversion gives the angular-frequency reflection integral at every real time. -/
theorem integral_cexp_mul_reflectionRational_eq (s : ℝ) :
    (∫ x : ℝ, Complex.exp ((s : ℂ) * x * I) * ((x : ℂ) ^ 2 / ((x : ℂ) - I) ^ 4)) =
      (2 * (Real.pi : ℂ)) * reflectionKernel s := by
  have hFourier (w : ℝ) : 𝓕 reflectionKernel w =
      ((2 * Real.pi * w : ℝ) : ℂ) ^ 2 / (((2 * Real.pi * w : ℝ) : ℂ) - I) ^ 4 := by
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_reflectionKernel_mul_cexp]
    apply integral_congr_ae
    filter_upwards with t
    rw [smul_eq_mul, mul_comm]
    congr 2
    push_cast
    ring
  have hFInt : Integrable (𝓕 reflectionKernel) := by
    rw [funext hFourier]
    exact integrable_reflectionRational.comp_mul_left' (by positivity : 2 * Real.pi ≠ 0)
  have hInv := integrable_reflectionKernel.fourierInv_fourier_eq hFInt
    (continuous_reflectionKernel.continuousAt (x := s))
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hInv
  let f : ℝ → ℂ := fun x => Complex.exp ((s : ℂ) * x * I) *
    ((x : ℂ) ^ 2 / ((x : ℂ) - I) ^ 4)
  have hScale : (∫ w : ℝ, f (2 * Real.pi * w)) = reflectionKernel s := by
    rw [← hInv]
    apply integral_congr_ae
    filter_upwards with w
    rw [hFourier, smul_eq_mul]
    dsimp only [f]
    congr 2
    push_cast
    ring
  rw [Measure.integral_comp_mul_left, abs_of_pos (by positivity), RCLike.real_smul_eq_coe_mul] at hScale
  rw [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat] at hScale
  change (∫ x : ℝ, f x) = _
  calc
    _ = (2 * (Real.pi : ℂ)) * ((2 * (Real.pi : ℂ))⁻¹ * ∫ x : ℝ, f x) := by
      rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (by positivity : 2 * Real.pi ≠ 0)), one_mul]
    _ = _ := by rw [hScale]

/-- The reflection integral in the proof of Lemma A.5 equals four pi divided by three times the
square of e. -/
theorem reflection_integral :
    (∫ x : ℝ, Complex.exp (2 * (x : ℂ) * I) * ((x : ℂ) ^ 2 / ((x : ℂ) - I) ^ 4)) =
      4 * (Real.pi : ℂ) / (3 * Complex.exp 2) := by
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
  rw [integral_cexp_mul_reflectionRational_eq]
  rw [reflectionKernel, indicator_of_mem (show (2 : ℝ) ∈ Ioi 0 by norm_num [mem_Ioi])]
  norm_num [Complex.exp_neg]
  ring

/-- The reflection integral in the factored form in which it arises in the proof of Lemma A.5. -/
theorem reflection_integral_factored :
    (∫ x : ℝ, Complex.exp (2 * (x : ℂ) * I) / ((x : ℂ) - I) ^ 2 *
      (1 + I / ((x : ℂ) - I)) ^ 2) = 4 * (Real.pi : ℂ) / (3 * Complex.exp 2) := by
  rw [← reflection_integral]
  apply integral_congr_ae
  filter_upwards with x
  field_simp [reflection_pole_ne_zero x]
  ring

end NLW
