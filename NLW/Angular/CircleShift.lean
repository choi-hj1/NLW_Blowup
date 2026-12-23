module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import NLW.Angular.CircleDecay
import NLW.Angular.CircleReconstruction
import NLW.Cauchy.IntervalTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Differentiating Fourier coefficients on a circle

Angular differentiation acts by the frequency multiplier. For a jointly continuously
differentiable family, differentiation in a parameter commutes with taking coefficients.
-/

public section

open Function MeasureTheory Set
open scoped ContDiff Interval

namespace NLW

/-- Angular differentiation multiplies the Fourier coefficient at frequency `k` by
`2 * π * I * k / T` on a circle of period `T`, including frequency zero. -/
theorem fourierCoeffOn_deriv {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ}
    (hp : Periodic f T) (hf : ContDiff ℝ 1 f) (k : ℤ) :
    AddCircle.fourierCoeffOn hT (deriv f) k =
      (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (T : ℂ)) *
        AddCircle.fourierCoeffOn hT f k := by
  by_cases hk : k = 0
  · subst k
    have hperiod : f T = f 0 := by simpa only [zero_add] using hp 0
    rw [fourierCoeffOn_zero_eq, intervalIntegral.integral_deriv_eq_sub
      (fun x _ ↦ hf.differentiable one_ne_zero x) (hf.continuous_deriv_one.intervalIntegrable 0 T),
      hperiod]
    simp only [sub_self, smul_zero, Int.cast_zero, mul_zero, zero_div, zero_mul]
  · have hrec := fourierCoeffOn_eq_pow_mul_iteratedDeriv hT hp 1 hf hk
    simp only [pow_one, iteratedDeriv_succ, iteratedDeriv_zero] at hrec
    have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hfreq : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) hk'
    calc
      _ = (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (T : ℂ)) *
            ((T : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) *
              AddCircle.fourierCoeffOn hT (deriv f) k) := by
          field_simp [hT', hfreq]
      _ = _ := by rw [← hrec]

/-- On a circle of period `2π`, the angular derivative acts by multiplication by `I * k`. -/
theorem fourierCoeffOn_deriv_two_pi {f : ℝ → ℂ}
    (hp : Periodic f (2 * Real.pi)) (hf : ContDiff ℝ 1 f) (k : ℤ) :
    AddCircle.fourierCoeffOn (mul_pos zero_lt_two Real.pi_pos) (deriv f) k =
      (Complex.I * (k : ℂ)) * AddCircle.fourierCoeffOn (mul_pos zero_lt_two Real.pi_pos) f k := by
  rw [fourierCoeffOn_deriv _ hp hf]
  congr 1
  apply (div_eq_iff (Complex.ofReal_ne_zero.mpr (mul_pos zero_lt_two Real.pi_pos).ne')).2
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- The Fréchet derivative of a Fourier coefficient, applied to `v`, is the coefficient
of the partial derivative of the family in the same direction. The interval is fixed. -/
theorem fderiv_fourierCoeffOn_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {F : E → ℝ → ℂ} (hF : ContDiff ℝ 1 (uncurry F))
    (k : ℤ) (x v : E) :
    fderiv ℝ (fun y ↦ AddCircle.fourierCoeffOn hT (F y) k) x v =
      AddCircle.fourierCoeffOn hT (fun θ ↦ fderiv ℝ (fun y ↦ F y θ) x v) k := by
  let W (θ : ℝ) : ℂ := AddCircle.fourier (-k) (θ : AddCircle (T - 0))
  let G (θ : ℝ) (y : E) := W θ * F y θ
  have hW : ContDiff ℝ 1 W := by
    simp only [W, AddCircle.fourier_coe_apply, sub_zero]
    have hcoe : ContDiff ℝ 1 (fun θ : ℝ ↦ (θ : ℂ)) := Complex.ofRealCLM.contDiff
    have hphase : ContDiff ℝ 1
        (fun θ : ℝ ↦ 2 * (Real.pi : ℂ) * Complex.I * ((-k : ℤ) : ℂ) * (θ : ℂ) / (T : ℂ)) :=
      (contDiff_const.mul hcoe).div_const _
    exact hphase.cexp
  have hG : ContDiff ℝ 1 (uncurry G) :=
    (hW.comp contDiff_fst).mul (hF.comp (contDiff_snd.prodMk contDiff_fst))
  have hD : Continuous (fun θ ↦ fderiv ℝ (G θ) x) := by
    have hswap : ContDiffOn ℝ (0 + 1) (uncurry (fun (y : E) (θ : ℝ) ↦ G θ y))
        ((univ : Set E) ×ˢ (univ : Set ℝ)) :=
      (hG.comp (contDiff_snd.prodMk contDiff_fst)).contDiffOn
    have hcont := (hswap.fderiv_left isOpen_univ).continuousOn
    rw [univ_prod_univ, continuousOn_univ] at hcont
    exact hcont.comp (continuous_const.prodMk continuous_id)
  have hpoint (θ : ℝ) :
      fderiv ℝ (G θ) x v = W θ * fderiv ℝ (fun y ↦ F y θ) x v := by
    have hslice : ContDiff ℝ 1 (fun y ↦ F y θ) :=
      hF.comp (contDiff_id.prodMk contDiff_const)
    change fderiv ℝ (fun y ↦ W θ * F y θ) x v = _
    rw [fderiv_const_mul (hslice.differentiable one_ne_zero x)]
    rfl
  have h := ((hasFDerivAt_spatial_intervalIntegral hG 0 T x).const_smul (1 / T)).fderiv
  simp only [Pi.smul_def] at h
  simp_rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, smul_eq_mul]
  change fderiv ℝ (fun y ↦ (1 / T) • ∫ θ in (0 : ℝ)..T, G θ y) x v =
    (1 / T) • ∫ θ in (0 : ℝ)..T, W θ * fderiv ℝ (fun y ↦ F y θ) x v
  rw [h]
  change (1 / T) • (∫ θ in (0 : ℝ)..T, fderiv ℝ (G θ) x) v = _
  rw [ContinuousLinearMap.intervalIntegral_apply (hD.intervalIntegrable 0 T), funext hpoint]

end NLW
