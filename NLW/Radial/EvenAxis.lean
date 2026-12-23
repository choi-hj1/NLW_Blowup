module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp

/-! # Radial extension of even profiles

The derivative of a radial extension factors through the average of the second
derivative of its profile. This average is even and retains two fewer orders
of differentiability, so induction gives smoothness through the origin.
-/

public section

open Asymptotics Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

variable {f : ℝ → ℝ}

private theorem odd_deriv_of_even (hf : Function.Even f) : Function.Odd (deriv f) := by
  intro r
  have h := deriv_comp_neg f r
  rw [show (fun s ↦ f (-s)) = f from funext hf] at h
  rw [h, neg_neg]

private theorem even_deriv_of_odd (hf : Function.Odd f) : Function.Even (deriv f) := by
  intro r
  have h := deriv_comp_neg f r
  rw [show (fun s ↦ f (-s)) = -f from funext hf, deriv.neg] at h
  exact (neg_inj.mp h).symm

/-- The averaged second derivative of a real profile, extending the radial
quotient `deriv f r / r` when the derivative of the profile vanishes at zero. -/
noncomputable def evenRadialFactor (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, deriv (deriv f) (t * r)

/-- The value of the radial factor at zero is the second derivative of the profile. -/
@[simp] theorem evenRadialFactor_zero (f : ℝ → ℝ) :
    evenRadialFactor f 0 = deriv (deriv f) 0 := by
  simp [evenRadialFactor]

/-- The radial factor of an even profile is even. -/
theorem even_evenRadialFactor (hf : Function.Even f) : Function.Even (evenRadialFactor f) := by
  intro r
  unfold evenRadialFactor
  simp only [mul_neg, (even_deriv_of_odd (odd_deriv_of_even hf)).eq]

/-- The radial factor inherits the regularity of the second derivative. -/
theorem contDiff_evenRadialFactor {n : ℕ∞} (hf : ContDiff ℝ ((n : ℕ∞ω) + 1 + 1) f) :
    ContDiff ℝ n (evenRadialFactor f) := by
  have h : ContDiff ℝ n (uncurry (fun r t : ℝ ↦ deriv (deriv f) (t * r))) :=
    hf.deriv'.deriv'.comp (contDiff_snd.mul contDiff_fst)
  unfold evenRadialFactor
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact h.parametric_integral (isCompact_Icc (a := (0 : ℝ)) (b := 1)) Ioc_subset_Icc_self
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

/-- Away from zero, the averaged second derivative equals the derivative divided by radius
when the derivative vanishes at zero. -/
theorem evenRadialFactor_eq_div (hf : ContDiff ℝ 2 f) (hzero : deriv f 0 = 0)
    {r : ℝ} (hr : r ≠ 0) : evenRadialFactor f r = deriv f r / r := by
  have hf' : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hf'' : Continuous (deriv (deriv f)) := hf'.continuous_deriv_one
  rw [evenRadialFactor, intervalIntegral.integral_comp_mul_right _ hr, zero_mul, one_mul,
    intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hf'.differentiable one_ne_zero x)
      (hf''.intervalIntegrable _ _), hzero, sub_zero, smul_eq_mul, div_eq_inv_mul]

/-- If a scalar profile has zero derivative at zero, its composition with the norm
has zero Fréchet derivative at the origin of any real normed space. -/
theorem hasFDerivAt_comp_norm_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hf : HasDerivAt f 0 0) : HasFDerivAt (fun x : E ↦ f ‖x‖) (0 : E →L[ℝ] ℝ) (0 : E) := by
  have h : (fun r : ℝ ↦ f r - f 0) =o[𝓝 0] (fun r ↦ r) := by
    simpa only [sub_zero, smul_zero] using hf.isLittleO
  have hnorm : Tendsto (fun x : E ↦ ‖x‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero] using (continuous_norm.continuousAt (x := (0 : E))).tendsto
  have hcomp : (fun x : E ↦ f ‖x‖ - f 0) =o[𝓝 0] (fun x ↦ ‖x‖) :=
    h.comp_tendsto hnorm
  apply hasFDerivAt_iff_isLittleO.mpr
  simpa using hcomp.of_norm_right

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Fréchet derivative of an even radial profile at every point, with the same
formula valid at the origin. -/
theorem hasFDerivAt_even_comp_norm (hf : ContDiff ℝ 2 f) (heven : Function.Even f) (x : E) :
    HasFDerivAt (fun y : E ↦ f ‖y‖) (evenRadialFactor f ‖x‖ • innerSL ℝ x) x := by
  have hzero : deriv f 0 = 0 := (odd_deriv_of_even heven).map_zero
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  by_cases hx : x = 0
  · subst x
    have h : HasDerivAt f 0 0 := by
      simpa only [hzero] using (hd 0).hasDerivAt
    simpa only [map_zero, smul_zero] using hasFDerivAt_comp_norm_zero (E := E) h
  · have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hnorm : HasFDerivAt (fun y : E ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
      have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hr)
      have hfun : (fun y : E ↦ √(‖y‖ ^ 2)) = fun y ↦ ‖y‖ :=
        funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
      rw [hfun, Real.sqrt_sq (norm_nonneg x), ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_smul] at h
      convert h using 2
      field_simp
    rw [evenRadialFactor_eq_div hf hzero hr, div_eq_mul_inv, ← smul_smul]
    exact (hd ‖x‖).hasDerivAt.comp_hasFDerivAt x hnorm

/-- An even `C^(2*n)` profile gives a `C^n` radial function, including at the origin. -/
theorem contDiff_nat_even_comp_norm (n : ℕ) (hf : ContDiff ℝ ((2 * n : ℕ) : ℕ∞ω) f)
    (heven : Function.Even f) : ContDiff ℝ n (fun x : E ↦ f ‖x‖) := by
  induction n generalizing f with
  | zero =>
    exact contDiff_zero.mpr (hf.continuous.comp continuous_norm)
  | succ n ih =>
    have hf₂ : ContDiff ℝ 2 f := hf.of_le (by
      exact_mod_cast (show 2 ≤ 2 * (n + 1) by omega))
    have hf' : ContDiff ℝ ((↑(2 * n : ℕ) : ℕ∞ω) + 1 + 1) f := by
      simpa only [Nat.mul_succ, Nat.cast_add, Nat.cast_ofNat, add_assoc, one_add_one_eq_two] using hf
    have hfactor : ContDiff ℝ n (fun x : E ↦ evenRadialFactor f ‖x‖) :=
      ih (contDiff_evenRadialFactor (n := (2 * n : ℕ)) hf') (even_evenRadialFactor heven)
    have hd := hasFDerivAt_even_comp_norm (E := E) hf₂ heven
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x ↦ (hd x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fun x : E ↦ f ‖x‖) =
      (fun x ↦ evenRadialFactor f ‖x‖ • innerSL ℝ x) from funext fun x ↦ (hd x).fderiv]
    exact hfactor.smul (innerSL ℝ (E := E)).contDiff

/-- A smooth even real profile defines a smooth radial function on any real
inner product space, including at the origin. -/
theorem contDiff_even_comp_norm (hf : ContDiff ℝ ∞ f) (heven : Function.Even f) :
    ContDiff ℝ ∞ (fun x : E ↦ f ‖x‖) :=
  contDiff_infty.mpr fun n ↦
    contDiff_nat_even_comp_norm n (contDiff_infty.mp hf (2 * n)) heven

end NLW
