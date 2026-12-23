module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Free coefficients of a complex oscillator

For a real frequency and a real potential, the coefficients in the two free
exponential modes obey a first-order system and preserve a signed squared norm.
-/

public section

namespace NLW

/-- The coefficient of the positive-frequency free mode in the phase data `(X,V)`. -/
@[expose] noncomputable def freeCoeffA (u : ℝ) (X V : ℝ → ℂ) (t : ℝ) : ℂ :=
  (X t + V t / ((u : ℂ) * Complex.I)) / 2 * Complex.exp (-((u : ℂ) * Complex.I * t))

/-- The coefficient of the negative-frequency free mode in the phase data `(X,V)`. -/
@[expose] noncomputable def freeCoeffB (u : ℝ) (X V : ℝ → ℂ) (t : ℝ) : ℂ :=
  (X t - V t / ((u : ℂ) * Complex.I)) / 2 * Complex.exp ((u : ℂ) * Complex.I * t)

variable {u : ℝ} {W : ℝ → ℝ} {X V : ℝ → ℂ} {t : ℝ}

private theorem frequency_ne_zero (hu : u ≠ 0) : (u : ℂ) * Complex.I ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr hu) Complex.I_ne_zero

private theorem exp_mul_exp_neg_eq_one (z : ℂ) : Complex.exp z * Complex.exp (-z) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

/-- The free coefficients reconstruct position and velocity at every nonzero frequency. -/
theorem freeCoeff_reconstruct (hu : u ≠ 0) (X V : ℝ → ℂ) (t : ℝ) :
    freeCoeffA u X V t * Complex.exp ((u : ℂ) * Complex.I * t) +
      freeCoeffB u X V t * Complex.exp (-((u : ℂ) * Complex.I * t)) = X t ∧
    ((u : ℂ) * Complex.I) *
      (freeCoeffA u X V t * Complex.exp ((u : ℂ) * Complex.I * t) -
        freeCoeffB u X V t * Complex.exp (-((u : ℂ) * Complex.I * t))) = V t := by
  have hn : ∀ z : ℂ, Complex.exp (-z) * Complex.exp z = 1 := fun z => by
    rw [mul_comm, exp_mul_exp_neg_eq_one]
  simp only [freeCoeffA, freeCoeffB, mul_assoc, hn, exp_mul_exp_neg_eq_one, mul_one]
  constructor
  · ring
  · have hq := frequency_ne_zero hu
    field_simp
    ring

/-- Any pair of coefficients reconstructing the given phase data equals the free coefficients. -/
theorem freeCoeff_unique {a b : ℂ} (hu : u ≠ 0)
    (hX : a * Complex.exp ((u : ℂ) * Complex.I * t) +
      b * Complex.exp (-((u : ℂ) * Complex.I * t)) = X t)
    (hV : ((u : ℂ) * Complex.I) *
      (a * Complex.exp ((u : ℂ) * Complex.I * t) -
        b * Complex.exp (-((u : ℂ) * Complex.I * t))) = V t) :
    freeCoeffA u X V t = a ∧ freeCoeffB u X V t = b := by
  have hq := frequency_ne_zero hu
  have hv : V t / ((u : ℂ) * Complex.I) =
      a * Complex.exp ((u : ℂ) * Complex.I * t) -
        b * Complex.exp (-((u : ℂ) * Complex.I * t)) := by
    rw [← hV, mul_comm, mul_div_cancel_right₀ _ hq]
  rw [freeCoeffA, freeCoeffB, ← hX, hv]
  constructor
  · rw [show (a * Complex.exp ((u : ℂ) * Complex.I * t) +
        b * Complex.exp (-((u : ℂ) * Complex.I * t)) +
        (a * Complex.exp ((u : ℂ) * Complex.I * t) -
          b * Complex.exp (-((u : ℂ) * Complex.I * t)))) / 2 =
        a * Complex.exp ((u : ℂ) * Complex.I * t) by ring,
      mul_assoc, exp_mul_exp_neg_eq_one, mul_one]
  · rw [show (a * Complex.exp ((u : ℂ) * Complex.I * t) +
        b * Complex.exp (-((u : ℂ) * Complex.I * t)) -
        (a * Complex.exp ((u : ℂ) * Complex.I * t) -
          b * Complex.exp (-((u : ℂ) * Complex.I * t)))) / 2 =
        b * Complex.exp (-((u : ℂ) * Complex.I * t)) by ring,
      mul_assoc, mul_comm (Complex.exp (-_)), exp_mul_exp_neg_eq_one, mul_one]

private theorem hasDerivAt_exp_mul_real (q : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (q * s)) (Complex.exp (q * t) * q) t := by
  have hc : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    exact
      (Complex.ofRealCLM.hasDerivAt (x := t))
  simpa only [mul_one] using (hc.const_mul q).cexp

private theorem frequency_sq (u : ℝ) : ((u : ℂ) * Complex.I) ^ 2 = -(u : ℂ) ^ 2 := by
  rw [mul_pow, Complex.I_sq, mul_neg_one]

/-- The positive-frequency coefficient derivative in terms of the position. -/
theorem hasDerivAt_freeCoeffA (hu : u ≠ 0)
    (hX : HasDerivAt X (V t) t) (hV : HasDerivAt V (-(((u : ℂ) ^ 2 + W t) * X t)) t) :
    HasDerivAt (freeCoeffA u X V)
      (-((W t : ℂ) / (2 * ((u : ℂ) * Complex.I))) * X t *
        Complex.exp (-((u : ℂ) * Complex.I * t))) t := by
  let q := (u : ℂ) * Complex.I
  have hq : q ≠ 0 := frequency_ne_zero hu
  have hv : HasDerivAt V ((q ^ 2 - W t) * X t) t := by
    rw [frequency_sq, sub_eq_add_neg, ← neg_add, neg_mul]
    exact hV
  have h := ((hX.add (hv.div_const q)).div_const 2).mul (hasDerivAt_exp_mul_real (-q) t)
  change HasDerivAt (fun s : ℝ => (X s + V s / q) / 2 * Complex.exp (-(q * s)))
    (-((W t : ℂ) / (2 * q)) * X t * Complex.exp (-(q * t))) t
  simp only [neg_mul] at h
  convert h using 1
  simp only [Pi.add_apply]
  field_simp [hq]
  ring

/-- The negative-frequency coefficient derivative in terms of the position. -/
theorem hasDerivAt_freeCoeffB (hu : u ≠ 0)
    (hX : HasDerivAt X (V t) t) (hV : HasDerivAt V (-(((u : ℂ) ^ 2 + W t) * X t)) t) :
    HasDerivAt (freeCoeffB u X V)
      ((W t : ℂ) / (2 * ((u : ℂ) * Complex.I)) * X t *
        Complex.exp ((u : ℂ) * Complex.I * t)) t := by
  let q := (u : ℂ) * Complex.I
  have hq : q ≠ 0 := frequency_ne_zero hu
  have hv : HasDerivAt V ((q ^ 2 - W t) * X t) t := by
    rw [frequency_sq, sub_eq_add_neg, ← neg_add, neg_mul]
    exact hV
  have h := ((hX.sub (hv.div_const q)).div_const 2).mul (hasDerivAt_exp_mul_real q t)
  change HasDerivAt (fun s : ℝ => (X s - V s / q) / 2 * Complex.exp (q * s))
    ((W t : ℂ) / (2 * q) * X t * Complex.exp (q * t)) t
  convert h using 1
  simp only [Pi.sub_apply]
  field_simp [hq]
  ring

/-- The two free coefficient equations, with the off-diagonal phases at frequency `2 * u`. -/
theorem hasDerivAt_freeCoeff_system (hu : u ≠ 0)
    (hX : HasDerivAt X (V t) t) (hV : HasDerivAt V (-(((u : ℂ) ^ 2 + W t) * X t)) t) :
    HasDerivAt (freeCoeffA u X V)
      (-((W t : ℂ) / (2 * ((u : ℂ) * Complex.I))) *
        (freeCoeffA u X V t + freeCoeffB u X V t *
          Complex.exp (-(2 * ((u : ℂ) * Complex.I * t))))) t ∧
    HasDerivAt (freeCoeffB u X V)
      ((W t : ℂ) / (2 * ((u : ℂ) * Complex.I)) *
        (freeCoeffA u X V t * Complex.exp (2 * ((u : ℂ) * Complex.I * t)) +
          freeCoeffB u X V t)) t := by
  obtain ⟨hpos, _⟩ := freeCoeff_reconstruct hu X V t
  have hneg (z : ℂ) : (-z) + (-z) = -(2 * z) := by ring
  have hdouble (z : ℂ) : z + z = 2 * z := by ring
  constructor
  · convert hasDerivAt_freeCoeffA hu hX hV using 1
    rw [mul_assoc _ (X t), ← hpos, add_mul]
    simp only [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one, hneg]
  · convert hasDerivAt_freeCoeffB hu hX hV using 1
    rw [mul_assoc _ (X t), ← hpos, add_mul]
    have hn (z : ℂ) : Complex.exp (-z) * Complex.exp z = 1 := by
      rw [mul_comm, exp_mul_exp_neg_eq_one]
    simp only [mul_assoc, hn, mul_one, ← Complex.exp_add, hdouble]

/-- The signed squared norm in free coordinates equals the phase-space current divided by
the frequency. -/
theorem freeCoeff_norm_sq_sub (u : ℝ) (X V : ℝ → ℂ) (t : ℝ) :
    ‖freeCoeffA u X V t‖ ^ 2 - ‖freeCoeffB u X V t‖ ^ 2 =
      ((X t).re * (V t).im - (X t).im * (V t).re) / u := by
  rw [freeCoeffA, freeCoeffB, norm_mul, norm_mul]
  have hnorm : ‖Complex.exp ((u : ℂ) * Complex.I * t)‖ = 1 := by
    rw [show (u : ℂ) * Complex.I * t = ((u * t : ℝ) : ℂ) * Complex.I by
      rw [Complex.ofReal_mul]; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hnorm' : ‖Complex.exp (-((u : ℂ) * Complex.I * t))‖ = 1 := by
    rw [Complex.exp_neg, norm_inv, hnorm, inv_one]
  simp only [hnorm, hnorm', mul_one, norm_div, Complex.norm_ofNat, div_pow,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, div_mul_eq_div_div, Complex.div_ofReal_re,
    Complex.div_ofReal_im, Complex.div_I, Complex.neg_re, Complex.neg_im, Complex.mul_I_re,
    Complex.mul_I_im]
  simp only [div_eq_mul_inv]
  ring

/-- The signed squared norm of the free coefficients has zero derivative along the oscillator. -/
theorem hasDerivAt_freeCoeff_norm_sq_sub
    (hX : HasDerivAt X (V t) t) (hV : HasDerivAt V (-(((u : ℂ) ^ 2 + W t) * X t)) t) :
    HasDerivAt (fun s => ‖freeCoeffA u X V s‖ ^ 2 - ‖freeCoeffB u X V s‖ ^ 2) 0 t := by
  have hre {f : ℝ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' t) :
      HasDerivAt (fun s => (f s).re) f'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him {f : ℝ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' t) :
      HasDerivAt (fun s => (f s).im) f'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hv : HasDerivAt V (-(((u ^ 2 + W t : ℝ) : ℂ) * X t)) t := by
    simpa only [Complex.ofReal_add, Complex.ofReal_pow] using hV
  simp only [freeCoeff_norm_sq_sub]
  have h := (((hre hX).mul (him hv)).sub ((him hX).mul (hre hv))).div_const u
  convert h using 1
  simp only [Complex.neg_re, Complex.neg_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

/-- A solution of the oscillator with real potential preserves the signed squared norm
of its free coefficients between any two times. -/
theorem freeCoeff_norm_sq_sub_conserved
    (hX : ∀ t, HasDerivAt X (V t) t) (hV : ∀ t, HasDerivAt V (-(((u : ℂ) ^ 2 + W t) * X t)) t)
    (s t : ℝ) :
    ‖freeCoeffA u X V s‖ ^ 2 - ‖freeCoeffB u X V s‖ ^ 2 =
      ‖freeCoeffA u X V t‖ ^ 2 - ‖freeCoeffB u X V t‖ ^ 2 := by
  have h := fun x => hasDerivAt_freeCoeff_norm_sq_sub (hX x) (hV x)
  exact is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) s t

end NLW
