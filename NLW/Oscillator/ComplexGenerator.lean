module

public import NLW.Oscillator.FreeTransfer
public import Mathlib.Analysis.Normed.Operator.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Generator in the complex free-mode basis

The operator acts on `ℂ × ℂ` with the product maximum norm. The potential enters
through its value at the current time. Frequency differentiation holds that time fixed.
-/

public section

namespace NLW

open ContinuousLinearMap

private noncomputable def complexMatrix (a b c d : ℂ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  a • ((fst ℝ ℂ ℂ).prod 0) + b • ((snd ℝ ℂ ℂ).prod 0) +
    c • ((0 : (ℂ × ℂ) →L[ℝ] ℂ).prod (fst ℝ ℂ ℂ)) +
    d • ((0 : (ℂ × ℂ) →L[ℝ] ℂ).prod (snd ℝ ℂ ℂ))

private theorem complexMatrix_apply (a b c d : ℂ) (z : ℂ × ℂ) :
    complexMatrix a b c d z = (a * z.1 + b * z.2, c * z.1 + d * z.2) := by
  ext <;> simp [complexMatrix, smul_eq_mul]

private theorem norm_complexMatrix_le {a b c d : ℂ} {M : ℝ}
    (h₁ : ‖a‖ + ‖b‖ ≤ M) (h₂ : ‖c‖ + ‖d‖ ≤ M) :
    ‖complexMatrix a b c d‖ ≤ M := by
  have row (e f : ℂ) (z : ℂ × ℂ) (h : ‖e‖ + ‖f‖ ≤ M) :
      ‖e * z.1 + f * z.2‖ ≤ M * ‖z‖ := calc
    _ ≤ ‖e‖ * ‖z.1‖ + ‖f‖ * ‖z.2‖ := by
      simpa only [norm_mul] using norm_add_le (e * z.1) (f * z.2)
    _ ≤ ‖e‖ * ‖z‖ + ‖f‖ * ‖z‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
    _ = (‖e‖ + ‖f‖) * ‖z‖ := (add_mul ..).symm
    _ ≤ M * ‖z‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
  refine opNorm_le_bound _ ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans h₁) fun z => ?_
  rw [complexMatrix_apply, Prod.norm_def]
  exact max_le (row a b z h₁) (row c d z h₂)

private theorem hasDerivAt_complexMatrix {a b c d : ℝ → ℂ} {a' b' c' d' : ℂ} {u : ℝ}
    (ha : HasDerivAt a a' u) (hb : HasDerivAt b b' u)
    (hc : HasDerivAt c c' u) (hd : HasDerivAt d d' u) :
    HasDerivAt (fun v => complexMatrix (a v) (b v) (c v) (d v))
      (complexMatrix a' b' c' d') u := by
  unfold complexMatrix
  exact (((ha.smul_const _).add (hb.smul_const _)).add (hc.smul_const _)).add (hd.smul_const ((0 : (ℂ × ℂ) →L[ℝ] ℂ).prod (snd ℝ ℂ ℂ)))

private noncomputable def freePhase (u T : ℝ) : ℂ :=
  Complex.exp (2 * ((u : ℂ) * Complex.I * T))

private noncomputable def freePhaseNeg (u T : ℝ) : ℂ :=
  Complex.exp (-(2 * ((u : ℂ) * Complex.I * T)))

private theorem norm_freePhase (u T : ℝ) : ‖freePhase u T‖ = 1 := by
  unfold freePhase
  rw [show (2 : ℂ) * ((u : ℂ) * Complex.I * T) = ((2 * u * T : ℝ) : ℂ) * Complex.I by
    push_cast
    ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem norm_freePhaseNeg (u T : ℝ) : ‖freePhaseNeg u T‖ = 1 := by
  unfold freePhaseNeg
  rw [Complex.exp_neg, norm_inv]
  change ‖freePhase u T‖⁻¹ = 1
  rw [norm_freePhase, inv_one]

private noncomputable def freeModeMatrix (u T : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  complexMatrix Complex.I (Complex.I * freePhaseNeg u T)
    (-Complex.I * freePhase u T) (-Complex.I)

private theorem norm_freeModeMatrix_le (u T : ℝ) : ‖freeModeMatrix u T‖ ≤ 2 := by
  apply norm_complexMatrix_le <;>
    simp only [norm_mul, norm_neg, Complex.norm_I, norm_freePhaseNeg, norm_freePhase, mul_one,
      one_add_one_eq_two, le_refl]

/-- The generator of the free coefficients at frequency `u` and time `T`. -/
noncomputable def freeCoeffGenerator (W : ℝ → ℝ) (u T : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  (W T / (2 * u)) • freeModeMatrix u T

/-- The generator acts by the two signed rows of the free-transfer matrix. -/
theorem freeCoeffGenerator_apply (W : ℝ → ℝ) (u T : ℝ) (z : ℂ × ℂ) :
    freeCoeffGenerator W u T z =
      (((W T : ℂ) / (2 * (u : ℂ))) * Complex.I *
          (z.1 + z.2 * Complex.exp (-(2 * ((u : ℂ) * Complex.I * T)))),
        -((W T : ℂ) / (2 * (u : ℂ))) * Complex.I *
          (z.1 * Complex.exp (2 * ((u : ℂ) * Complex.I * T)) + z.2)) := by
  rw [freeCoeffGenerator, smul_apply, freeModeMatrix, complexMatrix_apply]
  simp only [Prod.smul_mk, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat, freePhase, freePhaseNeg]
  exact Prod.ext (by ring) (by ring)

/-- The oscillator's pair of free coefficients solves the vector ODE with this generator. -/
theorem hasDerivAt_freeCoeff_pair {W : ℝ → ℝ} {X V : ℝ → ℂ} {u T : ℝ} (hu : 0 < u)
    (hX : HasDerivAt X (V T) T) (hV : HasDerivAt V (-(((u : ℂ) ^ 2 + W T) * X T)) T) :
    HasDerivAt (fun t => (freeCoeffA u X V t, freeCoeffB u X V t))
      (freeCoeffGenerator W u T (freeCoeffA u X V T, freeCoeffB u X V T)) T := by
  obtain ⟨ha, hb⟩ := hasDerivAt_freeCoeff_system hu.ne' hX hV
  rw [freeCoeffGenerator_apply]
  have hI : Complex.I * Complex.I = -1 := by rw [← pow_two, Complex.I_sq]
  have hsign : (W T : ℂ) / (2 * ((u : ℂ) * Complex.I)) =
      -((W T : ℂ) / (2 * (u : ℂ))) * Complex.I := by
    have hu' := Complex.ofReal_ne_zero.mpr hu.ne'
    field_simp [Complex.I_ne_zero, hu']
    linear_combination (W T : ℂ) * hI
  rw [hsign] at ha hb
  simpa only [neg_mul, neg_neg] using ha.prodMk hb

/-- The generator has operator norm at most `|W T| / u` for positive frequency. -/
theorem norm_freeCoeffGenerator_le (W : ℝ → ℝ) {u : ℝ} (hu : 0 < u) (T : ℝ) :
    ‖freeCoeffGenerator W u T‖ ≤ |W T| / u := by
  rw [freeCoeffGenerator, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos two_pos hu)]
  calc
    _ ≤ (|W T| / (2 * u)) * 2 :=
      mul_le_mul_of_nonneg_left (norm_freeModeMatrix_le u T)
        (div_nonneg (abs_nonneg _) (mul_nonneg zero_le_two hu.le))
    _ = _ := by field_simp

/-- Subtracting generators is equivalent to subtracting their potentials. -/
theorem freeCoeffGenerator_sub (W Z : ℝ → ℝ) (u T : ℝ) :
    freeCoeffGenerator W u T - freeCoeffGenerator Z u T = freeCoeffGenerator (W - Z) u T := by
  simp only [freeCoeffGenerator, Pi.sub_apply, sub_div]
  apply ContinuousLinearMap.ext
  intro z
  simp only [sub_apply, smul_apply, _root_.sub_smul]

/-- The generator difference is bounded by the pointwise potential difference divided by frequency. -/
theorem norm_freeCoeffGenerator_sub_le (W Z : ℝ → ℝ) {u : ℝ} (hu : 0 < u) (T : ℝ) :
    ‖freeCoeffGenerator W u T - freeCoeffGenerator Z u T‖ ≤ |W T - Z T| / u := by
  rw [freeCoeffGenerator_sub]
  exact norm_freeCoeffGenerator_le (W - Z) hu T

private noncomputable def freeModeMatrixDu (u T : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  complexMatrix 0 ((2 * (T : ℂ)) * freePhaseNeg u T) ((2 * (T : ℂ)) * freePhase u T) 0

private theorem hasDerivAt_freeModeMatrix (u T : ℝ) :
    HasDerivAt (fun v => freeModeMatrix v T) (freeModeMatrixDu u T) u := by
  have h : HasDerivAt (fun v : ℝ => 2 * ((v : ℂ) * Complex.I * T))
      (2 * (Complex.I * T)) u := by
    have hc : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
    simpa only [one_mul, mul_assoc] using ((hc.mul_const Complex.I).mul_const (T : ℂ)).const_mul 2
  unfold freeModeMatrix freeModeMatrixDu
  apply hasDerivAt_complexMatrix (hasDerivAt_const u _) _ _ (hasDerivAt_const u _)
  · have hp := h.neg.cexp.const_mul Complex.I
    change HasDerivAt (fun v => Complex.I * freePhaseNeg v T)
      (Complex.I * (freePhaseNeg u T * -(2 * (Complex.I * (T : ℂ))))) u at hp
    convert hp using 1
    have hI : Complex.I * Complex.I = -1 := by rw [← pow_two, Complex.I_sq]
    linear_combination (2 * (T : ℂ)) * freePhaseNeg u T * hI
  · have hp := h.cexp.const_mul (-Complex.I)
    change HasDerivAt (fun v => -Complex.I * freePhase v T)
      (-Complex.I * (freePhase u T * (2 * (Complex.I * (T : ℂ))))) u at hp
    convert hp using 1
    have hI : Complex.I * Complex.I = -1 := by rw [← pow_two, Complex.I_sq]
    linear_combination (2 * (T : ℂ)) * freePhase u T * hI

/-- The frequency derivative as an operator on the two free coefficients. -/
noncomputable def freeCoeffGeneratorDu (W : ℝ → ℝ) (u T : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  (-u⁻¹) • freeCoeffGenerator W u T + (W T / (2 * u)) • freeModeMatrixDu u T

/-- The derivative has a prefactor term and a term coupling the two differentiated phases. -/
theorem freeCoeffGeneratorDu_apply (W : ℝ → ℝ) (u T : ℝ) (z : ℂ × ℂ) :
    freeCoeffGeneratorDu W u T z =
      (-u⁻¹) • freeCoeffGenerator W u T z +
        (W T / (2 * u)) •
          ((2 * (T : ℂ)) * z.2 * Complex.exp (-(2 * ((u : ℂ) * Complex.I * T))),
            (2 * (T : ℂ)) * z.1 * Complex.exp (2 * ((u : ℂ) * Complex.I * T))) := by
  rw [freeCoeffGeneratorDu, add_apply, smul_apply, smul_apply, freeModeMatrixDu, complexMatrix_apply]
  simp only [zero_mul, zero_add, add_zero, freePhaseNeg, freePhase]
  rw [mul_right_comm _ _ z.2, mul_right_comm _ _ z.1]

/-- Differentiation in frequency gives the explicit operator `freeCoeffGeneratorDu`. -/
theorem hasDerivAt_freeCoeffGenerator (W : ℝ → ℝ) {u : ℝ} (hu : u ≠ 0) (T : ℝ) :
    HasDerivAt (fun v => freeCoeffGenerator W v T) (freeCoeffGeneratorDu W u T) u := by
  have h : HasDerivAt (fun v : ℝ => W T / (2 * v))
      ((-u⁻¹) * (W T / (2 * u))) u := by
    have h' := ((hasDerivAt_id' u).inv hu).const_mul (W T / 2)
    convert h' using 1
    · ext v
      rw [div_mul_eq_div_div, div_eq_mul_inv (W T / 2)]
      rfl
    · field_simp
  unfold freeCoeffGeneratorDu freeCoeffGenerator
  simpa only [mul_smul, add_comm] using h.fun_smul (hasDerivAt_freeModeMatrix u T)

private theorem norm_freeModeMatrixDu_le (u T : ℝ) :
    ‖freeModeMatrixDu u T‖ ≤ 2 * |T| := by
  apply norm_complexMatrix_le <;>
    simp only [norm_zero, zero_add, add_zero, norm_mul, norm_freePhase, norm_freePhaseNeg,
      mul_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, le_refl]

/-- At frequencies at least one, the derivative has norm at most `(1 + 2 * |T|) * |W T|`. -/
theorem norm_freeCoeffGeneratorDu_le (W : ℝ → ℝ) {u : ℝ} (hu : 1 ≤ u) (T : ℝ) :
    ‖freeCoeffGeneratorDu W u T‖ ≤ (1 + 2 * |T|) * |W T| := by
  have hpos : 0 < u := zero_lt_one.trans_le hu
  have hdiv : |W T| / u ≤ |W T| := (div_le_iff₀ hpos).2
    (le_mul_of_one_le_right (abs_nonneg _) hu)
  have hinv : u⁻¹ ≤ 1 := (inv_le_one₀ hpos).2 hu
  unfold freeCoeffGeneratorDu
  calc
    _ ≤ ‖(-u⁻¹) • freeCoeffGenerator W u T‖ + ‖(W T / (2 * u)) • freeModeMatrixDu u T‖ :=
      norm_add_le _ _
    _ ≤ 1 * |W T| + |W T| * (2 * |T|) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_inv,
        abs_of_pos hpos, abs_div, abs_of_pos (mul_pos two_pos hpos)]
      have hhalf : |W T| / (2 * u) ≤ |W T| := calc
        _ = (|W T| / u) / 2 := by rw [mul_comm, div_mul_eq_div_div]
        _ ≤ |W T| / u := div_le_self (div_nonneg (abs_nonneg _) hpos.le) one_le_two
        _ ≤ |W T| := hdiv
      exact add_le_add
        (mul_le_mul hinv ((norm_freeCoeffGenerator_le W hpos T).trans hdiv) (norm_nonneg _) zero_le_one)
        (mul_le_mul hhalf (norm_freeModeMatrixDu_le u T) (norm_nonneg _) (abs_nonneg _))
    _ = _ := by ring

/-- The operator norm estimate expressed directly in terms of `deriv`. -/
theorem norm_deriv_freeCoeffGenerator_le (W : ℝ → ℝ) {u : ℝ} (hu : 1 ≤ u) (T : ℝ) :
    ‖deriv (fun v => freeCoeffGenerator W v T) u‖ ≤ (1 + 2 * |T|) * |W T| := by
  rw [(hasDerivAt_freeCoeffGenerator W (zero_lt_one.trans_le hu).ne' T).deriv]
  exact norm_freeCoeffGeneratorDu_le W hu T

end NLW
