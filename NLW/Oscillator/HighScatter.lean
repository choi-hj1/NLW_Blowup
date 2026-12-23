module

public import NLW.Oscillator.ComplexGenerator
public import NLW.Oscillator.LinearComparison

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

/-!
# Stability of the complex free amplitudes

On a bounded time interval the free amplitudes depend Lipschitz continuously on
their initial values and on the potential in the integrated absolute value norm.
-/

public section

open Set MeasureTheory

namespace NLW

/-- The free-coefficient generator is continuous in time wherever the potential is continuous. -/
theorem continuousOn_freeCoeffGenerator {W : ℝ → ℝ} {s : Set ℝ}
    (hW : ContinuousOn W s) (u : ℝ) :
    ContinuousOn (freeCoeffGenerator W u) s := by
  let P := ContinuousLinearMap.fst ℝ ℂ ℂ
  let Q := ContinuousLinearMap.snd ℝ ℂ ℂ
  let phase := fun t : ℝ => 2 * ((u : ℂ) * Complex.I * t)
  have hp : Continuous phase :=
    continuous_const.mul (continuous_const.mul Complex.continuous_ofReal)
  let A := Complex.I • (P.prod 0) + (-Complex.I) • ((0 : (ℂ × ℂ) →L[ℝ] ℂ).prod Q)
  let B := Complex.I • (Q.prod (0 : (ℂ × ℂ) →L[ℝ] ℂ))
  let C := (-Complex.I) • ((0 : (ℂ × ℂ) →L[ℝ] ℂ).prod P)
  have hmatrix : Continuous (fun t => A + Complex.exp (-phase t) • B + Complex.exp (phase t) • C) :=
    (continuous_const.add (hp.neg.cexp.smul continuous_const)).add
      (hp.cexp.smul continuous_const)
  have hformula : freeCoeffGenerator W u =
      fun t => (W t / (2 * u)) •
        (A + Complex.exp (-phase t) • B + Complex.exp (phase t) • C) := by
    funext t
    apply ContinuousLinearMap.ext
    intro z
    rw [freeCoeffGenerator_apply]
    dsimp only [A, B, C, P, Q, phase]
    simp only [smul_apply, add_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      zero_apply, Prod.smul_mk, Prod.mk_add_mk, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, smul_eq_mul]
    exact Prod.ext (by ring) (by ring)
  rw [hformula]
  exact (hW.div_const _).smul hmatrix.continuousOn

private theorem integral_le_integral_div_of_continuousOn {f g : ℝ → ℝ} {l r u : ℝ}
    (hlr : l ≤ r) (hf : ContinuousOn f (Icc l r)) (hg : ContinuousOn g (Icc l r))
    (hle : ∀ s ∈ Icc l r, f s ≤ g s / u) :
    (∫ s in l..r, f s) ≤ (∫ s in l..r, g s) / u := by
  rw [← intervalIntegral.integral_div]
  exact intervalIntegral.integral_mono_on hlr (hf.intervalIntegrable_of_Icc hlr)
    ((hg.div_const u).intervalIntegrable_of_Icc hlr) hle

/-- At positive frequency, the exponential factors in free-amplitude comparison are
controlled by the integrated absolute potentials divided by frequency. -/
theorem norm_sub_le_mul_exp_integral_of_hasDerivAt_freeCoeffGenerator
    {W Z : ℝ → ℝ} {Y R : ℝ → ℂ × ℂ} {u l r : ℝ} (hu : 0 < u)
    (hW : ContinuousOn W (Icc l r)) (hZ : ContinuousOn Z (Icc l r))
    (hY : ContinuousOn Y (Icc l r)) (hR : ContinuousOn R (Icc l r))
    (hY' : ∀ s ∈ Ioo l r, HasDerivAt Y (freeCoeffGenerator W u s (Y s)) s)
    (hR' : ∀ s ∈ Ioo l r, HasDerivAt R (freeCoeffGenerator Z u s (R s)) s)
    {t : ℝ} (ht : t ∈ Icc l r) :
    ‖Y t - R t‖ ≤
      (‖Y l - R l‖ + ‖R l‖ * Real.exp ((∫ s in l..r, |Z s|) / u) *
        ((∫ s in l..r, |W s - Z s|) / u)) * Real.exp ((∫ s in l..r, |W s|) / u) := by
  have hlr := ht.1.trans ht.2
  have hL := continuousOn_freeCoeffGenerator hW u
  have hK := continuousOn_freeCoeffGenerator hZ u
  have hexp {P : ℝ → ℝ} (hP : ContinuousOn P (Icc l r)) :
      Real.exp (∫ s in l..r, ‖freeCoeffGenerator P u s‖) ≤
        Real.exp ((∫ s in l..r, |P s|) / u) :=
    Real.exp_le_exp.mpr (integral_le_integral_div_of_continuousOn hlr
      (continuousOn_freeCoeffGenerator hP u).norm hP.abs
      (fun s _ => norm_freeCoeffGenerator_le P hu s))
  have hdiff :
      (∫ s in l..r, ‖freeCoeffGenerator W u s - freeCoeffGenerator Z u s‖) ≤
        (∫ s in l..r, |W s - Z s|) / u :=
    integral_le_integral_div_of_continuousOn hlr (hL.sub hK).norm (hW.sub hZ).abs
      (fun s _ => norm_freeCoeffGenerator_sub_le W Z hu s)
  have hnonneg :
      0 ≤ ∫ s in l..r, ‖freeCoeffGenerator W u s - freeCoeffGenerator Z u s‖ :=
    intervalIntegral.integral_nonneg_of_forall hlr (fun s => norm_nonneg _)
  refine (norm_sub_le_mul_exp_integral_of_hasDerivAt_linear hY hR hL hK hY' hR' t ht).trans ?_
  refine mul_le_mul (add_le_add_right (mul_le_mul ?_ hdiff hnonneg ?_) _) (hexp hW)
    (Real.exp_pos _).le ?_
  · exact mul_le_mul_of_nonneg_left (hexp hZ) (norm_nonneg _)
  · exact mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  · exact add_nonneg (norm_nonneg _)
      (mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (hnonneg.trans hdiff))

/-- The positive- and negative-frequency amplitudes of complex position and velocity data. -/
@[expose] noncomputable def freeCoeffPair (u : ℝ) (X V : ℝ → ℂ) (t : ℝ) : ℂ × ℂ :=
  (freeCoeffA u X V t, freeCoeffB u X V t)

/-- The pair of free amplitudes is continuous wherever the position and velocity are continuous. -/
theorem continuousOn_freeCoeffPair {X V : ℝ → ℂ} {s : Set ℝ}
    (hX : ContinuousOn X s) (hV : ContinuousOn V s) (u : ℝ) :
    ContinuousOn (freeCoeffPair u X V) s := by
  have hp : Continuous (fun t : ℝ => (u : ℂ) * Complex.I * t) :=
    continuous_const.mul Complex.continuous_ofReal
  have hq := hV.div_const ((u : ℂ) * Complex.I)
  exact (((hX.add hq).div_const 2).mul hp.neg.cexp.continuousOn).prodMk
    (((hX.sub hq).div_const 2).mul hp.cexp.continuousOn)

/-- At frequencies at least one, two complex oscillator solutions whose potentials have
integrated absolute value at most M satisfy the free-amplitude comparison bound
with K = exp M. The initial discrepancy and the norm of the reference data are
measured in free coordinates at the left endpoint. -/
theorem norm_freeCoeffPair_sub_le {W Z : ℝ → ℝ} {X V XZ VZ : ℝ → ℂ} {u l r M : ℝ}
    (hu : 1 ≤ u)
    (hW : ContinuousOn W (Icc l r)) (hZ : ContinuousOn Z (Icc l r))
    (hX : ContinuousOn X (Icc l r)) (hV : ContinuousOn V (Icc l r))
    (hXZ : ContinuousOn XZ (Icc l r)) (hVZ : ContinuousOn VZ (Icc l r))
    (hX' : ∀ s ∈ Ioo l r, HasDerivAt X (V s) s)
    (hV' : ∀ s ∈ Ioo l r, HasDerivAt V (-(((u : ℂ) ^ 2 + W s) * X s)) s)
    (hXZ' : ∀ s ∈ Ioo l r, HasDerivAt XZ (VZ s) s)
    (hVZ' : ∀ s ∈ Ioo l r, HasDerivAt VZ (-(((u : ℂ) ^ 2 + Z s) * XZ s)) s)
    (hWM : (∫ s in l..r, |W s|) ≤ M) (hZM : (∫ s in l..r, |Z s|) ≤ M)
    {t : ℝ} (ht : t ∈ Icc l r) :
    ‖freeCoeffPair u X V t - freeCoeffPair u XZ VZ t‖ ≤
      (‖freeCoeffPair u X V l - freeCoeffPair u XZ VZ l‖ +
        Real.exp M * ‖freeCoeffPair u XZ VZ l‖ * ((∫ s in l..r, |W s - Z s|) / u)) *
      Real.exp M := by
  have hu' : 0 < u := zero_lt_one.trans_le hu
  have hlr := ht.1.trans ht.2
  have hexp {P : ℝ → ℝ} (hP : (∫ s in l..r, |P s|) ≤ M) :
      Real.exp ((∫ s in l..r, |P s|) / u) ≤ Real.exp M :=
    Real.exp_le_exp.mpr ((div_le_self
      (intervalIntegral.integral_nonneg_of_forall hlr (fun s => abs_nonneg (P s))) hu).trans hP)
  have hdiff : 0 ≤ (∫ s in l..r, |W s - Z s|) / u :=
    div_nonneg (intervalIntegral.integral_nonneg_of_forall hlr (fun s => abs_nonneg _)) hu'.le
  have hbound := norm_sub_le_mul_exp_integral_of_hasDerivAt_freeCoeffGenerator hu' hW hZ
    (continuousOn_freeCoeffPair hX hV u) (continuousOn_freeCoeffPair hXZ hVZ u)
    (fun s hs => hasDerivAt_freeCoeff_pair hu' (hX' s hs) (hV' s hs))
    (fun s hs => hasDerivAt_freeCoeff_pair hu' (hXZ' s hs) (hVZ' s hs)) ht
  rw [mul_comm (Real.exp M) ‖freeCoeffPair u XZ VZ l‖]
  exact hbound.trans (mul_le_mul
    (add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hexp hZM) (norm_nonneg _)) hdiff) _)
    (hexp hWM) (Real.exp_pos _).le
    (add_nonneg (norm_nonneg _)
      (mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hdiff)))

end NLW
