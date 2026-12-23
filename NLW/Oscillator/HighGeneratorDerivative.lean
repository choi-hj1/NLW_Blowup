module

public import NLW.Oscillator.ComplexGenerator
public import NLW.Oscillator.PulseUniform
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frequency differentiation of the complex free coefficient generator

The potential value is an independent scalar for joint smoothness. Frequency differentiation
holds both that value and time fixed. The operator norm estimate retains the inverse frequency
and uses only the first absolute time moment of the potential.
-/

public section

open ContinuousLinearMap MeasureTheory Set
open scoped ContDiff

namespace NLW

private noncomputable def phaseArgument (u T : ℝ) : ℂ :=
  2 * ((u : ℂ) * Complex.I * T)

private theorem contDiff_phaseArgument {n : ℕ∞ω} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u T : E → ℝ} (hu : ContDiff ℝ n u) (hT : ContDiff ℝ n T) :
    ContDiff ℝ n (fun x => phaseArgument (u x) (T x)) := by
  exact contDiff_const.mul
    (((Complex.ofRealCLM.contDiff.comp hu).mul contDiff_const).mul
      (Complex.ofRealCLM.contDiff.comp hT))

private theorem norm_exp_phaseArgument (u T : ℝ) :
    ‖Complex.exp (phaseArgument u T)‖ = 1 := by
  rw [show phaseArgument u T = ((2 * u * T : ℝ) : ℂ) * Complex.I by
    unfold phaseArgument
    push_cast
    ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem norm_exp_neg_phaseArgument (u T : ℝ) :
    ‖Complex.exp (-phaseArgument u T)‖ = 1 := by
  rw [Complex.exp_neg, norm_inv, norm_exp_phaseArgument, inv_one]

private noncomputable def phaseCoupling (u T : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  Complex.exp (-phaseArgument u T) • ((snd ℝ ℂ ℂ).prod 0) +
    Complex.exp (phaseArgument u T) • ((0 : (ℂ × ℂ) →L[ℝ] ℂ).prod (fst ℝ ℂ ℂ))

private theorem phaseCoupling_apply (u T : ℝ) (z : ℂ × ℂ) :
    phaseCoupling u T z =
      (Complex.exp (-phaseArgument u T) * z.2, Complex.exp (phaseArgument u T) * z.1) := by
  ext <;> simp [phaseCoupling, smul_eq_mul]

private theorem norm_phaseCoupling_le (u T : ℝ) : ‖phaseCoupling u T‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun z => ?_
  rw [phaseCoupling_apply, Prod.norm_def, norm_mul, norm_mul, norm_exp_neg_phaseArgument,
    norm_exp_phaseArgument, one_mul, one_mul, one_mul, Prod.norm_def, max_comm]

/-- The complex generator is smooth jointly in positive frequency, real time, and the
independent real value of the potential. The coordinates are (u, T, w). -/
theorem contDiffOn_freeCoeffGenerator_const {n : ℕ∞ω} :
    ContDiffOn ℝ n (fun x : ℝ × ℝ × ℝ => freeCoeffGenerator (fun _ => x.2.2) x.1 x.2.1)
      {x | 0 < x.1} := by
  have hphase := contDiff_phaseArgument (n := n) (E := ℝ × ℝ × ℝ)
    contDiff_fst contDiff_snd.fst
  have hden : ContDiff ℝ n (fun x : ℝ × ℝ × ℝ => 2 * x.1) :=
    contDiff_const.mul contDiff_fst
  have hscalar : ContDiffOn ℝ n (fun x : ℝ × ℝ × ℝ => x.2.2 / (2 * x.1)) {x | 0 < x.1} :=
    contDiff_snd.snd.contDiffOn.div hden.contDiffOn
      (fun _ hx => (mul_pos two_pos hx).ne')
  let e₁₁ := (fst ℝ ℂ ℂ).prod (0 : (ℂ × ℂ) →L[ℝ] ℂ)
  let e₁₂ := (snd ℝ ℂ ℂ).prod (0 : (ℂ × ℂ) →L[ℝ] ℂ)
  let e₂₁ := (0 : (ℂ × ℂ) →L[ℝ] ℂ).prod (fst ℝ ℂ ℂ)
  let e₂₂ := (0 : (ℂ × ℂ) →L[ℝ] ℂ).prod (snd ℝ ℂ ℂ)
  have hmode : ContDiff ℝ n (fun x : ℝ × ℝ × ℝ =>
      Complex.I • e₁₁ + (Complex.I * Complex.exp (-phaseArgument x.1 x.2.1)) • e₁₂ +
        (-Complex.I * Complex.exp (phaseArgument x.1 x.2.1)) • e₂₁ +
        (-Complex.I) • e₂₂) :=
    ((contDiff_const.add ((contDiff_const.mul hphase.neg.cexp).smul_const e₁₂)).add
      ((contDiff_const.mul hphase.cexp).smul_const e₂₁)).add contDiff_const
  apply (hscalar.smul hmode.contDiffOn).congr
  intro x _
  apply ContinuousLinearMap.ext
  intro z
  change freeCoeffGenerator (fun _ => x.2.2) x.1 x.2.1 z =
    ((x.2.2 / (2 * x.1)) •
      (Complex.I • e₁₁ + (Complex.I * Complex.exp (-phaseArgument x.1 x.2.1)) • e₁₂ +
        (-Complex.I * Complex.exp (phaseArgument x.1 x.2.1)) • e₂₁ + (-Complex.I) • e₂₂)) z
  rw [freeCoeffGenerator_apply]
  simp only [smul_apply, add_apply, ContinuousLinearMap.prod_apply,
    coe_fst', coe_snd', zero_apply,
    Prod.smul_mk, Prod.mk_add_mk, Complex.real_smul, smul_eq_mul, mul_zero, zero_add,
    add_zero, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    phaseArgument, e₁₁, e₁₂, e₂₁, e₂₂]
  exact Prod.ext (by ring) (by ring)

private theorem freeCoeffGeneratorDu_eq (W : ℝ → ℝ) (u T : ℝ) :
    freeCoeffGeneratorDu W u T =
      (-u⁻¹) • freeCoeffGenerator W u T + (W T / (2 * u)) • ((2 * T) • phaseCoupling u T) := by
  apply ContinuousLinearMap.ext
  intro z
  rw [freeCoeffGeneratorDu_apply, add_apply, smul_apply, smul_apply, smul_apply,
    phaseCoupling_apply]
  have hphase : (2 * T) •
      (Complex.exp (-phaseArgument u T) * z.2, Complex.exp (phaseArgument u T) * z.1) =
      ((2 * (T : ℂ)) * z.2 * Complex.exp (-phaseArgument u T),
        (2 * (T : ℂ)) * z.1 * Complex.exp (phaseArgument u T)) := by
    simp only [Prod.smul_mk, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat,
      ← mul_assoc]
    rw [mul_right_comm (2 * (T : ℂ)) _ z.2, mul_right_comm (2 * (T : ℂ)) _ z.1]
  rw [hphase]
  rfl

/-- For u ≥ 1, the first frequency derivative in operator norm is bounded by
(1 + |T|) * |W T| / u. -/
theorem norm_deriv_freeCoeffGenerator_le_div (W : ℝ → ℝ) {u : ℝ} (hu : 1 ≤ u) (T : ℝ) :
    ‖deriv (fun v => freeCoeffGenerator W v T) u‖ ≤ (1 + |T|) * |W T| / u := by
  have hpos : 0 < u := zero_lt_one.trans_le hu
  have hinv : u⁻¹ ≤ 1 := (inv_le_one₀ hpos).2 hu
  rw [(hasDerivAt_freeCoeffGenerator W hpos.ne' T).deriv, freeCoeffGeneratorDu_eq]
  calc
    _ ≤ ‖(-u⁻¹) • freeCoeffGenerator W u T‖ +
        ‖(W T / (2 * u)) • ((2 * T) • phaseCoupling u T)‖ := norm_add_le _ _
    _ ≤ 1 * (|W T| / u) + (|W T| / (2 * u)) * (2 * |T| * 1) := by
      simp only [norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_div, abs_mul,
        abs_of_pos hpos, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      refine add_le_add
        (mul_le_mul hinv (norm_freeCoeffGenerator_le W hpos T) (norm_nonneg _) zero_le_one)
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_phaseCoupling_le u T) (by positivity))
          (by positivity))
    _ = _ := by field_simp

private theorem deriv_freeCoeffGenerator_sub (W Z : ℝ → ℝ) {u : ℝ} (hu : u ≠ 0) (T : ℝ) :
    deriv (fun v => freeCoeffGenerator W v T) u - deriv (fun v => freeCoeffGenerator Z v T) u =
      deriv (fun v => freeCoeffGenerator (W - Z) v T) u := by
  have hW := hasDerivAt_freeCoeffGenerator W hu T
  have hZ := hasDerivAt_freeCoeffGenerator Z hu T
  rw [hW.deriv, hZ.deriv, ← (hW.sub hZ).deriv]
  have hsub : (fun v => freeCoeffGenerator W v T - freeCoeffGenerator Z v T) =
      (fun v => freeCoeffGenerator (W - Z) v T) := by
    funext v
    exact freeCoeffGenerator_sub W Z v T
  exact congrArg (fun f => deriv f u) hsub

/-- The first frequency derivative of a generator difference has the same estimate with
|W T - Z T| in place of |W T|. -/
theorem norm_deriv_freeCoeffGenerator_sub_le_div (W Z : ℝ → ℝ) {u : ℝ} (hu : 1 ≤ u) (T : ℝ) :
    ‖deriv (fun v => freeCoeffGenerator W v T) u -
      deriv (fun v => freeCoeffGenerator Z v T) u‖ ≤ (1 + |T|) * |W T - Z T| / u := by
  rw [deriv_freeCoeffGenerator_sub W Z (zero_lt_one.trans_le hu).ne' T]
  exact norm_deriv_freeCoeffGenerator_le_div (W - Z) hu T

/-- At fixed positive frequency, its first frequency derivative is continuous in time
for every continuous potential. -/
theorem continuous_deriv_freeCoeffGenerator {W : ℝ → ℝ} (hW : Continuous W)
    {u : ℝ} (hu : 0 < u) :
    Continuous (fun T => deriv (fun v => freeCoeffGenerator W v T) u) := by
  simp_rw [(hasDerivAt_freeCoeffGenerator W hu.ne' _).deriv, freeCoeffGeneratorDu_eq]
  have hphase := (contDiff_phaseArgument (n := 0) (E := ℝ) (u := fun _ => u)
    (T := id) contDiff_const contDiff_id).continuous
  have hcoupling : Continuous (phaseCoupling u) :=
    (hphase.neg.cexp.smul continuous_const).add (hphase.cexp.smul continuous_const)
  have hparam : Continuous (fun T => (u, T, W T)) :=
    continuous_const.prodMk (continuous_id.prodMk hW)
  have hgen : Continuous (fun T => freeCoeffGenerator W u T) := by
    have h := (contDiffOn_freeCoeffGenerator_const (n := 0)).continuousOn.comp_continuous
      hparam (fun _ => hu)
    convert h using 1
    funext T
    apply ContinuousLinearMap.ext
    intro z
    simp only [Function.comp_apply, freeCoeffGenerator_apply]
  have hinv : Continuous (fun _ : ℝ => -(u⁻¹)) := continuous_const
  have htime : Continuous (fun T : ℝ => 2 * T) := continuous_const.mul continuous_id
  exact (hinv.smul hgen).add ((hW.div_const (2 * u)).smul (htime.smul hcoupling))

/-- On any ordered interval, the integral of the operator norm is bounded by the first
absolute moment of the potential on that interval divided by frequency. -/
theorem intervalIntegral_norm_deriv_freeCoeffGenerator_le {W : ℝ → ℝ} (hW : Continuous W)
    {u a b : ℝ} (hu : 1 ≤ u) (hab : a ≤ b) :
    IntervalIntegrable (fun T => ‖deriv (fun v => freeCoeffGenerator W v T) u‖) volume a b ∧
    (∫ T in a..b, ‖deriv (fun v => freeCoeffGenerator W v T) u‖) ≤
      (∫ T in a..b, (1 + |T|) * |W T|) / u := by
  have hint : IntervalIntegrable (fun T => ‖deriv (fun v => freeCoeffGenerator W v T) u‖)
      volume a b :=
    (continuous_deriv_freeCoeffGenerator hW (zero_lt_one.trans_le hu)).norm.intervalIntegrable a b
  have hmoment : Continuous (fun T : ℝ => (1 + |T|) * |W T|) :=
    (continuous_const.add continuous_id.abs).mul hW.abs
  refine ⟨hint, ?_⟩
  calc
    _ ≤ ∫ T in a..b, ((1 + |T|) * |W T|) / u :=
      intervalIntegral.integral_mono_on hab hint (hmoment.div_const u |>.intervalIntegrable a b)
        (fun T _ => norm_deriv_freeCoeffGenerator_le_div W hu T)
    _ = _ := by simp_rw [div_eq_mul_inv, intervalIntegral.integral_mul_const]

/-- The corresponding interval estimate for the difference uses the absolute moment
of the potential difference. -/
theorem intervalIntegral_norm_deriv_freeCoeffGenerator_sub_le {W Z : ℝ → ℝ}
    (hW : Continuous W) (hZ : Continuous Z) {u a b : ℝ} (hu : 1 ≤ u) (hab : a ≤ b) :
    IntervalIntegrable (fun T => ‖deriv (fun v => freeCoeffGenerator W v T) u -
      deriv (fun v => freeCoeffGenerator Z v T) u‖) volume a b ∧
    (∫ T in a..b, ‖deriv (fun v => freeCoeffGenerator W v T) u -
      deriv (fun v => freeCoeffGenerator Z v T) u‖) ≤
      (∫ T in a..b, (1 + |T|) * |W T - Z T|) / u := by
  simp_rw [deriv_freeCoeffGenerator_sub W Z (zero_lt_one.trans_le hu).ne']
  exact intervalIntegral_norm_deriv_freeCoeffGenerator_le (hW.sub hZ) hu hab

/-- One constant bounds the interval-integrated frequency derivative of every normalized
odd-degree truncated pulse by C / u, uniformly over ordered intervals. -/
theorem exists_intervalIntegral_norm_deriv_freeCoeffGenerator_truncated_le :
    ∃ C > (0 : ℝ), ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ},
      Odd p → 3 ≤ p → 0 < η →
      η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1) →
      (∀ t, HasDerivAt P (v t) t) → (∀ t, HasDerivAt v (-(P t ^ p)) t) →
      0 < P 0 → v 0 = 0 →
      IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) →
      ∀ {u a b : ℝ}, 1 ≤ u → a ≤ b →
        IntervalIntegrable (fun T => ‖deriv (fun w =>
          freeCoeffGenerator (truncatedScaledPotential p P η) w T) u‖) volume a b ∧
        (∫ T in a..b, ‖deriv (fun w =>
          freeCoeffGenerator (truncatedScaledPotential p P η) w T) u‖) ≤ C / u := by
  obtain ⟨C, hC, hmoment⟩ := exists_integral_weighted_abs_truncatedScaledPotential_le 1
  refine ⟨C, hC, ?_⟩
  intro p P v η hp hp₃ hη hscale hP hv hP₀ hv₀ hleast u a b hu hab
  have hp₁ : 1 < p := (by decide : 1 < 3).trans_le hp₃
  have hW := continuous_truncatedScaledPotential hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  obtain ⟨hint, hle, _⟩ := hmoment hp hp₃ hη hscale hP hv hP₀ hv₀ hleast
  obtain ⟨hderiv, hbound⟩ := intervalIntegral_norm_deriv_freeCoeffGenerator_le hW hu hab
  refine ⟨hderiv, hbound.trans (div_le_div_of_nonneg_right ?_ (zero_lt_one.trans_le hu).le)⟩
  rw [intervalIntegral.integral_of_le hab]
  simpa only [pow_one] using
    (setIntegral_le_integral (s := Ioc a b) hint
      (ae_of_all _ fun T => by positivity)).trans hle

/-- For the truncated pulse minus the limiting pulse, one constant bounds the
interval-integrated frequency derivative difference by C * pulseExponent p / u. -/
theorem exists_intervalIntegral_norm_deriv_freeCoeffGenerator_pulse_sub_le :
    ∃ C > (0 : ℝ), ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ},
      Odd p → 3 ≤ p → 0 < η →
      η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1) →
      (∀ t, HasDerivAt P (v t) t) → (∀ t, HasDerivAt v (-(P t ^ p)) t) →
      0 < P 0 → v 0 = 0 →
      IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) →
      ∀ {u a b : ℝ}, 1 ≤ u → a ≤ b →
        IntervalIntegrable (fun T => ‖deriv (fun w =>
          freeCoeffGenerator (truncatedScaledPotential p P η) w T) u -
          deriv (fun w => freeCoeffGenerator (fun t => 2 / Real.cosh t ^ 2) w T) u‖) volume a b ∧
        (∫ T in a..b, ‖deriv (fun w => freeCoeffGenerator (truncatedScaledPotential p P η) w T) u -
          deriv (fun w => freeCoeffGenerator (fun t => 2 / Real.cosh t ^ 2) w T) u‖) ≤
          C * pulseExponent p / u := by
  obtain ⟨C, hC, hmoment⟩ := exists_weighted_abs_pulse_difference_tail_and_interval_le 1
  refine ⟨C, hC, ?_⟩
  intro p P v η hp hp₃ hη hscale hP hv hP₀ hv₀ hleast u a b hu hab
  have hp₁ : 1 < p := (by decide : 1 < 3).trans_le hp₃
  have hW := continuous_truncatedScaledPotential hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  have hZ : Continuous (fun t : ℝ => 2 / Real.cosh t ^ 2) :=
    continuous_const.div (Real.continuous_cosh.pow 2)
      (fun t => pow_ne_zero 2 (Real.cosh_pos t).ne')
  obtain ⟨_, _, hle⟩ := hmoment hp hp₃ hη hscale hP hv hP₀ hv₀ hleast
  obtain ⟨hint, hbound⟩ := intervalIntegral_norm_deriv_freeCoeffGenerator_sub_le hW hZ hu hab
  refine ⟨hint, hbound.trans (div_le_div_of_nonneg_right ?_ (zero_lt_one.trans_le hu).le)⟩
  simpa only [pow_one] using (hle a b hab).2

end NLW
