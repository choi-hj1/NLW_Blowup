module

public import NLW.Angular.InwardTiltFourier
public import NLW.Angular.OutgoingAdjust
public import NLW.Angular.Mean
public import NLW.Angular.Tilt
public import NLW.Angular.OutgoingNull
public import Mathlib.Analysis.Fourier.AddCircle

import NLW.Angular.CircleDecay
import NLW.Angular.CircleShift
import NLW.Angular.CircleReconstruction
import NLW.Angular.LineOrthogonality
import NLW.Angular.LabelDistinct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring

/-! # The mixed correction of the outgoing approximation

In the two incident angles the principal operator reduces to a mixed derivative.
The normalized incident primitives give an explicit real inverse on the pair source.
The free corrections match the potential at one and control its mean discrepancy
on the initial graph. The local rescaling gives uniform derivative bounds for the
particular correction on compact parameter sets.
-/

public section

open scoped BigOperators ContDiff Interval

namespace NLW

/-- The pair contribution to the order-one nonlinear term (q Zq). -/
@[expose] noncomputable def outgoingPairResidual (μ₁ μ₂ : ℝ) (q₁ q₂ : ℝ → ℝ)
    (a b : ℝ) : ℝ :=
  -(μ₁ * deriv q₁ a * q₂ b) - μ₂ * q₁ a * deriv q₂ b

/-- The exact diagonal and off-diagonal decomposition of the order-one term. -/
theorem outgoing_pair_residual_split (μ₁ μ₂ : ℝ) (q₁ q₂ : ℝ → ℝ) (a b : ℝ) :
    (q₁ a + q₂ b) * (-(μ₁ * deriv q₁ a) - μ₂ * deriv q₂ b) =
      -(μ₁ * q₁ a * deriv q₁ a) - μ₂ * q₂ b * deriv q₂ b +
        outgoingPairResidual μ₁ μ₂ q₁ q₂ a b := by
  unfold outgoingPairResidual
  ring

/-- The real mixed corrector obtained by integrating the negative pair residual in
both independent incident angles and dividing by the polarized principal coefficient. -/
@[expose] noncomputable def outgoingPairCorrection (κ n₁ n₂ : ℝ) (k₁ k₂ : ℝ × ℝ)
    (A₁ A₂ : ℝ × ℝ → ℝ) (y : ℝ × ℝ) (a b : ℝ) : ℝ :=
  let μ₁ := outgoingRoot n₁ (planarNormSq k₁) κ
  let μ₂ := outgoingRoot n₂ (planarNormSq k₂) κ
  let q₁ := outgoingIncidentWave n₁ k₁ A₁
  let q₂ := outgoingIncidentWave n₂ k₂ A₂
  let F₁ := outgoingIncidentPrimitive n₁ k₁ A₁
  let F₂ := outgoingIncidentPrimitive n₂ k₂ A₂
  (2 * μ₁ * μ₂ / outgoingCrossSymbol κ n₁ n₂ k₁ k₂ μ₁ μ₂) *
    (q₁ (κ, y, a) * F₂ (κ, y, b) + F₁ (κ, y, a) * q₂ (κ, y, b))

private theorem outgoing_slice_smooth {n : ℝ} {k y : ℝ × ℝ} {A : ℝ × ℝ → ℝ}
    {κ : ℝ} (hn : 0 < n) (hk : 0 < planarNormSq k) (hA : ContDiff ℝ ∞ A)
    (hp : ∀ z, (κ, y, z) ∈ outgoingPrimitiveRegion n k A) :
    ContDiff ℝ ∞ (fun z => outgoingIncidentWave n k A (κ, y, z)) ∧
      ContDiff ℝ ∞ (fun z => outgoingIncidentPrimitive n k A (κ, y, z)) := by
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    exact (contDiffAt_outgoingIncidentWave hn.ne' hA ((interior_subset (hp z)).2 z)).comp
      (f := fun u : ℝ => (κ, y, u)) z (by fun_prop)
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    exact (contDiffAt_outgoingIncidentPrimitive hn hk hA (hp z)).comp
      (f := fun u : ℝ => (κ, y, u)) z (by fun_prop)

/-- The pair corrector cancels the actual order-one mixed residual. The root equations
remove both pure second derivatives from the principal operator, leaving the mixed
derivative multiplied by the negative polarized symbol. -/
theorem outgoing_pair_correction_cancels
    {κ n₁ n₂ : ℝ} {k₁ k₂ y : ℝ × ℝ} {A₁ A₂ : ℝ × ℝ → ℝ}
    (hκ : κ ≤ 1) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hk₁ : 0 < planarNormSq k₁) (hk₂ : 0 < planarNormSq k₂)
    (hdir : n₂ • k₁ ≠ n₁ • k₂) (hA₁ : ContDiff ℝ ∞ A₁) (hA₂ : ContDiff ℝ ∞ A₂)
    (hp₁ : ∀ z, (κ, y, z) ∈ outgoingPrimitiveRegion n₁ k₁ A₁)
    (hp₂ : ∀ z, (κ, y, z) ∈ outgoingPrimitiveRegion n₂ k₂ A₂) (a b : ℝ) :
    let μ₁ := outgoingRoot n₁ (planarNormSq k₁) κ
    let μ₂ := outgoingRoot n₂ (planarNormSq k₂) κ
    let C := outgoingCrossSymbol κ n₁ n₂ k₁ k₂ μ₁ μ₂
    (-C) * deriv (fun x => deriv (fun z =>
      outgoingPairCorrection κ n₁ n₂ k₁ k₂ A₁ A₂ y x z) b) a +
      outgoingPairResidual μ₁ μ₂
        (fun z => outgoingIncidentWave n₁ k₁ A₁ (κ, y, z))
        (fun z => outgoingIncidentWave n₂ k₂ A₂ (κ, y, z)) a b = 0 := by
  intro μ₁ μ₂ C
  let q₁ := fun z => outgoingIncidentWave n₁ k₁ A₁ (κ, y, z)
  let q₂ := fun z => outgoingIncidentWave n₂ k₂ A₂ (κ, y, z)
  let F₁ := fun z => outgoingIncidentPrimitive n₁ k₁ A₁ (κ, y, z)
  let F₂ := fun z => outgoingIncidentPrimitive n₂ k₂ A₂ (κ, y, z)
  obtain ⟨hq₁, hF₁⟩ := outgoing_slice_smooth hn₁ hk₁ hA₁ hp₁
  obtain ⟨hq₂, hF₂⟩ := outgoing_slice_smooth hn₂ hk₂ hA₂ hp₂
  have hC : C ≠ 0 := (outgoing_cross_symbol_pos
    (outgoing_symbol_root_eq_zero k₁ hn₁.ne' hκ)
    (outgoing_symbol_root_eq_zero k₂ hn₂.ne' hκ)
    (outgoingIncident_root_pos hn₁ hk₁) (outgoingIncident_root_pos hn₂ hk₂) hdir).ne'
  have hleft : (-2 * μ₁) * deriv F₁ a = q₁ a :=
    mul_deriv_outgoingIncidentPrimitive hn₁ hk₁ hA₁ (hp₁ a)
  have hright : (-2 * μ₂) * deriv F₂ b = q₂ b :=
    mul_deriv_outgoingIncidentPrimitive hn₂ hk₂ hA₂ (hp₂ b)
  let c := 2 * μ₁ * μ₂ / C
  have hb (x : ℝ) : deriv (fun z => outgoingPairCorrection κ n₁ n₂ k₁ k₂ A₁ A₂ y x z) b =
      c * (q₁ x * deriv F₂ b + F₁ x * deriv q₂ b) := by
    exact ((((hF₂.differentiable (by simp) b).hasDerivAt.const_mul (q₁ x)).add
      ((hq₂.differentiable (by simp) b).hasDerivAt.const_mul (F₁ x))).const_mul c).deriv
  have ha : deriv (fun x => c * (q₁ x * deriv F₂ b + F₁ x * deriv q₂ b)) a =
      c * (deriv q₁ a * deriv F₂ b + deriv F₁ a * deriv q₂ b) := by
    exact ((((hq₁.differentiable (by simp) a).hasDerivAt.mul_const (deriv F₂ b)).add
      ((hF₁.differentiable (by simp) a).hasDerivAt.mul_const (deriv q₂ b))).const_mul c).deriv
  simp_rw [hb]
  rw [ha]
  change -C * (2 * μ₁ * μ₂ / C * (deriv q₁ a * deriv F₂ b + deriv F₁ a * deriv q₂ b)) +
    outgoingPairResidual μ₁ μ₂ q₁ q₂ a b = 0
  unfold outgoingPairResidual
  rw [← hleft, ← hright]
  field_simp
  ring

/-- The Fourier coefficient in one independent outgoing angle of period (2pi). -/
@[expose] noncomputable def outgoingAngleCoeff (f : ℝ → ℝ) (m : ℤ) : ℂ :=
  AddCircle.fourierCoeffOn (mul_pos zero_lt_two Real.pi_pos) (fun z => (f z : ℂ)) m

/-- A harmonic in one of the independent outgoing angles. -/
@[expose] noncomputable def outgoingHarmonic (m : ℤ) (a : ℝ) : ℂ :=
  Complex.exp ((m : ℂ) * (a : ℂ) * Complex.I)

private theorem norm_outgoingHarmonic (m : ℤ) (a : ℝ) : ‖outgoingHarmonic m a‖ = 1 := by
  simp [outgoingHarmonic, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem hasSum_outgoingAngleCoeff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2 * Real.pi)) (a : ℝ) :
    HasSum (fun m => outgoingAngleCoeff f m * outgoingHarmonic m a) (f a : ℂ) := by
  have hs : ContDiff ℝ ∞ (fun z => (f z : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hper : Function.Periodic (fun z => (f z : ℂ)) (2 * Real.pi) :=
    fun z => congrArg Complex.ofReal (hp z)
  have h := hasSum_fourierCoeffOn_mul_exp (mul_pos zero_lt_two Real.pi_pos) hs.continuous hper
    (summable_fourierCoeffOn (mul_pos zero_lt_two Real.pi_pos) hper hs) a
  suffices he : ∀ m : ℤ, outgoingHarmonic m a =
      Complex.exp (2 * Real.pi * Complex.I * m * a / ((2 * Real.pi : ℝ) : ℂ)) by
    simpa only [outgoingAngleCoeff, he] using h
  intro m
  unfold outgoingHarmonic
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

private theorem hasSum_outgoingAngleCoeff_mul {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfp : Function.Periodic f (2 * Real.pi)) (hgp : Function.Periodic g (2 * Real.pi))
    (a b : ℝ) :
    HasSum (fun p : ℤ × ℤ => (outgoingAngleCoeff f p.1 * outgoingAngleCoeff g p.2) *
      (outgoingHarmonic p.1 a * outgoingHarmonic p.2 b)) ((f a : ℂ) * (g b : ℂ)) := by
  have hs {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
      (hp : Function.Periodic F (2 * Real.pi)) (x : ℝ) :
      Summable (fun m => ‖outgoingAngleCoeff F m * outgoingHarmonic m x‖) := by
    simp only [norm_mul, norm_outgoingHarmonic, mul_one, outgoingAngleCoeff]
    have hc : ContDiff ℝ ∞ (fun z => (F z : ℂ)) := Complex.ofRealCLM.contDiff.comp hF
    have hcper : Function.Periodic (fun z => (F z : ℂ)) (2 * Real.pi) :=
      fun z => congrArg Complex.ofReal (hp z)
    simpa only [pow_zero, one_mul] using
      summable_one_add_abs_pow_mul_norm_fourierCoeffOn (mul_pos zero_lt_two Real.pi_pos)
        hcper hc 0
  have h := (hasSum_outgoingAngleCoeff hf hfp a).mul (hasSum_outgoingAngleCoeff hg hgp b)
    (summable_mul_of_summable_norm (hs hf hfp a) (hs hg hgp b))
  convert h using 1
  funext p
  ring

/-- The separated double Fourier coefficient of the real pair corrector. -/
@[expose] noncomputable def outgoingPairCoeff (κ n₁ n₂ : ℝ) (k₁ k₂ : ℝ × ℝ)
    (A₁ A₂ : ℝ × ℝ → ℝ) (y : ℝ × ℝ) (m n : ℤ) : ℂ :=
  let μ₁ := outgoingRoot n₁ (planarNormSq k₁) κ
  let μ₂ := outgoingRoot n₂ (planarNormSq k₂) κ
  let q₁ := fun z => outgoingIncidentWave n₁ k₁ A₁ (κ, y, z)
  let q₂ := fun z => outgoingIncidentWave n₂ k₂ A₂ (κ, y, z)
  let F₁ := fun z => outgoingIncidentPrimitive n₁ k₁ A₁ (κ, y, z)
  let F₂ := fun z => outgoingIncidentPrimitive n₂ k₂ A₂ (κ, y, z)
  (↑(2 * μ₁ * μ₂ / outgoingCrossSymbol κ n₁ n₂ k₁ k₂ μ₁ μ₂) : ℂ) *
    (outgoingAngleCoeff q₁ m * outgoingAngleCoeff F₂ n +
      outgoingAngleCoeff F₁ m * outgoingAngleCoeff q₂ n)

/-- The double exponential series of the mixed corrector converges to its real
primitive formula at every pair of angles. These angles may be evaluated at the
two outgoing phases, including their separate radial shifts. -/
theorem hasSum_outgoing_pair_correction
    {κ n₁ n₂ : ℝ} {k₁ k₂ y : ℝ × ℝ} {A₁ A₂ : ℝ × ℝ → ℝ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hk₁ : 0 < planarNormSq k₁) (hk₂ : 0 < planarNormSq k₂)
    (hA₁ : ContDiff ℝ ∞ A₁) (hA₂ : ContDiff ℝ ∞ A₂)
    (hp₁ : ∀ z, (κ, y, z) ∈ outgoingPrimitiveRegion n₁ k₁ A₁)
    (hp₂ : ∀ z, (κ, y, z) ∈ outgoingPrimitiveRegion n₂ k₂ A₂) (a b : ℝ) :
    HasSum (fun p : ℤ × ℤ => outgoingPairCoeff κ n₁ n₂ k₁ k₂ A₁ A₂ y p.1 p.2 *
      (outgoingHarmonic p.1 a * outgoingHarmonic p.2 b))
      (outgoingPairCorrection κ n₁ n₂ k₁ k₂ A₁ A₂ y a b : ℂ) := by
  obtain ⟨hq₁, hF₁⟩ := outgoing_slice_smooth hn₁ hk₁ hA₁ hp₁
  obtain ⟨hq₂, hF₂⟩ := outgoing_slice_smooth hn₂ hk₂ hA₂ hp₂
  have hqp₁ := (outgoingIncidentWave_periodic_mean ((interior_subset (hp₁ a)).2 a)).1
  have hqp₂ := (outgoingIncidentWave_periodic_mean ((interior_subset (hp₂ b)).2 b)).1
  have hFp₁ := periodic_outgoingIncidentPrimitive hn₁.ne' hA₁ (hp₁ a)
  have hFp₂ := periodic_outgoingIncidentPrimitive hn₂.ne' hA₂ (hp₂ b)
  have h₁ := hasSum_outgoingAngleCoeff_mul hq₁ hF₂ hqp₁ hFp₂ a b
  have h₂ := hasSum_outgoingAngleCoeff_mul hF₁ hq₂ hFp₁ hqp₂ a b
  have h := (h₁.add h₂).mul_left
      (↑(2 * outgoingRoot n₁ (planarNormSq k₁) κ * outgoingRoot n₂ (planarNormSq k₂) κ /
        outgoingCrossSymbol κ n₁ n₂ k₁ k₂
          (outgoingRoot n₁ (planarNormSq k₁) κ) (outgoingRoot n₂ (planarNormSq k₂) κ)) : ℂ)
  convert h using 1
  · funext p
    simp only [outgoingPairCoeff]
    ring
  · simp only [outgoingPairCorrection, Complex.ofReal_mul, Complex.ofReal_add]

/-- Real angular factors give conjugate symmetry on reversing both harmonics. -/
theorem outgoing_pair_coeff_neg (κ n₁ n₂ : ℝ) (k₁ k₂ : ℝ × ℝ)
    (A₁ A₂ : ℝ × ℝ → ℝ) (y : ℝ × ℝ) (m n : ℤ) :
    outgoingPairCoeff κ n₁ n₂ k₁ k₂ A₁ A₂ y (-m) (-n) =
      star (outgoingPairCoeff κ n₁ n₂ k₁ k₂ A₁ A₂ y m n) := by
  have h (f : ℝ → ℝ) (j : ℤ) : outgoingAngleCoeff f (-j) = star (outgoingAngleCoeff f j) :=
    fourierCoeffOn_neg_eq_conj (mul_pos zero_lt_two Real.pi_pos) (fun z _ => Complex.ofReal_im (f z)) j
  simp only [outgoingPairCoeff, h, star_mul, star_add, Complex.star_def, Complex.conj_ofReal]
  ring

private theorem outgoingAngleCoeff_wave_eq {κ n : ℝ} {k y : ℝ × ℝ} {A : ℝ × ℝ → ℝ}
    (hn : 0 < n) (hk : 0 < planarNormSq k) (hA : ContDiff ℝ ∞ A)
    (hp : ∀ z, (κ, y, z) ∈ outgoingPrimitiveRegion n k A) (m : ℤ) :
    outgoingAngleCoeff (fun z => outgoingIncidentWave n k A (κ, y, z)) m =
      (-2 * (outgoingRoot n (planarNormSq k) κ : ℂ)) * (Complex.I * (m : ℂ)) *
        outgoingAngleCoeff (fun z => outgoingIncidentPrimitive n k A (κ, y, z)) m := by
  let F := fun z => outgoingIncidentPrimitive n k A (κ, y, z)
  let μ := outgoingRoot n (planarNormSq k) κ
  have hF := (outgoing_slice_smooth hn hk hA hp).2
  have hper := periodic_outgoingIncidentPrimitive hn.ne' hA (hp 0)
  have hder (z : ℝ) : deriv (fun u => (F u : ℂ)) z = ((deriv F z : ℝ) : ℂ) :=
    ((hF.differentiable (by simp) z).hasDerivAt.ofReal_comp).deriv
  have hval : (fun z => (outgoingIncidentWave n k A (κ, y, z) : ℂ)) =
      fun z => (-2 * (μ : ℂ)) * deriv (fun u => (F u : ℂ)) z := by
    funext z
    rw [hder]
    exact_mod_cast (mul_deriv_outgoingIncidentPrimitive hn hk hA (hp z)).symm
  have hperC : Function.Periodic (fun z => (F z : ℂ)) (2 * Real.pi) :=
    fun z => congrArg Complex.ofReal (hper z)
  have hFC : ContDiff ℝ 1 (fun z => (F z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hF.of_le (by simp))
  unfold outgoingAngleCoeff
  rw [hval, AddCircle.fourierCoeffOn_const_mul, fourierCoeffOn_deriv_two_pi hperC hFC]
  ring

/-- The actual pair correction is Fourier division of the negative order-one
source, with the symbol evaluated on the sum of the two signed incident harmonics. -/
theorem outgoing_pair_coeff_mul_symbol
    {κ n₁ n₂ : ℝ} {k₁ k₂ y : ℝ × ℝ} {A₁ A₂ : ℝ × ℝ → ℝ}
    (hκ : κ ≤ 1) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hk₁ : 0 < planarNormSq k₁) (hk₂ : 0 < planarNormSq k₂)
    (hdir : n₂ • k₁ ≠ n₁ • k₂) (hA₁ : ContDiff ℝ ∞ A₁) (hA₂ : ContDiff ℝ ∞ A₂)
    (hp₁ : ∀ z, (κ, y, z) ∈ outgoingPrimitiveRegion n₁ k₁ A₁)
    (hp₂ : ∀ z, (κ, y, z) ∈ outgoingPrimitiveRegion n₂ k₂ A₂) (m n : ℤ) :
    let μ₁ := outgoingRoot n₁ (planarNormSq k₁) κ
    let μ₂ := outgoingRoot n₂ (planarNormSq k₂) κ
    let σ := outgoingSymbol κ ((m : ℝ) * n₁ + (n : ℝ) * n₂)
      ((m : ℝ) • k₁ + (n : ℝ) • k₂) ((m : ℝ) * μ₁ + (n : ℝ) * μ₂)
    (σ : ℂ) * outgoingPairCoeff κ n₁ n₂ k₁ k₂ A₁ A₂ y m n =
      ((μ₁ : ℂ) * Complex.I * (m : ℂ) + (μ₂ : ℂ) * Complex.I * (n : ℂ)) *
        outgoingAngleCoeff (fun z => outgoingIncidentWave n₁ k₁ A₁ (κ, y, z)) m *
        outgoingAngleCoeff (fun z => outgoingIncidentWave n₂ k₂ A₂ (κ, y, z)) n := by
  intro μ₁ μ₂ σ
  let C := outgoingCrossSymbol κ n₁ n₂ k₁ k₂ μ₁ μ₂
  have h₁ := outgoing_symbol_root_eq_zero k₁ hn₁.ne' hκ
  have h₂ := outgoing_symbol_root_eq_zero k₂ hn₂.ne' hκ
  have hC : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (outgoing_cross_symbol_pos h₁ h₂
      (outgoingIncident_root_pos hn₁ hk₁) (outgoingIncident_root_pos hn₂ hk₂) hdir).ne'
  have hσ : σ = (m : ℝ) * (n : ℝ) * C :=
    outgoing_symbol_combo_eq_mul_cross h₁ h₂ m n
  rw [hσ, outgoingPairCoeff]
  dsimp only
  rw [outgoingAngleCoeff_wave_eq hn₁ hk₁ hA₁ hp₁, outgoingAngleCoeff_wave_eq hn₂ hk₂ hA₂ hp₂]
  let F₁ := outgoingAngleCoeff (fun z => outgoingIncidentPrimitive n₁ k₁ A₁ (κ, y, z)) m
  let F₂ := outgoingAngleCoeff (fun z => outgoingIncidentPrimitive n₂ k₂ A₂ (κ, y, z)) n
  change (↑((m : ℝ) * (n : ℝ) * C) : ℂ) * ((↑(2 * μ₁ * μ₂ / C) : ℂ) *
      ((-2 * (μ₁ : ℂ)) * (Complex.I * (m : ℂ)) * F₁ * F₂ +
        F₁ * ((-2 * (μ₂ : ℂ)) * (Complex.I * (n : ℂ)) * F₂))) =
    ((μ₁ : ℂ) * Complex.I * (m : ℂ) + (μ₂ : ℂ) * Complex.I * (n : ℂ)) *
      ((-2 * (μ₁ : ℂ)) * (Complex.I * (m : ℂ)) * F₁) *
      ((-2 * (μ₂ : ℂ)) * (Complex.I * (n : ℂ)) * F₂)
  have hscalar : (↑((m : ℝ) * (n : ℝ) * C) : ℂ) * (↑(2 * μ₁ * μ₂ / C) : ℂ) =
      (m : ℂ) * (n : ℂ) * (2 * (μ₁ : ℂ) * (μ₂ : ℂ)) := by
    push_cast
    field_simp
  rw [← mul_assoc, hscalar]
  linear_combination
    -4 * (μ₁ : ℂ) * (μ₂ : ℂ) * (m : ℂ) * (n : ℂ) * F₁ * F₂ *
      ((μ₁ : ℂ) * Complex.I * (m : ℂ) + (μ₂ : ℂ) * Complex.I * (n : ℂ)) * Complex.I_sq

private theorem outgoingAngleCoeff_zero_of_integral {f : ℝ → ℝ}
    (h : (∫ z in (0 : ℝ)..2 * Real.pi, f z) = 0) :
    outgoingAngleCoeff f 0 = 0 := by
  unfold outgoingAngleCoeff
  rw [fourierCoeffOn_zero_eq_zero_iff, intervalIntegral.integral_ofReal, h, Complex.ofReal_zero]

/-- The mixed correction uses a nonzero harmonic in each incident angle. -/
theorem outgoing_pair_coeff_axes_zero
    {κ n₁ n₂ : ℝ} {k₁ k₂ y : ℝ × ℝ} {A₁ A₂ : ℝ × ℝ → ℝ}
    (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
    (hA₁ : ContDiff ℝ ∞ A₁) (hA₂ : ContDiff ℝ ∞ A₂)
    (hp₁ : (κ, y, (0 : ℝ)) ∈ outgoingPrimitiveRegion n₁ k₁ A₁)
    (hp₂ : (κ, y, (0 : ℝ)) ∈ outgoingPrimitiveRegion n₂ k₂ A₂) (m n : ℤ) :
    outgoingPairCoeff κ n₁ n₂ k₁ k₂ A₁ A₂ y 0 n = 0 ∧
      outgoingPairCoeff κ n₁ n₂ k₁ k₂ A₁ A₂ y m 0 = 0 := by
  have hq₁ := outgoingAngleCoeff_zero_of_integral
    (outgoingIncidentWave_periodic_mean ((interior_subset hp₁).2 0)).2
  have hq₂ := outgoingAngleCoeff_zero_of_integral
    (outgoingIncidentWave_periodic_mean ((interior_subset hp₂).2 0)).2
  have hF₁ := outgoingAngleCoeff_zero_of_integral
    (integral_outgoingIncidentPrimitive_eq_zero hn₁ hA₁ hp₁)
  have hF₂ := outgoingAngleCoeff_zero_of_integral
    (integral_outgoingIncidentPrimitive_eq_zero hn₂ hA₂ hp₂)
  simp only [outgoingPairCoeff, hq₁, hq₂, hF₁, hF₂, zero_mul, mul_zero, add_zero, and_self]

/-- A potential matched at one differs from the layer potential on the initial
graph by order four. The needed order-two velocity bound on the short segment
follows from the endpoint velocity and slope matches and the order-minus-one
second radial derivative bound. -/
theorem abs_outgoing_layer_potential_gap_le
    {ε B layer H J S T U : ℝ} {f : ℝ → ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hB : B ≤ 1) (hdist : 1 - B ≤ H * ε ^ 2)
    (hJ : 0 ≤ J) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (htrace : f 1 = 0) (hf : ∀ κ ∈ Set.Icc B 1, DifferentiableAt ℝ f κ)
    (hv : ∀ κ ∈ Set.Icc B 1, DifferentiableAt ℝ (fun u => 2 * deriv f u) κ)
    (hjump : |2 * deriv f 1| ≤ J * ε ^ 2)
    (hslope : |deriv (fun u => 2 * deriv f u) 1| ≤ S)
    (hv₂ : ∀ κ ∈ Set.Icc B 1, DifferentiableAt ℝ (deriv (fun u => 2 * deriv f u)) κ)
    (hcurv : ∀ κ ∈ Set.Icc B 1, |deriv (deriv (fun u => 2 * deriv f u)) κ| ≤ T / ε)
    (hlayer : |layer| ≤ U * ε ^ 4) :
    |f B + layer| ≤ (H * (J + H * (S + H * T)) / 2 + U) * ε ^ 4 := by
  let v := fun u => 2 * deriv f u
  have hH : 0 ≤ H := nonneg_of_mul_nonneg_left
    ((sub_nonneg.mpr hB).trans hdist) (by positivity : 0 < ε ^ 2)
  have hright : (1 : ℝ) ∈ Set.Icc B 1 := Set.right_mem_Icc.mpr hB
  have hdistκ (κ : ℝ) (hκ : κ ∈ Set.Icc B 1) : ‖κ - 1‖ ≤ H * ε ^ 2 := by
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hκ.2)]
    exact (sub_le_sub_left hκ.1 1).trans hdist
  have hslope' (κ : ℝ) (hκ : κ ∈ Set.Icc B 1) : ‖deriv v κ‖ ≤ S + H * T := by
    have hmv := (convex_Icc B 1).norm_image_sub_le_of_norm_deriv_le
      (f := deriv v) (C := T / ε) hv₂ (fun t ht => by
        simpa only [Real.norm_eq_abs] using hcurv t ht) hright hκ
    calc
      ‖deriv v κ‖ ≤ ‖deriv v κ - deriv v 1‖ + ‖deriv v 1‖ := by
        simpa only [sub_add_cancel] using norm_add_le (deriv v κ - deriv v 1) (deriv v 1)
      _ ≤ T / ε * (H * ε ^ 2) + S := add_le_add
        (hmv.trans (mul_le_mul_of_nonneg_left (hdistκ κ hκ) (div_nonneg hT hε.le)))
        (by simpa only [Real.norm_eq_abs] using hslope)
      _ ≤ S + H * T := by
        have hh : T / ε * (H * ε ^ 2) = H * T * ε := by field_simp
        rw [hh, add_comm S]
        exact add_le_add_left (mul_le_of_le_one_right (mul_nonneg hH hT) hε₁) S
  have hv' (κ : ℝ) (hκ : κ ∈ Set.Icc B 1) : |v κ| ≤ (J + H * (S + H * T)) * ε ^ 2 := by
    have hmv := (convex_Icc B 1).norm_image_sub_le_of_norm_deriv_le hv hslope' hright hκ
    simp only [Real.norm_eq_abs] at hmv
    calc
      |v κ| ≤ |v κ - v 1| + |v 1| := by
        simpa only [sub_add_cancel] using abs_add_le (v κ - v 1) (v 1)
      _ ≤ (S + H * T) * (H * ε ^ 2) + J * ε ^ 2 := add_le_add
        (hmv.trans (mul_le_mul_of_nonneg_left (by
          simpa only [Real.norm_eq_abs] using hdistκ κ hκ) (by positivity))) hjump
      _ = _ := by ring
  have hgap := abs_outgoing_potential_gap_le hB htrace hf hv'
  calc
    _ ≤ |f B| + |layer| := abs_add_le _ _
    _ ≤ ((J + H * (S + H * T)) * ε ^ 2 / 2) * (H * ε ^ 2) + U * ε ^ 4 :=
      add_le_add (hgap.trans (mul_le_mul_of_nonneg_left hdist (by positivity))) hlayer
    _ = _ := by ring

/-- Normalized angular averaging preserves a uniform absolute bound. -/
theorem abs_angularMean_le_of_uniform_bound_outgoing {F : ℝ × ℝ → ℝ} {M : ℝ}
    (hF : ∀ θ, |F θ| ≤ M) : |angularMean F| ≤ M := by
  let P := 2 * Real.pi
  have hP : 0 < P := mul_pos zero_lt_two Real.pi_pos
  have h₁ (x : ℝ) : ‖∫ y in (0 : ℝ)..P, F (x, y)‖ ≤ M * P := by
    simpa only [sub_zero, abs_of_pos hP] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun y : ℝ => F (x, y)) (a := 0) (b := P) (fun y _ => by
          simpa only [Real.norm_eq_abs] using hF (x, y)))
  have h₂ : ‖∫ x in (0 : ℝ)..P, ∫ y in (0 : ℝ)..P, F (x, y)‖ ≤ M * P * P := by
    simpa only [sub_zero, abs_of_pos hP] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun x : ℝ => ∫ y in (0 : ℝ)..P, F (x, y)) (a := 0) (b := P)
        (fun x _ => h₁ x))
  unfold angularMean
  change |(∫ x in (0 : ℝ)..P, ∫ y in (0 : ℝ)..P, F (x, y)) / P ^ 2| ≤ M
  rw [abs_div, abs_of_pos (pow_pos hP _)]
  apply (div_le_iff₀ (pow_pos hP _)).2
  simpa only [Real.norm_eq_abs, pow_two, mul_assoc] using h₂

/-- Transport of the nonconstant order-four adjustment to the initial graph
changes the discrepancy from its original mean by order five in supremum. -/
theorem abs_outgoing_adjusted_potential_sub_mean_le
    (P Λ : ℕ) {ε H : ℝ} {B D : ℝ × ℝ → ℝ}
    (hε : 0 < ε) (hB : ∀ θ, B θ ≤ 1) (hdist : ∀ θ, 1 - B θ ≤ H * ε ^ 2)
    {c : OutgoingLabel → ℂ} (hc : Summable (fun m => ‖c m‖))
    {M : OutgoingLabel → ℝ} (hM : Summable M)
    (hb : ∀ m, |outgoingTraceRoot P Λ m 1| * ‖c m‖ ≤ M m)
    (htrace : ∀ θ, D θ - angularMean D =
      ((ε : ℂ) ^ 4 * outgoingTraceSeries P Λ ε 1 θ c).re) (θ : ℝ × ℝ) :
    |D θ - ((ε : ℂ) ^ 4 * outgoingTraceSeries P Λ ε (B θ) θ c).re - angularMean D| ≤
      H * (∑' m, M m) * ε ^ 5 := by
  rw [sub_right_comm, htrace, ← Complex.sub_re, ← mul_sub]
  exact (Complex.abs_re_le_norm _).trans
    (outgoing_potential_adjustment_on_graph P Λ hε (hB θ) (hdist θ) θ hc hM hb).1

/-- The mean potential mismatch after the second adjustment is bounded by the
order-four size of the unadjusted defect and the order-five trace transport error. -/
theorem abs_angularMean_outgoing_adjusted_potential_le
    (P Λ : ℕ) {ε H U : ℝ} {B D : ℝ × ℝ → ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hB : ∀ θ, B θ ≤ 1)
    (hdist : ∀ θ, 1 - B θ ≤ H * ε ^ 2) (hD : ∀ θ, |D θ| ≤ U * ε ^ 4)
    {c : OutgoingLabel → ℂ} (hc : Summable (fun m => ‖c m‖))
    {M : OutgoingLabel → ℝ} (hM : Summable M)
    (hb : ∀ m, |outgoingTraceRoot P Λ m 1| * ‖c m‖ ≤ M m)
    (htrace : ∀ θ, D θ - angularMean D =
      ((ε : ℂ) ^ 4 * outgoingTraceSeries P Λ ε 1 θ c).re) :
    |angularMean (fun θ => D θ -
      ((ε : ℂ) ^ 4 * outgoingTraceSeries P Λ ε (B θ) θ c).re)| ≤
      (U + H * (∑' m, M m)) * ε ^ 4 := by
  have hH : 0 ≤ H := nonneg_of_mul_nonneg_left
    ((sub_nonneg.mpr (hB (0, 0))).trans (hdist (0, 0))) (by positivity : 0 < ε ^ 2)
  have hsum : 0 ≤ ∑' m, M m := tsum_nonneg fun m =>
    (mul_nonneg (abs_nonneg _) (norm_nonneg _)).trans (hb m)
  have hmean := abs_angularMean_le_of_uniform_bound_outgoing hD
  apply abs_angularMean_le_of_uniform_bound_outgoing
  intro θ
  have h := abs_outgoing_adjusted_potential_sub_mean_le P Λ hε hB hdist hc hM hb htrace θ
  let v := D θ - ((ε : ℂ) ^ 4 * outgoingTraceSeries P Λ ε (B θ) θ c).re
  calc
    |v| ≤ |v - angularMean D| + |angularMean D| := by
      simpa only [sub_add_cancel] using abs_add_le (v - angularMean D) (angularMean D)
    _ ≤ H * (∑' m, M m) * ε ^ 5 + U * ε ^ 4 := add_le_add h hmean
    _ ≤ (U + H * (∑' m, M m)) * ε ^ 4 := by
      rw [pow_succ ε 4, ← mul_assoc, add_mul, add_comm (U * ε ^ 4)]
      exact add_le_add_left (mul_le_of_le_one_right (by positivity) hε₁) _

/-- The order-one nonlinearity of a finite incident sum separates into its
single-wave terms and a symmetric off-diagonal sum. -/
theorem outgoing_sum_residual_split {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (μ : ι → ℝ) (q : ι → ℝ → ℝ) (a : ι → ℝ) :
    (∑ i ∈ s, q i (a i)) * (∑ i ∈ s, -(μ i * deriv (q i) (a i))) =
      (∑ i ∈ s, -(μ i * q i (a i) * deriv (q i) (a i))) +
        (∑ p ∈ s.offDiag, outgoingPairResidual (μ p.1) (μ p.2) (q p.1) (q p.2)
          (a p.1) (a p.2)) / 2 := by
  let f := fun i => q i (a i)
  let g := fun i => -(μ i * deriv (q i) (a i))
  have hdiag :
      (∑ i ∈ s, f i) * (∑ i ∈ s, g i) =
        (∑ i ∈ s, f i * g i) + ∑ p ∈ s.offDiag, f p.1 * g p.2 := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_product (f := fun p => f p.1 * g p.2), ← Finset.diag_union_offDiag,
      Finset.sum_union (Finset.disjoint_diag_offDiag _), Finset.sum_diag]
  have hswap :
      (∑ p ∈ s.offDiag, f p.2 * g p.1) = ∑ p ∈ s.offDiag, f p.1 * g p.2 := by
    apply Finset.sum_bij (fun p _ => p.swap)
    · intro p hp
      obtain ⟨h₁, h₂, hne⟩ := Finset.mem_offDiag.mp hp
      exact Finset.mem_offDiag.mpr ⟨h₂, h₁, hne.symm⟩
    · intro p _ p' _ h
      exact Prod.swap_injective h
    · intro p hp
      obtain ⟨h₁, h₂, hne⟩ := Finset.mem_offDiag.mp hp
      exact ⟨p.swap, Finset.mem_offDiag.mpr ⟨h₂, h₁, hne.symm⟩, Prod.swap_swap p⟩
    · intro p _
      rfl
  change (∑ i ∈ s, f i) * (∑ i ∈ s, g i) = _
  rw [hdiag]
  have hp (p : ι × ι) :
      outgoingPairResidual (μ p.1) (μ p.2) (q p.1) (q p.2) (a p.1) (a p.2) =
        f p.2 * g p.1 + f p.1 * g p.2 := by
    unfold outgoingPairResidual f g
    ring
  simp_rw [hp, Finset.sum_add_distrib]
  rw [hswap]
  have hself : (∑ i ∈ s, f i * g i) = ∑ i ∈ s, -(μ i * q i (a i) * deriv (q i) (a i)) := by
    apply Finset.sum_congr rfl
    intro i _
    unfold f g
    ring
  rw [hself]
  ring

/-- Exact residual expansion for normalized outgoing jets. The two velocity
jets are split into a principal term and a normalized remainder. The angular
jets represent the two scaled linear terms in the flat equation. -/
theorem outgoing_flat_residual_expansion
    {ε : ℝ} (hε : ε ≠ 0) (κ ℓ q u z v d₀ d₁ a₀ a₁ a₂ : ℝ)
    (hR : 1 + ε * q + ε ^ 2 * u ≠ 0) :
    flatGraphResidual ε κ (1 + ε * q + ε ^ 2 * u) (z + ε * v) (ε ^ 2 * ℓ)
        (ε * (d₀ + ε * d₁)) (2 * ε ^ 2 * (a₀ + ε * a₁ + ε ^ 2 * a₂)) =
      (d₀ + (κ - 1) * z + a₀) + ε * (d₁ + (κ - 1) * v + q * z + a₁) +
        ε ^ 2 * (2 * ℓ + a₂ + q * v +
          (u - q * (q + ε * u)) * (z + ε * v) / (1 + ε * q + ε ^ 2 * u)) := by
  have hcoef :
      κ - 1 / (1 + ε * q + ε ^ 2 * u) =
        (κ - 1) + ε * q + ε ^ 2 * ((u - q * (q + ε * u)) / (1 + ε * q + ε ^ 2 * u)) := by
    field_simp
    ring
  unfold flatGraphResidual
  rw [hcoef]
  field_simp
  ring

/-- The real pair correction is jointly smooth in radius, the slow spatial
coordinates, and both independent incident angles. -/
theorem contDiffAt_outgoing_pair_correction
    {κ n₁ n₂ a b : ℝ} {k₁ k₂ y : ℝ × ℝ} {A₁ A₂ : ℝ × ℝ → ℝ}
    (hκ : κ ≤ 1) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hk₁ : 0 < planarNormSq k₁) (hk₂ : 0 < planarNormSq k₂)
    (hdir : n₂ • k₁ ≠ n₁ • k₂) (hA₁ : ContDiff ℝ ∞ A₁) (hA₂ : ContDiff ℝ ∞ A₂)
    (hp₁ : (κ, y, a) ∈ outgoingPrimitiveRegion n₁ k₁ A₁)
    (hp₂ : (κ, y, b) ∈ outgoingPrimitiveRegion n₂ k₂ A₂) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) × ℝ × ℝ =>
      outgoingPairCorrection p.1 n₁ n₂ k₁ k₂ A₁ A₂ p.2.1 p.2.2.1 p.2.2.2) (κ, y, a, b) := by
  let p : ℝ × (ℝ × ℝ) × ℝ × ℝ := (κ, y, a, b)
  let π₁ := fun w : ℝ × (ℝ × ℝ) × ℝ × ℝ => (w.1, w.2.1, w.2.2.1)
  let π₂ := fun w : ℝ × (ℝ × ℝ) × ℝ × ℝ => (w.1, w.2.1, w.2.2.2)
  have hπ₁ : ContDiffAt ℝ ∞ π₁ p := by unfold π₁; fun_prop
  have hπ₂ : ContDiffAt ℝ ∞ π₂ p := by unfold π₂; fun_prop
  have hp₁' := interior_subset hp₁
  have hp₂' := interior_subset hp₂
  have hq₁ := (contDiffAt_outgoingIncidentWave hn₁.ne' hA₁ (hp₁'.2 a)).comp p hπ₁
  have hq₂ := (contDiffAt_outgoingIncidentWave hn₂.ne' hA₂ (hp₂'.2 b)).comp p hπ₂
  have hF₁ := (contDiffAt_outgoingIncidentPrimitive hn₁ hk₁ hA₁ hp₁).comp p hπ₁
  have hF₂ := (contDiffAt_outgoingIncidentPrimitive hn₂ hk₂ hA₂ hp₂).comp p hπ₂
  have hμ₁ : ContDiffAt ℝ ∞ (outgoingRoot n₁ (planarNormSq k₁)) κ :=
    contDiffAt_outgoing_root hn₁.ne' hp₁'.1
  have hμ₂ : ContDiffAt ℝ ∞ (outgoingRoot n₂ (planarNormSq k₂)) κ :=
    contDiffAt_outgoing_root hn₂.ne' hp₂'.1
  have hC : ContDiffAt ℝ ∞ (fun t => outgoingCrossSymbol t n₁ n₂ k₁ k₂
      (outgoingRoot n₁ (planarNormSq k₁) t) (outgoingRoot n₂ (planarNormSq k₂) t)) κ := by
    unfold outgoingCrossSymbol
    fun_prop
  have hC₀ := (outgoing_cross_symbol_pos
    (outgoing_symbol_root_eq_zero k₁ hn₁.ne' hκ)
    (outgoing_symbol_root_eq_zero k₂ hn₂.ne' hκ)
    (outgoingIncident_root_pos hn₁ hk₁ (t := κ))
    (outgoingIncident_root_pos hn₂ hk₂ (t := κ)) hdir).ne'
  have hfactor := ((contDiffAt_const (c := (2 : ℝ)).mul hμ₁).mul hμ₂).div hC hC₀
  exact (hfactor.comp p contDiff_fst.contDiffAt).mul ((hq₁.mul hF₂).add (hF₁.mul hq₂))

/-- The linear contribution of one incident profile at order one in the flat
residual. Angular and slow radial differentiation here hold the other variables
fixed. -/
@[expose] noncomputable def outgoingIncidentOrderOneLinear
    (κ n : ℝ) (k : ℝ × ℝ) (A : ℝ × ℝ → ℝ) (y : ℝ × ℝ) (a : ℝ) : ℝ :=
  let μ := outgoingRoot n (planarNormSq k) κ
  let q := outgoingIncidentWave n k A
  let r := fun z => 2 * deriv (fun t => outgoingIncidentPrimitive n k A (t, y, z)) κ
  (n - (κ - 1) * μ) * deriv r a + (κ - 1) * deriv (fun t => q (t, y, a)) κ -
    fderiv ℝ q (κ, y, a) (0, k, 0) / (2 * μ)

/-- For the actual Burgers waves the entire order-one source before the particular
correction is the sum of the mixed pair sources. -/
theorem outgoing_order_one_residual_eq_sum_pairs {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {κ : ℝ} {y : ℝ × ℝ} (n : ι → ℝ) (k : ι → ℝ × ℝ)
    (A : ι → ℝ × ℝ → ℝ) (a : ι → ℝ)
    (hn : ∀ i ∈ s, 0 < n i) (hk : ∀ i ∈ s, 0 < planarNormSq (k i))
    (hA : ∀ i ∈ s, ContDiff ℝ ∞ (A i))
    (hp : ∀ i ∈ s, (κ, y, a i) ∈ outgoingPrimitiveRegion (n i) (k i) (A i)) :
    let μ := fun i => outgoingRoot (n i) (planarNormSq (k i)) κ
    let q := fun i z => outgoingIncidentWave (n i) (k i) (A i) (κ, y, z)
    (∑ i ∈ s, outgoingIncidentOrderOneLinear κ (n i) (k i) (A i) y (a i)) +
      (∑ i ∈ s, q i (a i)) * (∑ i ∈ s, -(μ i * deriv (q i) (a i))) =
      (∑ p ∈ s.offDiag, outgoingPairResidual (μ p.1) (μ p.2) (q p.1) (q p.2)
        (a p.1) (a p.2)) / 2 := by
  intro μ q
  rw [outgoing_sum_residual_split s μ q a, ← add_assoc, ← Finset.sum_add_distrib]
  have hzero :
      (∑ i ∈ s, (outgoingIncidentOrderOneLinear κ (n i) (k i) (A i) y (a i) +
        -(μ i * q i (a i) * deriv (q i) (a i)))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simpa only [outgoingIncidentOrderOneLinear, μ, q, ← sub_eq_add_neg] using
      outgoingIncidentPrimitive_residual_eq_zero (hn i hi) (hk i hi) (hA i hi) (hp i hi)
  rw [hzero, zero_add]

/-- The particular order-three potential which cancels the products of two waves in the proof of
Lemma 4.5, evaluated at the outgoing phases. Each unordered pair contributes once. -/
@[expose] noncomputable def outgoingMixedPotential (N Λ : ℕ) (lam : ℝ × ℝ → ℝ)
    (ε κ : ℝ) (y θ : ℝ × ℝ) : ℝ := by
  classical
  exact (∑ p ∈ (Finset.univ : Finset (AngularIndex N)).offDiag,
    outgoingPairCorrection κ (angularTemporal N p.1) (angularTemporal N p.2)
      (angularWaveVector N Λ p.1) (angularWaveVector N Λ p.2)
      (incidentAmplitude N Λ lam) (incidentAmplitude N Λ lam) y
      (outgoingAngularPhase N Λ ε p.1 κ θ) (outgoingAngularPhase N Λ ε p.2 κ θ)) / 2

/-- Distinct incident directions give no constant angular mode among the
supported pair coefficients. -/
theorem outgoing_pair_coeff_zero_at_zero_label
    {κ n₁ n₂ : ℝ} {k₁ k₂ y : ℝ × ℝ} {A₁ A₂ : ℝ × ℝ → ℝ}
    {u v : ℤ × ℤ} (hdet : angularLabelDet u v ≠ 0)
    (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
    (hA₁ : ContDiff ℝ ∞ A₁) (hA₂ : ContDiff ℝ ∞ A₂)
    (hp₁ : (κ, y, (0 : ℝ)) ∈ outgoingPrimitiveRegion n₁ k₁ A₁)
    (hp₂ : (κ, y, (0 : ℝ)) ∈ outgoingPrimitiveRegion n₂ k₂ A₂) {m n : ℤ}
    (hlabel : m • u + n • v = 0) :
    outgoingPairCoeff κ n₁ n₂ k₁ k₂ A₁ A₂ y m n = 0 := by
  obtain ⟨rfl, rfl⟩ :=
    eq_zero_and_eq_zero_of_zsmul_add_eq_zero_of_angular_label_det_ne_zero hdet hlabel
  exact (outgoing_pair_coeff_axes_zero hn₁ hn₂ hA₁ hA₂ hp₁ hp₂ 0 0).1

/-- The principal symbol of the outgoing operator contracts a symmetric two-angle
second derivative to its mixed entry on two incident null triples. -/
theorem outgoing_pair_principal_on_null
    {κ n₁ n₂ μ₁ μ₂ : ℝ} {k₁ k₂ : ℝ × ℝ}
    (h₁ : outgoingSymbol κ n₁ k₁ μ₁ = 0)
    (h₂ : outgoingSymbol κ n₂ k₂ μ₂ = 0) (d₁₁ d₁₂ d₂₂ : ℝ) :
    -2 * (n₁ * μ₁ * d₁₁ + (n₁ * μ₂ + n₂ * μ₁) * d₁₂ + n₂ * μ₂ * d₂₂) +
      2 * (κ - 1) * (μ₁ ^ 2 * d₁₁ + 2 * μ₁ * μ₂ * d₁₂ + μ₂ ^ 2 * d₂₂) +
      (planarNormSq k₁ * d₁₁ + 2 * planarDot k₁ k₂ * d₁₂ +
        planarNormSq k₂ * d₂₂) / 2 =
    -outgoingCrossSymbol κ n₁ n₂ k₁ k₂ μ₁ μ₂ * d₁₂ := by
  unfold outgoingCrossSymbol
  unfold outgoingSymbol at h₁ h₂
  linear_combination -d₁₁ * h₁ - d₂₂ * h₂

/-- The outgoing waves of the paper and the particular order-three potential cancel the complete
order-one coefficient at their evaluated outgoing angles, as in the proof of Lemma 4.5. -/
theorem outgoing_angular_order_one_cancelled {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hlam : ContDiff ℝ ∞ lam)
    (hrange : ∀ x, lam x ∈ Set.Icc (0 : ℝ) 1)
    {κ : ℝ} (hκ : κ ≤ 1) (ε : ℝ) (y θ : ℝ × ℝ) :
    let n := angularTemporal N
    let k := angularWaveVector N Λ
    let A := incidentAmplitude N Λ lam
    let a := fun i => outgoingAngularPhase N Λ ε i κ θ
    let μ := fun i => outgoingRoot (n i) (planarNormSq (k i)) κ
    let q := fun i z => outgoingIncidentWave (n i) (k i) A (κ, y, z)
    (∑ i : AngularIndex N, outgoingIncidentOrderOneLinear κ (n i) (k i) A y (a i)) +
      (∑ i : AngularIndex N, q i (a i)) * (∑ i : AngularIndex N, -(μ i * deriv (q i) (a i))) +
      (∑ p ∈ (Finset.univ : Finset (AngularIndex N)).offDiag,
        (-outgoingCrossSymbol κ (n p.1) (n p.2) (k p.1) (k p.2) (μ p.1) (μ p.2)) *
          deriv (fun x => deriv (fun z =>
            outgoingPairCorrection κ (n p.1) (n p.2) (k p.1) (k p.2) A A y x z) (a p.2))
            (a p.1)) / 2 = 0 := by
  intro n k A a μ q
  have hN₀ : 0 < N := (by decide : 0 < (2457600 : ℕ)).trans_le hN
  have hΛ₀ : 0 < Λ := (by decide : 0 < (4 : ℕ)).trans_le hΛ
  have hΛR : (0 : ℝ) < Λ := Nat.cast_pos.mpr hΛ₀
  have hn (i : AngularIndex N) : 0 < n i :=
    zero_lt_one.trans_le (angular_temporal_bounds hN₀ i).1
  have hk (i : AngularIndex N) : 0 < planarNormSq (k i) := by
    have hrad := (div_pos (pow_pos hΛR 2) (by norm_num : (0 : ℝ) < 32)).trans_le
      (angular_radial_bounds hN₀ (Λ : ℝ) i).1
    exact (div_pos_iff_of_pos_right (mul_pos (by norm_num) (hn i))).mp hrad
  have hA : ContDiff ℝ ∞ A := (contDiff_const.mul hlam).div_const _
  have hp (i : AngularIndex N) (z : ℝ) :
      (κ, y, z) ∈ outgoingPrimitiveRegion (n i) (k i) A :=
    mem_outgoingPrimitiveRegion_of_angular hN hΛR hrange i hκ
  have hdir {i j : AngularIndex N} (hij : i ≠ j) : n j • k i ≠ n i • k j := by
    let L := incidentLabels hN₀ hΛ
    simpa only [IncidentLabels.outgoingTemporal, IncidentLabels.outgoingWaveVector,
      L.temporal_eq, L.wave_vector_eq] using L.outgoing_directions_nonproportional hN₀ hΛ₀ hij
  rw [outgoing_order_one_residual_eq_sum_pairs Finset.univ n k (fun _ => A) a
    (fun i _ => hn i) (fun i _ => hk i) (fun _ _ => hA) (fun i _ => hp i (a i))]
  rw [← add_div, ← Finset.sum_add_distrib]
  have hzero :
      (∑ p ∈ (Finset.univ : Finset (AngularIndex N)).offDiag,
        (outgoingPairResidual (μ p.1) (μ p.2) (q p.1) (q p.2) (a p.1) (a p.2) +
        (-outgoingCrossSymbol κ (n p.1) (n p.2) (k p.1) (k p.2) (μ p.1) (μ p.2)) *
          deriv (fun x => deriv (fun z =>
            outgoingPairCorrection κ (n p.1) (n p.2) (k p.1) (k p.2) A A y x z) (a p.2))
            (a p.1))) = 0 := by
    apply Finset.sum_eq_zero
    intro p hmem
    rw [add_comm]
    exact outgoing_pair_correction_cancels hκ (hn p.1) (hn p.2) (hk p.1) (hk p.2)
      (hdir (Finset.mem_offDiag.mp hmem).2.2) hA hA (hp p.1) (hp p.2) (a p.1) (a p.2)
  rw [hzero, zero_div]

/-- The real particular correction has zero mean on the common angular torus.
Both phases can have arbitrary offsets at the given radius and slow point. -/
theorem angularMean_outgoing_pair_correction_eq_zero
    {κ n₁ n₂ : ℝ} {k₁ k₂ y : ℝ × ℝ} {A₁ A₂ : ℝ × ℝ → ℝ}
    {u v : ℤ × ℤ} (hdet : angularLabelDet u v ≠ 0)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hk₁ : 0 < planarNormSq k₁) (hk₂ : 0 < planarNormSq k₂)
    (hA₁ : ContDiff ℝ ∞ A₁) (hA₂ : ContDiff ℝ ∞ A₂)
    (hp₁ : ∀ z, (κ, y, z) ∈ outgoingPrimitiveRegion n₁ k₁ A₁)
    (hp₂ : ∀ z, (κ, y, z) ∈ outgoingPrimitiveRegion n₂ k₂ A₂) (φ ψ : ℝ) :
    angularMean (fun θ => outgoingPairCorrection κ n₁ n₂ k₁ k₂ A₁ A₂ y
      (angularPhase u φ θ) (angularPhase v ψ θ)) = 0 := by
  obtain ⟨hq₁, hF₁⟩ := outgoing_slice_smooth hn₁ hk₁ hA₁ hp₁
  obtain ⟨hq₂, hF₂⟩ := outgoing_slice_smooth hn₂ hk₂ hA₂ hp₂
  obtain ⟨hqp₁, hqm₁⟩ := outgoingIncidentWave_periodic_mean ((interior_subset (hp₁ 0)).2 0)
  obtain ⟨hqp₂, hqm₂⟩ := outgoingIncidentWave_periodic_mean ((interior_subset (hp₂ 0)).2 0)
  have hFp₁ := periodic_outgoingIncidentPrimitive hn₁.ne' hA₁ (hp₁ 0)
  have hFp₂ := periodic_outgoingIncidentPrimitive hn₂.ne' hA₂ (hp₂ 0)
  have hFm₁ := integral_outgoingIncidentPrimitive_eq_zero hn₁.ne' hA₁ (hp₁ 0)
  have hFm₂ := integral_outgoingIncidentPrimitive_eq_zero hn₂.ne' hA₂ (hp₂ 0)
  have h₁ := angular_mean_mul_angular_phase_eq_zero_of_angular_label_det_ne_zero
    (q := (u, 0)) (r := (v, 0)) hdet hq₁ hF₂ hqp₁ hFp₂ hqm₁ hFm₂ φ ψ
  have h₂ := angular_mean_mul_angular_phase_eq_zero_of_angular_label_det_ne_zero
    (q := (u, 0)) (r := (v, 0)) hdet hF₁ hq₂ hFp₁ hqp₂ hFm₁ hqm₂ φ ψ
  unfold outgoingPairCorrection
  dsimp only
  rw [angularMean_const_mul, angularMean_add, h₁, h₂, add_zero, mul_zero]
  · exact (hq₁.continuous.comp (continuous_angularPhase u φ)).mul
      (hF₂.continuous.comp (continuous_angularPhase v ψ))
  · exact (hF₁.continuous.comp (continuous_angularPhase u φ)).mul
      (hq₂.continuous.comp (continuous_angularPhase v ψ))

/-- The outgoing potential with the particular mixed correction and the two free
trace corrections. The coefficient families depend only on the slow point. -/
@[expose] noncomputable def outgoingApproximatePotential (N P Λ : ℕ)
    (lam GinMean : ℝ × ℝ → ℝ) (c₁ c₂ : (ℝ × ℝ) → OutgoingLabel → ℂ)
    (ε κ : ℝ) (y θ : ℝ × ℝ) : ℝ :=
  (κ - 1) / 2 + GinMean y +
    ε ^ 2 * (∑ i : AngularIndex N, outgoingAngularPrimitive N Λ lam i
      (κ, y, outgoingAngularPhase N Λ ε i κ θ)) +
    ε ^ 3 * outgoingMixedPotential N Λ lam ε κ y θ +
    ((ε : ℂ) ^ 3 * outgoingTraceSeries P Λ ε κ θ (c₁ y)).re +
    ((ε : ℂ) ^ 4 * outgoingTraceSeries P Λ ε κ θ (c₂ y)).re

/-- The first adjustment matches the full potential at one when the two
order-three remainders are represented in the common angular lattice. The
leading common trace can include an arbitrary slowly varying mean. -/
theorem outgoing_approximate_potential_one
    (N P Λ : ℕ) (lam GinMean : ℝ × ℝ → ℝ)
    {a b : (ℝ × ℝ) → OutgoingLabel → ℂ} (ε : ℝ) (y θ : ℝ × ℝ)
    (ha : Summable (fun m => ‖a y m‖)) (hb : Summable (fun m => ‖b y m‖))
    (hmixed : (outgoingTraceSeries P Λ ε 1 θ (b y)).re =
      outgoingMixedPotential N Λ lam ε 1 y θ) :
    outgoingApproximatePotential N P Λ lam GinMean (fun z m => a z m - b z m)
        (fun _ _ => 0) ε 1 y θ =
      GinMean y + ε ^ 2 * (∑ i : AngularIndex N, outgoingAngularPrimitive N Λ lam i
        (1, y, outgoingAngularPhase N Λ ε i 1 θ)) +
      ((ε : ℂ) ^ 3 * outgoingTraceSeries P Λ ε 1 θ (a y)).re := by
  have htrace := congrArg Complex.re (outgoing_trace_first_adjustment P Λ ε θ 0 ha hb)
  simp only [zero_add, Complex.add_re] at htrace
  have hpart : ((ε : ℂ) ^ 3 * outgoingTraceSeries P Λ ε 1 θ (b y)).re =
      ε ^ 3 * outgoingMixedPotential N Λ lam ε 1 y θ := by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, hmixed]
  rw [hpart] at htrace
  have hz : outgoingTraceSeries P Λ ε 1 θ (fun _ => 0) = 0 := by
    simp [outgoingTraceSeries]
  simp only [outgoingApproximatePotential, sub_self, zero_div, zero_add, hz, mul_zero,
    Complex.zero_re, add_zero]
  rw [htrace]
  ring

/-- The principal linear expression on a free trace mode has an exact error
proportional to the derivative of its radial root. At order three in the
potential this contributes at order two in the flat residual. -/
theorem outgoing_trace_mode_linear_residual
    {P : ℕ} (hP : 0 < P) (Λ : ℕ) (m : OutgoingLabel) {ε κ : ℝ}
    (hε : ε ≠ 0) (hκ : κ ≤ 1) (θ : ℝ × ℝ) :
    let n := quadValue m.val / P
    let k := ((Λ : ℝ) * m.val.1 / P, (Λ : ℝ) * m.val.2 / P)
    let μ := outgoingTraceRoot P Λ m
    let W := fun t => outgoingTraceMode P Λ m ε t θ
    2 * ((κ - 1 : ℝ) : ℂ) * (ε : ℂ) ^ 2 * deriv (deriv W) κ +
      2 * Complex.I * (n : ℂ) * (ε : ℂ) * deriv W κ -
      (planarNormSq k : ℂ) * W κ / 2 =
      -(2 * Complex.I * (ε : ℂ) * ((κ - 1 : ℝ) : ℂ) * ((deriv μ κ : ℝ) : ℂ) * W κ) := by
  intro n k μ W
  have hn : n ≠ 0 := div_ne_zero
    (fun h => m.property (quad_value_injective (h.trans (by norm_num [quadValue]))))
    (Nat.cast_ne_zero.mpr hP.ne')
  have hsym : (outgoingSymbol κ n k (μ κ) : ℂ) = 0 := by
    exact_mod_cast outgoing_symbol_root_eq_zero k hn hκ
  have hμ : DifferentiableAt ℝ μ κ :=
    (contDiffAt_outgoing_root_lattice hP Λ m.property hκ (j := 1)).differentiableAt one_ne_zero
  have hW (t : ℝ) : deriv W t = W t * ((↑(-(μ t / ε)) : ℂ) * Complex.I) :=
    (hasDerivAt_outgoing_trace_mode P Λ m ε t θ).deriv
  have hc : HasDerivAt (fun t => (↑(-(μ t / ε)) : ℂ) * Complex.I)
      ((↑(-(deriv μ κ / ε)) : ℂ) * Complex.I) κ :=
    ((hμ.hasDerivAt.div_const ε).neg.ofReal_comp).mul_const Complex.I
  have hZ₂ : deriv (fun t => W t * ((↑(-(μ t / ε)) : ℂ) * Complex.I)) κ =
      W κ * ((↑(-(μ κ / ε)) : ℂ) * Complex.I) * ((↑(-(μ κ / ε)) : ℂ) * Complex.I) +
        W κ * ((↑(-(deriv μ κ / ε)) : ℂ) * Complex.I) :=
    ((hasDerivAt_outgoing_trace_mode P Λ m ε κ θ).mul hc).deriv
  rw [show deriv W = (fun t => W t * ((↑(-(μ t / ε)) : ℂ) * Complex.I)) from funext hW,
    hZ₂]
  unfold outgoingSymbol at hsym
  push_cast at hsym ⊢
  field_simp [Complex.ofReal_ne_zero.mpr hε]
  linear_combination
    2 * W κ * hsym +
      (2 * W κ * (2 * ((κ : ℂ) - 1) * (μ κ : ℂ) ^ 2 -
        2 * (n : ℂ) * (μ κ : ℂ))) * Complex.I_sq

/-- The actual finite particular potential has zero mean on each fixed-radius
section, so it does not change the mean when matching the trace at one. -/
theorem angularMean_outgoingMixedPotential_eq_zero
    {N Λ : ℕ} {lam : ℝ × ℝ → ℝ} (hN : 2457600 ≤ N) (hΛ : 0 < Λ)
    (hlam : ContDiff ℝ ∞ lam) (hrange : ∀ x, lam x ∈ Set.Icc (0 : ℝ) 1)
    {κ : ℝ} (hκ : κ ≤ 1) (ε : ℝ) (y : ℝ × ℝ) :
    angularMean (fun θ => outgoingMixedPotential N Λ lam ε κ y θ) = 0 := by
  classical
  let n := angularTemporal N
  let k := angularWaveVector N Λ
  let A := incidentAmplitude N Λ lam
  let φ := fun i => angularOffset N i - (∫ t in (1 : ℝ)..κ, outgoingAngularRoot N Λ i t) / ε
  let a := fun i => angularPhase (angularLabel N i) (φ i)
  have hphase (i : AngularIndex N) (θ : ℝ × ℝ) :
      outgoingAngularPhase N Λ ε i κ θ = a i θ := by
    unfold outgoingAngularPhase a φ angularPhase
    ring
  have hN₀ : 0 < N := (by decide : 0 < (2457600 : ℕ)).trans_le hN
  have hΛR : (0 : ℝ) < Λ := Nat.cast_pos.mpr hΛ
  have hn (i : AngularIndex N) : 0 < n i :=
    zero_lt_one.trans_le (angular_temporal_bounds hN₀ i).1
  have hk (i : AngularIndex N) : 0 < planarNormSq (k i) := by
    have hrad := (div_pos (pow_pos hΛR 2) (by norm_num : (0 : ℝ) < 32)).trans_le
      (angular_radial_bounds hN₀ (Λ : ℝ) i).1
    exact (div_pos_iff_of_pos_right (mul_pos (by norm_num) (hn i))).mp hrad
  have hA : ContDiff ℝ ∞ A := (contDiff_const.mul hlam).div_const _
  have hp (i : AngularIndex N) (z : ℝ) :
      (κ, y, z) ∈ outgoingPrimitiveRegion (n i) (k i) A :=
    mem_outgoingPrimitiveRegion_of_angular hN hΛR hrange i hκ
  let F := fun (p : AngularIndex N × AngularIndex N) θ =>
    outgoingPairCorrection κ (n p.1) (n p.2) (k p.1) (k p.2) A A y (a p.1 θ) (a p.2 θ)
  have hF (p : AngularIndex N × AngularIndex N) : Continuous (F p) := by
    obtain ⟨hq₁, hF₁⟩ := outgoing_slice_smooth (hn p.1) (hk p.1) hA (hp p.1)
    obtain ⟨hq₂, hF₂⟩ := outgoing_slice_smooth (hn p.2) (hk p.2) hA (hp p.2)
    have ha (i : AngularIndex N) : Continuous (a i) := continuous_angularPhase _ _
    unfold F outgoingPairCorrection
    exact continuous_const.mul (((hq₁.continuous.comp (ha p.1)).mul
      (hF₂.continuous.comp (ha p.2))).add
      ((hF₁.continuous.comp (ha p.1)).mul (hq₂.continuous.comp (ha p.2))))
  have hz (p : AngularIndex N × AngularIndex N) (hp' : p.1 ≠ p.2) : angularMean (F p) = 0 :=
    angularMean_outgoing_pair_correction_eq_zero
      (angular_label_det_ne_zero_of_ne hp') (hn p.1) (hn p.2) (hk p.1) (hk p.2)
      hA hA (hp p.1) (hp p.2) (φ p.1) (φ p.2)
  have he : (fun θ => outgoingMixedPotential N Λ lam ε κ y θ) =
      fun θ => (2 : ℝ)⁻¹ * ∑ p ∈ (Finset.univ : Finset (AngularIndex N)).offDiag, F p θ := by
    funext θ
    simp only [outgoingMixedPotential, hphase, F, n, k, A, div_eq_inv_mul]
  rw [he, angularMean_const_mul, angularMean_sum _ (fun i _ => hF i)]
  rw [Finset.sum_eq_zero (fun p hp => hz p (Finset.mem_offDiag.mp hp).2.2), mul_zero]

/-- Increment of the outgoing radial phase in the coordinate with radial speed
ε. The integral formula also applies at ε equal to zero. -/
@[expose] noncomputable def outgoingScaledPhaseIncrement (μ : ℝ → ℝ)
    (ε κ x : ℝ) : ℝ :=
  -x * ∫ v in (0 : ℝ)..1, μ (κ + ε * x * v)

/-- The smooth scaled phase increment equals the difference of the original
phase integrals at nonzero ε. -/
theorem outgoing_scaled_phase_increment_eq (μ : ℝ → ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (κ x : ℝ) :
    outgoingScaledPhaseIncrement μ ε κ x = -(∫ t in κ..κ + ε * x, μ t) / ε := by
  have h := intervalIntegral.smul_integral_comp_mul_left
    (f := fun t => μ (κ + t)) (a := (0 : ℝ)) (b := 1) (ε * x)
  rw [smul_eq_mul, mul_zero, mul_one, intervalIntegral.integral_comp_add_left, add_zero] at h
  unfold outgoingScaledPhaseIncrement
  rw [← h]
  field_simp

/-- On a convex open branch of the radial root, the scaled phase increment is
jointly smooth even as ε tends to zero. -/
theorem contDiffAt_outgoing_scaled_phase_increment {μ : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hconvex : Convex ℝ U) (hμ : ContDiffOn ℝ ∞ μ U)
    {ε κ x : ℝ} (hκ : κ ∈ U) (hκx : κ + ε * x ∈ U) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
      outgoingScaledPhaseIncrement μ p.1 p.2.1 p.2.2) (ε, κ, x) := by
  let S : Set (ℝ × ℝ × ℝ) := {p | p.2.1 ∈ U ∧ p.2.1 + p.1 * p.2.2 ∈ U}
  have hS : IsOpen S := (hU.preimage (by fun_prop : Continuous
    (fun p : ℝ × ℝ × ℝ => p.2.1))).inter (hU.preimage (by fun_prop :
      Continuous (fun p : ℝ × ℝ × ℝ => p.2.1 + p.1 * p.2.2)))
  have hi := ContDiffOn.parametric_integral (μ := MeasureTheory.volume)
    (f := fun (p : ℝ × ℝ × ℝ) (v : ℝ) => μ (p.2.1 + p.1 * p.2.2 * v))
    hS (isCompact_Icc (a := (0 : ℝ)) (b := 1)) Set.Ioc_subset_Icc_self
    (by
      intro w hw
      have hp : w.1.2.1 ∈ U ∧ w.1.2.1 + w.1.1 * w.1.2.2 ∈ U := hw.1
      have hv : w.2 ∈ Set.Icc (0 : ℝ) 1 := hw.2
      have hmem := hconvex hp.1 hp.2 (sub_nonneg.mpr hv.2) hv.1
        (sub_add_cancel (1 : ℝ) w.2)
      have he : (1 - w.2) • w.1.2.1 + w.2 • (w.1.2.1 + w.1.1 * w.1.2.2) =
          w.1.2.1 + w.1.1 * w.1.2.2 * w.2 := by
        simp only [smul_eq_mul]
        ring
      rw [he] at hmem
      exact ((hμ.contDiffAt (hU.mem_nhds hmem)).comp w (by fun_prop)).contDiffWithinAt)
    measure_Ioc_lt_top.ne
  have hp : (ε, κ, x) ∈ S := ⟨hκ, hκx⟩
  unfold outgoingScaledPhaseIncrement
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact (contDiff_snd.snd.contDiffAt.neg).mul (hi.contDiffAt (hS.mem_nhds hp))

private theorem contDiffAt_outgoing_root_scaled_phase {n K κ ε : ℝ}
    (hn : n ≠ 0) (hD : 0 < outgoingDiscriminant n K κ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
      outgoingScaledPhaseIncrement (outgoingRoot n K) p.1 p.2.1 p.2.2) (ε, κ, 0) := by
  have hc : Continuous (outgoingDiscriminant n K) := by
    unfold outgoingDiscriminant
    fun_prop
  have ho : IsOpen {t | 0 < outgoingDiscriminant n K t} := isOpen_lt continuous_const hc
  obtain ⟨l, u, hκ, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hD)
  have hs : ContDiffOn ℝ ∞ (outgoingRoot n K) (Set.Ioo l u) :=
    fun _ ht => (contDiffAt_outgoing_root hn (hsub ht)).contDiffWithinAt
  exact contDiffAt_outgoing_scaled_phase_increment isOpen_Ioo (convex_Ioo l u)
    hs hκ (by simpa using hκ)

/-- The radius, slow spatial point, and two independent angles of a pair profile. -/
abbrev OutgoingPairPoint := ℝ × (ℝ × ℝ) × ℝ × ℝ

/-- The local rescaling of the evaluated pair correction. The first component
of the increment moves the radius at speed ε, and the remaining components
increment the slow point and the two base angles. -/
@[expose] noncomputable def outgoingPairRescaled (n₁ n₂ : ℝ) (k₁ k₂ : ℝ × ℝ)
    (A₁ A₂ : ℝ × ℝ → ℝ) (p : ℝ × OutgoingPairPoint) (w : OutgoingPairPoint) : ℝ :=
  outgoingPairCorrection (p.2.1 + p.1 * w.1) n₁ n₂ k₁ k₂ A₁ A₂ (p.2.2.1 + w.2.1)
    (p.2.2.2.1 + w.2.2.1 + outgoingScaledPhaseIncrement
      (outgoingRoot n₁ (planarNormSq k₁)) p.1 p.2.1 w.1)
    (p.2.2.2.2 + w.2.2.2 + outgoingScaledPhaseIncrement
      (outgoingRoot n₂ (planarNormSq k₂)) p.1 p.2.1 w.1)

/-- The rescaled pair correction is smooth in the base variables and in all
increments at zero increment, including at zero radial scale. -/
theorem contDiffAt_outgoing_pair_rescaled
    {n₁ n₂ : ℝ} {k₁ k₂ : ℝ × ℝ} {A₁ A₂ : ℝ × ℝ → ℝ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hk₁ : 0 < planarNormSq k₁) (hk₂ : 0 < planarNormSq k₂)
    (hdir : n₂ • k₁ ≠ n₁ • k₂) (hA₁ : ContDiff ℝ ∞ A₁) (hA₂ : ContDiff ℝ ∞ A₂)
    {p : ℝ × OutgoingPairPoint} (hκ : p.2.1 ≤ 1)
    (hp₁ : (p.2.1, p.2.2.1, p.2.2.2.1) ∈ outgoingPrimitiveRegion n₁ k₁ A₁)
    (hp₂ : (p.2.1, p.2.2.1, p.2.2.2.2) ∈ outgoingPrimitiveRegion n₂ k₂ A₂) :
    ContDiffAt ℝ ∞ (Function.uncurry (outgoingPairRescaled n₁ n₂ k₁ k₂ A₁ A₂)) (p, 0) := by
  let Q := (ℝ × OutgoingPairPoint) × OutgoingPairPoint
  let R : Q → ℝ × ℝ × ℝ := fun z => (z.1.1, z.1.2.1, z.2.1)
  let S (n : ℝ) (k : ℝ × ℝ) : Q → ℝ := fun z =>
    outgoingScaledPhaseIncrement (outgoingRoot n (planarNormSq k)) (R z).1 (R z).2.1 (R z).2.2
  have hR : ContDiffAt ℝ ∞ R (p, 0) := by unfold R Q; fun_prop
  have hS₁ : ContDiffAt ℝ ∞ (S n₁ k₁) (p, 0) :=
    (contDiffAt_outgoing_root_scaled_phase (ε := p.1) (κ := p.2.1)
      hn₁.ne' (interior_subset hp₁).1).fun_comp (f := R) (p, 0) hR
  have hS₂ : ContDiffAt ℝ ∞ (S n₂ k₂) (p, 0) :=
    (contDiffAt_outgoing_root_scaled_phase (ε := p.1) (κ := p.2.1)
      hn₂.ne' (interior_subset hp₂).1).fun_comp (f := R) (p, 0) hR
  let Φ : Q → OutgoingPairPoint := fun z =>
    (z.1.2.1 + z.1.1 * z.2.1, z.1.2.2.1 + z.2.2.1,
      z.1.2.2.2.1 + z.2.2.2.1 + S n₁ k₁ z, z.1.2.2.2.2 + z.2.2.2.2 + S n₂ k₂ z)
  have hΦ : ContDiffAt ℝ ∞ Φ (p, 0) := by
    unfold Φ
    fun_prop
  have hΦ₀ : Φ (p, 0) = p.2 := by simp [Φ, S, R, outgoingScaledPhaseIncrement]
  have hbase := contDiffAt_outgoing_pair_correction hκ hn₁ hn₂ hk₁ hk₂ hdir hA₁ hA₂ hp₁ hp₂
  change ContDiffAt ℝ ∞ (fun z : OutgoingPairPoint =>
    outgoingPairCorrection z.1 n₁ n₂ k₁ k₂ A₁ A₂ z.2.1 z.2.2.1 z.2.2.2) p.2 at hbase
  rw [← hΦ₀] at hbase
  exact hbase.comp (p, 0) hΦ

/-- Every fixed mixed jet of the rescaled particular correction is uniformly
bounded on compact sets of base parameters on the smooth branch. -/
theorem exists_bound_outgoing_pair_rescaled_jet
    {n₁ n₂ : ℝ} {k₁ k₂ : ℝ × ℝ} {A₁ A₂ : ℝ × ℝ → ℝ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hk₁ : 0 < planarNormSq k₁) (hk₂ : 0 < planarNormSq k₂)
    (hdir : n₂ • k₁ ≠ n₁ • k₂) (hA₁ : ContDiff ℝ ∞ A₁) (hA₂ : ContDiff ℝ ∞ A₂)
    {K : Set (ℝ × OutgoingPairPoint)} (hK : IsCompact K)
    (hκ : ∀ p ∈ K, p.2.1 ≤ 1)
    (hp₁ : ∀ p ∈ K, (p.2.1, p.2.2.1, p.2.2.2.1) ∈ outgoingPrimitiveRegion n₁ k₁ A₁)
    (hp₂ : ∀ p ∈ K, (p.2.1, p.2.2.1, p.2.2.2.2) ∈ outgoingPrimitiveRegion n₂ k₂ A₂)
    (j : ℕ) :
    ∃ C : ℝ, ∀ p ∈ K,
      ‖iteratedFDeriv ℝ j (Function.uncurry (outgoingPairRescaled n₁ n₂ k₁ k₂ A₁ A₂))
        (p, 0)‖ ≤ C := by
  apply hK.exists_bound_of_continuousOn
  intro p hp
  have hm : ContinuousAt (fun q : ℝ × OutgoingPairPoint => (q, (0 : OutgoingPairPoint))) p :=
    continuousAt_id.prodMk continuousAt_const
  have hd := (contDiffAt_outgoing_pair_rescaled hn₁ hn₂ hk₁ hk₂ hdir hA₁ hA₂
    (hκ p hp) (hp₁ p hp) (hp₂ p hp)).continuousAt_iteratedFDeriv (k := j) (by simp)
  exact (hd.comp' (f := fun q : ℝ × OutgoingPairPoint => (q, (0 : OutgoingPairPoint))) hm).continuousWithinAt

/-- Once the zeroth- and first-order linear coefficients are set by cancellation,
the pointwise flat residual is bounded by ε squared times an explicit
expression in the raw normalized jets. -/
theorem abs_outgoing_flat_residual_le_of_cancelled_jets
    {ε : ℝ} (hε : 0 < ε) (κ ℓ q u z v a₀ a₁ a₂ : ℝ)
    (hR : 1 / 2 ≤ 1 + ε * q + ε ^ 2 * u) :
    |flatGraphResidual ε κ (1 + ε * q + ε ^ 2 * u) (z + ε * v) (ε ^ 2 * ℓ)
        (ε * (-(κ - 1) * z - a₀ + ε * (-(κ - 1) * v - q * z - a₁)))
        (2 * ε ^ 2 * (a₀ + ε * a₁ + ε ^ 2 * a₂))| ≤
      ε ^ 2 * (2 * |ℓ| + |a₂| + |q| * |v| +
        2 * (|u| + |q| * (|q| + ε * |u|)) * (|z| + ε * |v|)) := by
  let R := 1 + ε * q + ε ^ 2 * u
  have hR₀ : 0 < R := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hR
  have h₀ : -(κ - 1) * z - a₀ + (κ - 1) * z + a₀ = 0 := by ring
  have h₁ : -(κ - 1) * v - q * z - a₁ + (κ - 1) * v + q * z + a₁ = 0 := by ring
  rw [outgoing_flat_residual_expansion hε.ne' κ ℓ q u z v (-(κ - 1) * z - a₀)
    (-(κ - 1) * v - q * z - a₁) a₀ a₁ a₂ hR₀.ne', h₀, h₁, mul_zero, add_zero, zero_add,
    abs_mul, abs_of_nonneg (sq_nonneg ε)]
  have hbound (a b : ℝ) : |a + ε * b| ≤ |a| + ε * |b| := by
    simpa only [abs_mul, abs_of_pos hε] using abs_add_le a (ε * b)
  have hnum : |u - q * (q + ε * u)| ≤ |u| + |q| * (|q| + ε * |u|) := by
    calc
      _ ≤ |u| + |q * (q + ε * u)| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (hbound q u) (abs_nonneg q)) _
  have hinv : 1 / R ≤ 2 := (div_le_iff₀ hR₀).2 (by linarith only [show 1 / 2 ≤ R from hR])
  have hquot :
      |(u - q * (q + ε * u)) * (z + ε * v) / R| ≤
        2 * (|u| + |q| * (|q| + ε * |u|)) * (|z| + ε * |v|) := by
    rw [abs_div, abs_of_pos hR₀, abs_mul, div_eq_mul_one_div]
    calc
      _ ≤ ((|u| + |q| * (|q| + ε * |u|)) * (|z| + ε * |v|)) * 2 :=
        mul_le_mul (mul_le_mul hnum (hbound z v) (abs_nonneg _) (by positivity))
          hinv (by positivity) (by positivity)
      _ = _ := by ring
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg ε)
  calc
    _ ≤ |2 * ℓ| + |a₂| + |q * v| + |(u - q * (q + ε * u)) * (z + ε * v) / R| :=
      (abs_add_le _ _).trans (add_le_add_left
        ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
    _ ≤ _ := by
      simp only [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      exact add_le_add_right hquot _

/-- The nonzero lattice coefficients of a real potential trace. -/
@[expose] noncomputable def outgoingPotentialTraceCoeff (f : ℝ × ℝ → ℝ)
    (m : OutgoingLabel) : ℂ :=
  torusTiltCoeff (fun θ => (f θ : ℂ)) m.val

private theorem torusTiltCoeff_real_zero (f : ℝ × ℝ → ℝ) :
    torusTiltCoeff (fun θ => (f θ : ℂ)) (0, 0) = (angularMean f : ℂ) := by
  simp only [torusTiltCoeff, angularMean, fourierCoeffOn_zero_eq, Complex.real_smul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Smooth real zero-mean angular data are exactly reconstructed by the free
outgoing trace at one. This supplies the coefficients for either potential
adjustment directly from its prescribed zero-mean trace. -/
theorem outgoing_trace_series_one_eq_of_zero_mean {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f)
    (hper₁ : ∀ t, Function.Periodic (fun s => f (s, t)) (2 * Real.pi))
    (hper₂ : ∀ s, Function.Periodic (fun t => f (s, t)) (2 * Real.pi))
    (hm : angularMean f = 0) (P Λ : ℕ) (ε : ℝ) (θ : ℝ × ℝ) :
    outgoingTraceSeries P Λ ε 1 θ (outgoingPotentialTraceCoeff f) = (f θ : ℂ) := by
  let F := fun θ => (f θ : ℂ)
  let c := torusTiltLatticeCoeff F
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp hf
  have hp₁ (t : ℝ) : Function.Periodic (fun s => F (s, t)) (2 * Real.pi) :=
    fun s => congrArg Complex.ofReal (hper₁ t s)
  have hp₂ (s : ℝ) : Function.Periodic (fun t => F (s, t)) (2 * Real.pi) :=
    fun t => congrArg Complex.ofReal (hper₂ s t)
  have hr : RapidLattice c := rapidLattice_torusTiltLatticeCoeff hF hp₁ hp₂
  let J : OutgoingLabel → WaveLattice := fun m => (m.val, 0)
  have hJ : Function.Injective J := fun _ _ h => Subtype.ext (congrArg Prod.fst h)
  let term := fun q => c q * latticeChar 1 θ 0 q
  have hsum : Summable term := summable_lattice_series hr (norm_lattice_char 1 θ 0)
  have hz (q : WaveLattice) (hq : q ∉ Set.range J) : term q = 0 := by
    by_cases ho : q.2 = 0
    · have hq₁ : q.1 = 0 := by
        by_contra hn
        exact hq ⟨⟨q.1, hn⟩, Prod.ext rfl ho.symm⟩
      rw [show q = (0, 0) from Prod.ext hq₁ ho]
      simp only [term, c, F, torusTiltLatticeCoeff, ite_true,
        show (0 : ℤ × ℤ) = (0, 0) from rfl, torusTiltCoeff_real_zero, hm,
        Complex.ofReal_zero, zero_mul]
    · simp only [term, c, torusTiltLatticeCoeff, ho, ite_false, zero_mul]
  have hseries : HasSum (fun m => outgoingTraceMode P Λ m ε 1 θ * outgoingPotentialTraceCoeff f m)
      (latticeReconstruct 1 c θ 0) := by
    refine ((hJ.hasSum_iff hz).2 hsum.hasSum).congr_fun ?_
    intro m
    simp only [Function.comp_apply, term, J, c, torusTiltLatticeCoeff, ite_true,
      outgoingPotentialTraceCoeff, F, outgoing_trace_mode_one, latticeChar, mul_zero, sub_zero]
    rw [mul_comm]
  exact hseries.tsum_eq.trans (latticeReconstruct_torusTiltLatticeCoeff hF hp₁ hp₂ hr 1 θ 0)

/-- The canonical coefficients of a smooth periodic trace are summable with
any lattice weight. -/
theorem summable_weighted_outgoing_potential_trace_coeff {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f)
    (hper₁ : ∀ t, Function.Periodic (fun s => f (s, t)) (2 * Real.pi))
    (hper₂ : ∀ s, Function.Periodic (fun t => f (s, t)) (2 * Real.pi)) (j : ℕ) :
    Summable (fun m : OutgoingLabel => latticeWeight (m.val, 0) ^ j *
      ‖outgoingPotentialTraceCoeff f m‖) := by
  let F := fun θ => (f θ : ℂ)
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp hf
  have hp₁ (t : ℝ) : Function.Periodic (fun s => F (s, t)) (2 * Real.pi) :=
    fun s => congrArg Complex.ofReal (hper₁ t s)
  have hp₂ (s : ℝ) : Function.Periodic (fun t => F (s, t)) (2 * Real.pi) :=
    fun t => congrArg Complex.ofReal (hper₂ s t)
  have hr := rapidLattice_torusTiltLatticeCoeff hF hp₁ hp₂
  have hi : Function.Injective (fun m : OutgoingLabel => ((m.val, 0) : WaveLattice)) :=
    fun _ _ h => Subtype.ext (congrArg Prod.fst h)
  simpa only [Function.comp_def, F, torusTiltLatticeCoeff, ite_true, outgoingPotentialTraceCoeff]
    using (hr j).comp_injective hi

/-- For the prescribed second adjustment the remaining mean mismatch is bounded
by the original order-four defect plus its order-five transport cost. The root
weight of the canonical Fourier coefficients is summable. -/
theorem outgoing_second_potential_adjustment
    (P Λ : ℕ) {ε H U : ℝ} {B D : ℝ × ℝ → ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hB : ∀ θ, B θ ≤ 1)
    (hdist : ∀ θ, 1 - B θ ≤ H * ε ^ 2) (hD : ∀ θ, |D θ| ≤ U * ε ^ 4)
    (hDf : ContDiff ℝ ∞ D)
    (hper₁ : ∀ t, Function.Periodic (fun s => D (s, t)) (2 * Real.pi))
    (hper₂ : ∀ s, Function.Periodic (fun t => D (s, t)) (2 * Real.pi)) :
    let c := outgoingPotentialTraceCoeff (fun θ => (D θ - angularMean D) / ε ^ 4)
    let M := fun m => |outgoingTraceRoot P Λ m 1| * ‖c m‖
    Summable M ∧ |angularMean (fun θ => D θ -
      ((ε : ℂ) ^ 4 * outgoingTraceSeries P Λ ε (B θ) θ c).re)| ≤
      (U + H * (∑' m, M m)) * ε ^ 4 := by
  intro c M
  let f := fun θ => (D θ - angularMean D) / ε ^ 4
  have hf : ContDiff ℝ ∞ f := (hDf.sub contDiff_const).div_const _
  have hp₁ (t : ℝ) : Function.Periodic (fun s => f (s, t)) (2 * Real.pi) :=
    fun s => congrArg (fun a => (a - angularMean D) / ε ^ 4) (hper₁ t s)
  have hp₂ (s : ℝ) : Function.Periodic (fun t => f (s, t)) (2 * Real.pi) :=
    fun t => congrArg (fun a => (a - angularMean D) / ε ^ 4) (hper₂ s t)
  have hf₀ : angularMean f = 0 := by
    unfold f
    simp_rw [div_eq_inv_mul]
    rw [angularMean_const_mul, angularMean_sub hDf.continuous continuous_const,
      angularMean_const, sub_self, mul_zero]
  have hc : Summable (fun m => ‖c m‖) := by
    simpa only [pow_zero, one_mul] using
      summable_weighted_outgoing_potential_trace_coeff hf hp₁ hp₂ 0
  obtain ⟨C, hC, hroot⟩ := abs_iteratedDeriv_outgoing_root_lattice_le P Λ 0
  have hM : Summable M := by
    have hw := (summable_weighted_outgoing_potential_trace_coeff hf hp₁ hp₂ 3).mul_left C
    apply hw.of_nonneg_of_le
    · intro m
      exact mul_nonneg (abs_nonneg _) (norm_nonneg _)
    · intro m
      have hr := hroot (m.val, 0) 1 m.property le_rfl
      simp only [iteratedDeriv_zero, Nat.mul_zero, Nat.zero_add] at hr
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)
  refine ⟨hM, abs_angularMean_outgoing_adjusted_potential_le P Λ hε hε₁ hB hdist hD
    hc hM (fun _ => le_rfl) ?_⟩
  intro θ
  rw [outgoing_trace_series_one_eq_of_zero_mean hf hp₁ hp₂ hf₀, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  unfold f
  field_simp

/-- At one, the canonical first trace correction adds the prescribed potential
defect exactly. A common mean is the sole compatibility condition on smooth
periodic data. -/
theorem outgoing_first_potential_adjustment
    (N P Λ : ℕ) (lam GinMean : ℝ × ℝ → ℝ)
    {ε : ℝ} (hε : ε ≠ 0) {D : ℝ × ℝ → ℝ}
    (hD : ContDiff ℝ ∞ D) (hD₀ : angularMean D = 0)
    (hper₁ : ∀ t, Function.Periodic (fun s => D (s, t)) (2 * Real.pi))
    (hper₂ : ∀ s, Function.Periodic (fun t => D (s, t)) (2 * Real.pi)) (y θ : ℝ × ℝ) :
    let c := outgoingPotentialTraceCoeff (fun z => D z / ε ^ 3)
    outgoingApproximatePotential N P Λ lam GinMean (fun _ => c) (fun _ _ => 0) ε 1 y θ =
      outgoingApproximatePotential N P Λ lam GinMean (fun _ _ => 0) (fun _ _ => 0)
        ε 1 y θ + D θ := by
  intro c
  let f := fun z => D z / ε ^ 3
  have hf : ContDiff ℝ ∞ f := hD.div_const _
  have hp₁ (t : ℝ) : Function.Periodic (fun s => f (s, t)) (2 * Real.pi) :=
    fun s => congrArg (fun a => a / ε ^ 3) (hper₁ t s)
  have hp₂ (s : ℝ) : Function.Periodic (fun t => f (s, t)) (2 * Real.pi) :=
    fun t => congrArg (fun a => a / ε ^ 3) (hper₂ s t)
  have hm : angularMean f = 0 := by
    unfold f
    simp_rw [div_eq_inv_mul]
    rw [angularMean_const_mul, hD₀, mul_zero]
  have hadd : ((ε : ℂ) ^ 3 * outgoingTraceSeries P Λ ε 1 θ c).re = D θ := by
    rw [outgoing_trace_series_one_eq_of_zero_mean hf hp₁ hp₂ hm,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    unfold f
    field_simp
  have hz : outgoingTraceSeries P Λ ε 1 θ (fun _ => 0) = 0 := by
    simp [outgoingTraceSeries]
  simp only [outgoingApproximatePotential, hadd, hz, mul_zero, Complex.zero_re, add_zero]

/-- Four bounded angular jets give a uniform, summable bound for the
root-weighted trace coefficients. The constant depends only on the fixed
lattice scales. -/
theorem exists_outgoing_root_weighted_trace_bound (P Λ : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {f : ℝ × ℝ → ℝ} {B : ℝ},
      ContDiff ℝ ∞ f →
      (∀ t, Function.Periodic (fun s => f (s, t)) (2 * Real.pi)) →
      (∀ s, Function.Periodic (fun t => f (s, t)) (2 * Real.pi)) → 0 ≤ B →
      (∀ r ∈ ({0, 11} : Set ℕ), ∀ u ∈ ({0, 11} : Set ℕ),
        ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
          ‖torusTiltAngularJet r u (fun θ => (f θ : ℂ)) θ‖ ≤ B) →
      (∑' m : OutgoingLabel, |outgoingTraceRoot P Λ m 1| *
        ‖outgoingPotentialTraceCoeff f m‖) ≤ C * B := by
  obtain ⟨C, hC, hroot⟩ := abs_iteratedDeriv_outgoing_root_lattice_le P Λ 0
  let w := fun m : OutgoingLabel => latticeWeight (m.val, 0)
  let J : OutgoingLabel → WaveLattice := fun m => (m.val, 0)
  have hJ : Function.Injective J := fun _ _ h => Subtype.ext (congrArg Prod.fst h)
  have hs : Summable (fun m => (w m)⁻¹ ^ 8) :=
    summable_inv_lattice_weight_pow_eight.comp_injective hJ
  have hw (m : OutgoingLabel) : 0 < w m := zero_lt_one.trans_le (one_le_lattice_weight (J m))
  let K := C * (2 : ℝ) ^ 33
  refine ⟨K * (∑' m, (w m)⁻¹ ^ 8), by
    exact mul_nonneg (by dsimp [K]; positivity) (tsum_nonneg fun m => by positivity), ?_⟩
  intro f B hf hper₁ hper₂ hB hb
  let F := fun p : ℝ × (ℝ × ℝ) => (f p.2 : ℂ)
  have hF : ContDiff ℝ ∞ F := (Complex.ofRealCLM.contDiff.comp hf).comp contDiff_snd
  have hp₁ (_ t : ℝ) : Function.Periodic (fun s => (f (s, t) : ℂ)) (2 * Real.pi) :=
    fun s => congrArg Complex.ofReal (hper₁ t s)
  have hp₂ (_ s : ℝ) : Function.Periodic (fun t => (f (s, t) : ℂ)) (2 * Real.pi) :=
    fun t => congrArg Complex.ofReal (hper₂ s t)
  have hcoeff (m : OutgoingLabel) :
      w m ^ 11 * ‖outgoingPotentialTraceCoeff f m‖ ≤ (2 : ℝ) ^ 33 * B := by
    have h := weighted_iteratedFDeriv_torusTiltLatticeCoeff_le (F := F)
      hF hp₁ hp₂ 0 11 (0 : ℝ) hB (fun r hr u hu θ hθ v => by
        simpa [F, iteratedFDeriv_zero_apply] using hb r hr u hu θ hθ) (J m)
    simpa only [norm_iteratedFDeriv_zero, F, J, w, torusTiltLatticeCoeff, ite_true,
      outgoingPotentialTraceCoeff, ← mul_assoc, ← pow_add] using h
  have hmajor (m : OutgoingLabel) :
      |outgoingTraceRoot P Λ m 1| * ‖outgoingPotentialTraceCoeff f m‖ ≤
        K * B * (w m)⁻¹ ^ 8 := by
    have hr : |outgoingTraceRoot P Λ m 1| ≤ C * w m ^ 3 := by
      simpa only [iteratedDeriv_zero, Nat.mul_zero, Nat.zero_add, outgoingTraceRoot, J, w] using
        hroot (J m) 1 m.property le_rfl
    have hcancel : (w m)⁻¹ ^ 8 * w m ^ 11 = w m ^ 3 := by
      rw [show 11 = 8 + 3 from rfl, pow_add, ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ (hw m).ne', one_pow, one_mul]
    calc
      _ ≤ (C * w m ^ 3) * ‖outgoingPotentialTraceCoeff f m‖ :=
        mul_le_mul_of_nonneg_right hr (norm_nonneg _)
      _ = (C * (w m)⁻¹ ^ 8) * (w m ^ 11 * ‖outgoingPotentialTraceCoeff f m‖) := by
        rw [← hcancel]
        ring
      _ ≤ (C * (w m)⁻¹ ^ 8) * ((2 : ℝ) ^ 33 * B) :=
        mul_le_mul_of_nonneg_left (hcoeff m) (by positivity)
      _ = _ := by unfold K; ring
  have hsum := hs.mul_left (K * B)
  have hle := (hsum.of_nonneg_of_le (fun m => mul_nonneg (abs_nonneg _) (norm_nonneg _))
    hmajor).tsum_le_tsum hmajor hsum
  rw [tsum_mul_left] at hle
  exact hle.trans_eq (by ring)

/-- On the initial graph the mean potential mismatch after the canonical second
adjustment is uniformly of order four. Uniform bounds on the normalized
angular trace jets furnish the constant independently of ε. -/
theorem outgoing_second_potential_adjustment_uniform (P Λ : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {ε H U J : ℝ} {B D : ℝ × ℝ → ℝ},
      0 < ε → ε ≤ 1 → (∀ θ, B θ ≤ 1) → (∀ θ, 1 - B θ ≤ H * ε ^ 2) →
      (∀ θ, |D θ| ≤ U * ε ^ 4) → ContDiff ℝ ∞ D →
      (∀ t, Function.Periodic (fun s => D (s, t)) (2 * Real.pi)) →
      (∀ s, Function.Periodic (fun t => D (s, t)) (2 * Real.pi)) → 0 ≤ J →
      (∀ r ∈ ({0, 11} : Set ℕ), ∀ u ∈ ({0, 11} : Set ℕ),
        ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
          ‖torusTiltAngularJet r u (fun α => (↑((D α - angularMean D) / ε ^ 4) : ℂ)) θ‖ ≤ J) →
      |angularMean (fun θ => D θ - ((ε : ℂ) ^ 4 * outgoingTraceSeries P Λ ε (B θ) θ
        (outgoingPotentialTraceCoeff (fun α => (D α - angularMean D) / ε ^ 4))).re)| ≤
        (U + H * (C * J)) * ε ^ 4 := by
  obtain ⟨C, hC, hweight⟩ := exists_outgoing_root_weighted_trace_bound P Λ
  refine ⟨C, hC, ?_⟩
  intro ε H U J B D hε hε₁ hB hdist hD hDf hper₁ hper₂ hJ hjet
  let f := fun θ => (D θ - angularMean D) / ε ^ 4
  have hf : ContDiff ℝ ∞ f := (hDf.sub contDiff_const).div_const _
  have hp₁ (t : ℝ) : Function.Periodic (fun s => f (s, t)) (2 * Real.pi) :=
    fun s => congrArg (fun a => (a - angularMean D) / ε ^ 4) (hper₁ t s)
  have hp₂ (s : ℝ) : Function.Periodic (fun t => f (s, t)) (2 * Real.pi) :=
    fun t => congrArg (fun a => (a - angularMean D) / ε ^ 4) (hper₂ s t)
  have h := (outgoing_second_potential_adjustment P Λ hε hε₁ hB hdist hD hDf hper₁ hper₂).2
  have hH : 0 ≤ H := nonneg_of_mul_nonneg_left
    ((sub_nonneg.mpr (hB (0, 0))).trans (hdist (0, 0))) (by positivity : 0 < ε ^ 2)
  exact h.trans (mul_le_mul_of_nonneg_right (add_le_add_right
    (mul_le_mul_of_nonneg_left (hweight hf hp₁ hp₂ hJ hjet) hH) U) (by positivity))

end NLW
