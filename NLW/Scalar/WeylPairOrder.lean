module

public import NLW.Scalar.WeylBound
public import NLW.Scalar.WeylCompose
public import NLW.Scalar.WeylOrder

import NLW.Scalar.WeylTail

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sobolev bound for the first-order Weyl composition error

The independent shifts remain separate parameters in the amplitude. Their sum translates
the input profile, so pushing the absolute majorant forward by addition reduces the
weighted estimate to the single-shift bound.
-/

public section

namespace NLW

open MeasureTheory
open scoped ENNReal Topology

/-- A kernel with an arbitrary measurable shift parameter satisfies the translation-invariant
(L^2) bound when its norm is dominated by an integrable parameter weight times the
translated profile. -/
theorem memLp_integral_of_norm_le_parametric_shift {P : Type*} [MeasurableSpace P]
    {σ : Measure P} [SFinite σ] {s : P → Space}
    {K : Space → P → ℂ} {B : P → ℝ} {g : Space → ℂ}
    (hs : Measurable s) (hK : Measurable (Function.uncurry K))
    (hB : Measurable B) (hBi : Integrable B σ) (hB₀ : ∀ p, 0 ≤ B p)
    (hg : Measurable g) (hgi : MemLp g 2 volume)
    (hdom : ∀ x p, ‖K x p‖ ≤ B p * ‖g (x - s p)‖) :
    (∀ᵐ x ∂(volume : Measure Space), Integrable (K x) σ) ∧
      MemLp (fun x ↦ ∫ p, K x p ∂σ) 2 volume ∧
      lpNorm (fun x ↦ ∫ p, K x p ∂σ) 2 volume ≤ (∫ p, B p ∂σ) * lpNorm g 2 volume := by
  let τ := σ.withDensity (fun p ↦ ENNReal.ofReal (B p))
  let ρ := τ.map s
  let G (x : Space) : ℂ := (‖g x‖ : ℝ)
  have hτ : IsFiniteMeasure τ := isFiniteMeasure_withDensity_ofReal hBi.hasFiniteIntegral
  have hρ : IsFiniteMeasure ρ := τ.isFiniteMeasure_map s
  have hG : Measurable G := Complex.continuous_ofReal.measurable.comp hg.norm
  have hGnorm (x : Space) : ‖G x‖ = ‖g x‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hGi : MemLp G 2 volume :=
    hgi.mono hG.aestronglyMeasurable (.of_forall fun x ↦ (hGnorm x).le)
  have hnorm : lpNorm G 2 volume = lpNorm g 2 volume := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae hG.aestronglyMeasurable
      hgi.aestronglyMeasurable (.of_forall hGnorm))
  have hmass : (∫ _ : Space, (1 : ℝ) ∂ρ) = ∫ p, B p ∂σ := by
    rw [integral_map hs.aemeasurable measurable_const.aestronglyMeasurable]
    rw [integral_withDensity_eq_integral_toReal_smul hB.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hB₀ _), smul_eq_mul, mul_one]
  obtain ⟨hi, hL, hLnorm⟩ := memLp_integral_of_norm_le_shift (μ := ρ)
    (K := fun x z ↦ G (x - z)) (B := fun _ ↦ 1) (g := G)
    (hG.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    (integrable_const _) (.of_forall fun _ ↦ zero_le_one) hGi
    (.of_forall fun _ ↦ .of_forall fun _ ↦ by rw [one_mul])
  have hKm (x : Space) : Measurable (K x) :=
    hK.comp measurable_prodMk_left
  have hmajor : ∀ᵐ x ∂(volume : Measure Space), Integrable (fun p ↦ B p * ‖g (x - s p)‖) σ := by
    filter_upwards [hi] with x hx
    have hf : Measurable (fun z : Space ↦ G (x - z)) :=
      hG.comp (measurable_const.sub measurable_id)
    have ht := (integrable_map_measure hf.aestronglyMeasurable hs.aemeasurable).mp hx
    have hd := (integrable_withDensity_iff_integrable_smul' hB.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp ht
    simpa only [Function.comp_apply, ENNReal.toReal_ofReal (hB₀ _), norm_smul,
      Real.norm_of_nonneg (hB₀ _), hGnorm] using hd.norm
  have hKi : ∀ᵐ x ∂(volume : Measure Space), Integrable (K x) σ := by
    filter_upwards [hmajor] with x hx
    exact hx.mono' (hKm x).aestronglyMeasurable (.of_forall (hdom x))
  have hcomparison : ∀ᵐ x ∂(volume : Measure Space),
      ‖∫ p, K x p ∂σ‖ ≤ ‖∫ z, G (x - z) ∂ρ‖ := by
    filter_upwards [hKi, hmajor] with x hx hmx
    have hconv : (∫ z, G (x - z) ∂ρ) = Complex.ofReal (∫ p, B p * ‖g (x - s p)‖ ∂σ) := by
      have hf : Measurable (fun z : Space ↦ G (x - z)) :=
        hG.comp (measurable_const.sub measurable_id)
      rw [integral_map hs.aemeasurable hf.aestronglyMeasurable]
      rw [integral_withDensity_eq_integral_toReal_smul hB.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      calc
        _ = ∫ p, Complex.ofReal (B p * ‖g (x - s p)‖) ∂σ := by
          apply integral_congr_ae
          exact .of_forall fun p ↦ by
            simp only [ENNReal.toReal_ofReal (hB₀ p), Complex.real_smul, Complex.ofReal_mul, G]
        _ = _ := integral_complex_ofReal
    rw [hconv, Complex.norm_real, Real.norm_of_nonneg
      (integral_nonneg fun p ↦ mul_nonneg (hB₀ p) (norm_nonneg _))]
    exact (norm_integral_le_integral_norm _).trans (integral_mono hx.norm hmx (hdom x))
  have hmeas := hK.aestronglyMeasurable.integral_prod_right' (μ := (volume : Measure Space)) (ν := σ)
  refine ⟨hKi, hL.mono hmeas hcomparison, ?_⟩
  calc
    _ ≤ lpNorm (fun x ↦ ∫ z, G (x - z) ∂ρ) 2 volume := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono hL.eLpNorm_ne_top (eLpNorm_mono_ae hmeas hcomparison)
    _ ≤ _ := by simpa only [hmass, hnorm] using hLnorm

/-- A Weyl action whose amplitude retains both shifts as parameters. The input is translated
by their sum, with the amplitude evaluated at the midpoint of the translation. -/
@[expose] noncomputable def weylPairIntegral (μ ν : Measure Space)
    (a : Space × Space → Space → ℂ) (v : Space → ℂ) (x : Space) : ℂ :=
  ∫ p, a p (x - (1 / 2 : ℝ) • (p.1 + p.2)) * v (x - (p.1 + p.2)) ∂(μ.prod ν)

/-- The constant and linear midpoint Taylor terms of the shifted product. -/
@[expose] noncomputable def weylPairTaylorAmplitude (q f : Space → Space → ℂ)
    (p : Space × Space) (x : Space) : ℂ :=
  q p.1 x * f p.2 x + weylShiftCorrection (q p.1) (f p.2) x p.1 p.2

/-- The exact shifted product minus its constant and linear midpoint terms. -/
@[expose] noncomputable def weylPairRemainderAmplitude (q f : Space → Space → ℂ)
    (p : Space × Space) (x : Space) : ℂ :=
  weylComposeAmplitude q f p.1 p.2 x - weylPairTaylorAmplitude q f p x

/-- Uniform frequency estimates through two derivatives for a shift amplitude. Shift
decay may be placed in the integrating measure. -/
structure WeylAmplitudeBounds (q : Space → Space → ℂ) (j : ℝ) where
  /-- Joint measurability in shift and frequency. -/
  measurable : Measurable (Function.uncurry q)
  /-- Twice continuously differentiable frequency sections. -/
  contDiff : ∀ z, ContDiff ℝ 2 (q z)
  /-- Order-zero derivative bound coefficient. -/
  C₀ : ℝ
  /-- First derivative bound coefficient. -/
  C₁ : ℝ
  /-- Second derivative bound coefficient. -/
  C₂ : ℝ
  /-- Frequency estimate for the amplitude itself. -/
  norm_le : ∀ z x, ‖q z x‖ ≤ C₀ * japaneseBracket x ^ j
  /-- Frequency estimate for the first derivative. -/
  norm_fderiv_le : ∀ z x, ‖fderiv ℝ (q z) x‖ ≤ C₁ * japaneseBracket x ^ (j - 1)
  /-- Frequency estimate for the second derivative. -/
  norm_second_fderiv_le :
    ∀ z x, ‖fderiv ℝ (fderiv ℝ (q z)) x‖ ≤ C₂ * japaneseBracket x ^ (j - 2)

private theorem nonneg_of_le_bracket {a c e : ℝ} {x : Space}
    (h : a ≤ c * japaneseBracket x ^ e) (ha : 0 ≤ a) : 0 ≤ c :=
  nonneg_of_mul_nonneg_left (ha.trans h)
    (Real.rpow_pos_of_pos (japaneseBracket_pos x) e)

private theorem measurable_weyl_fderiv_apply {X : Type*} [MeasurableSpace X]
    {q : Space → Space → ℂ} {z x u : X → Space}
    (hq : Measurable (Function.uncurry q)) (hd : ∀ z, Differentiable ℝ (q z))
    (hz : Measurable z) (hx : Measurable x) (hu : Measurable u) :
    Measurable (fun p ↦ fderiv ℝ (q (z p)) (x p) (u p)) := by
  let t (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let a (n : ℕ) (p : X) : ℂ := (t n)⁻¹ • (q (z p) (x p + t n • u p) - q (z p) (x p))
  refine measurable_of_tendsto_metrizable (f := a) (fun n ↦ ?_) ?_
  · exact (measurable_const (a := (t n)⁻¹)).smul
      ((hq.comp (hz.prodMk (hx.add (hu.fun_const_smul (t n))))).sub (hq.comp (hz.prodMk hx)))
  · apply tendsto_pi_nhds.mpr
    intro p
    have hline : HasDerivAt (fun t : ℝ ↦ x p + t • u p) (u p) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (u p)).const_add (x p)
    have hd' : HasDerivAt (fun t : ℝ ↦ q (z p) (x p + t • u p))
        (fderiv ℝ (q (z p)) (x p) (u p)) 0 := by
      simpa only [Function.comp_def, zero_smul, add_zero] using
        ((hd (z p) (x p + (0 : ℝ) • u p)).hasFDerivAt.comp_hasDerivAt 0 hline)
    have ht : Filter.Tendsto t Filter.atTop (𝓝[≠] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun n ↦ by
        simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using (show t n ≠ 0 by
          unfold t
          positivity)⟩
    have hlim := hd'.tendsto_slope.comp ht
    change Filter.Tendsto (fun n ↦ slope (fun t : ℝ ↦ q (z p) (x p + t • u p)) 0 (t n))
      Filter.atTop _ at hlim
    simpa only [a, slope_def_module, sub_zero, zero_smul, add_zero] using hlim

private theorem measurable_weyl_pair_taylor {q f : Space → Space → ℂ} {j k : ℝ}
    (hq : WeylAmplitudeBounds q j) (hf : WeylAmplitudeBounds f k) :
    Measurable (Function.uncurry (weylPairTaylorAmplitude q f)) := by
  have hz : Measurable (fun p : (Space × Space) × Space ↦ p.1.1) :=
    measurable_fst.comp measurable_fst
  have hz' : Measurable (fun p : (Space × Space) × Space ↦ p.1.2) :=
    measurable_snd.comp measurable_fst
  have hQ := hq.measurable.comp (hz.prodMk measurable_snd)
  have hF := hf.measurable.comp (hz'.prodMk measurable_snd)
  have hQ' := measurable_weyl_fderiv_apply hq.measurable
    (fun z ↦ (hq.contDiff z).differentiable (by norm_num)) hz measurable_snd hz'
  have hF' := measurable_weyl_fderiv_apply hf.measurable
    (fun z ↦ (hf.contDiff z).differentiable (by norm_num)) hz' measurable_snd hz
  change Measurable (fun p : (Space × Space) × Space ↦ q p.1.1 p.2 * f p.1.2 p.2 +
    (1 / 2 : ℝ) • (fderiv ℝ (q p.1.1) p.2 p.1.2 * f p.1.2 p.2 -
      q p.1.1 p.2 * fderiv ℝ (f p.1.2) p.2 p.1.1))
  exact (hQ.mul hF).add ((measurable_const (a := (1 / 2 : ℝ))).smul
    ((hQ'.mul hF).sub (hQ.mul hF')))

private theorem measurable_weyl_pair_compose {q f : Space → Space → ℂ}
    (hq : Measurable (Function.uncurry q)) (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : (Space × Space) × Space ↦
      weylComposeAmplitude q f p.1.1 p.1.2 p.2) := by
  have h₁ : Measurable (fun p : (Space × Space) × Space ↦
      (p.1.1, p.2 + (1 / 2 : ℝ) • p.1.2)) := by fun_prop
  have h₂ : Measurable (fun p : (Space × Space) × Space ↦
      (p.1.2, p.2 - (1 / 2 : ℝ) • p.1.1)) := by fun_prop
  exact (hq.comp h₁).mul (hf.comp h₂)

/-- The symbol bounds control the quadratic midpoint remainder by degree six in each
shift and frequency order `j + k - 2`. -/
theorem norm_weyl_pair_remainder_amplitude_le {q f : Space → Space → ℂ} {j k : ℝ}
    (hq : WeylAmplitudeBounds q j) (hf : WeylAmplitudeBounds f k)
    (hj : j ∈ Set.Icc (-2 : ℝ) 3) (hk : k ∈ Set.Icc (-2 : ℝ) 3)
    (p : Space × Space) (x : Space) :
    ‖weylPairRemainderAmplitude q f p x‖ ≤
      ((hq.C₂ * hf.C₀ + hq.C₀ * hf.C₂) / 8 + hq.C₁ * hf.C₁ / 4) *
        ((2 * japaneseBracket p.1) ^ (6 : ℕ) * (2 * japaneseBracket p.2) ^ (6 : ℕ)) *
        japaneseBracket x ^ (j + k - 2) := by
  simpa only [weylPairRemainderAmplitude, weylPairTaylorAmplitude, weylComposeAmplitude,
    neg_smul, ← sub_eq_add_neg, ← sub_sub, mul_comm ((2 * japaneseBracket p.2) ^ (6 : ℕ))]
    using norm_weyl_shift_remainder_le_order_of_mem_Icc (hq.contDiff p.1) (hf.contDiff p.2)
      hj hk (hq.norm_le p.1) (hq.norm_fderiv_le p.1) (hq.norm_second_fderiv_le p.1)
      (hf.norm_le p.2) (hf.norm_fderiv_le p.2) (hf.norm_second_fderiv_le p.2) x p.1 p.2

/-- Shift weight for the two-derivative remainder of frequency order `m` acting on
the Fourier representative of `H^r`. -/
@[expose] noncomputable def weylPairMoment (r m : ℝ) (z : Space) : ℝ :=
  (2 * japaneseBracket z) ^ (6 + |r - m| + |m|)

private theorem continuous_weylPairMoment (r m : ℝ) : Continuous (weylPairMoment r m) :=
  (continuous_const.mul lipschitzWith_japaneseBracket.continuous).rpow_const
    (fun z ↦ Or.inl (mul_pos (by norm_num) (japaneseBracket_pos z)).ne')

private theorem weylPairMoment_nonneg (r m : ℝ) (z : Space) : 0 ≤ weylPairMoment r m z :=
  Real.rpow_nonneg (by positivity [japaneseBracket_pos z]) _

private theorem norm_weighted_pair_kernel_le {a : Space × Space → Space → ℂ}
    {C r m : ℝ} (hC : 0 ≤ C)
    (ha : ∀ p x, ‖a p x‖ ≤ C *
      ((2 * japaneseBracket p.1) ^ (6 : ℕ) * (2 * japaneseBracket p.2) ^ (6 : ℕ)) *
      japaneseBracket x ^ m)
    (v : Space → ℂ) (x : Space) (p : Space × Space) :
    ‖japaneseBracket x ^ (r - m) •
      (a p (x - (1 / 2 : ℝ) • (p.1 + p.2)) * v (x - (p.1 + p.2)))‖ ≤
      (C * (weylPairMoment r m p.1 * weylPairMoment r m p.2)) *
        ‖japaneseBracket (x - (p.1 + p.2)) ^ r • v (x - (p.1 + p.2))‖ := by
  let z := p.1 + p.2
  let y := x - z
  let A := 2 * japaneseBracket p.1
  let B := 2 * japaneseBracket p.2
  have hA : 0 < A := mul_pos (by norm_num) (japaneseBracket_pos _)
  have hB : 0 < B := mul_pos (by norm_num) (japaneseBracket_pos _)
  have hsum : 2 * japaneseBracket z ≤ A * B := by
    calc
      _ ≤ 2 * ((2 * japaneseBracket p.2) * japaneseBracket p.1) :=
        mul_le_mul_of_nonneg_left (japaneseBracket_add_le_mul _ _) (by norm_num)
      _ = _ := by dsimp [A, B]; ring
  have htransport (e : ℝ) :
      (2 * japaneseBracket z) ^ |e| ≤ A ^ |e| * B ^ |e| := by
    rw [← Real.mul_rpow hA.le hB.le]
    exact Real.rpow_le_rpow (by positivity [japaneseBracket_pos z]) hsum (abs_nonneg e)
  have hshift (t : ℝ) (ht : |t| ≤ 1) (e : ℝ) :
      japaneseBracket (y + t • z) ^ e ≤
        (A ^ |e| * B ^ |e|) * japaneseBracket y ^ e :=
    (japaneseBracket_add_smul_rpow_le y z ht e).trans <|
      mul_le_mul_of_nonneg_right (htransport e)
        (Real.rpow_nonneg (japaneseBracket_pos y).le _)
  have hout : y + (1 : ℝ) • z = x := by rw [one_smul, sub_add_cancel]
  have hmid : y + (1 / 2 : ℝ) • z = x - (1 / 2 : ℝ) • z := by
    have hz : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z = z := by
      rw [← add_smul]
      norm_num
    change x - z + (1 / 2 : ℝ) • z = _
    calc
      _ = x - ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z) + (1 / 2 : ℝ) • z := by rw [hz]
      _ = _ := by rw [← sub_sub, sub_add_cancel]
  have h₁ := hshift 1 (by norm_num) (r - m)
  have h₂ := hshift (1 / 2) (by norm_num) m
  rw [hout] at h₁
  rw [hmid] at h₂
  have hp (u : Space) (e : ℝ) : 0 ≤ japaneseBracket u ^ e :=
    Real.rpow_nonneg (japaneseBracket_pos u).le _
  change ‖japaneseBracket x ^ (r - m) • (a p (x - (1 / 2 : ℝ) • z) * v y)‖ ≤
    _ * ‖japaneseBracket y ^ r • v y‖
  simp only [norm_smul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hp _ _)]
  calc
    _ ≤ ((A ^ |r - m| * B ^ |r - m|) * japaneseBracket y ^ (r - m)) *
        ((C * (A ^ (6 : ℕ) * B ^ (6 : ℕ)) *
          ((A ^ |m| * B ^ |m|) * japaneseBracket y ^ m)) * ‖v y‖) := by
      have haa := ha p (x - (1 / 2 : ℝ) • z)
      have hAa : 0 ≤ A ^ |r - m| := Real.rpow_nonneg hA.le _
      have hBa : 0 ≤ B ^ |r - m| := Real.rpow_nonneg hB.le _
      apply mul_le_mul h₁ _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (mul_nonneg hAa hBa) (hp _ _))
      exact mul_le_mul_of_nonneg_right (haa.trans (mul_le_mul_of_nonneg_left h₂
        (mul_nonneg hC (mul_nonneg (pow_nonneg hA.le _) (pow_nonneg hB.le _))))) (norm_nonneg _)
    _ = _ := by
      change _ = (C * (A ^ (6 + |r - m| + |m|) * B ^ (6 + |r - m| + |m|))) *
        (japaneseBracket y ^ r * ‖v y‖)
      rw [Real.rpow_add hA, Real.rpow_add hA, Real.rpow_add hB, Real.rpow_add hB,
        show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
      rw [← show japaneseBracket y ^ (r - m) * japaneseBracket y ^ m =
        japaneseBracket y ^ r from by
          rw [← Real.rpow_add (japaneseBracket_pos y), sub_add_cancel]]
      ring

private theorem nonneg_pair_coefficient {q f : Space → Space → ℂ} {j k : ℝ}
    (hq : WeylAmplitudeBounds q j) (hf : WeylAmplitudeBounds f k) :
    0 ≤ (hq.C₂ * hf.C₀ + hq.C₀ * hf.C₂) / 8 + hq.C₁ * hf.C₁ / 4 :=
  add_nonneg (div_nonneg (add_nonneg
    (mul_nonneg (nonneg_of_le_bracket (hq.norm_second_fderiv_le 0 0) (fderiv ℝ (fderiv ℝ (q 0)) 0).opNorm_nonneg)
      (nonneg_of_le_bracket (hf.norm_le 0 0) (norm_nonneg _)))
    (mul_nonneg (nonneg_of_le_bracket (hq.norm_le 0 0) (norm_nonneg _))
      (nonneg_of_le_bracket (hf.norm_second_fderiv_le 0 0) (fderiv ℝ (fderiv ℝ (f 0)) 0).opNorm_nonneg))) (by norm_num))
    (div_nonneg (mul_nonneg (nonneg_of_le_bracket (hq.norm_fderiv_le 0 0) (fderiv ℝ (q 0) 0).opNorm_nonneg)
      (nonneg_of_le_bracket (hf.norm_fderiv_le 0 0) (fderiv ℝ (f 0) 0).opNorm_nonneg)) (by norm_num))

private theorem measurable_pair_kernel {a : Space × Space → Space → ℂ}
    {v : Space → ℂ} (ha : Measurable (Function.uncurry a)) (hv : Measurable v) :
    Measurable (fun p : Space × (Space × Space) ↦
      a p.2 (p.1 - (1 / 2 : ℝ) • (p.2.1 + p.2.2)) * v (p.1 - (p.2.1 + p.2.2))) := by
  have h₁ : Measurable (fun p : Space × (Space × Space) ↦
    (p.2, p.1 - (1 / 2 : ℝ) • (p.2.1 + p.2.2))) := by fun_prop
  have h₂ : Measurable (fun p : Space × (Space × Space) ↦ p.1 - (p.2.1 + p.2.2)) := by fun_prop
  exact (ha.comp h₁).mul (hv.comp h₂)

private theorem measurable_pair_remainder {q f : Space → Space → ℂ} {j k : ℝ}
    (hq : WeylAmplitudeBounds q j) (hf : WeylAmplitudeBounds f k) :
    Measurable (Function.uncurry (weylPairRemainderAmplitude q f)) :=
  (measurable_weyl_pair_compose hq.measurable hf.measurable).sub (measurable_weyl_pair_taylor hq hf)

/-- At fixed time the first-order Weyl composition remainder takes the Fourier
representative of `H^r` to that of `H^(r-j-k+2)`. Its norm is bounded by the product
of the two absolute shift moments and an explicit second-order symbol coefficient. -/
theorem memLp_weyl_pair_remainder {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q f : Space → Space → ℂ} {v : Space → ℂ} {j k : ℝ} (r : ℝ)
    (hq : WeylAmplitudeBounds q j) (hf : WeylAmplitudeBounds f k)
    (hj : j ∈ Set.Icc (-2 : ℝ) 3) (hk : k ∈ Set.Icc (-2 : ℝ) 3)
    (hμ : Integrable (weylPairMoment r (j + k - 2)) μ)
    (hν : Integrable (weylPairMoment r (j + k - 2)) ν)
    (hv : Measurable v) (hvi : MemLp (fun x ↦ japaneseBracket x ^ r • v x) 2 volume) :
    (∀ᵐ x ∂(volume : Measure Space), Integrable (fun p : Space × Space ↦
        weylPairRemainderAmplitude q f p (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
          v (x - (p.1 + p.2))) (μ.prod ν)) ∧
      MemLp (fun x ↦ japaneseBracket x ^ (r - (j + k - 2)) •
        weylPairIntegral μ ν (weylPairRemainderAmplitude q f) v x) 2 volume ∧
      lpNorm (fun x ↦ japaneseBracket x ^ (r - (j + k - 2)) •
        weylPairIntegral μ ν (weylPairRemainderAmplitude q f) v x) 2 volume ≤
        (((hq.C₂ * hf.C₀ + hq.C₀ * hf.C₂) / 8 + hq.C₁ * hf.C₁ / 4) *
          ((∫ z, weylPairMoment r (j + k - 2) z ∂μ) *
            (∫ z, weylPairMoment r (j + k - 2) z ∂ν))) *
          lpNorm (fun x ↦ japaneseBracket x ^ r • v x) 2 volume := by
  let m := j + k - 2
  let C := (hq.C₂ * hf.C₀ + hq.C₀ * hf.C₂) / 8 + hq.C₁ * hf.C₁ / 4
  let W := weylPairMoment r m
  let B (p : Space × Space) := C * (W p.1 * W p.2)
  let K (x : Space) (p : Space × Space) := japaneseBracket x ^ (r - m) •
    (weylPairRemainderAmplitude q f p (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
      v (x - (p.1 + p.2)))
  have hC : 0 ≤ C := nonneg_pair_coefficient hq hf
  have hW : Measurable W := (continuous_weylPairMoment r m).measurable
  have hK : Measurable (Function.uncurry K) :=
    ((continuous_japaneseBracket_rpow (r - m)).measurable.comp measurable_fst).smul
      (measurable_pair_kernel (measurable_pair_remainder hq hf) hv)
  obtain ⟨hi, hm, hn⟩ := memLp_integral_of_norm_le_parametric_shift
    (s := fun p : Space × Space ↦ p.1 + p.2) (B := B)
    (g := fun x ↦ japaneseBracket x ^ r • v x)
    (measurable_fst.add measurable_snd) hK
    (measurable_const.mul ((hW.comp measurable_fst).mul (hW.comp measurable_snd)))
    ((hμ.mul_prod hν).const_mul C)
    (fun p ↦ mul_nonneg hC (mul_nonneg (weylPairMoment_nonneg r m _) (weylPairMoment_nonneg r m _)))
    ((continuous_japaneseBracket_rpow r).measurable.smul hv) hvi
    (norm_weighted_pair_kernel_le hC (norm_weyl_pair_remainder_amplitude_le hq hf hj hk) v)
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hi] with x hx
    have hw : japaneseBracket x ^ (r - m) ≠ 0 :=
      (Real.rpow_pos_of_pos (japaneseBracket_pos x) _).ne'
    simpa only [K, inv_smul_smul₀ hw] using hx.fun_smul (japaneseBracket x ^ (r - m))⁻¹
  · simpa only [K, integral_smul, weylPairIntegral] using hm
  · simpa only [K, B, W, m, C, integral_smul, weylPairIntegral, integral_const_mul,
      integral_prod_mul]
      using hn

private theorem one_le_double_bracket (x : Space) : 1 ≤ 2 * japaneseBracket x := by
  simpa only [two_mul] using
    (one_le_japaneseBracket x).trans (le_add_of_nonneg_right (japaneseBracket_pos x).le)

private theorem integrable_norm_moment_of_pair_moment {μ : Measure Space} {r m : ℝ}
    (hμ : Integrable (weylPairMoment r m) μ) {d : ℕ} (hd : d ≤ 6) :
    Integrable (fun z : Space ↦ (1 + ‖z‖) ^ d) μ := by
  refine hμ.mono' (by fun_prop) (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hz : 1 + ‖z‖ ≤ 2 * japaneseBracket z := by
    simpa only [two_mul] using add_le_add (one_le_japaneseBracket z) (norm_le_japaneseBracket z)
  refine (pow_le_pow_left₀ (by positivity) hz d).trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_double_bracket z)
    ((by exact_mod_cast hd : (d : ℝ) ≤ 6).trans (by
      linarith only [abs_nonneg (r - m), abs_nonneg m]))

private theorem amplitude_polynomial_growth {q : Space → Space → ℂ} {j : ℝ}
    (hq : WeylAmplitudeBounds q j) (hj : j ≤ 3) (z x : Space) :
    ‖q z x‖ ≤ hq.C₀ * (1 + ‖z‖ + ‖x‖) ^ (3 : ℕ) := by
  have hC := nonneg_of_le_bracket (hq.norm_le z x) (norm_nonneg _)
  apply (hq.norm_le z x).trans (mul_le_mul_of_nonneg_left _ hC)
  have hzero : japaneseBracket (0 : Space) = 1 := by
    simp only [japaneseBracket, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_one]
  have hb : japaneseBracket x ≤ 1 + ‖z‖ + ‖x‖ := by
    have h := japaneseBracket_add_le (0 : Space) x
    rw [zero_add, hzero] at h
    exact h.trans (add_le_add_left (le_add_of_nonneg_right (norm_nonneg z)) _)
  rw [← Real.rpow_natCast]
  exact (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket x)
    (by exact_mod_cast hj)).trans (Real.rpow_le_rpow (japaneseBracket_pos x).le hb (by positivity))

/-- For bounded measurable, compactly supported Fourier tests the composition is the
pointwise sum of the midpoint Taylor action and the remainder action. Each double
integral in the splitting is justified by absolute integrability. -/
theorem weyl_fourier_op_comp_eq_pair_taylor_add_remainder
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q f : Space → Space → ℂ} {v : Space → ℂ} {j k : ℝ} (r : ℝ)
    (hq : WeylAmplitudeBounds q j) (hf : WeylAmplitudeBounds f k)
    (hj : j ∈ Set.Icc (-2 : ℝ) 3) (hk : k ∈ Set.Icc (-2 : ℝ) 3)
    (hμ : Integrable (weylPairMoment r (j + k - 2)) μ)
    (hν : Integrable (weylPairMoment r (j + k - 2)) ν)
    (hv : Measurable v) (hvs : HasCompactSupport v) {D : ℝ} (hvD : ∀ x, ‖v x‖ ≤ D)
    (x : Space) :
    weylFourierOp μ q (weylFourierOp ν f v) x =
      weylPairIntegral μ ν (weylPairTaylorAmplitude q f) v x +
      weylPairIntegral μ ν (weylPairRemainderAmplitude q f) v x := by
  let m := j + k - 2
  let C := (hq.C₂ * hf.C₀ + hq.C₀ * hf.C₂) / 8 + hq.C₁ * hf.C₁ / 4
  let W := weylPairMoment r m
  let a := weylPairRemainderAmplitude q f
  let a₀ := weylPairTaylorAmplitude q f
  let K (a : Space × Space → Space → ℂ) (p : Space × Space) :=
    a p (x - (1 / 2 : ℝ) • (p.1 + p.2)) * v (x - (p.1 + p.2))
  have hC : 0 ≤ C := nonneg_pair_coefficient hq hf
  have hQ := nonneg_of_le_bracket (hq.norm_le 0 0) (norm_nonneg _)
  have hF := nonneg_of_le_bracket (hf.norm_le 0 0) (norm_nonneg _)
  have hμ' := integrable_norm_moment_of_pair_moment hμ (d := 3 + 3) (by decide)
  have hν' := integrable_norm_moment_of_pair_moment hν (d := 3) (by decide)
  have hgrowq := amplitude_polynomial_growth hq hj.2
  have hgrowf := amplitude_polynomial_growth hf hk.2
  have hexact := integrable_weyl_compose_integrand hq.measurable hf.measurable hv hQ hF
    hgrowq hgrowf hvD hμ' hν' x
  have hcomp := weyl_fourier_op_comp hq.measurable hf.measurable hv hQ hF
    hgrowq hgrowf hvD hμ' hν' x
  obtain ⟨R, hR⟩ := hvs.bddAbove_image (continuous_japaneseBracket_rpow r).continuousOn
  have hbound (y : Space) : ‖japaneseBracket y ^ r • v y‖ ≤ max R 0 * D := by
    have hD : 0 ≤ D := (norm_nonneg (v 0)).trans (hvD 0)
    by_cases hy : v y = 0
    · simpa only [hy, smul_zero, norm_zero] using mul_nonneg (le_max_right R 0) hD
    have hRy : japaneseBracket y ^ r ≤ R := hR ⟨y, subset_tsupport v hy, rfl⟩
    have hp : 0 ≤ japaneseBracket y ^ r := Real.rpow_nonneg (japaneseBracket_pos y).le _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]
    exact mul_le_mul (hRy.trans (le_max_left _ _)) (hvD y) (norm_nonneg _) (le_max_right _ _)
  have hmajor : Integrable (fun p : Space × Space ↦ C * (W p.1 * W p.2) * (max R 0 * D))
      (μ.prod ν) := ((hμ.mul_prod hν).const_mul C).mul_const _
  have hmeas : Measurable (K a) :=
    (measurable_pair_kernel (measurable_pair_remainder hq hf) hv).comp measurable_prodMk_left
  have hi : Integrable (fun p ↦ japaneseBracket x ^ (r - m) • K a p) (μ.prod ν) := by
    refine hmajor.mono' (hmeas.const_smul (japaneseBracket x ^ (r - m))).aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    exact (norm_weighted_pair_kernel_le hC
      (norm_weyl_pair_remainder_amplitude_le hq hf hj hk) v x p).trans
        (mul_le_mul_of_nonneg_left (hbound _) (mul_nonneg hC
          (mul_nonneg (weylPairMoment_nonneg r m _) (weylPairMoment_nonneg r m _))))
  have hrem : Integrable (K a) (μ.prod ν) := by
    have hw : japaneseBracket x ^ (r - m) ≠ 0 :=
      (Real.rpow_pos_of_pos (japaneseBracket_pos x) _).ne'
    simpa only [inv_smul_smul₀ hw] using hi.fun_smul (japaneseBracket x ^ (r - m))⁻¹
  have hdiff (p : Space × Space) :
      K a₀ p = K (fun p y ↦ weylComposeAmplitude q f p.1 p.2 y) p - K a p := by
    dsimp only [K, a, a₀, weylPairRemainderAmplitude]
    ring
  have htaylor : Integrable (K a₀) (μ.prod ν) :=
    (hexact.sub hrem).congr (.of_forall fun p ↦ (hdiff p).symm)
  change _ = (∫ p, K a₀ p ∂(μ.prod ν)) + ∫ p, K a p ∂(μ.prod ν)
  rw [hcomp, ← integral_add htaylor hrem]
  apply integral_congr_ae
  exact .of_forall fun p ↦ (sub_add_cancel _ _).symm.trans (congrArg (· + K a p) (hdiff p).symm)

/-- Polynomial Fourier decay supplies the shift moment for the pair remainder.
The parameter `d` is an integer upper bound on the required real moment exponent. -/
theorem integrable_weyl_pair_moment_withDensity {F : Type*} [NormedAddCommGroup F]
    {b : Space → F} {A r m : ℝ} {d : ℕ}
    (hb : AEStronglyMeasurable b volume)
    (hdecay : ∀ᵐ z ∂(volume : Measure Space), ‖b z‖ ≤ A * japaneseBracket z ^ (-60 : ℤ))
    (he : 6 + |r - m| + |m| ≤ (d : ℝ)) (hd : d ≤ 55) :
    Integrable (weylPairMoment r m)
      ((volume : Measure Space).withDensity (fun z ↦ ENNReal.ofReal ‖b z‖)) := by
  have h := (weyl_shift_moment hb hdecay hd).1.const_mul ((2 : ℝ) ^ d)
  have hw := (continuous_weylPairMoment r m).aestronglyMeasurable (μ := (volume : Measure Space))
  refine (integrable_withDensity_iff_integrable_smul₀' hb.norm.aemeasurable.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mpr ?_
  refine h.mono' (hb.norm.aemeasurable.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable.smul hw)
    (.of_forall fun z ↦ ?_)
  change ‖(ENNReal.ofReal ‖b z‖).toReal • weylPairMoment r m z‖ ≤
    (2 : ℝ) ^ d * (japaneseBracket z ^ d * ‖b z‖)
  rw [ENNReal.toReal_ofReal (norm_nonneg _), smul_eq_mul,
    Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (weylPairMoment_nonneg r m z))]
  calc
    _ ≤ ‖b z‖ * (2 * japaneseBracket z) ^ (d : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_double_bracket z) he)
        (norm_nonneg _)
    _ = _ := by rw [Real.rpow_natCast, mul_pow]; ring

/-- The pair action on measurable Fourier representatives respects equality almost
everywhere, even when either shift measure has atoms. -/
theorem weyl_pair_integral_congr_ae {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {a : Space × Space → Space → ℂ} {v w : Space → ℂ}
    (hv : Measurable v) (hw : Measurable w) (he : v =ᵐ[volume] w) :
    weylPairIntegral μ ν a v =ᵐ[volume] weylPairIntegral μ ν a w := by
  have hs : Measurable (fun xp : Space × (Space × Space) ↦ xp.1 - (xp.2.1 + xp.2.2)) := by
    fun_prop
  have hm := measurableSet_eq_fun (hv.comp hs) (hw.comp hs)
  have ht : ∀ᵐ x ∂(volume : Measure Space), ∀ᵐ p : Space × Space ∂(μ.prod ν),
      v (x - (p.1 + p.2)) = w (x - (p.1 + p.2)) := by
    apply (Measure.ae_ae_comm hm).mpr
    exact .of_forall fun p ↦ (measurePreserving_sub_right volume (p.1 + p.2)).quasiMeasurePreserving.ae he
  filter_upwards [ht] with x hx
  exact integral_congr_ae (hx.mono fun p hp ↦ congrArg (fun u ↦
    a p (x - (1 / 2 : ℝ) • (p.1 + p.2)) * u) hp)

/-- In the weighted Fourier coordinates for `H^r` and `H^(r-j-k+2)`, the remainder
is represented by a bounded complex-linear map on `L²`. -/
theorem exists_weyl_pair_remainder_clm {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q f : Space → Space → ℂ} {j k : ℝ} (r : ℝ)
    (hq : WeylAmplitudeBounds q j) (hf : WeylAmplitudeBounds f k)
    (hj : j ∈ Set.Icc (-2 : ℝ) 3) (hk : k ∈ Set.Icc (-2 : ℝ) 3)
    (hμ : Integrable (weylPairMoment r (j + k - 2)) μ)
    (hν : Integrable (weylPairMoment r (j + k - 2)) ν) :
    ∃ T : Lp ℂ 2 (volume : Measure Space) →L[ℂ] Lp ℂ 2 (volume : Measure Space),
      (∀ u : Lp ℂ 2 (volume : Measure Space), T u =ᵐ[volume]
        fun x ↦ japaneseBracket x ^ (r - (j + k - 2)) •
          weylPairIntegral μ ν (weylPairRemainderAmplitude q f)
            (fun y ↦ (japaneseBracket y ^ r)⁻¹ • u y) x) ∧
      ‖T‖ ≤ ((hq.C₂ * hf.C₀ + hq.C₀ * hf.C₂) / 8 + hq.C₁ * hf.C₁ / 4) *
        ((∫ z, weylPairMoment r (j + k - 2) z ∂μ) *
          (∫ z, weylPairMoment r (j + k - 2) z ∂ν)) := by
  let m := j + k - 2
  let C := ((hq.C₂ * hf.C₀ + hq.C₀ * hf.C₂) / 8 + hq.C₁ * hf.C₁ / 4) *
    ((∫ z, weylPairMoment r m z ∂μ) * (∫ z, weylPairMoment r m z ∂ν))
  let L : Type := Lp ℂ 2 (volume : Measure Space)
  let a := weylPairRemainderAmplitude q f
  let V (u : L) (x : Space) := (japaneseBracket x ^ r)⁻¹ • u x
  let G (u : L) (x : Space) :=
    japaneseBracket x ^ (r - m) • weylPairIntegral μ ν a (V u) x
  have hp (x : Space) : japaneseBracket x ^ r ≠ 0 :=
    (Real.rpow_pos_of_pos (japaneseBracket_pos x) _).ne'
  have hV (u : L) : Measurable (V u) :=
    ((continuous_japaneseBracket_rpow r).inv₀ hp).measurable.smul (Lp.stronglyMeasurable u).measurable
  have hweight (u : L) : (fun x ↦ japaneseBracket x ^ r • V u x) = ⇑u := by
    funext x
    exact smul_inv_smul₀ (hp x) (u x)
  have H (u : L) := memLp_weyl_pair_remainder r hq hf hj hk hμ hν (hV u)
    (hweight u ▸ Lp.memLp u)
  have hG (u : L) : MemLp (G u) 2 volume := (H u).2.1
  let F (u : L) : L := (hG u).toLp (G u)
  have hF (u : L) : F u =ᵐ[volume] G u := (hG u).coeFn_toLp
  have hnorm (u : L) : ‖F u‖ ≤ C * ‖u‖ := by
    have h := (H u).2.2
    rw [hweight u] at h
    change lpNorm (G u) 2 volume ≤ C * lpNorm (⇑u) 2 volume at h
    change (eLpNorm (⇑(F u)) 2 volume).toReal ≤ C * (eLpNorm (⇑u) 2 volume).toReal
    rw [eLpNorm_congr_ae (hF u), toReal_eLpNorm, toReal_eLpNorm]
    exact h
  let S : L →ₗ[ℂ] L :=
    { toFun := F
      map_add' := by
        intro u w
        have hv : V (u + w) =ᵐ[volume] fun x ↦ V u x + V w x := by
          filter_upwards [Lp.coeFn_add u w] with x hx
          change (japaneseBracket x ^ r)⁻¹ • (u + w : L) x = _
          rw [show (u + w : L) x = u x + w x from hx, smul_add]
        have h := weyl_pair_integral_congr_ae (μ := μ) (ν := ν) (a := a)
          (hV (u + w)) ((hV u).add (hV w)) hv
        apply Lp.ext
        filter_upwards [hF (u + w), hF u, hF w, Lp.coeFn_add (F u) (F w),
          h, (H u).1, (H w).1] with x h₁ h₂ h₃ h₄ h₅ hi hj'
        change F (u + w) x = (F u + F w : L) x
        rw [h₁, show (F u + F w : L) x = F u x + F w x from h₄, h₂, h₃]
        dsimp only [G]
        rw [h₅, ← smul_add]
        congr 1
        simp only [weylPairIntegral, Pi.add_apply, mul_add]
        exact integral_add hi hj'
      map_smul' := by
        intro c u
        have hv : V (c • u) =ᵐ[volume] fun x ↦ c • V u x := by
          filter_upwards [Lp.coeFn_smul c u] with x hx
          change (japaneseBracket x ^ r)⁻¹ • (c • u : L) x = c • ((japaneseBracket x ^ r)⁻¹ • u x)
          rw [show (c • u : L) x = c • u x from hx, smul_comm]
        have h := weyl_pair_integral_congr_ae (μ := μ) (ν := ν) (a := a)
          (hV (c • u)) ((hV u).const_smul c) hv
        apply Lp.ext
        filter_upwards [hF (c • u), hF u, Lp.coeFn_smul c (F u), h] with x h₁ h₂ h₃ h₄
        change F (c • u) x = (c • F u : L) x
        rw [h₁, show (c • F u : L) x = c • F u x from h₃, h₂]
        dsimp only [G]
        rw [h₄, smul_comm c]
        congr 1
        simp only [weylPairIntegral, Pi.smul_apply, mul_smul_comm, integral_smul] }
  let T := S.mkContinuous C hnorm
  have hC : 0 ≤ C :=
    mul_nonneg (nonneg_pair_coefficient hq hf) (mul_nonneg
      (integral_nonneg (weylPairMoment_nonneg r m)) (integral_nonneg (weylPairMoment_nonneg r m)))
  exact ⟨T, hF, T.opNorm_le_bound hC hnorm⟩

end NLW
