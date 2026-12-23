module

public import NLW.Scalar.PositiveFrequencyEvolution

import NLW.Angular.FourierMoment
import NLW.Scalar.AdjointLowPair
import NLW.Scalar.AdjointSecondPair
import NLW.Scalar.PositiveVelocityTightness
import all NLW.Scalar.WeylPairOrder
import all NLW.Scalar.WeylCommutator
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positive-frequency displacement on Schwartz slices

The compact-slice proof uses Fourier support to bound the input in the exact
composition and Taylor integrals and to put the weighted input in L².
Schwartz seminorms give the pointwise bounds here, while polynomially weighted
L² and absolute shift moments justify the principal-symbol pairings.
-/

public section

namespace NLW

open MeasureTheory Filter
open scoped SchwartzMap ContDiff FourierTransform NNReal ENNReal

local notation "S" => 𝓢(Space, ℂ)
local notation "J" => japaneseBracket
local notation "W" => weylPairMoment 0 0

/-- Polynomial weights preserve square integrability of a Schwartz slice. -/
theorem memLp_japaneseBracket_pow_smul_schwartz (f : S) (k : ℕ) :
    MemLp (fun x ↦ J x ^ k • f x) 2 volume := by
  have hm := (lipschitzWith_japaneseBracket.continuous.pow k).smul f.continuous
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  refine (integrable_schwartz_weighted_sq f k).mono' (hm.norm.pow 2).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  have hJ : J x ≤ 1 + ‖x‖ := by
    simpa [japaneseBracket] using japaneseBracket_add_le (0 : Space) x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change ‖J x ^ k • f x‖ ^ 2 ≤ _
  rw [norm_smul,
    Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos x).le _)]
  exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg (japaneseBracket_pos x).le _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (japaneseBracket_pos x).le hJ k)
      (norm_nonneg _)) 2

/-- Unit-normalized angular Fourier transform of a smooth compact physical
spacetime test at a fixed time. -/
noncomputable def compactPhysicalAngularFourierSlice
    {w : ScalarCoordinates 3 → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (a : ℝ) : S :=
  unitaryAngularFourier ((carrier_slice_compact hc a).toSchwartzMap
    (hw.comp (carrier_slice_smooth a)))

private theorem compactPhysicalAngularFourierSlice_apply
    {w : ScalarCoordinates 3 → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (a : ℝ) (x : Space) :
    compactPhysicalAngularFourierSlice hw hc a x =
      (Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹) : ℂ) *
        scalarSpatialFourier w (a, (2 * Real.pi)⁻¹ • x) := by
  rw [compactPhysicalAngularFourierSlice, unitaryAngularFourier_apply, angularFourier,
    scalarSpatialFourier]
  rfl

/-- The angular Fourier slice of a compact physical test has the angular
Fourier transform of its physical time derivative as its time jet. -/
theorem hasDerivAt_compactPhysicalAngularFourierSlice
    {w : ScalarCoordinates 3 → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (a : ℝ) (x : Space) :
    HasDerivAt (fun t ↦ compactPhysicalAngularFourierSlice hw hc t x)
      (compactPhysicalAngularFourierSlice
        ((hw.fderiv_right (by simp)).clm_apply contDiff_const)
        (hc.fderiv_apply ℝ (1, 0)) a x) a := by
  simp_rw [compactPhysicalAngularFourierSlice_apply]
  exact (hasDerivAt_scalarSpatialFourier_time hw hc a ((2 * Real.pi)⁻¹ • x)).const_mul _

/-- The high Fourier displacement of a smooth compact physical spacetime
test is a Schwartz slice. The multiplier is allowed to be one out to infinity. -/
theorem exists_schwartz_positive_displacement_of_compact_test
    {w : ScalarCoordinates 3 → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {χ : ℝ → ℝ} {l b : ℝ} (hχ : ContDiff ℝ ∞ χ) (hχb : ∀ t, χ t ∈ Set.Icc (0 : ℝ) 1)
    (hz : ∀ t, t ≤ l → χ t = 0) (ho : ∀ t, b ≤ t → χ t = 1)
    (H a : ℝ) :
    ∃ f : S, ∀ x, f x = (carrierP χ H x : ℂ) *
      compactPhysicalAngularFourierSlice hw hc a x := by
  let u : S := (carrier_slice_compact hc a).toSchwartzMap (hw.comp (carrier_slice_smooth a))
  have hg := (hasTemperateGrowth_and_exists_lipschitzWith_highCutoff hχ hχb hz ho).1
  refine ⟨𝓕 (dilatedHighVelocitySlice χ H u), fun x ↦ ?_⟩
  rw [fourier_dilatedHighVelocitySlice hg, Complex.real_smul, compactPhysicalAngularFourierSlice]

/-- Absolute integration of an order-one midpoint kernel on Schwartz input.
The output is square integrable and its pairing with a Schwartz test is
absolutely integrable with respect to the product measure. -/
theorem schwartz_midpoint_kernel_integrable {P : Type*} [MeasurableSpace P]
    {σ : Measure P} [SFinite σ] {s : P → Space} {a : P → Space → ℂ} {B : P → ℝ}
    (hs : Measurable s) (ha : Measurable (Function.uncurry a))
    (hB : Measurable B) (hBi : Integrable B σ) (hB₀ : ∀ p, 0 ≤ B p)
    (hb : ∀ p x, ‖a p x‖ * (2 * J (s p)) ≤ B p * J x) (f : S) :
    let K := fun (x : Space) p ↦ a p (x - (1 / 2 : ℝ) • s p) * f (x - s p)
    MemLp (fun x ↦ ∫ p, K x p ∂σ) 2 volume ∧
      ∀ g : S, Integrable (fun p : P × Space ↦ K p.2 p.1 * star (g p.2)) (σ.prod volume) := by
  intro K
  let F (x : Space) := J x • f x
  have hF : Measurable F := lipschitzWith_japaneseBracket.continuous.measurable.smul
    f.continuous.measurable
  have hF₂ : MemLp F 2 volume := by
    simpa only [pow_one] using memLp_japaneseBracket_pow_smul_schwartz f 1
  have hK : Measurable (Function.uncurry K) := by
    exact (ha.comp (measurable_snd.prodMk
      (measurable_fst.sub (hs.comp measurable_snd |>.fun_const_smul _)))).mul
      (f.continuous.measurable.comp (measurable_fst.sub (hs.comp measurable_snd)))
  have hdom (x : Space) (p : P) : ‖K x p‖ ≤ B p * ‖F (x - s p)‖ := by
    have he : x - (1 / 2 : ℝ) • s p = (x - s p) + (1 / 2 : ℝ) • s p := by
      module
    have hj : J (x - (1 / 2 : ℝ) • s p) ≤ (2 * J (s p)) * J (x - s p) := by
      rw [he]
      simpa only [Real.rpow_one, abs_one] using
        japaneseBracket_add_smul_rpow_le (x - s p) (s p) (s := 1 / 2) (by norm_num) 1
    have hh := (hb p _).trans (mul_le_mul_of_nonneg_left hj (hB₀ p))
    have hp : 0 < 2 * J (s p) := by positivity [japaneseBracket_pos (s p)]
    have hA : ‖a p (x - (1 / 2 : ℝ) • s p)‖ ≤ B p * J (x - s p) := by
      apply le_of_mul_le_mul_right _ hp
      exact hh.trans_eq (by ring)
    simp only [K, F, norm_mul, norm_smul, Real.norm_of_nonneg (japaneseBracket_pos _).le,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)
  obtain ⟨hi, hOp, _⟩ := memLp_integral_of_norm_le_parametric_shift hs hK hB hBi hB₀ hF hF₂ hdom
  let G (x : Space) (p : P) := (‖K x p‖ : ℂ)
  have hG : Measurable (Function.uncurry G) :=
    Complex.continuous_ofReal.measurable.comp hK.norm
  have hGn (x : Space) (p : P) : ‖G x p‖ = ‖K x p‖ := by
    simp only [G, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  obtain ⟨_, hAbs, _⟩ := memLp_integral_of_norm_le_parametric_shift hs hG hB hBi hB₀ hF hF₂
    (fun x p ↦ (hGn x p).trans_le (hdom x p))
  refine ⟨hOp, fun g ↦ ?_⟩
  let L (p : Space × P) := K p.1 p.2 * star (g p.1)
  have hL : Measurable L :=
    hK.mul (Complex.continuous_conj.measurable.comp (g.continuous.measurable.comp measurable_fst))
  have hLi : Integrable L ((volume : Measure Space).prod σ) := by
    apply (integrable_prod_iff hL.aestronglyMeasurable).mpr
    refine ⟨hi.mono fun x hx ↦ hx.mul_const (star (g x)), ?_⟩
    have hInt := hAbs.norm.integrable_mul (g.memLp 2 (by norm_num) volume).norm
    refine hInt.congr (.of_forall fun x ↦ ?_)
    simp only [L, G, Pi.mul_apply, norm_mul, norm_star, integral_mul_const,
      integral_complex_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact hLi.swap

/-- An absolutely continuous shift measure with Schwartz density in modulus
has the sixth absolute shift moment used by the displacement equation. This
applies in particular to Fourier transforms of smooth compact coefficients. -/
theorem integrable_weylPairMoment_of_schwartz_density (g : S) :
    Integrable W ((volume : Measure Space).withDensity (fun z ↦ ENNReal.ofReal ‖g z‖)) := by
  have hm := g.continuous.measurable.norm.ennreal_ofReal
  refine (integrable_withDensity_iff_integrable_smul₀' hm.aemeasurable
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mpr ?_
  have hi := ((weighted_l1_moment_le 6 g.continuous.aestronglyMeasurable
    (integrable_schwartz_weighted_sq g 8)).1).const_mul (2 ^ (6 : ℕ) : ℝ)
  refine hi.mono' (hm.ennreal_toReal.smul (continuous_weylPairMoment 0 0).measurable).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  have hj : J z ≤ 1 + ‖z‖ := by
    simpa [japaneseBracket] using japaneseBracket_add_le (0 : Space) z
  change ‖(ENNReal.ofReal ‖g z‖).toReal • W z‖ ≤ _
  rw [ENNReal.toReal_ofReal (norm_nonneg _), smul_eq_mul,
    Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (weylPairMoment_nonneg 0 0 z))]
  simp only [weylPairMoment, sub_self, abs_zero, add_zero]
  rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]
  calc
    _ ≤ ‖g z‖ * ((2 : ℝ) ^ (6 : ℕ) * (1 + ‖z‖) ^ (6 : ℕ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (japaneseBracket_pos z).le hj _) (by positivity)) (norm_nonneg _)
    _ = _ := by ring

private theorem norm_shift_le_double_bracket (z : Space) : ‖z‖ ≤ 2 * J z :=
  (norm_le_japaneseBracket z).trans (by linarith only [japaneseBracket_pos z])

private theorem integrable_double_bracket_pow {σ : Measure Space}
    (hσ : Integrable W σ) (k : ℕ) (hk : k ≤ 6) :
    Integrable (fun z : Space ↦ (2 * J z) ^ k) σ := by
  refine hσ.mono' ((lipschitzWith_japaneseBracket.continuous.const_mul 2).pow k).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity [japaneseBracket_pos z]), ← Real.rpow_natCast]
  simpa only [weylPairMoment, sub_self, abs_zero, add_zero] using
    Real.rpow_le_rpow_of_exponent_le (one_le_double_bracket z)
      (show (k : ℝ) ≤ 6 by exact_mod_cast hk)

private theorem order_one_midpoint_integrals {P : Type*} [MeasurableSpace P]
    {σ : Measure P} [SFinite σ] {s : P → Space} {a : P → Space → ℂ} {B : P → ℝ}
    (hs : Measurable s) (ha : Measurable (Function.uncurry a))
    (hB : Measurable B) (hBi : Integrable (fun p ↦ B p * (2 * J (s p))) σ)
    (hB₀ : ∀ p, 0 ≤ B p) (hb : ∀ p x, ‖a p x‖ ≤ B p * J x) (f : S) :
    (∀ x, Integrable (fun p ↦ a p x) σ) ∧
    MemLp (fun x ↦ ∫ p, a p (x - (1 / 2 : ℝ) • s p) * f (x - s p) ∂σ) 2 volume ∧
    ∀ g : S, Integrable (fun p : P × Space ↦
      a p.1 (p.2 - (1 / 2 : ℝ) • s p.1) * (f (p.2 - s p.1) * star (g p.2))) (σ.prod volume) := by
  have hB' : Integrable B σ := hBi.mono' hB.aestronglyMeasurable (.of_forall fun p ↦ by
    rw [Real.norm_of_nonneg (hB₀ p)]
    exact le_mul_of_one_le_right (hB₀ p) (one_le_double_bracket (s p)))
  refine ⟨fun x ↦ (hB'.mul_const (J x)).mono'
    (ha.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (.of_forall fun p ↦ hb p x), ?_⟩
  obtain ⟨hm, hp⟩ := schwartz_midpoint_kernel_integrable
    (B := fun p ↦ B p * (2 * J (s p))) hs ha
    (hB.mul ((lipschitzWith_japaneseBracket.continuous.measurable.comp hs).const_mul 2)) hBi
    (fun p ↦ mul_nonneg (hB₀ p) (by positivity [japaneseBracket_pos (s p)]))
    (fun p x ↦ (mul_le_mul_of_nonneg_right (hb p x)
      (by positivity [japaneseBracket_pos (s p)])).trans_eq (by ring)) f
  exact ⟨hm, fun g ↦ (hp g).congr (.of_forall fun _ ↦ mul_assoc _ _ _)⟩

private theorem integrable_order_one_single_weight {σ : Measure Space}
    (hσ : Integrable W σ) (C : ℝ) :
    Integrable (fun z : Space ↦ C * (2 * J z)) σ := by
  simpa only [pow_one] using (integrable_double_bracket_pow hσ 1 (by decide)).const_mul C

private theorem integrable_order_one_pair_weight {μ ν : Measure Space}
    (hμ : Integrable W μ) (hν : Integrable W ν) {B : Space × Space → ℝ}
    (hB : Measurable B) (hB₀ : ∀ p, 0 ≤ B p) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ p, B p ≤ C * ((2 * J p.1) * (2 * J p.2))) :
    Integrable (fun p : Space × Space ↦ B p * (2 * J (p.1 + p.2))) (μ.prod ν) := by
  have hi := ((integrable_double_bracket_pow hμ 2 (by decide)).mul_prod
    (integrable_double_bracket_pow hν 2 (by decide))).const_mul C
  refine hi.mono' (hB.mul ((lipschitzWith_japaneseBracket.continuous.measurable.comp
    (measurable_fst.add measurable_snd)).const_mul 2)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
  have hj : 2 * J (p.1 + p.2) ≤ (2 * J p.1) * (2 * J p.2) := by
    calc
      _ ≤ 2 * ((2 * J p.2) * J p.1) :=
        mul_le_mul_of_nonneg_left (japaneseBracket_add_le_mul _ _) (by norm_num)
      _ = _ := by ring
  rw [Real.norm_of_nonneg (by positivity [hB₀ p, japaneseBracket_pos (p.1 + p.2)])]
  calc
    _ ≤ (C * ((2 * J p.1) * (2 * J p.2))) * ((2 * J p.1) * (2 * J p.2)) :=
      mul_le_mul (hb p) hj (by positivity [japaneseBracket_pos (p.1 + p.2)])
        (by positivity [japaneseBracket_pos p.1, japaneseBracket_pos p.2])
    _ = _ := by ring

private theorem measurable_order_one_poisson {d q : Space → Space → ℂ}
    (hd : WeylAmplitudeBounds d 1) (hq : WeylAmplitudeBounds q 1) :
    Measurable (Function.uncurry (weylPairPoissonAmplitude d q)) := by
  have hm := (measurable_weyl_pair_taylor hd hq).sub
    ((measurable_weyl_pair_taylor hq hd).comp
      ((measurable_swap.comp measurable_fst).prodMk measurable_snd))
  have he : Function.uncurry (weylPairPoissonAmplitude d q) =
      fun p : (Space × Space) × Space ↦
        (weylPairTaylorAmplitude d q p.1 p.2 -
          weylPairTaylorAmplitude q d p.1.swap p.2) * Complex.I := by
    funext p
    rw [(weyl_pair_taylor_sub_swap d q p.1 p.2).2, div_mul_cancel₀ _ Complex.I_ne_zero]
    rfl
  rw [he]
  exact hm.mul measurable_const

private theorem norm_order_one_poisson_le {d q : Space → Space → ℂ}
    (hd : WeylAmplitudeBounds d 1) (hq : WeylAmplitudeBounds q 1) (p : Space × Space) (x : Space) :
    ‖weylPairPoissonAmplitude d q p x‖ ≤
      (hd.C₁ * hq.C₀ * ‖p.2‖ + hd.C₀ * hq.C₁ * ‖p.1‖) * J x := by
  have hd₀ : ‖d p.1 x‖ ≤ hd.C₀ * J x := by simpa only [Real.rpow_one] using hd.norm_le p.1 x
  have hq₀ : ‖q p.2 x‖ ≤ hq.C₀ * J x := by simpa only [Real.rpow_one] using hq.norm_le p.2 x
  have hd₁ : ‖fderiv ℝ (d p.1) x p.2‖ ≤ hd.C₁ * ‖p.2‖ :=
    ((fderiv ℝ (d p.1) x).le_opNorm p.2).trans (mul_le_mul_of_nonneg_right
      (by simpa only [sub_self, Real.rpow_zero, mul_one] using hd.norm_fderiv_le p.1 x)
      (norm_nonneg _))
  have hq₁ : ‖fderiv ℝ (q p.2) x p.1‖ ≤ hq.C₁ * ‖p.1‖ :=
    ((fderiv ℝ (q p.2) x).le_opNorm p.1).trans (mul_le_mul_of_nonneg_right
      (by simpa only [sub_self, Real.rpow_zero, mul_one] using hq.norm_fderiv_le p.2 x)
      (norm_nonneg _))
  apply (norm_sub_le _ _).trans
  simp only [norm_mul, Complex.norm_I, one_mul]
  exact (add_le_add (mul_le_mul hd₁ hq₀ (norm_nonneg _) ((norm_nonneg _).trans hd₁))
    (mul_le_mul hd₀ hq₁ (norm_nonneg _) ((norm_nonneg _).trans hd₀))).trans_eq (by ring)

/-- Finite shift moments and order-one amplitude bounds supply the absolute
Schwartz pairings and local integrability for principal-symbol factorization. -/
theorem ae_weyl_metric_factor_principal_schwartz
    {μ ρ ν : Measure Space} [SFinite μ] [SFinite ρ] [SFinite ν]
    {d r q qt : Space → Space → ℂ} (f : S)
    (hd : WeylAmplitudeBounds d 1) (hr : WeylAmplitudeBounds r 0)
    (hq : WeylAmplitudeBounds q 1) (hμ : Integrable W μ) (hρ : Integrable W ρ)
    (hν : Integrable W ν) (hqm : Measurable (Function.uncurry qt))
    {C : ℝ} (hC : ∀ z x, ‖qt z x‖ ≤ C * J x)
    (hrRec : ∀ η y, weylShiftSymbol ρ r y η = metricLogRateSymbol μ ν d q qt y η)
    (hqNonzero : ∀ η y, weylShiftSymbol ν q y η ≠ 0) :
    (weylFourierOp ν qt f + weylPairIntegral μ ν (weylPairPoissonAmplitude d q) f)
      =ᵐ[volume] weylPairIntegral ρ ν (fun p η ↦ r p.1 η * q p.2 η) f := by
  have hC₀ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC 0 0)) (japaneseBracket_pos 0)
  have hd₀ := nonneg_of_le_bracket (hd.norm_le 0 0) (norm_nonneg _)
  have hd₁ := nonneg_of_le_bracket (hd.norm_fderiv_le 0 0) (norm_nonneg _)
  have hq₀ := nonneg_of_le_bracket (hq.norm_le 0 0) (norm_nonneg _)
  have hq₁ := nonneg_of_le_bracket (hq.norm_fderiv_le 0 0) (norm_nonneg _)
  have hr₀ := nonneg_of_le_bracket (hr.norm_le 0 0) (norm_nonneg _)
  obtain ⟨ht, ht₂, htp⟩ := order_one_midpoint_integrals (σ := ν) (s := id) (a := qt)
    measurable_id hqm measurable_const (integrable_order_one_single_weight hν C)
    (fun _ ↦ hC₀) hC f
  obtain ⟨hqI, _, _⟩ := order_one_midpoint_integrals (σ := ν) (s := id) (a := q)
    measurable_id hq.measurable measurable_const (integrable_order_one_single_weight hν hq.C₀)
    (fun _ ↦ hq₀) (fun z x ↦ by simpa only [Real.rpow_one] using hq.norm_le z x) f
  have hrI (x : Space) : Integrable (fun z ↦ r z x) ρ := by
    refine ((integrable_order_one_single_weight hρ hr.C₀)).mono'
      (hr.measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    exact (by simpa only [Real.rpow_zero, mul_one] using hr.norm_le z x :
      ‖r z x‖ ≤ hr.C₀).trans (le_mul_of_one_le_right hr₀ (one_le_double_bracket z))
  let s (p : Space × Space) := p.1 + p.2
  have hs : Measurable s := measurable_fst.add measurable_snd
  let B (p : Space × Space) := hd.C₁ * hq.C₀ * ‖p.2‖ + hd.C₀ * hq.C₁ * ‖p.1‖
  have hBm : Measurable B := by dsimp only [B]; fun_prop
  have hB₀ (p : Space × Space) : 0 ≤ B p := by dsimp only [B]; positivity
  have hBi : Integrable (fun p ↦ B p * (2 * J (s p))) (μ.prod ν) := by
    apply integrable_order_one_pair_weight hμ hν hBm hB₀ (hd.C₁ * hq.C₀ + hd.C₀ * hq.C₁)
      (by positivity)
    intro p
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left ((norm_shift_le_double_bracket p.2).trans
      (le_mul_of_one_le_left (by positivity [japaneseBracket_pos p.2]) (one_le_double_bracket p.1)))
      (mul_nonneg hd₁ hq₀)) (mul_le_mul_of_nonneg_left ((norm_shift_le_double_bracket p.1).trans
      (le_mul_of_one_le_right (by positivity [japaneseBracket_pos p.1]) (one_le_double_bracket p.2)))
      (mul_nonneg hd₀ hq₁))
  obtain ⟨hb, hb₂, hbp⟩ := order_one_midpoint_integrals hs (measurable_order_one_poisson hd hq)
    hBm hBi hB₀ (norm_order_one_poisson_le hd hq) f
  let A (p : Space × Space) (x : Space) := r p.1 x * q p.2 x
  have hAm : Measurable (Function.uncurry A) :=
    (hr.measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hq.measurable.comp (measurable_fst.snd.prodMk measurable_snd))
  have hA (p : Space × Space) (x : Space) : ‖A p x‖ ≤ (hr.C₀ * hq.C₀) * J x := by
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (by simpa only [Real.rpow_zero, mul_one] using hr.norm_le p.1 x)
      (by simpa only [Real.rpow_one] using hq.norm_le p.2 x) (norm_nonneg _) hr₀
  have hAi : Integrable (fun p ↦ (hr.C₀ * hq.C₀) * (2 * J (s p))) (ρ.prod ν) :=
    integrable_order_one_pair_weight hρ hν measurable_const (fun _ ↦ mul_nonneg hr₀ hq₀)
      _ (mul_nonneg hr₀ hq₀) (fun p ↦ le_mul_of_one_le_right (mul_nonneg hr₀ hq₀)
        (one_le_mul_of_one_le_of_one_le (one_le_double_bracket p.1) (one_le_double_bracket p.2)))
  obtain ⟨_, ha₂, hap⟩ := order_one_midpoint_integrals hs hAm measurable_const hAi
    (fun _ ↦ mul_nonneg hr₀ hq₀) hA f
  exact ae_weyl_metric_factor_principal f hrRec hqNonzero ht hb hrI hqI htp hbp hap
    (ht₂.locallyIntegrable (by norm_num)) (hb₂.locallyIntegrable (by norm_num))
    (ha₂.locallyIntegrable (by norm_num))

private theorem order_one_weyl_pointwise {σ : Measure Space} [SFinite σ]
    {q : Space → Space → ℂ} {u : Space → ℂ} {C D : ℝ} (k : ℕ) (hk : k + 1 ≤ 6)
    (hq : Measurable (Function.uncurry q)) (hu : Measurable u)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hqb : ∀ z x, ‖q z x‖ ≤ C * J x) (hub : ∀ x, ‖u x‖ ≤ D * J x ^ k)
    (hσ : Integrable W σ) :
    Measurable (weylFourierOp σ q u) ∧
    (∀ x, Integrable (fun z ↦ q z (x - (1 / 2 : ℝ) • z) * u (x - z)) σ) ∧
    ∀ x, ‖weylFourierOp σ q u x‖ ≤
      (C * D * ∫ z : Space, (2 * J z) ^ (k + 1) ∂σ) * J x ^ (k + 1) := by
  let K (x z : Space) := q z (x - (1 / 2 : ℝ) • z) * u (x - z)
  have hK : Measurable (Function.uncurry K) :=
    (hq.comp (measurable_snd.prodMk (measurable_fst.sub (measurable_snd.fun_const_smul _)))).mul
      (hu.comp (measurable_fst.sub measurable_snd))
  have hB (x z : Space) (t : ℝ) (ht : |t| ≤ 1) : J (x - t • z) ≤ (2 * J z) * J x := by
    simpa only [Real.rpow_one, abs_one, neg_smul, ← sub_eq_add_neg] using
      japaneseBracket_add_smul_rpow_le x z (s := -t) (by simpa only [abs_neg] using ht) 1
  have hi := integrable_double_bracket_pow hσ (k + 1) hk
  have hdom (x z : Space) :
      ‖K x z‖ ≤ (C * D * J x ^ (k + 1)) * (2 * J z) ^ (k + 1) := by
    have hm := hB x z (1 / 2) (by norm_num)
    have hn : J (x - z) ≤ (2 * J z) * J x := by simpa only [one_smul] using hB x z 1 (by norm_num)
    calc
      ‖K x z‖ ≤ (C * ((2 * J z) * J x)) * (D * ((2 * J z) * J x) ^ k) := by
        change ‖q z (x - (1 / 2 : ℝ) • z) * u (x - z)‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul ((hqb _ _).trans (mul_le_mul_of_nonneg_left hm hC))
          ((hub _).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (japaneseBracket_pos _).le hn _) hD)) (norm_nonneg _)
          (by positivity [japaneseBracket_pos x, japaneseBracket_pos z])
      _ = _ := by rw [pow_succ, pow_succ (2 * J z), mul_pow]; ring
  exact ⟨hK.stronglyMeasurable.integral_prod_right'.measurable,
    fun x ↦ (hi.const_mul _).mono' (hK.comp measurable_prodMk_left).aestronglyMeasurable
      (.of_forall (hdom x)), fun x ↦
    (norm_integral_le_of_norm_le (hi.const_mul (C * D * J x ^ (k + 1)))
      (.of_forall (hdom x))).trans_eq (by rw [integral_const_mul]; ring)⟩

private theorem order_one_comp_and_taylor {μ ν : Measure Space}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q d : Space → Space → ℂ} (hq : WeylAmplitudeBounds q 1)
    (hd : WeylAmplitudeBounds d 1) (hμ : Integrable W μ) (hν : Integrable W ν)
    (f : S) (x : Space) :
    (weylFourierOp μ q (weylFourierOp ν d f) x =
      weylPairIntegral μ ν (weylPairTaylorAmplitude q d) f x +
        weylPairIntegral μ ν (weylPairRemainderAmplitude q d) f x) ∧
    Integrable (fun p : Space × Space ↦ weylPairTaylorAmplitude q d p
      (x - (1 / 2 : ℝ) • (p.1 + p.2)) * f (x - (p.1 + p.2))) (μ.prod ν) := by
  have hone : (1 : ℝ) ∈ Set.Icc (-2 : ℝ) 3 := by norm_num [Set.mem_Icc]
  have hm : (1 : ℝ) + 1 - 2 = 0 := by norm_num
  have hμ' : Integrable (weylPairMoment 0 (1 + 1 - 2)) μ := hm.symm ▸ hμ
  have hν' : Integrable (weylPairMoment 0 (1 + 1 - 2)) ν := hm.symm ▸ hν
  have hf := f.continuous.measurable
  have hb := f.norm_le_seminorm ℝ
  have hc := nonneg_of_le_bracket (hq.norm_le 0 0) (norm_nonneg _)
  have hc' := nonneg_of_le_bracket (hd.norm_le 0 0) (norm_nonneg _)
  have hq' := amplitude_polynomial_growth hq hone.2
  have hd' := amplitude_polynomial_growth hd hone.2
  have hμ₆ := integrable_norm_moment_of_pair_moment hμ (d := 3 + 3) (by decide)
  have hν₃ := integrable_norm_moment_of_pair_moment hν (d := 3) (by decide)
  have hi := integrable_weyl_compose_integrand (μ := μ) (ν := ν)
    hq.measurable hd.measurable hf hc hc' hq' hd' hb hμ₆ hν₃ x
  have hr := integrable_weyl_midpoint_remainder hq hd hone hone hμ' hν' hf hb x
  have ht := integrable_weyl_taylor_of_integrable q d f x hi hr
  refine ⟨?_, ht⟩
  rw [weyl_fourier_op_comp hq.measurable hd.measurable hf hc hc' hq' hd' hb hμ₆ hν₃ x,
    weylPairIntegral, weylPairIntegral, ← integral_add ht hr]
  apply integral_congr_ae
  exact .of_forall fun p ↦ by dsimp only [weylPairRemainderAmplitude]; ring

/-- The scalar commutator of two order-one Weyl operators has the exact
Poisson term and quadratic Taylor remainder on a Schwartz Fourier slice. -/
theorem weyl_fourier_commutator_expansion_schwartz {μ ν : Measure Space}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q d : Space → Space → ℂ} (hq : WeylAmplitudeBounds q 1)
    (hd : WeylAmplitudeBounds d 1) (hμ : Integrable W μ) (hν : Integrable W ν)
    (f : S) (x : Space) :
    weylFourierOp μ q (weylFourierOp ν d f) x -
      weylFourierOp ν d (weylFourierOp μ q f) x =
      weylPairIntegral μ ν (fun p y ↦ weylPairPoissonAmplitude q d p y / Complex.I) f x +
        weylCommutatorRemainder μ ν q d f x := by
  obtain ⟨h, hi⟩ := order_one_comp_and_taylor hq hd hμ hν f x
  obtain ⟨h', hi'⟩ := order_one_comp_and_taylor hd hq hν hμ f x
  have hswap := weyl_pair_integral_sub_swap (weylPairTaylorAmplitude q d)
    (weylPairTaylorAmplitude d q) f x hi hi'
  simp_rw [(weyl_pair_taylor_sub_swap q d _ _).2] at hswap
  rw [h, h', ← hswap, weylCommutatorRemainder]
  ring

private theorem weyl_fourier_drift_commutator_schwartz {μ ν : Measure Space}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a : ℝ}
    {d q : ℝ → Space → Space → ℂ} {qt : Space → Space → ℂ} {v : ℝ → Space → ℂ}
    (hd : WeylAmplitudeBounds (d a) 1) (hq : WeylAmplitudeBounds (q a) 1)
    (hμ : Integrable (weylPairMoment 0 0) μ) (hν : Integrable (weylPairMoment 0 0) ν)
    (f : S) (hf : v a = (f : Space → ℂ))
    (ht : ∀ x, HasDerivAt (fun t ↦ weylFourierOp ν (q t) (v t) x)
      (weylFourierOp ν qt (v a) x +
        weylFourierOp ν (q a) (fun ξ ↦ deriv (fun t ↦ v t ξ) a) x) a)
    (hvt : ∀ x, Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) *
      deriv (fun t ↦ v t (x - z)) a) ν)
    (hvd : ∀ x, Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) *
      weylFourierOp μ (d a) (v a) (x - z)) ν) :
    ∀ x, weylFourierDrift μ d (fun t ↦ weylFourierOp ν (q t) (v t)) a x -
        weylFourierOp ν (q a) (weylFourierDrift μ d v a) x =
      weylFourierOp ν qt (v a) x +
        weylPairIntegral μ ν (weylPairPoissonAmplitude (d a) (q a)) (v a) x +
        Complex.I * weylCommutatorRemainder μ ν (d a) (q a) (v a) x := by
  intro x
  have he := weyl_fourier_commutator_expansion_schwartz hd hq hμ hν f x
  rw [← hf] at he
  have hlinear : weylFourierOp ν (q a) (weylFourierDrift μ d v a) x =
      weylFourierOp ν (q a) (fun ξ ↦ deriv (fun t ↦ v t ξ) a) x +
        Complex.I * weylFourierOp ν (q a) (weylFourierOp μ (d a) (v a)) x := by
    let F (z : Space) := q a z (x - (1 / 2 : ℝ) • z) * deriv (fun t ↦ v t (x - z)) a
    let G (z : Space) := q a z (x - (1 / 2 : ℝ) • z) *
      weylFourierOp μ (d a) (v a) (x - z)
    calc
      _ = ∫ z, F z + Complex.I * G z ∂ν := by
        apply integral_congr_ae
        exact .of_forall fun z ↦ by simp only [F, G, weylFourierDrift]; ring
      _ = _ := by rw [integral_add (hvt x) ((hvd x).const_mul Complex.I), integral_const_mul]; rfl
  have hpoisson :
      Complex.I * weylPairIntegral μ ν
        (fun p ξ ↦ weylPairPoissonAmplitude (d a) (q a) p ξ / Complex.I) (v a) x =
      weylPairIntegral μ ν (weylPairPoissonAmplitude (d a) (q a)) (v a) x := by
    simp only [weylPairIntegral, ← integral_const_mul, ← mul_assoc]
    apply integral_congr_ae
    exact .of_forall fun _ ↦ by dsimp only; rw [mul_div_cancel₀ _ Complex.I_ne_zero]
  rw [weylFourierDrift, (ht x).deriv, hlinear]
  have he' := congrArg (Complex.I * ·) he
  rw [mul_sub, mul_add, hpoisson] at he'
  linear_combination he'

/-- The exact first row of the positive-frequency state on Schwartz Fourier
slices. The drift error is the moving-cutoff term acted on by the dispersion
plus the metric drift factor remainder. -/
theorem ae_positiveFrequencyState_displacement_drift_schwartz
    {μ ρ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    {a : ℝ} {d q : ℝ → Space → Space → ℂ} {r qt : Space → Space → ℂ}
    {χ : ℝ → ℝ} {h δ : ℝ} (hχ : Differentiable ℝ χ)
    (w : ℝ → Space → ℂ)
    (hwd : ∀ x, DifferentiableAt ℝ (fun t ↦ w t x) a)
    (hdw : ∀ x, Integrable (fun z ↦ d a z (x - (1 / 2 : ℝ) • z) * w a (x - z)) μ)
    (hdP : ∀ x, Integrable (fun z ↦ d a z (x - (1 / 2 : ℝ) • z) *
      ((carrierP χ (carrierScale h δ a) (x - z) : ℂ) * w a (x - z))) μ)
    (f : S)
    (hf : ∀ x, f x = (carrierP χ (carrierScale h δ a) x : ℂ) * w a x)
    (hd : WeylAmplitudeBounds (d a) 1) (hr : WeylAmplitudeBounds r 0)
    (hq : WeylAmplitudeBounds (q a) 1)
    (hμ : Integrable (weylPairMoment 0 0) μ) (hρ : Integrable (weylPairMoment 0 0) ρ) (hν : Integrable (weylPairMoment 0 0) ν)
    (ht : let v := fun t x ↦ (carrierP χ (carrierScale h δ t) x : ℂ) * w t x
       ∀ x, HasDerivAt (fun t ↦ weylFourierOp ν (q t) (v t) x)
      (weylFourierOp ν qt (v a) x +
        weylFourierOp ν (q a) (fun ξ ↦ deriv (fun t ↦ v t ξ) a) x) a)
    (hvt : let v := fun t x ↦ (carrierP χ (carrierScale h δ t) x : ℂ) * w t x
       ∀ x, Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) *
      deriv (fun t ↦ v t (x - z)) a) ν)
    (hvd : ∀ x, Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) *
      weylFourierOp μ (d a) f (x - z)) ν)
    (hrRec : ∀ η y, weylShiftSymbol ρ r y η = metricLogRateSymbol μ ν (d a) (q a) qt y η)
    (hqNonzero : ∀ η y, weylShiftSymbol ν (q a) y η ≠ 0)
    (hqm : Measurable (Function.uncurry qt)) {C : ℝ}
    (hC : ∀ z x, ‖qt z x‖ ≤ C * J x)
    (hvel : ∀ x, Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) *
      ((carrierP χ (carrierScale h δ a) (x - z) : ℂ) *
        weylFourierDrift μ d w a (x - z))) ν)
    (hcut : ∀ x, Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) *
      positiveCutoffDrift μ (carrierScale h δ a) δ χ (d a) (w a) (x - z)) ν) :
    let Z := fun t ↦ positiveFrequencyState ν (q t) χ (carrierScale h δ t) (w t)
      (weylFourierDrift μ d w t)
    let v := fun t x ↦ (carrierP χ (carrierScale h δ t) x : ℂ) * w t x
    weylFourierDrift μ d (fun t ↦ (Z t).1) a =ᵐ[volume]
      weylFourierOp ν (q a) (Z a).2 + weylFourierOp ρ r (Z a).1 +
        (weylFourierOp ν (q a)
          (positiveCutoffDrift μ (carrierScale h δ a) δ χ (d a) (w a)) +
        metricDriftFactorRemainder μ ρ ν (d a) r (q a) (v a)) := by
  intro Z v
  have hf' : v a = (f : Space → ℂ) := funext fun x ↦ (hf x).symm
  have hp := ae_weyl_metric_factor_principal_schwartz f hd hr hq hμ hρ hν hqm hC
    hrRec hqNonzero
  rw [← hf'] at hp
  have hfac : (fun x ↦ weylFourierDrift μ d (fun t ↦ weylFourierOp ν (q t) (v t)) a x -
      weylFourierOp ν (q a) (weylFourierDrift μ d v a) x) =ᵐ[volume]
      weylFourierOp ρ r (weylFourierOp ν (q a) (v a)) +
        metricDriftFactorRemainder μ ρ ν (d a) r (q a) (v a) := by
    filter_upwards [hp] with x hx
    rw [Pi.add_apply] at hx ⊢
    rw [weyl_fourier_drift_commutator_schwartz hd hq hμ hν f hf' ht hvt
        (by simpa only [hf'] using hvd) x, hx,
      weyl_fourier_metric_factor_eq hr hq hρ hν (hf'.symm ▸ f.continuous.measurable)
        (by rw [hf']; exact f.norm_le_seminorm ℝ) x, metricDriftFactorRemainder]
    ring
  have hc (x : Space) : weylFourierDrift μ d v a x =
      (Z a).2 x + positiveCutoffDrift μ (carrierScale h δ a) δ χ (d a) (w a) x := by
    have he := weylFourierDrift_carrierP_sub hχ (h := h) (δ := δ) d w x
      (hwd x) (hdw x) (hdP x)
    have he' := sub_eq_iff_eq_add.mp he
    rw [add_comm] at he'
    exact he'
  have hsplit (x : Space) :
      weylFourierOp ν (q a) (weylFourierDrift μ d v a) x =
        weylFourierOp ν (q a) (Z a).2 x +
          weylFourierOp ν (q a)
            (positiveCutoffDrift μ (carrierScale h δ a) δ χ (d a) (w a)) x := by
    simp only [weylFourierOp, hc, mul_add]
    exact integral_add (hvel x) (hcut x)
  filter_upwards [hfac] with x hx
  simp only [Pi.add_apply] at hx ⊢
  rw [hsplit x] at hx
  change weylFourierDrift μ d (fun t ↦ (Z t).1) a x - _ = _ at hx
  have hZ : weylFourierOp ν (q a) (v a) = (Z a).1 := by
    congr 1
  rw [hZ] at hx
  linear_combination hx

/-- The positive-frequency displacement equation for a Schwartz spatial
slice and its Schwartz time jet. All midpoint and pairing integrals at the
given time follow from the amplitude bounds and absolute shift moments. -/
theorem ae_positiveFrequencyState_displacement_drift_of_schwartz_jet
    {μ ρ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    {a : ℝ} {d q : ℝ → Space → Space → ℂ} {r qt : Space → Space → ℂ}
    {χ : ℝ → ℝ} {h δ : ℝ} (hχ : Differentiable ℝ χ)
    {L : ℝ≥0} (hL : LipschitzWith L χ) (hχ₁ : ∀ t, |χ t| ≤ 1)
    (w : ℝ → Space → ℂ)
    (u uₜ : S) (hu : w a = (u : Space → ℂ))
    (hut : ∀ x, HasDerivAt (fun t ↦ w t x) (uₜ x) a)
    (f : S)
    (hf : ∀ x, f x = (carrierP χ (carrierScale h δ a) x : ℂ) * w a x)
    (hd : WeylAmplitudeBounds (d a) 1) (hr : WeylAmplitudeBounds r 0)
    (hq : WeylAmplitudeBounds (q a) 1)
    (hμ : Integrable (weylPairMoment 0 0) μ) (hρ : Integrable (weylPairMoment 0 0) ρ) (hν : Integrable (weylPairMoment 0 0) ν)
    (ht : let v := fun t x ↦ (carrierP χ (carrierScale h δ t) x : ℂ) * w t x
       ∀ x, HasDerivAt (fun t ↦ weylFourierOp ν (q t) (v t) x)
      (weylFourierOp ν qt (v a) x +
        weylFourierOp ν (q a) (fun ξ ↦ deriv (fun t ↦ v t ξ) a) x) a)
    (hrRec : ∀ η y, weylShiftSymbol ρ r y η = metricLogRateSymbol μ ν (d a) (q a) qt y η)
    (hqNonzero : ∀ η y, weylShiftSymbol ν (q a) y η ≠ 0)
    (hqm : Measurable (Function.uncurry qt)) {C : ℝ}
    (hC : ∀ z x, ‖qt z x‖ ≤ C * J x) :
    let Z := fun t ↦ positiveFrequencyState ν (q t) χ (carrierScale h δ t) (w t)
      (weylFourierDrift μ d w t)
    let v := fun t x ↦ (carrierP χ (carrierScale h δ t) x : ℂ) * w t x
    weylFourierDrift μ d (fun t ↦ (Z t).1) a =ᵐ[volume]
      weylFourierOp ν (q a) (Z a).2 + weylFourierOp ρ r (Z a).1 +
        (weylFourierOp ν (q a)
          (positiveCutoffDrift μ (carrierScale h δ a) δ χ (d a) (w a)) +
        metricDriftFactorRemainder μ ρ ν (d a) r (q a) (v a)) := by
  let H := carrierScale h δ a
  let P (x : Space) : ℂ := carrierP χ H x
  let v (t : ℝ) (x : Space) := (carrierP χ (carrierScale h δ t) x : ℂ) * w t x
  have hm : Measurable (fun x : Space ↦ H * J x) :=
    lipschitzWith_japaneseBracket.continuous.measurable.const_mul H
  have hPm : Measurable P := (hχ.continuous.measurable.comp hm).complex_ofReal
  have hP₁ (x : Space) : ‖P x‖ ≤ 1 := by
    simpa only [P, carrierP, Complex.norm_real, Real.norm_eq_abs] using hχ₁ (H * J x)
  have hd₀ := nonneg_of_le_bracket (hd.norm_le 0 0) (norm_nonneg _)
  have hq₀ := nonneg_of_le_bracket (hq.norm_le 0 0) (norm_nonneg _)
  have hdB (z x : Space) : ‖d a z x‖ ≤ hd.C₀ * J x := by
    simpa only [Real.rpow_one] using hd.norm_le z x
  have hqB (z x : Space) : ‖q a z x‖ ≤ hq.C₀ * J x := by
    simpa only [Real.rpow_one] using hq.norm_le z x
  let B := SchwartzMap.seminorm ℝ 0 0 u
  let Bₜ := SchwartzMap.seminorm ℝ 0 0 uₜ
  have hB : 0 ≤ B := (norm_nonneg _).trans (u.norm_le_seminorm ℝ 0)
  have hBₜ : 0 ≤ Bₜ := (norm_nonneg _).trans (uₜ.norm_le_seminorm ℝ 0)
  let D := hd.C₀ * B * ∫ z : Space, (2 * J z) ^ (0 + 1 : ℕ) ∂μ
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hd₀ hB)
    (integral_nonneg fun z ↦ pow_nonneg (by positivity [japaneseBracket_pos z]) _)
  obtain ⟨hdu, hiu, hdn⟩ := order_one_weyl_pointwise (σ := μ) 0 (by decide)
    hd.measurable u.continuous.measurable hd₀ hB hdB
    (by simpa only [pow_zero, mul_one] using u.norm_le_seminorm ℝ) hμ
  let F := SchwartzMap.seminorm ℝ 0 0 f
  have hF : 0 ≤ F := (norm_nonneg _).trans (f.norm_le_seminorm ℝ 0)
  obtain ⟨hdf, hif, hdfn⟩ := order_one_weyl_pointwise (σ := μ) 0 (by decide)
    hd.measurable f.continuous.measurable hd₀ hF hdB
    (by simpa only [pow_zero, mul_one] using f.norm_le_seminorm ℝ) hμ
  have hDF : 0 ≤ hd.C₀ * F * ∫ z : Space, (2 * J z) ^ (0 + 1 : ℕ) ∂μ :=
    mul_nonneg (mul_nonneg hd₀ hF)
      (integral_nonneg fun z ↦ pow_nonneg (by positivity [japaneseBracket_pos z]) _)
  obtain ⟨_, hdi, _⟩ := order_one_weyl_pointwise (σ := ν) 1 (by decide)
    hq.measurable hdf hq₀ hDF hqB hdfn hν
  let m (x : Space) := (↑(deriv χ (H * J x) * (-δ * (H * J x))) : ℂ)
  let E := (L : ℝ) * ‖δ‖ * ‖H‖
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hmm : Measurable m := (((measurable_deriv χ).comp hm).mul (hm.const_mul (-δ))).complex_ofReal
  have hmn (x : Space) : ‖m x‖ ≤ E * J x := by
    simp only [m, Complex.norm_real, norm_mul, norm_neg,
      Real.norm_of_nonneg (japaneseBracket_pos x).le, E, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (norm_deriv_le_of_lipschitz hL) (norm_nonneg _))
      (norm_nonneg _)) (japaneseBracket_pos _).le
  have hvt (x : Space) : deriv (fun t ↦ v t x) a = m x * u x + P x * uₜ x := by
    have hs : Differentiable ℝ (carrierScale h δ) := by unfold carrierScale; fun_prop
    have hp : DifferentiableAt ℝ (fun t ↦ carrierP χ (carrierScale h δ t) x) a :=
      (hχ _).comp a ((hs a).mul_const (J x))
    have h := (hp.hasDerivAt.ofReal_comp.mul (hut x)).deriv
    rw [deriv_carrierP hχ, hu] at h
    exact h
  have hv₂m : Measurable (fun x ↦ deriv (fun t ↦ v t x) a) := by
    simp_rw [hvt]
    exact (hmm.mul u.continuous.measurable).add (hPm.mul uₜ.continuous.measurable)
  have hv₂b (x : Space) : ‖deriv (fun t ↦ v t x) a‖ ≤ (E * B + Bₜ) * J x ^ 1 := by
    rw [hvt, pow_one]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, add_mul]
    exact add_le_add ((mul_le_mul (hmn x) (u.norm_le_seminorm ℝ x) (norm_nonneg _)
      ((norm_nonneg _).trans (hmn x))).trans_eq (by ring))
      ((mul_le_mul (hP₁ x) (uₜ.norm_le_seminorm ℝ x) (norm_nonneg _) zero_le_one).trans
        (by rw [one_mul]; exact le_mul_of_one_le_right hBₜ (one_le_japaneseBracket x)))
  obtain ⟨_, hvti, _⟩ := order_one_weyl_pointwise (σ := ν) 1 (by decide)
    hq.measurable hv₂m hq₀ (add_nonneg (mul_nonneg hE hB) hBₜ) hqB hv₂b hν
  have hvel (x : Space) : P x * weylFourierDrift μ d w a x =
      P x * (uₜ x + Complex.I * weylFourierOp μ (d a) u x) := by
    rw [weylFourierDrift, hu, (hut x).deriv]
  have hvelm : Measurable (fun x ↦ P x * weylFourierDrift μ d w a x) := by
    simp_rw [hvel]
    exact hPm.mul (uₜ.continuous.measurable.add (measurable_const.mul hdu))
  have hvelb (x : Space) : ‖P x * weylFourierDrift μ d w a x‖ ≤ (Bₜ + D) * J x ^ 1 := by
    rw [hvel, norm_mul, pow_one]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hP₁ x)).trans ((norm_add_le _ _).trans ?_)
    rw [norm_mul, Complex.norm_I, one_mul, add_mul]
    exact add_le_add ((uₜ.norm_le_seminorm ℝ x).trans
      (le_mul_of_one_le_right hBₜ (one_le_japaneseBracket x)))
      (by simpa only [D, Nat.zero_add, pow_one] using hdn x)
  obtain ⟨_, hveli, _⟩ := order_one_weyl_pointwise (σ := ν) 1 (by decide)
    hq.measurable hvelm hq₀ (add_nonneg hBₜ hD) hqB hvelb hν
  have hfu : v a = (f : Space → ℂ) := funext fun x ↦ (hf x).symm
  have hcuti (x : Space) : Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) *
      positiveCutoffDrift μ H δ χ (d a) (w a) (x - z)) ν := by
    refine (((hvti x).add ((hdi x).const_mul Complex.I)).sub (hveli x)).congr
      (.of_forall fun z ↦ ?_)
    have he := weylFourierDrift_carrierP_sub hχ (h := h) (δ := δ) d w (x - z)
      (hut _).differentiableAt (by simpa only [hu] using hiu (x - z))
      (by simpa only [← hf] using hif (x - z))
    change weylFourierDrift μ d v a (x - z) - P (x - z) * weylFourierDrift μ d w a (x - z) =
      positiveCutoffDrift μ H δ χ (d a) (w a) (x - z) at he
    have hdv : weylFourierDrift μ d v a (x - z) =
        deriv (fun t ↦ v t (x - z)) a + Complex.I * weylFourierOp μ (d a) f (x - z) := by
      rw [weylFourierDrift, hfu]
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [← he, hdv]
    ring
  exact ae_positiveFrequencyState_displacement_drift_schwartz hχ w
    (fun x ↦ (hut x).differentiableAt) (by simpa only [hu] using hiu)
    (by simpa only [← hf] using hif) f hf hd hr hq hμ hρ hν ht hvti hdi
    hrRec hqNonzero hqm hC hveli hcuti

/-- The displacement equation on the angular Fourier transform of a smooth
compact physical spacetime test. The cutoff can have an unbounded upper plateau. -/
theorem ae_positiveFrequencyState_displacement_drift_of_compact_test
    {μ ρ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    {a : ℝ} {d q : ℝ → Space → Space → ℂ} {r qt : Space → Space → ℂ}
    {χ : ℝ → ℝ} {h δ l b : ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχb : ∀ t, χ t ∈ Set.Icc (0 : ℝ) 1)
    (hz : ∀ t, t ≤ l → χ t = 0) (ho : ∀ t, b ≤ t → χ t = 1)
    {p : ScalarCoordinates 3 → ℂ} (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p)
    (hd : WeylAmplitudeBounds (d a) 1) (hr : WeylAmplitudeBounds r 0)
    (hq : WeylAmplitudeBounds (q a) 1)
    (hμ : Integrable (weylPairMoment 0 0) μ) (hρ : Integrable (weylPairMoment 0 0) ρ) (hν : Integrable (weylPairMoment 0 0) ν)
    (ht : let w := fun t x ↦ compactPhysicalAngularFourierSlice hp hpc t x
      let v := fun t x ↦ (carrierP χ (carrierScale h δ t) x : ℂ) * w t x
       ∀ x, HasDerivAt (fun t ↦ weylFourierOp ν (q t) (v t) x)
      (weylFourierOp ν qt (v a) x +
        weylFourierOp ν (q a) (fun ξ ↦ deriv (fun t ↦ v t ξ) a) x) a)
    (hrRec : ∀ η y, weylShiftSymbol ρ r y η = metricLogRateSymbol μ ν (d a) (q a) qt y η)
    (hqNonzero : ∀ η y, weylShiftSymbol ν (q a) y η ≠ 0)
    (hqm : Measurable (Function.uncurry qt)) {C : ℝ}
    (hC : ∀ z x, ‖qt z x‖ ≤ C * J x) :
    let w := fun t x ↦ compactPhysicalAngularFourierSlice hp hpc t x
    let Z := fun t ↦ positiveFrequencyState ν (q t) χ (carrierScale h δ t) (w t)
      (weylFourierDrift μ d w t)
    let v := fun t x ↦ (carrierP χ (carrierScale h δ t) x : ℂ) * w t x
    weylFourierDrift μ d (fun t ↦ (Z t).1) a =ᵐ[volume]
      weylFourierOp ν (q a) (Z a).2 + weylFourierOp ρ r (Z a).1 +
        (weylFourierOp ν (q a)
          (positiveCutoffDrift μ (carrierScale h δ a) δ χ (d a) (w a)) +
        metricDriftFactorRemainder μ ρ ν (d a) r (q a) (v a)) := by
  intro w
  obtain ⟨_, L, hL⟩ := hasTemperateGrowth_and_exists_lipschitzWith_highCutoff hχ hχb hz ho
  obtain ⟨f, hf⟩ := exists_schwartz_positive_displacement_of_compact_test hp hpc hχ hχb hz ho
    (carrierScale h δ a) a
  have hχ₁ (t : ℝ) : |χ t| ≤ 1 := by rw [abs_of_nonneg (hχb t).1]; exact (hχb t).2
  exact ae_positiveFrequencyState_displacement_drift_of_schwartz_jet (hχ.differentiable (by simp))
    hL hχ₁ w (compactPhysicalAngularFourierSlice hp hpc a)
    (compactPhysicalAngularFourierSlice ((hp.fderiv_right (by simp)).clm_apply contDiff_const)
      (hpc.fderiv_apply ℝ (1, 0)) a) rfl
    (hasDerivAt_compactPhysicalAngularFourierSlice hp hpc a) f hf hd hr hq hμ hρ hν ht
    hrRec hqNonzero hqm hC

end NLW
