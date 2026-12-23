module

public import NLW.Oscillator.RegularAssembly
public import NLW.Scalar.LowFrameEvolution
public import NLW.Scalar.LowBracket
public import NLW.Scalar.PositiveMetricRemainder
public import NLW.Scalar.TemporalProducts
public import NLW.Scalar.FreeFrequency
public import NLW.Scalar.LowOscillation

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # The regular frame for the low Weyl system

The covector is measured in radians. The frame and the signed oscillations
are regular functions of the scaled dispersion, including at zero.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

/-- The signed real generator in the convention `∂ₐ + i Op(p)`. -/
@[expose] def lowWeylGenerator (drift freq quotient sign : ℝ) : ℝ :=
  drift - sign * (freq * quotient)

private theorem diagonal_scale (a b : ℝ) :
    a • lowFrameDiagonal b = lowFrameDiagonal (a * b) := by
  rw [lowFrameDiagonal, lowFrameDiagonal, ← Matrix.diagonal_smul]
  congr 1
  ext i
  fin_cases i <;> simp [Complex.real_smul, mul_assoc]

/-- The derivative of the scaled dispersion along a drift characteristic. -/
theorem hasDerivAt_low_weyl_scaled_dispersion {H freq : ℝ → ℝ} {a r₁ δ : ℝ}
    (hH : HasDerivAt H (-δ * H a) a)
    (hfreq : HasDerivAt freq (r₁ * freq a) a) :
    HasDerivAt (fun s ↦ H s * freq s) ((r₁ - δ) * (H a * freq a)) a :=
  (hH.mul hfreq).congr_deriv (by ring)

/-- Multiplying the inverse angle equation by the fast rate cancels the
nondiagonal principal Hill product. The phase quotient is the extended quotient. -/
theorem low_weyl_fast_cancellation
    {P g χ : ℝ → ℝ} {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {R : ℝ → Mat}
    {θ k H freq α E : ℝ} (hH : H ≠ 0) (hk : k = H * freq) (hdet : (R θ).det ≠ 0)
    (hangle : HasDerivAt R
      (k • (smallHillReducedGenerator P g α E k θ).map Complex.ofReal *
        R θ - R θ * lowFrameDiagonal (smallBlochPhase M k)) θ) :
    let Q := χ k • (R θ)⁻¹
    let A := (smallHillReducedGenerator P g α E k θ).map Complex.ofReal
    H⁻¹ • (χ k • deriv (fun s ↦ (R s)⁻¹) θ) + Q * (freq • A) =
      lowFrameDiagonal (freq * smallBlochPhaseDivided M k) * Q := by
  dsimp only
  have h := (hasDerivAt_small_hill_inverse_frame_angle hangle hdet).deriv
  have hscale : H⁻¹ * k = freq := by
    rw [hk, ← mul_assoc, inv_mul_cancel₀ hH, one_mul]
  have hphase : H⁻¹ * smallBlochPhase M k = freq * smallBlochPhaseDivided M k := by
    rw [← mul_small_bloch_phase_divided M k, ← mul_assoc, hscale]
  rw [h, smul_comm H⁻¹ (χ k), smul_sub, smul_smul, hscale, ← Matrix.smul_mul,
    diagonal_scale, hphase, smul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    sub_add_cancel]

/-- The slow path derivative of the cutoff frame contains one derivative of
the inverse frame and one derivative of the cutoff. -/
theorem hasDerivAt_low_weyl_slow_frame {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ → F} {χ k : ℝ → ℝ}
    {a r₁ δ : ℝ} (hk : HasDerivAt k ((r₁ - δ) * k a) a)
    (hχ : DifferentiableAt ℝ χ (k a)) (hT : DifferentiableAt ℝ T (k a)) :
    HasDerivAt (fun s ↦ χ (k s) • T (k s))
      ((deriv χ (k a) * ((r₁ - δ) * k a)) • T (k a) +
        χ (k a) • (((r₁ - δ) * k a) • deriv T (k a))) a := by
  have hd := (hχ.hasDerivAt.comp a hk).smul (hT.hasDerivAt.scomp a hk)
  exact hd.congr_deriv (add_comm _ _)

/-- Factoring the transformed slow term gives the order-zero coefficient
`T C R + (r₁ - δ) k (∂ₖ T) R`. -/
theorem low_weyl_slow_correction_mul {R C Tk : Mat} {r₁ δ k : ℝ}
    (hR : R.det ≠ 0) :
    (R⁻¹ * C * R + ((r₁ - δ) * k) • Tk * R) * R⁻¹ =
      R⁻¹ * C + ((r₁ - δ) * k) • Tk := by
  rw [add_mul, Matrix.mul_nonsing_inv_cancel_right R _ (isUnit_iff_ne_zero.mpr hR),
    Matrix.mul_nonsing_inv_cancel_right R _ (isUnit_iff_ne_zero.mpr hR)]

/-- The frame entry and a leading entry have zero first bracket because both
are profiles of the same radian dispersion. -/
theorem low_weyl_frame_bracket_eq_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : (X →L[ℝ] ℂ) →ₗ[ℂ] (X →L[ℝ] ℂ) →ₗ[ℂ] ℂ)
    (hB : ∀ d, B d d = 0) {lam : X → ℝ} {χ : ℝ → ℝ} {T A : ℝ → ℂ} {x : X} {H : ℝ}
    (hl : DifferentiableAt ℝ lam x) (hχ : DifferentiableAt ℝ χ (H * lam x))
    (hT : DifferentiableAt ℝ T (H * lam x)) (hA : DifferentiableAt ℝ A (H * lam x)) :
    B (fderiv ℝ (fun y ↦ χ (H * lam y) • T (H * lam y)) x)
      (fderiv ℝ (fun y ↦ lam y • A (H * lam y)) x) = 0 := by
  have hscale : DifferentiableAt ℝ (fun s : ℝ ↦ H * s) (lam x) :=
    (differentiableAt_const H).mul differentiableAt_id
  exact weyl_poisson_bracket_comp_eq_zero B hB hl
    ((hχ.comp _ hscale).smul (hT.comp _ hscale))
    (differentiableAt_id.smul (hA.comp _ hscale))

/-- The diagonal generators give the divided principal coefficient in the
zero-harmonic pairing, including its value with the extended quotient. -/
theorem low_weyl_zero_harmonic {drift freq quotient j t q : ℝ}
    (hfreq : freq ≠ 0) (hjt : j ≠ t) (hb : 0 < quotient) :
    ((lowWeylGenerator drift freq quotient t - lowWeylGenerator drift freq quotient j) /
      freq) * (q / ((j - t) * quotient)) = q :=
  low_zero_harmonic_symbol_mul_div hfreq hjt hb

/-- The time-sliced quadratic Taylor remainder for two Weyl amplitudes.
Spatial shifts and the midpoint use the radian Fourier variable. -/
@[expose] noncomputable def lowWeylPairRemainder (μ ν : Measure Space)
    (q f : ℝ → Space → Space → ℂ) (u : ℝ × Space → ℂ) (p : ℝ × Space) : ℂ :=
  weylPairIntegral μ ν (weylPairRemainderAmplitude (q p.1) (f p.1))
    (fun x ↦ u (p.1, x)) p.2

/-- A quadratic Weyl remainder of total symbol order one is controlled in
spacetime by the order-minus-one spatial norm of the input. -/
theorem memLp_low_weyl_pair_remainder {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {τ : Measure ℝ} [SFinite τ] {q f : ℝ → Space → Space → ℂ}
    {u : ℝ × Space → ℂ} {j k C : ℝ}
    (hj : j ∈ Icc (-2 : ℝ) 3) (hk : k ∈ Icc (-2 : ℝ) 3) (hjk : j + k = 1)
    (hμ : Integrable (weylPairMoment (-1) (-1)) μ)
    (hν : Integrable (weylPairMoment (-1) (-1)) ν)
    (hu : Measurable u) (hu₂ : MemLp (spatialFourierWeight (-1) u) 2 (τ.prod volume))
    (hm : Measurable (Function.uncurry (fun a ↦ Function.uncurry (weylPairRemainderAmplitude (q a) (f a)))))
    (hC : 0 ≤ C)
    (hb : ∀ᵐ a ∂τ, ∃ (hq : WeylAmplitudeBounds (q a) j) (hf : WeylAmplitudeBounds (f a) k),
      ((hq.C₂ * hf.C₀ + hq.C₀ * hf.C₂) / 8 + hq.C₁ * hf.C₁ / 4) *
        ((∫ z, weylPairMoment (-1) (-1) z ∂μ) *
          ∫ z, weylPairMoment (-1) (-1) z ∂ν) ≤ C) :
    MemLp (lowWeylPairRemainder μ ν q f u) 2 (τ.prod volume) ∧
      lpNorm (lowWeylPairRemainder μ ν q f u) 2 (τ.prod volume) ≤
        C * lpNorm (spatialFourierWeight (-1) u) 2 (τ.prod volume) := by
  have horder : j + k - 2 = -1 := by rw [hjk]; norm_num
  have hmeas : Measurable (lowWeylPairRemainder μ ν q f u) := by
    unfold lowWeylPairRemainder weylPairIntegral
    have harg : Measurable (fun z : (ℝ × Space) × (Space × Space) ↦
        (z.1.1, z.2, z.1.2 - (1 / 2 : ℝ) • (z.2.1 + z.2.2))) := by fun_prop
    have huarg : Measurable (fun z : (ℝ × Space) × (Space × Space) ↦
        (z.1.1, z.1.2 - (z.2.1 + z.2.2))) := by fun_prop
    have hi : Measurable (fun z : (ℝ × Space) × (Space × Space) ↦
        weylPairRemainderAmplitude (q z.1.1) (f z.1.1) z.2
          (z.1.2 - (1 / 2 : ℝ) • (z.2.1 + z.2.2)) *
          u (z.1.1, z.1.2 - (z.2.1 + z.2.2))) :=
      (hm.comp harg).mul (hu.comp huarg)
    exact hi.stronglyMeasurable.integral_prod_right'.measurable
  apply spacetime_memLp_two_of_slice_bound hC hu₂ hmeas.aestronglyMeasurable
  filter_upwards [hb] with a ha hslice
  obtain ⟨hq, hf, hbound⟩ := ha
  obtain ⟨_, hmem, hn⟩ := memLp_weyl_pair_remainder (-1) hq hf hj hk
    (by simpa only [horder] using hμ) (by simpa only [horder] using hν) (hu.comp (measurable_const.prodMk measurable_id)) hslice
  rw [horder] at hmem hn
  simp only [sub_self, Real.rpow_zero, one_smul] at hmem hn
  exact ⟨hmem, hn.trans (mul_le_mul_of_nonneg_right hbound lpNorm_nonneg)⟩

/-- Any uniformly controlled order-minus-one Weyl remainder vanishes on an
escaping input, even after applying a uniformly bounded order-zero operator. -/
theorem tendsto_low_weyl_localized_remainder {τ : Measure ℝ} [SFinite τ]
    {ν : Measure Space} [SFinite ν]
    {u E : ℕ → ℝ × Space → ℂ} {q : ℕ → ℝ × Space × Space → ℂ}
    {A : Space → ℝ} {C D : ℝ}
    (hu : free_of_bounded_frequencies (τ.prod volume) u)
    (hE : ∀ n, Measurable (E n)) (hE₂ : ∀ n, MemLp (E n) 2 (τ.prod volume))
    (hEn : ∀ n, lpNorm (E n) 2 (τ.prod volume) ≤
      C * lpNorm (spatialFourierWeight (-1) (u n)) 2 (τ.prod volume))
    (hq : ∀ n, Measurable (q n))
    (hA : ∀ n, ∀ᵐ a ∂τ, ∀ᵐ z ∂ν, ∀ x, ‖q n (a, z, x)‖ ≤ A z)
    (hm : Integrable A ν) (hD : 0 ≤ D) (hbound : (∫ z, A z ∂ν) ≤ D) :
    Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral ν (q n) (E n)) 2 (τ.prod volume))
      atTop (𝓝 0) := by
  have hzero := (free_of_bounded_frequencies_iff_tendsto_spatialFourierWeight
    (show (-1 : ℝ) < 0 by norm_num) hu.1 hu.2.1).mp hu
  refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_)
    (show Tendsto (fun n ↦ (D * C) * lpNorm (spatialFourierWeight (-1) (u n))
      2 (τ.prod volume)) atTop (𝓝 0) by
        simpa only [mul_zero] using tendsto_const_nhds.mul hzero)
  have h := (memLp_timeWeylShiftIntegral 0 0 (hq n) (hE n)
    (by simpa only [Real.rpow_zero, mul_one] using hA n)
    (by simpa only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one] using hm)
    hD (by simpa only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one] using hbound)
    (by simpa only [spatialFourierWeight_zero] using hE₂ n)).2
  simp only [sub_zero, spatialFourierWeight_zero] at h
  exact h.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hEn n) hD)

/-- A cutoff frame amplitude acts entrywise by the radian Weyl midpoint rule. -/
@[expose] noncomputable def lowWeylTransform (ν : Measure Space)
    (q : Fin 2 → Fin 2 → ℝ → Space → Space → ℂ)
    (Z : Fin 2 → ℝ → Space → ℂ) (i : Fin 2) (a : ℝ) (x : Space) : ℂ :=
  ∑ j, weylFourierOp ν (q i j a) (Z j a) x

/-- The fast cancellation for the actual normalized oscillator frame holds
uniformly on the closed regular band. The endpoint zero is included. -/
theorem exists_oscillator_low_weyl_fast_cancellation :
    ∃ p₀ : ℕ, ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ θ, HasDerivAt P (g θ) θ) →
      (hg : ∀ θ, HasDerivAt g (-(P θ ^ p)) θ) →
      0 < P 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun θ ↦ (hP θ).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt
      let E := smallHillEnergy p P g
      let M := smallHillPeriodMatrix p hPc hgc
      let R := oscillatorRegularHillFrame p hPc hgc
      ∀ (χ : ℝ → ℝ) {θ k H freq : ℝ}, k ∈ Icc 0 (1 / 8) → H ≠ 0 → k = H * freq →
        let Q := χ k • (R (θ, k))⁻¹
        let A := (smallHillReducedGenerator P g (oscillatorAlpha p) E k θ).map Complex.ofReal
        H⁻¹ • (χ k • deriv (fun s ↦ (R (s, k))⁻¹) θ) + Q * (freq • A) =
          lowFrameDiagonal (freq * smallBlochPhaseDivided M k) * Q := by
  obtain ⟨p₀, C, hC, hband⟩ := exists_oscillator_regular_hill_frame_band
  refine ⟨p₀, ?_⟩
  intro p P g hp ho hP hg hP₀ he ha hPc hgc E M R χ θ k H freq hk hH hscale
  obtain ⟨_, _, _, _, _, _, _, hclosed⟩ := hband hp ho hP hg hP₀ he ha
  obtain ⟨hangle, _, hdet⟩ := (hclosed k hk).2.2.2 θ
  apply low_weyl_fast_cancellation (χ := χ) (M := M) hH hscale hdet
  simpa only [lowFrameDiagonal, R, E, M, neg_mul] using hangle

/-- For a Fourier left cutoff and an amplitude supported beyond a fixed
scaled midpoint gap, the shift integral gains a full power of the scale.
The left cutoff can include zero. -/
theorem memLp_low_weyl_separated_cutoff {τ : Measure ℝ} {ν : Measure Space}
    [SFinite τ] [SFinite ν] {q : ℝ × Space × Space → ℂ}
    {u : ℝ × Space → ℂ} {ℓ : ℝ × Space → ℂ} {A : Space → ℝ}
    {H : ℝ → ℝ} {lam : ℝ → Space → ℝ} {a b h : ℝ}
    (hab : a < b) (hh : 0 ≤ h) (hH : ∀ t, 0 ≤ H t ∧ H t ≤ h)
    (hlam : ∀ t, LipschitzWith 1 (lam t))
    (hℓ : ∀ t x, ℓ (t, x) ≠ 0 → H t * lam t x ≤ a)
    (hs : ∀ t z η, q (t, z, η) ≠ 0 → b ≤ H t * lam t η)
    (hℓm : Measurable ℓ) (hqm : Measurable q) (hum : Measurable u)
    (hu : MemLp u 2 (τ.prod volume))
    (hℓb : ∀ t x, ‖ℓ (t, x)‖ ≤ 1) (hA₀ : ∀ z, 0 ≤ A z)
    (hA : ∀ t z η, ‖q (t, z, η)‖ ≤ A z)
    (hAm : Measurable A) (hi : Integrable (fun z ↦ A z * ‖z‖) ν) :
    let F := fun x ↦ ℓ x * timeWeylShiftIntegral ν q u x
    MemLp F 2 (τ.prod volume) ∧
      lpNorm F 2 (τ.prod volume) ≤
        (h / (2 * (b - a)) * ∫ z, A z * ‖z‖ ∂ν) * lpNorm u 2 (τ.prod volume) := by
  let c := h / (2 * (b - a))
  have hc : 0 ≤ c := div_nonneg hh (by linarith)
  have hdom (t : ℝ) (x z : Space) :
      ‖ℓ (t, x) * q (t, z, x - (1 / 2 : ℝ) • z)‖ ≤ c * (A z * ‖z‖) := by
    by_cases hl : ℓ (t, x) = 0
    · simp only [hl, zero_mul, norm_zero]
      exact mul_nonneg hc (mul_nonneg (hA₀ z) (norm_nonneg _))
    by_cases hz : q (t, z, x - (1 / 2 : ℝ) • z) = 0
    · simp only [hz, mul_zero, norm_zero]
      exact mul_nonneg hc (mul_nonneg (hA₀ z) (norm_nonneg _))
    have hd := (hlam t).dist_le_mul (x - (1 / 2 : ℝ) • z) x
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, sub_sub_cancel_left,
      norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hd
    have hgap : b - a ≤ h * ((1 / 2 : ℝ) * ‖z‖) := by
      calc
        _ ≤ H t * lam t (x - (1 / 2 : ℝ) • z) - H t * lam t x :=
          sub_le_sub (hs _ _ _ hz) (hℓ _ _ hl)
        _ ≤ H t * ((1 / 2 : ℝ) * ‖z‖) := by
          rw [← mul_sub]
          exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hd) (hH t).1
        _ ≤ _ := mul_le_mul_of_nonneg_right (hH t).2 (by positivity)
    have hlarge : 1 ≤ c * ‖z‖ := by
      dsimp [c]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 2 * (b - a)), one_mul]
      linarith only [hgap]
    calc
      _ ≤ A z := by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hℓb t x) (norm_nonneg _)).trans
          (by rw [one_mul]; exact hA _ _ _)
      _ ≤ _ := by
        rw [mul_left_comm]
        exact le_mul_of_one_le_right (hA₀ z) hlarge
  have hm : AEStronglyMeasurable (fun x ↦ ℓ x * timeWeylShiftIntegral ν q u x)
      (τ.prod volume) :=
    (hℓm.mul (measurable_timeWeylShiftIntegral (ν := ν) hqm hum)).aestronglyMeasurable
  apply spacetime_memLp_two_of_slice_bound
    (mul_nonneg hc (integral_nonneg fun _ ↦ mul_nonneg (hA₀ _) (norm_nonneg _))) hu hm
  refine .of_forall fun t hut ↦ ?_
  let K (x z : Space) := ℓ (t, x) * q (t, z, x - (1 / 2 : ℝ) • z) * u (t, x - z)
  have hK : Measurable (Function.uncurry K) :=
    ((hℓm.comp (by fun_prop)).mul (hqm.comp (by fun_prop))).mul (hum.comp (by fun_prop))
  obtain ⟨_, hmem, hn⟩ := memLp_integral_of_norm_le_parametric_shift
    (σ := ν) (s := id) (K := K) (B := fun z ↦ c * (A z * ‖z‖))
    measurable_id hK ((hAm.mul continuous_norm.measurable).const_mul c) (hi.const_mul c)
    (fun z ↦ mul_nonneg hc (mul_nonneg (hA₀ z) (norm_nonneg z)))
    (hum.comp (measurable_const.prodMk measurable_id)) hut (fun x z ↦ by
      rw [Function.id_def, show K x z = _ from rfl, norm_mul]
      exact mul_le_mul_of_nonneg_right (hdom t x z) (norm_nonneg _))
  simpa only [K, mul_assoc, integral_const_mul, timeWeylShiftIntegral, weylShiftIntegral,
    Function.comp_def, id_eq] using And.intro hmem hn

/-- The full cutoff diagonalization identity at the symbol level. On the
plateau the final term is zero, leaving the two signed generators and the
conjugated order-zero coefficient. -/
theorem low_weyl_diagonal_symbol_identity
    {P g χ : ℝ → ℝ} {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {R : ℝ → Mat}
    {θ k H freq α E r₁ δ : ℝ} {C Tk : Mat}
    (hH : H ≠ 0) (hk : k = H * freq) (hdet : (R θ).det ≠ 0)
    (hangle : HasDerivAt R
      (k • (smallHillReducedGenerator P g α E k θ).map Complex.ofReal *
        R θ - R θ * lowFrameDiagonal (smallBlochPhase M k)) θ) :
    let T := (R θ)⁻¹
    let Q := χ k • T
    let A := (smallHillReducedGenerator P g α E k θ).map Complex.ofReal
    let C' := T * C * R θ + ((r₁ - δ) * k) • Tk * R θ
    H⁻¹ • (χ k • deriv (fun s ↦ (R s)⁻¹) θ) + Q * (freq • A) +
        χ k • (((r₁ - δ) * k) • Tk) + Q * C +
        (deriv χ k * ((r₁ - δ) * k)) • T =
      lowFrameDiagonal (freq * smallBlochPhaseDivided M k) * Q + C' * Q +
        (deriv χ k * ((r₁ - δ) * k)) • T := by
  dsimp only
  rw [low_weyl_fast_cancellation (χ := χ) hH hk hdet hangle]
  rw [Matrix.mul_smul, Matrix.mul_smul, low_weyl_slow_correction_mul hdet,
    smul_add, Matrix.smul_mul]
  abel

/-- The zeroth midpoint product has symbol equal to the pointwise product
of the two radian symbols. -/
theorem low_weyl_pair_zero_order_symbol {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q f : Space → Space → ℂ} {y η : Space}
    :
    weylPairShiftSymbol μ ν (fun p ξ ↦ q p.1 ξ * f p.2 ξ) y η =
      weylShiftSymbol μ q y η * weylShiftSymbol ν f y η := by
  rw [weylPairShiftSymbol, weylShiftSymbol, weylShiftSymbol,
    ← integral_prod_mul (fun z ↦ radianPhase y z * q z η)
      (fun z ↦ radianPhase y z * f z η)]
  apply integral_congr_ae
  exact .of_forall fun z ↦ by dsimp only; rw [radianPhase_add, mul_mul_mul_comm]

open scoped ComplexConjugate in
/-- A principal product between disjoint radian symbol supports has zero Weyl
action. The symbol supports can depend on position and covector. -/
theorem ae_low_weyl_pair_zero_order_of_disjoint {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q f : Space → Space → ℂ} (v : SchwartzMap Space ℂ)
    (hq : ∀ η, Integrable (fun z ↦ q z η) μ)
    (hf : ∀ η, Integrable (fun z ↦ f z η) ν)
    (hs : ∀ y η, weylShiftSymbol μ q y η = 0 ∨ weylShiftSymbol ν f y η = 0)
    (hK : ∀ g : SchwartzMap Space ℂ,
      Integrable (fun p : (Space × Space) × Space ↦
        (q p.1.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
          f p.1.2 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2))) *
            (v (p.2 - (p.1.1 + p.1.2)) * conj (g p.2))) ((μ.prod ν).prod volume))
    (hlocal : LocallyIntegrable
      (weylPairIntegral μ ν (fun p ξ ↦ q p.1 ξ * f p.2 ξ) v) volume) :
    weylPairIntegral μ ν (fun p ξ ↦ q p.1 ξ * f p.2 ξ) v =ᵐ[volume] 0 := by
  apply ae_eq_of_integral_contDiff_smul_eq hlocal locallyIntegrable_zero
  intro g hg hgs
  let gℂ := (hgs.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  have hgℂ (ξ : Space) : conj (gℂ ξ) = g ξ := Complex.conj_ofReal _
  have hp := integral_radian_weyl_pairing (σ := μ.prod ν) (fun p : Space × Space ↦ p.1 + p.2)
    (measurable_fst.add measurable_snd) (fun p ξ ↦ q p.1 ξ * f p.2 ξ)
    v gℂ (fun η ↦ (hq η).mul_prod (hf η)) (hK gℂ)
  have hz (y η : Space) : weylPairShiftSymbol μ ν (fun p ξ ↦ q p.1 ξ * f p.2 ξ) y η = 0 := by
    rw [low_weyl_pair_zero_order_symbol]
    rcases hs y η with h | h
    · rw [h, zero_mul]
    · rw [h, mul_zero]
  simp only [weylPairShiftSymbol] at hz
  simp only [hz, zero_mul, integral_zero, mul_zero, hgℂ] at hp
  simpa only [weylPairIntegral, Complex.real_smul, mul_comm (↑(g _) : ℂ),
    Pi.zero_apply, smul_zero, integral_zero] using hp

/-- The cutoff inverse of the actual normalized oscillator frame, evaluated
at the radian phase-space dispersion. -/
@[expose] noncomputable def oscillatorLowWeylFrameSymbol (p : ℕ) {P g : ℝ → ℝ}
    (hP : Continuous P) (hg : Continuous g) (χ : ℝ → ℝ)
    (θ H : ℝ) (lam : Space → Space → ℝ) (y ξ : Space) : Mat :=
  χ (H * lam y ξ) • (oscillatorRegularHillFrame p hP hg (θ, H * lam y ξ))⁻¹

/-- Combining the common drift with the signed diagonal leaves the two
real generators used in the zero-harmonic pairing. -/
theorem low_weyl_diagonal_generator_matrix (drift freq quotient : ℝ) :
    ((drift : ℂ) * Complex.I) • (1 : Mat) - lowFrameDiagonal (freq * quotient) =
      Matrix.diagonal ![(lowWeylGenerator drift freq quotient 1 : ℂ) * Complex.I,
        (lowWeylGenerator drift freq quotient (-1) : ℂ) * Complex.I] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowFrameDiagonal, lowWeylGenerator] <;> ring

/-- A family of separated cutoff errors tends to zero when its scale and
the uniform first shift moment bound give a vanishing operator norm. -/
theorem tendsto_low_weyl_separated_cutoff {τ : Measure ℝ} {ν : Measure Space}
    [SFinite τ] [SFinite ν] {q : ℕ → ℝ × Space × Space → ℂ}
    {u ℓ : ℕ → ℝ × Space → ℂ} {A : Space → ℝ}
    {H : ℕ → ℝ → ℝ} {lam : ℕ → ℝ → Space → ℝ} {a b B : ℝ} {h : ℕ → ℝ}
    (hab : a < b) (hh : ∀ n, 0 ≤ h n) (hzero : Tendsto h atTop (𝓝 0))
    (hH : ∀ n t, 0 ≤ H n t ∧ H n t ≤ h n)
    (hlam : ∀ n t, LipschitzWith 1 (lam n t))
    (hℓ : ∀ n t x, ℓ n (t, x) ≠ 0 → H n t * lam n t x ≤ a)
    (hs : ∀ n t z η, q n (t, z, η) ≠ 0 → b ≤ H n t * lam n t η)
    (hℓm : ∀ n, Measurable (ℓ n)) (hqm : ∀ n, Measurable (q n))
    (hum : ∀ n, Measurable (u n)) (hu : ∀ n, MemLp (u n) 2 (τ.prod volume))
    (hB : ∀ n, lpNorm (u n) 2 (τ.prod volume) ≤ B)
    (hℓb : ∀ n t x, ‖ℓ n (t, x)‖ ≤ 1) (hA₀ : ∀ z, 0 ≤ A z)
    (hA : ∀ n t z η, ‖q n (t, z, η)‖ ≤ A z)
    (hAm : Measurable A) (hi : Integrable (fun z ↦ A z * ‖z‖) ν) :
    Tendsto (fun n ↦ lpNorm (fun x ↦ ℓ n x * timeWeylShiftIntegral ν (q n) (u n) x)
      2 (τ.prod volume)) atTop (𝓝 0) := by
  have hm : 0 ≤ ∫ z, A z * ‖z‖ ∂ν :=
    integral_nonneg fun z ↦ mul_nonneg (hA₀ z) (norm_nonneg z)
  apply squeeze_zero (fun _ ↦ lpNorm_nonneg)
    (g := fun n ↦ (h n / (2 * (b - a)) * ∫ z, A z * ‖z‖ ∂ν) * B)
  · intro n
    refine (memLp_low_weyl_separated_cutoff hab (hh n) (hH n) (hlam n) (hℓ n) (hs n)
      (hℓm n) (hqm n) (hum n) (hu n) (hℓb n) hA₀ (hA n) hAm hi).2.trans ?_
    exact mul_le_mul_of_nonneg_left (hB n) (mul_nonneg (div_nonneg (hh n) (by linarith)) hm)
  · simpa only [zero_div, zero_mul] using
      (((hzero.div_const (2 * (b - a))).mul_const (∫ z, A z * ‖z‖ ∂ν)).mul_const B)

private theorem low_weyl_order_zero_increment {q : Space → Space → ℂ}
    (hq : WeylAmplitudeBounds q 0) (z ξ w : Space) {s : ℝ} (hs : |s| ≤ 1) :
    ‖q z (ξ + s • w) - q z ξ‖ ≤
      (hq.C₁ * (2 * japaneseBracket w) * japaneseBracket ξ ^ (-1 : ℝ)) * ‖w‖ := by
  have hc : 0 ≤ hq.C₁ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans
    (hq.norm_fderiv_le z ξ)) (Real.rpow_pos_of_pos (japaneseBracket_pos ξ) _)
  apply (norm_sub_le_of_segment_fderiv_bound
    ((hq.contDiff z).differentiable (by norm_num)) ξ (s • w) (M := _) ?_).trans
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hs)
      (mul_nonneg (mul_nonneg hc (mul_nonneg (by norm_num) (japaneseBracket_pos _).le))
        (Real.rpow_nonneg (japaneseBracket_pos _).le _))
  · intro t ht
    rw [smul_smul]
    have hts : |t * s| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg s)).trans (by rwa [one_mul])
    exact (hq.norm_fderiv_le _ _).trans (by
      rw [zero_sub, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [abs_neg, abs_one, Real.rpow_one] using
          japaneseBracket_add_smul_rpow_le ξ w hts (-1)) hc)

/-- The error in replacing an order-zero composition by its pointwise
principal product is of order minus one. -/
theorem norm_low_weyl_order_zero_product_error {q f : Space → Space → ℂ}
    (hq : WeylAmplitudeBounds q 0) (hf : WeylAmplitudeBounds f 0)
    (z : Space × Space) (ξ : Space) :
    ‖metricFactorErrorAmplitude q f z ξ‖ ≤
      (hq.C₀ * hf.C₁ * (2 * japaneseBracket z.1) * ‖z.1‖ +
        hq.C₁ * hf.C₀ * (2 * japaneseBracket z.2) * ‖z.2‖) *
          japaneseBracket ξ ^ (-1 : ℝ) := by
  have hq₀ (s x : Space) : ‖q s x‖ ≤ hq.C₀ := by
    simpa only [Real.rpow_zero, mul_one] using hq.norm_le s x
  have hf₀ (s x : Space) : ‖f s x‖ ≤ hf.C₀ := by
    simpa only [Real.rpow_zero, mul_one] using hf.norm_le s x
  have hqinc := low_weyl_order_zero_increment hq z.1 ξ z.2
    (show |(1 / 2 : ℝ)| ≤ 1 by norm_num)
  have hfinc := low_weyl_order_zero_increment hf z.2 ξ z.1
    (show |-(1 / 2 : ℝ)| ≤ 1 by norm_num)
  rw [neg_smul, ← sub_eq_add_neg] at hfinc
  rw [metricFactorErrorAmplitude, weylComposeAmplitude]
  let q₀ := q z.1 ξ
  let f₁ := f z.2 (ξ - (1 / 2 : ℝ) • z.1)
  let dq := q z.1 (ξ + (1 / 2 : ℝ) • z.2) - q₀
  let df := f₁ - f z.2 ξ
  calc
    _ = ‖q₀ * df + dq * f₁‖ := by congr 1; dsimp [q₀, f₁, dq, df]; ring
    _ ≤ ‖q₀ * df‖ + ‖dq * f₁‖ := norm_add_le _ _
    _ ≤ hq.C₀ * ((hf.C₁ * (2 * japaneseBracket z.1) *
        japaneseBracket ξ ^ (-1 : ℝ)) * ‖z.1‖) +
        ((hq.C₁ * (2 * japaneseBracket z.2) * japaneseBracket ξ ^ (-1 : ℝ)) * ‖z.2‖) *
          hf.C₀ := by
      simp only [norm_mul]
      exact add_le_add (mul_le_mul (hq₀ _ _) hfinc (norm_nonneg _)
        ((norm_nonneg (q z.1 ξ)).trans (hq₀ z.1 ξ))) (mul_le_mul hqinc (hf₀ _ _)
        (norm_nonneg _) ((norm_nonneg _).trans hqinc))
    _ = _ := by ring

/-- An order-minus-one double-shift amplitude has a spacetime operator
bound with one moment of the total shift. -/
theorem memLp_low_weyl_pair_order_neg_one {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {τ : Measure ℝ} [SFinite τ] {e : ℝ → Space × Space → Space → ℂ}
    {u : ℝ × Space → ℂ} {A : Space × Space → ℝ}
    (he : Measurable (Function.uncurry (fun t ↦ Function.uncurry (e t))))
    (hu : Measurable u) (hu₂ : MemLp (spatialFourierWeight (-1) u) 2 (τ.prod volume))
    (hA : Measurable A) (hA₀ : ∀ z, 0 ≤ A z)
    (hi : Integrable (fun z ↦ A z * (2 * japaneseBracket (z.1 + z.2))) (μ.prod ν))
    (hb : ∀ᵐ t ∂τ, ∀ z ξ, ‖e t z ξ‖ ≤ A z * japaneseBracket ξ ^ (-1 : ℝ)) :
    let E := fun p : ℝ × Space ↦ weylPairIntegral μ ν (e p.1) (fun x ↦ u (p.1, x)) p.2
    MemLp E 2 (τ.prod volume) ∧
      lpNorm E 2 (τ.prod volume) ≤
        (∫ z, A z * (2 * japaneseBracket (z.1 + z.2)) ∂(μ.prod ν)) *
          lpNorm (spatialFourierWeight (-1) u) 2 (τ.prod volume) := by
  let B (z : Space × Space) := A z * (2 * japaneseBracket (z.1 + z.2))
  have hB₀ (z : Space × Space) : 0 ≤ B z :=
    mul_nonneg (hA₀ z) (mul_nonneg (by norm_num) (japaneseBracket_pos _).le)
  have hB : Measurable B := hA.mul (lipschitzWith_japaneseBracket.continuous.measurable.comp
    (measurable_fst.add measurable_snd) |>.const_mul 2)
  let E (p : ℝ × Space) := weylPairIntegral μ ν (e p.1) (fun x ↦ u (p.1, x)) p.2
  let s (z : Space × Space) := z.1 + z.2
  have hs : Measurable s := measurable_fst.add measurable_snd
  have hearg : Measurable (fun p : (ℝ × Space) × (Space × Space) ↦
      (p.1.1, p.2, p.1.2 - (1 / 2 : ℝ) • s p.2)) := by fun_prop
  have huarg : Measurable (fun p : (ℝ × Space) × (Space × Space) ↦
      (p.1.1, p.1.2 - s p.2)) := by fun_prop
  have hK := (he.comp hearg).mul (hu.comp huarg)
  have hE : Measurable E := hK.stronglyMeasurable.integral_prod_right'.measurable
  apply spacetime_memLp_two_of_slice_bound (integral_nonneg hB₀) hu₂ hE.aestronglyMeasurable
  filter_upwards [hb] with t ht hut
  have hKu : Measurable (fun x : Space ↦ (japaneseBracket x ^ (-1 : ℝ)) • u (t, x)) :=
    (continuous_japaneseBracket_rpow (-1)).measurable.smul
      (hu.comp (measurable_const.prodMk measurable_id))
  let K (x : Space) (z : Space × Space) := e t z (x - (1 / 2 : ℝ) • s z) * u (t, x - s z)
  have hKt : Measurable (Function.uncurry K) :=
    hK.comp (show Measurable (fun p : Space × (Space × Space) ↦ ((t, p.1), p.2)) by fun_prop)
  obtain ⟨_, hm, hn⟩ := memLp_integral_of_norm_le_parametric_shift
    (σ := μ.prod ν) (K := K) hs hKt hB hi hB₀ hKu hut (fun x z ↦ by
      have hshift : x - (1 / 2 : ℝ) • s z = (x - s z) + (1 / 2 : ℝ) • s z := by module
      have hw := japaneseBracket_add_smul_rpow_le (x - s z) (s z)
        (show |(1 / 2 : ℝ)| ≤ 1 by norm_num) (-1)
      simp only [abs_neg, abs_one, Real.rpow_one] at hw
      dsimp only [K, B]
      rw [norm_mul, norm_smul, Real.norm_of_nonneg
        (Real.rpow_nonneg (japaneseBracket_pos _).le _)]
      calc
        _ ≤ (A z * japaneseBracket (x - (1 / 2 : ℝ) • s z) ^ (-1 : ℝ)) * ‖u (t, x - s z)‖ :=
          mul_le_mul_of_nonneg_right (ht _ _) (norm_nonneg _)
        _ ≤ _ := by
          change (A z * japaneseBracket (x - (1 / 2 : ℝ) • s z) ^ (-1 : ℝ)) *
              ‖u (t, x - s z)‖ ≤
            (A z * (2 * japaneseBracket (s z))) *
              (japaneseBracket (x - s z) ^ (-1 : ℝ) * ‖u (t, x - s z)‖)
          rw [hshift]
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hw (hA₀ z)) (norm_nonneg (u (t, x - s z))))
  exact ⟨hm, hn⟩

/-- Exact composition of two bounded order-zero amplitudes into the zeroth
midpoint product and its order-minus-one error. -/
theorem low_weyl_order_zero_comp_eq {μ ν : Measure Space}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q f : Space → Space → ℂ} {v : Space → ℂ} {D : ℝ}
    (hq : WeylAmplitudeBounds q 0) (hf : WeylAmplitudeBounds f 0)
    (hv : Measurable v) (hD : ∀ x, ‖v x‖ ≤ D) (x : Space) :
    weylFourierOp μ q (weylFourierOp ν f v) x =
      weylPairIntegral μ ν (fun z ξ ↦ q z.1 ξ * f z.2 ξ) v x +
        weylPairIntegral μ ν (metricFactorErrorAmplitude q f) v x := by
  have hq₀ (z ξ : Space) : ‖q z ξ‖ ≤ hq.C₀ := by
    simpa only [Real.rpow_zero, mul_one] using hq.norm_le z ξ
  have hf₀ (z ξ : Space) : ‖f z ξ‖ ≤ hf.C₀ := by
    simpa only [Real.rpow_zero, mul_one] using hf.norm_le z ξ
  have hC : 0 ≤ hq.C₀ := (norm_nonneg (q 0 0)).trans (hq₀ 0 0)
  have hF : 0 ≤ hf.C₀ := (norm_nonneg (f 0 0)).trans (hf₀ 0 0)
  have hgq (z ξ : Space) : ‖q z ξ‖ ≤ hq.C₀ * (1 + ‖z‖ + ‖ξ‖) ^ (0 : ℕ) := by
    simpa only [pow_zero, mul_one] using hq₀ z ξ
  have hgf (z ξ : Space) : ‖f z ξ‖ ≤ hf.C₀ * (1 + ‖z‖ + ‖ξ‖) ^ (0 : ℕ) := by
    simpa only [pow_zero, mul_one] using hf₀ z ξ
  have hm (σ : Measure Space) [IsFiniteMeasure σ] :
      Integrable (fun z : Space ↦ (1 + ‖z‖) ^ (0 : ℕ)) σ := by
    simp only [pow_zero]
    exact integrable_const _
  have hm' : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ (0 + 0 : ℕ)) μ := hm μ
  rw [weyl_fourier_op_comp hq.measurable hf.measurable hv hC hF hgq hgf hD hm' (hm ν)]
  let m (z : Space × Space) := x - (1 / 2 : ℝ) • (z.1 + z.2)
  let u (z : Space × Space) := v (x - (z.1 + z.2))
  let L (z : Space × Space) := q z.1 (m z) * f z.2 (m z) * u z
  let K (z : Space × Space) := weylComposeAmplitude q f z.1 z.2 (m z) * u z
  have hK := integrable_weyl_compose_integrand hq.measurable hf.measurable hv
    hC hF hgq hgf hD hm' (hm ν) x
  have hL : Integrable L (μ.prod ν) := by
    apply (integrable_const (hq.C₀ * hf.C₀ * D)).mono'
    · have hqm := hq.measurable
      have hfm := hf.measurable
      have hqa : Measurable (fun z : Space × Space ↦ (z.1, m z)) := by
        dsimp [m]
        fun_prop
      have hfa : Measurable (fun z : Space × Space ↦ (z.2, m z)) := by
        dsimp [m]
        fun_prop
      have hua : Measurable (fun z : Space × Space ↦ x - (z.1 + z.2)) := by fun_prop
      exact (((hqm.comp hqa).mul (hfm.comp hfa)).mul (hv.comp hua)).aestronglyMeasurable
    · exact .of_forall fun z ↦ by
        simp only [L, norm_mul]
        exact mul_le_mul (mul_le_mul (hq₀ _ _) (hf₀ _ _) (norm_nonneg _) hC)
          (hD _) (norm_nonneg _) (mul_nonneg hC hF)
  have hE : Integrable (fun z ↦ K z - L z) (μ.prod ν) := hK.sub hL
  change (∫ z, K z ∂(μ.prod ν)) =
    (∫ z, L z ∂(μ.prod ν)) +
      ∫ z, metricFactorErrorAmplitude q f z (m z) * u z ∂(μ.prod ν)
  rw [show (fun z ↦ metricFactorErrorAmplitude q f z (m z) * u z) = fun z ↦ K z - L z by
    funext z; dsimp only [metricFactorErrorAmplitude, K, L]; rw [sub_mul]]
  rw [← integral_add hL hE]
  exact integral_congr_ae (.of_forall fun z ↦ (add_sub_cancel _ _).symm)

open scoped ComplexConjugate in
/-- Left localization by an order-zero Weyl symbol disjoint from the
transition symbol leaves precisely the order-minus-one composition error. -/
theorem ae_low_weyl_order_zero_comp_of_disjoint {μ ν : Measure Space}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {q f : Space → Space → ℂ}
    (v : SchwartzMap Space ℂ)
    (hq : WeylAmplitudeBounds q 0) (hf : WeylAmplitudeBounds f 0)
    (hs : ∀ y η, weylShiftSymbol μ q y η = 0 ∨ weylShiftSymbol ν f y η = 0)
    (hK : ∀ g : SchwartzMap Space ℂ,
      Integrable (fun p : (Space × Space) × Space ↦
        (q p.1.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
          f p.1.2 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2))) *
            (v (p.2 - (p.1.1 + p.1.2)) * conj (g p.2))) ((μ.prod ν).prod volume))
    (hlocal : LocallyIntegrable
      (weylPairIntegral μ ν (fun p ξ ↦ q p.1 ξ * f p.2 ξ) v) volume) :
    weylFourierOp μ q (weylFourierOp ν f v) =ᵐ[volume]
      weylPairIntegral μ ν (metricFactorErrorAmplitude q f) v := by
  have hqi (η : Space) : Integrable (fun z ↦ q z η) μ := by
    refine (integrable_const hq.C₀).mono'
      (hq.measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    simpa only [Real.rpow_zero, mul_one] using hq.norm_le z η
  have hfi (η : Space) : Integrable (fun z ↦ f z η) ν := by
    refine (integrable_const hf.C₀).mono'
      (hf.measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    simpa only [Real.rpow_zero, mul_one] using hf.norm_le z η
  filter_upwards [ae_low_weyl_pair_zero_order_of_disjoint v hqi hfi hs hK hlocal] with x hx
  rw [low_weyl_order_zero_comp_eq hq hf v.continuous.measurable
    (v.norm_le_seminorm ℝ) x, hx, Pi.zero_apply, zero_add]

/-- The derivative of the regular cutoff frame along simultaneous angle and
scaled-frequency motion, resolved into the actual two partial derivatives. -/
theorem hasDerivAt_low_weyl_frame_path {T : ℝ × ℝ → Mat} {χ θ k : ℝ → ℝ}
    {a H r₁ δ : ℝ} (hT : DifferentiableAt ℝ T (θ a, k a))
    (hχ : DifferentiableAt ℝ χ (k a)) (hθ : HasDerivAt θ H⁻¹ a)
    (hk : HasDerivAt k ((r₁ - δ) * k a) a) :
    HasDerivAt (fun t ↦ χ (k t) • T (θ t, k t))
      (H⁻¹ • (χ (k a) • deriv (fun s ↦ T (s, k a)) (θ a)) +
        χ (k a) • (((r₁ - δ) * k a) • deriv (fun s ↦ T (θ a, s)) (k a)) +
        (deriv χ (k a) * ((r₁ - δ) * k a)) • T (θ a, k a)) a := by
  let L := fderiv ℝ T (θ a, k a)
  have hL : HasFDerivAt T L (θ a, k a) := hT.hasFDerivAt
  have h₁ : HasDerivAt (fun s ↦ T (s, k a)) (L (1, 0)) (θ a) :=
    hL.comp_hasDerivAt (θ a) ((hasDerivAt_id (θ a)).prodMk (hasDerivAt_const (θ a) (k a)))
  have h₂ : HasDerivAt (fun s ↦ T (θ a, s)) (L (0, 1)) (k a) :=
    hL.comp_hasDerivAt (k a) ((hasDerivAt_const (k a) (θ a)).prodMk (hasDerivAt_id (k a)))
  have hp : HasDerivAt (fun t ↦ T (θ t, k t)) (L (H⁻¹, (r₁ - δ) * k a)) a :=
    hL.comp_hasDerivAt a (hθ.prodMk hk)
  have hlin : L (H⁻¹, (r₁ - δ) * k a) =
      H⁻¹ • L (1, 0) + ((r₁ - δ) * k a) • L (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  refine ((hχ.hasDerivAt.comp a hk).smul hp).congr_deriv ?_
  rw [hlin, ← h₁.deriv, ← h₂.deriv, smul_add, Function.comp_apply,
    smul_comm (χ (k a)) H⁻¹]

/-- The transported cutoff symbol satisfies the diagonal equation with
the explicit cutoff derivative. Here the path uses the slow drift together
with the fast angle, and the correction uses the actual frequency derivative
of the inverse frame. -/
theorem low_weyl_diagonal_path_equation
    {P g χ θ k : ℝ → ℝ} {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {R : ℝ × ℝ → Mat} {a H freq α E r₁ δ : ℝ} {C : Mat}
    (hH : H ≠ 0) (hscale : k a = H * freq)
    (hθ : HasDerivAt θ H⁻¹ a) (hk : HasDerivAt k ((r₁ - δ) * k a) a)
    (hR : DifferentiableAt ℝ R (θ a, k a)) (hdet : (R (θ a, k a)).det ≠ 0)
    (hχ : DifferentiableAt ℝ χ (k a))
    (hangle : HasDerivAt (fun s ↦ R (s, k a))
      (k a • (smallHillReducedGenerator P g α E (k a) (θ a)).map Complex.ofReal *
        R (θ a, k a) - R (θ a, k a) * lowFrameDiagonal (smallBlochPhase M (k a))) (θ a)) :
    let T := fun p ↦ (R p)⁻¹
    let Q := fun s ↦ χ (k s) • T (θ s, k s)
    let A := (smallHillReducedGenerator P g α E (k a) (θ a)).map Complex.ofReal
    let C' := T (θ a, k a) * C * R (θ a, k a) +
      ((r₁ - δ) * k a) • deriv (fun t ↦ T (θ a, t)) (k a) * R (θ a, k a)
    deriv Q a + Q a * (freq • A) + Q a * C =
      lowFrameDiagonal (freq * smallBlochPhaseDivided M (k a)) * Q a +
        C' * Q a + (deriv χ (k a) * ((r₁ - δ) * k a)) • T (θ a, k a) := by
  dsimp only
  have hT := (hasFDerivAt_low_frame_inverse hR.hasFDerivAt hdet).differentiableAt
  rw [(hasDerivAt_low_weyl_frame_path hT hχ hθ hk).deriv]
  have h := low_weyl_diagonal_symbol_identity (χ := χ) (C := C)
    (Tk := deriv (fun t ↦ (R (θ a, t))⁻¹) (k a)) (r₁ := r₁) (δ := δ)
    hH hscale hdet hangle
  dsimp only at h
  rw [← h]
  abel

open scoped ComplexConjugate in
/-- Disjoint order-zero Weyl localizations of an escaping spacetime family
vanish in joint L². The support condition is on the reconstructed radian
symbols and therefore allows position-dependent plateaus. -/
theorem tendsto_low_weyl_disjoint_comp {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {τ : Measure ℝ} [SFinite τ]
    {q f : ℕ → ℝ → Space → Space → ℂ} {v : ℕ → ℝ → SchwartzMap Space ℂ}
    {A : Space × Space → ℝ}
    (hu : free_of_bounded_frequencies (τ.prod volume) (fun n p ↦ v n p.1 p.2))
    (hum : ∀ n, Measurable (fun p : ℝ × Space ↦ v n p.1 p.2))
    (hqm : ∀ n, Measurable (Function.uncurry (fun t ↦ Function.uncurry (q n t))))
    (hfm : ∀ n, Measurable (Function.uncurry (fun t ↦ Function.uncurry (f n t))))
    (hA : Measurable A) (hA₀ : ∀ z, 0 ≤ A z)
    (hi : Integrable (fun z ↦ A z * (2 * japaneseBracket (z.1 + z.2))) (μ.prod ν))
    (hb : ∀ n, ∀ᵐ t ∂τ, ∃ (hq : WeylAmplitudeBounds (q n t) 0) (hf : WeylAmplitudeBounds (f n t) 0),
      ∀ z, hq.C₀ * hf.C₁ * (2 * japaneseBracket z.1) * ‖z.1‖ +
        hq.C₁ * hf.C₀ * (2 * japaneseBracket z.2) * ‖z.2‖ ≤ A z)
    (hs : ∀ n t y η, weylShiftSymbol μ (q n t) y η = 0 ∨ weylShiftSymbol ν (f n t) y η = 0)
    (hK : ∀ n t (g : SchwartzMap Space ℂ),
      Integrable (fun p : (Space × Space) × Space ↦
        (q n t p.1.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
          f n t p.1.2 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2))) *
            (v n t (p.2 - (p.1.1 + p.1.2)) * conj (g p.2))) ((μ.prod ν).prod volume))
    (hlocal : ∀ n t, LocallyIntegrable
      (weylPairIntegral μ ν (fun p ξ ↦ q n t p.1 ξ * f n t p.2 ξ) (v n t)) volume) :
    Tendsto (fun n ↦ lpNorm (fun p : ℝ × Space ↦
      weylFourierOp μ (q n p.1) (weylFourierOp ν (f n p.1) (v n p.1)) p.2)
        2 (τ.prod volume)) atTop (𝓝 0) := by
  let u (n : ℕ) (p : ℝ × Space) := v n p.1 p.2
  let e (n : ℕ) (t : ℝ) := metricFactorErrorAmplitude (q n t) (f n t)
  let F (n : ℕ) (p : ℝ × Space) :=
    weylFourierOp μ (q n p.1) (weylFourierOp ν (f n p.1) (v n p.1)) p.2
  let E (n : ℕ) (p : ℝ × Space) :=
    weylPairIntegral μ ν (e n p.1) (fun x ↦ u n (p.1, x)) p.2
  let C := ∫ z, A z * (2 * japaneseBracket (z.1 + z.2)) ∂(μ.prod ν)
  have he (n : ℕ) : Measurable (Function.uncurry (fun t ↦ Function.uncurry (e n t))) := by
    have ha : Measurable (fun a : ℝ × (Space × Space) × Space ↦
        (a.1, a.2.1.1, a.2.2 + (1 / 2 : ℝ) • a.2.1.2)) := by fun_prop
    have hb' : Measurable (fun a : ℝ × (Space × Space) × Space ↦
        (a.1, a.2.1.2, a.2.2 - (1 / 2 : ℝ) • a.2.1.1)) := by fun_prop
    have hc : Measurable (fun a : ℝ × (Space × Space) × Space ↦ (a.1, a.2.1.1, a.2.2)) := by
      fun_prop
    have hd : Measurable (fun a : ℝ × (Space × Space) × Space ↦ (a.1, a.2.1.2, a.2.2)) := by
      fun_prop
    exact (((hqm n).comp ha).mul ((hfm n).comp hb')).sub
      (((hqm n).comp hc).mul ((hfm n).comp hd))
  have hE (n : ℕ) : Measurable (E n) := by
    have ha : Measurable (fun p : (ℝ × Space) × (Space × Space) ↦
        (p.1.1, p.2, p.1.2 - (1 / 2 : ℝ) • (p.2.1 + p.2.2))) := by fun_prop
    have huarg : Measurable (fun p : (ℝ × Space) × (Space × Space) ↦
        (p.1.1, p.1.2 - (p.2.1 + p.2.2))) := by fun_prop
    exact (((he n).comp ha).mul ((hum n).comp huarg)).stronglyMeasurable.integral_prod_right'.measurable
  have hF (n : ℕ) : Measurable (F n) :=
    measurable_timeWeylShiftIntegral (ν := μ) (hqm n)
      (measurable_timeWeylShiftIntegral (ν := ν) (hfm n) (hum n))
  have hEq (n : ℕ) : F n =ᵐ[τ.prod volume] E n := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hF n) (hE n))).mpr
    filter_upwards [hb n] with t ht
    obtain ⟨hq, hf, _⟩ := ht
    exact ae_low_weyl_order_zero_comp_of_disjoint (v n t) hq hf (hs n t) (hK n t) (hlocal n t)
  have hnorm (n : ℕ) : lpNorm (F n) 2 (τ.prod volume) ≤
      C * lpNorm (spatialFourierWeight (-1) (u n)) 2 (τ.prod volume) := by
    rw [← toReal_eLpNorm, eLpNorm_congr_ae (hEq n), toReal_eLpNorm]
    have huv := (memLp_spatialFourierWeight_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0) (hu.1 n)).1
    apply (memLp_low_weyl_pair_order_neg_one (he n) (hum n) huv hA hA₀ hi ?_).2
    filter_upwards [hb n] with t ht z ξ
    obtain ⟨hq, hf, hz⟩ := ht
    exact (norm_low_weyl_order_zero_product_error hq hf z ξ).trans
      (mul_le_mul_of_nonneg_right (hz z) (Real.rpow_nonneg (japaneseBracket_pos _).le _))
  have hzero := (free_of_bounded_frequencies_iff_tendsto_spatialFourierWeight
    (show (-1 : ℝ) < 0 by norm_num) hu.1 hu.2.1).mp hu
  exact squeeze_zero (fun _ ↦ lpNorm_nonneg) hnorm
    (by simpa only [mul_zero] using tendsto_const_nhds.mul hzero)

end NLW
