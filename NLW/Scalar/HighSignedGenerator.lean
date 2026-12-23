module

public import NLW.Scalar.TwoMeasuresSymbol
public import NLW.Scalar.WeylCommutator
public import NLW.Scalar.FreeFrequency
public import NLW.Scalar.TemporalProducts
public import NLW.Scalar.PositiveMetricDrift
public import NLW.Scalar.WindowFourierDecay
public import NLW.Scalar.WeylMetricGradient

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The high-frequency signed Hill generator

The current converts the generator contribution into diagonal scalar
commutators. Their first corrections are computed with radian Fourier shifts.
-/

public section

namespace NLW

open MeasureTheory Filter
open scoped ENNReal Matrix Topology ContDiff

/-- The ordinary spatial generator has the prefactor `H⁻¹` with scaled frequency `k = H * lam`. -/
@[expose] noncomputable def highSignedGenerator (H lam V : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  H⁻¹ • complexScaledHillGenerator (H * lam) V

/-- Both pointwise zeroth products cancel, including the potential part. -/
theorem high_signed_generator_zeroth (H lam V : ℝ) (Q : ℂ) :
    (highSignedGenerator H lam V)ᴴ * (Q • hillCurrentMatrix) +
      (Q • hillCurrentMatrix) * highSignedGenerator H lam V = 0 := by
  simp only [highSignedGenerator, Matrix.conjTranspose_smul, star_trivial,
    Matrix.mul_smul, Matrix.smul_mul, complexScaledHillGenerator_conjTranspose_mul_current,
    smul_neg]
  rw [smul_comm (H⁻¹ : ℝ) Q, neg_add_cancel]

/-- Multiplication by the current diagonalizes the generator before quantization. -/
theorem hillCurrentMatrix_mul_highSignedGenerator {H : ℝ} (hH : H ≠ 0) (lam V : ℝ) :
    hillCurrentMatrix * highSignedGenerator H lam V =
      (Complex.I / 2) •
        !![((lam + lam * (V / (H * lam) ^ 2) : ℝ) : ℂ), 0; 0, (lam : ℂ)] := by
  by_cases hl : lam = 0
  · subst lam
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [highSignedGenerator, complexScaledHillGenerator, scaledHillGenerator,
        hillCurrentMatrix, Complex.real_smul, Matrix.mul_apply, Fin.sum_univ_two]
  · have hH' : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH
    have hl' : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [highSignedGenerator, complexScaledHillGenerator, scaledHillGenerator,
        hillCurrentMatrix, Complex.real_smul, Matrix.mul_apply, Fin.sum_univ_two,
        Complex.ofReal_div] <;>
      field_simp [hH', hl', Complex.I_ne_zero]
    ring

/-- The negative frequency symbol is the free scalar diagonal plus a
potential term in its first entry. -/
theorem neg_hillCurrentFrequencySymbol_eq_free_add {k : ℝ} (hk : k ≠ 0) (V : ℝ) :
    -hillCurrentFrequencySymbol k V =
      (-(1 / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        !![((V / (2 * k ^ 2) : ℝ) : ℂ), 0; 0, 0] := by
  rw [neg_hillCurrentFrequencySymbol_eq hk]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Complex.ofReal_div]
  ring

/-- For orders zero and one the scalar Weyl correction has order zero,
and the remainder maps the spatial norm of order minus one to `L²`.
The two entries of the current-weighted generator use this same expansion. -/
theorem high_signed_commutator_expansion {μ ν : Measure Space}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q f : Space → Space → ℂ} {v : Space → ℂ}
    (hq : WeylAmplitudeBounds q 0) (hf : WeylAmplitudeBounds f 1)
    (hμ : Integrable (weylPairMoment (-1) (-1)) μ)
    (hν : Integrable (weylPairMoment (-1) (-1)) ν)
    (hv : Continuous v) (hvs : HasCompactSupport v) :
    (∀ x : Space,
      weylFourierOp μ q (weylFourierOp ν f v) x -
        weylFourierOp ν f (weylFourierOp μ q v) x =
        weylPairIntegral μ ν (fun p y ↦ weylPairPoissonAmplitude q f p y / Complex.I) v x +
          weylCommutatorRemainder μ ν q f v x) ∧
    MemLp (weylCommutatorRemainder μ ν q f v) 2 volume ∧
    lpNorm (weylCommutatorRemainder μ ν q f v) 2 volume ≤
      (2 * (((hq.C₂ * hf.C₀ + hq.C₀ * hf.C₂) / 8 + hq.C₁ * hf.C₁ / 4) *
        ((∫ z, weylPairMoment (-1) (-1) z ∂μ) *
          (∫ z, weylPairMoment (-1) (-1) z ∂ν)))) *
        lpNorm (fun x ↦ japaneseBracket x ^ (-1 : ℝ) • v x) 2 volume := by
  have hm : (0 : ℝ) + 1 - 2 = -1 := by norm_num
  have h := weyl_fourier_commutator_expansion (μ := μ) (ν := ν) (-1) hq hf
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
    (by rwa [hm]) (by rwa [hm]) hv hvs
  simpa only [hm, sub_self, Real.rpow_zero, one_smul] using h


open scoped InnerProductSpace

/-- The Hamilton derivative in ordinary spatial coordinates with radian covectors. -/
@[expose] noncomputable def highSignedHamilton (f q : Space × Space → ℂ)
    (w : Space × Space) : ℂ :=
  ∑ i : Fin 3,
    (fderiv ℝ f w (0, EuclideanSpace.basisFun (Fin 3) ℝ i) *
        fderiv ℝ q w (EuclideanSpace.basisFun (Fin 3) ℝ i, 0) -
      fderiv ℝ f w (EuclideanSpace.basisFun (Fin 3) ℝ i, 0) *
        fderiv ℝ q w (0, EuclideanSpace.basisFun (Fin 3) ℝ i))

/-- The upper entry of the current-weighted generator after the factor `i/2`
is removed, on the region where the fixed low cutoff is one. -/
@[expose] noncomputable def highSignedProfile (H V s : ℝ) : ℝ :=
  s + V / H ^ 2 / s

/-- In the region where the cutoff is one the first signed correction is the
free Hamilton test plus the inverse-square potential correction. The potential
and scale are held fixed in this spatial calculation. -/
theorem high_signed_hamilton_profile {lam : Space × Space → ℝ}
    {q : Space × Space → ℂ} {w : Space × Space} {H V : ℝ}
    (hH : H ≠ 0) (hl : lam w ≠ 0) (hd : DifferentiableAt ℝ lam w) :
    -(1 / 2 : ℂ) * highSignedHamilton (fun z ↦ (highSignedProfile H V (lam z) : ℂ)) q w =
      -(1 / 2 : ℂ) * highSignedHamilton (fun z ↦ (lam z : ℂ)) q w +
        ((V / (2 * (H * lam w) ^ 2) : ℝ) : ℂ) *
          highSignedHamilton (fun z ↦ (lam z : ℂ)) q w := by
  have h := (hasDerivAt_id (lam w)).add
    ((hasDerivAt_inv hl).const_mul (V / H ^ 2))
  have hprofile : HasDerivAt (highSignedProfile H V)
      (1 - V / (H * lam w) ^ 2) (lam w) := by
    convert h using 1
    · funext x
      simp [highSignedProfile, div_eq_mul_inv]
    · field_simp [hH, hl]
      ring
  have hderiv (v : Space × Space) :
      fderiv ℝ (fun z ↦ (highSignedProfile H V (lam z) : ℂ)) w v =
        ((1 - V / (H * lam w) ^ 2 : ℝ) : ℂ) *
          fderiv ℝ (fun z ↦ (lam z : ℂ)) w v := by
    have ha := Complex.ofRealCLM.hasFDerivAt.comp w
      (hprofile.hasFDerivAt.comp w hd.hasFDerivAt)
    have hb := Complex.ofRealCLM.hasFDerivAt.comp w hd.hasFDerivAt
    change HasFDerivAt (fun z ↦ (highSignedProfile H V (lam z) : ℂ)) _ w at ha
    change HasFDerivAt (fun z ↦ (lam z : ℂ)) _ w at hb
    rw [ha.fderiv, hb.fderiv]
    simp [ContinuousLinearMap.toSpanSingleton_apply, Complex.ofReal_mul, mul_comm]
  have hfactor : (-(1 / 2 : ℂ)) * ((1 - V / (H * lam w) ^ 2 : ℝ) : ℂ) =
      -(1 / 2 : ℂ) + ((V / (2 * (H * lam w) ^ 2) : ℝ) : ℂ) := by
    push_cast
    ring
  unfold highSignedHamilton
  simp_rw [hderiv, mul_assoc, ← mul_sub]
  rw [← Finset.mul_sum, ← mul_assoc, hfactor, add_mul]

/-- Uniform gain on the entire high region for the potential coefficient.
The bound is independent of any upper cutoff on the magnitude. -/
theorem norm_high_signed_potential_coefficient_le {k eta N V : ℝ}
    (hpos : 0 < eta * N) (hk : eta * N ≤ k) :
    ‖((V / (2 * k ^ 2) : ℝ) : ℂ)‖ ≤ |V| / 2 * (eta * N)⁻¹ ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (mul_pos two_pos (sq_pos_of_pos (hpos.trans_le hk)))]
  rw [div_mul_eq_div_div, inv_pow, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hpos)
    (pow_le_pow_left₀ hpos.le hk 2)


/-- The quadratic remainder acts on general measurable Fourier fields with
finite spatial norm of order minus one. -/
theorem memLp_high_signed_commutator_remainder_slice {μ ν : Measure Space}
    [SFinite μ] [SFinite ν]
    {q f : Space → Space → ℂ} {v : Space → ℂ}
    (hq : WeylAmplitudeBounds q 0) (hf : WeylAmplitudeBounds f 1)
    (hμ : Integrable (weylPairMoment (-1) (-1)) μ)
    (hν : Integrable (weylPairMoment (-1) (-1)) ν)
    (hv : Measurable v)
    (hvi : MemLp (fun x ↦ japaneseBracket x ^ (-1 : ℝ) • v x) 2 volume) :
    MemLp (weylCommutatorRemainder μ ν q f v) 2 volume ∧
    lpNorm (weylCommutatorRemainder μ ν q f v) 2 volume ≤
      (2 * (((hq.C₂ * hf.C₀ + hq.C₀ * hf.C₂) / 8 + hq.C₁ * hf.C₁ / 4) *
        ((∫ z, weylPairMoment (-1) (-1) z ∂μ) *
          (∫ z, weylPairMoment (-1) (-1) z ∂ν)))) *
        lpNorm (fun x ↦ japaneseBracket x ^ (-1 : ℝ) • v x) 2 volume := by
  have hm : (0 : ℝ) + 1 - 2 = -1 := by norm_num
  have hm' : (1 : ℝ) + 0 - 2 = -1 := by norm_num
  obtain ⟨_, hqMem, hqB⟩ := memLp_weyl_pair_remainder (μ := μ) (ν := ν) (-1) hq hf
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
    (by rwa [hm]) (by rwa [hm]) hv hvi
  obtain ⟨_, hfMem, hfB⟩ := memLp_weyl_pair_remainder (μ := ν) (ν := μ) (-1) hf hq
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
    (by rwa [hm']) (by rwa [hm']) hv hvi
  simp only [hm, sub_self, Real.rpow_zero, one_smul] at hqMem hqB
  simp only [hm', sub_self, Real.rpow_zero, one_smul] at hfMem hfB
  let Rq := weylPairIntegral μ ν (weylPairRemainderAmplitude q f) v
  let Rf := weylPairIntegral ν μ (weylPairRemainderAmplitude f q) v
  have h : weylCommutatorRemainder μ ν q f v = Rq - Rf := rfl
  rw [h]
  refine ⟨hqMem.sub hfMem, (lpNorm_sub_le hqMem (by norm_num)).trans ?_⟩
  exact (add_le_add hqB hfB).trans_eq (by ring)

/-- The quadratic commutator remainder satisfies the order-minus-one estimate
in joint time and radian frequency. The coefficient bound is uniform in time. -/
theorem memLp_high_signed_commutator_remainder
    {τ : Measure ℝ} [SFinite τ] {μ ν : Measure Space}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q f : ℝ → Space → Space → ℂ} {u : ℝ × Space → ℂ} {C : ℝ}
    (hq : ∀ a, WeylAmplitudeBounds (q a) 0)
    (hf : ∀ a, WeylAmplitudeBounds (f a) 1)
    (hμ : Integrable (weylPairMoment (-1) (-1)) μ)
    (hν : Integrable (weylPairMoment (-1) (-1)) ν)
    (hC : 0 ≤ C)
    (hb : ∀ a, 2 * ((((hq a).C₂ * (hf a).C₀ + (hq a).C₀ * (hf a).C₂) / 8 +
        (hq a).C₁ * (hf a).C₁ / 4) *
      ((∫ z, weylPairMoment (-1) (-1) z ∂μ) *
        (∫ z, weylPairMoment (-1) (-1) z ∂ν))) ≤ C)
    (hu : MemLp u 2 (τ.prod volume))
    (hum : Measurable u)
    (hm : AEStronglyMeasurable (fun p : ℝ × Space ↦
      weylCommutatorRemainder μ ν (q p.1) (f p.1) (fun x ↦ u (p.1, x)) p.2)
      (τ.prod volume)) :
    MemLp (fun p : ℝ × Space ↦
      weylCommutatorRemainder μ ν (q p.1) (f p.1) (fun x ↦ u (p.1, x)) p.2)
      2 (τ.prod volume) ∧
    lpNorm (fun p : ℝ × Space ↦
      weylCommutatorRemainder μ ν (q p.1) (f p.1) (fun x ↦ u (p.1, x)) p.2)
      2 (τ.prod volume) ≤ C * lpNorm (spatialFourierWeight (-1) u) 2 (τ.prod volume) := by
  apply spacetime_memLp_two_of_slice_bound hC
    (memLp_spatialFourierWeight_of_nonpos (by norm_num) hu).1 hm
  refine .of_forall fun a ha ↦ ?_
  have hmeas : Measurable (fun x ↦ u (a, x)) := hum.comp measurable_prodMk_left
  obtain ⟨hi, hn⟩ :=
    memLp_high_signed_commutator_remainder_slice (hq a) (hf a) hμ hν hmeas ha
  exact ⟨hi, hn.trans (mul_le_mul_of_nonneg_right (hb a) lpNorm_nonneg)⟩

private theorem norm_integral_high_signed_pairing_le {X : Type*} [MeasurableSpace X]
    {σ : Measure X} {u v : X → ℂ} (hu : MemLp u 2 σ) (hv : MemLp v 2 σ) :
    ‖∫ x, v x * star (u x) ∂σ‖ ≤ lpNorm v 2 σ * lpNorm u 2 σ := by
  have hn (x : X) : ‖v x * star (u x)‖ = ‖v x‖ * ‖u x‖ := by
    rw [norm_mul, norm_star]
  have hle := norm_integral_le_integral_norm (μ := σ) (fun x ↦ v x * star (u x))
  simp_rw [hn] at hle
  refine hle.trans ?_
  have ht : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (ht.symm ▸ hv) (ht.symm ▸ hu)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top
      hv.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top
      hu.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat, one_div] using h

/-- The potential and quadratic Weyl errors vanish in the integrated pairing.
The potential is given by its order-zero shift density, with an integrable
majorant independent of time and of the upper end of the frequency range. -/
theorem tendsto_integral_high_signed_errors {τ : Measure ℝ} [SFinite τ]
    {ν : Measure Space} [SFinite ν]
    {u R : ℕ → ℝ × Space → ℂ} {b : ℕ → ℝ × Space × Space → ℂ}
    {A : Space → ℝ} {eta : ℝ} {N : ℕ → ℝ} {C : ℝ}
    (hu : free_of_bounded_frequencies (τ.prod volume) u)
    (huMeas : ∀ n, Measurable (u n)) (hR : ∀ n, MemLp (R n) 2 (τ.prod volume))
    (hRbound : ∀ n, lpNorm (R n) 2 (τ.prod volume) ≤
      C * lpNorm (spatialFourierWeight (-1) (u n)) 2 (τ.prod volume))
    (hb : ∀ n, Measurable (b n)) (hA₀ : ∀ z, 0 ≤ A z) (hA : Integrable A ν)
    (hpot : ∀ n, ∀ᵐ a ∂τ, ∀ᵐ z ∂ν, ∀ x,
      ‖b n (a, z, x)‖ ≤ (eta * N n)⁻¹ ^ 2 * A z)
    (heta : 0 < eta) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n ↦ ∫ p, (timeWeylShiftIntegral ν (b n) (u n) p + R n p) *
      star (u n p) ∂(τ.prod volume)) atTop (𝓝 0) := by
  let d (n : ℕ) : ℝ := (eta * N n)⁻¹ ^ 2
  let P (n : ℕ) := timeWeylShiftIntegral ν (b n) (u n)
  let σ := τ.prod (volume : Measure Space)
  obtain ⟨B, hB⟩ := hu.2.1
  have hM : 0 ≤ ∫ z, A z ∂ν := integral_nonneg hA₀
  have hP (n : ℕ) : MemLp (P n) 2 σ ∧
      lpNorm (P n) 2 σ ≤ (d n * ∫ z, A z ∂ν) * lpNorm (u n) 2 σ := by
    have hm : Integrable (fun z ↦ d n * A z *
        (2 * japaneseBracket z) ^ (|(0 : ℝ) - 0| + |(0 : ℝ)|)) ν := by
      simpa only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one] using
        hA.const_mul (d n)
    have hdom : ∀ᵐ a ∂τ, ∀ᵐ z ∂ν, ∀ x,
        ‖b n (a, z, x)‖ ≤ d n * A z * japaneseBracket x ^ (0 : ℝ) := by
      simpa only [Real.rpow_zero, mul_one] using hpot n
    have hmoment : (∫ z, d n * A z *
        (2 * japaneseBracket z) ^ (|(0 : ℝ) - 0| + |(0 : ℝ)|) ∂ν) ≤
        d n * ∫ z, A z ∂ν := by
      simp only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one, integral_const_mul, le_refl]
    have hw : MemLp (spatialFourierWeight 0 (u n)) 2 (τ.prod volume) := by
      rw [spatialFourierWeight_zero]
      exact hu.1 n
    have h := memLp_timeWeylShiftIntegral 0 0 (hb n) (huMeas n) hdom hm
      (mul_nonneg (sq_nonneg _) hM) hmoment hw
    simpa only [sub_zero, spatialFourierWeight_zero] using h
  have hd : Tendsto d atTop (𝓝 0) := by
    have hh := (tendsto_const_mul_atTop_of_pos heta).2 hN
    simpa only [d, Pi.inv_apply, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hh.inv_tendsto_atTop.pow 2
  have hp₀ : Tendsto (fun n ↦ lpNorm (P n) 2 σ) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ ↦ lpNorm_nonneg)
      (fun n ↦ (hP n).2.trans (mul_le_mul_of_nonneg_left (hB n)
        (mul_nonneg (sq_nonneg _) hM)))
    simpa only [zero_mul] using (hd.mul tendsto_const_nhds).mul
      (tendsto_const_nhds (x := B))
  have hr₀ := (free_of_bounded_frequencies_iff_tendsto_spatialFourierWeight
    (neg_lt_zero.mpr zero_lt_one) hu.1 hu.2.1).1 hu
  have hr : Tendsto (fun n ↦ lpNorm (R n) 2 σ) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ lpNorm_nonneg) hRbound (by
      simpa only [mul_zero] using tendsto_const_nhds.mul hr₀)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ ↦ norm_nonneg _)
    (g := fun n ↦ (lpNorm (P n) 2 σ + lpNorm (R n) 2 σ) * B)
  · intro n
    refine (norm_integral_high_signed_pairing_le (hu.1 n) ((hP n).1.add (hR n))).trans ?_
    exact mul_le_mul (lpNorm_add_le (g := R n) (hP n).1 (by norm_num)) (hB n) lpNorm_nonneg
      (add_nonneg lpNorm_nonneg lpNorm_nonneg)
  · simpa only [add_zero, zero_mul] using (hp₀.add hr).mul (tendsto_const_nhds (x := B))


/-- The directional covector jet of one synthesized Fourier mode. -/
@[expose] noncomputable def signedFrequencyJet (a : Space → Space → ℂ)
    (y ξ e z : Space) : ℂ :=
  radianPhase y z * fderiv ℝ (a z) ξ e

/-- The directional spatial jet of one synthesized Fourier mode. -/
@[expose] noncomputable def signedSpaceJet (a : Space → Space → ℂ)
    (y ξ e z : Space) : ℂ :=
  radianPhase y z * (Complex.I * (inner ℝ e z : ℂ) * a z ξ)

/-- Synthesis of the first scalar correction in radian coordinates gives the
negative Hamilton derivative of the test. The hypotheses identify the first
derivatives of each single-symbol synthesis with its Fourier integrals. -/
theorem weyl_pair_poisson_eq_neg_highSignedHamilton
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q f : Space → Space → ℂ} {Q F : Space × Space → ℂ} (y ξ : Space)
    (hqξ : ∀ e, Integrable (signedFrequencyJet q y ξ e) μ)
    (hqy : ∀ e, Integrable (signedSpaceJet q y ξ e) μ)
    (hfξ : ∀ e, Integrable (signedFrequencyJet f y ξ e) ν)
    (hfy : ∀ e, Integrable (signedSpaceJet f y ξ e) ν)
    (hQξ : ∀ e, fderiv ℝ Q (y, ξ) (0, e) = ∫ z, signedFrequencyJet q y ξ e z ∂μ)
    (hQy : ∀ e, fderiv ℝ Q (y, ξ) (e, 0) = ∫ z, signedSpaceJet q y ξ e z ∂μ)
    (hFξ : ∀ e, fderiv ℝ F (y, ξ) (0, e) = ∫ z, signedFrequencyJet f y ξ e z ∂ν)
    (hFy : ∀ e, fderiv ℝ F (y, ξ) (e, 0) = ∫ z, signedSpaceJet f y ξ e z ∂ν) :
    weylPairShiftSymbol μ ν (weylPairPoissonAmplitude q f) y ξ =
      -highSignedHamilton F Q (y, ξ) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let A (i : Fin 3) (p : Space × Space) :=
    signedFrequencyJet q y ξ (e i) p.1 * signedSpaceJet f y ξ (e i) p.2
  let B (i : Fin 3) (p : Space × Space) :=
    signedSpaceJet q y ξ (e i) p.1 * signedFrequencyJet f y ξ (e i) p.2
  have hsum (L : Space →L[ℝ] ℂ) (z : Space) :
      L z = ∑ i : Fin 3, (inner ℝ (e i) z : ℂ) * L (e i) := by
    nth_rw 1 [← e.sum_repr' z, map_sum]
    simp only [map_smul, Complex.real_smul]
  have he (p : Space × Space) :
      radianPhase y (p.1 + p.2) * weylPairPoissonAmplitude q f p ξ =
        (∑ i : Fin 3, A i p) - ∑ i : Fin 3, B i p := by
    rw [radianPhase_add, weylPairPoissonAmplitude, hsum _ p.2, hsum _ p.1]
    simp only [mul_sub, Finset.sum_mul, Finset.mul_sum]
    congr 1
    all_goals
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [A, B, signedFrequencyJet, signedSpaceJet]
      ring
  have hA (i : Fin 3) : Integrable (A i) (μ.prod ν) := (hqξ _).mul_prod (hfy _)
  have hB (i : Fin 3) : Integrable (B i) (μ.prod ν) := (hqy _).mul_prod (hfξ _)
  unfold weylPairShiftSymbol
  simp_rw [he]
  rw [integral_sub (integrable_finsetSum _ (fun i _ ↦ hA i))
    (integrable_finsetSum _ (fun i _ ↦ hB i))]
  rw [integral_finsetSum _ (fun i _ ↦ hA i), integral_finsetSum _ (fun i _ ↦ hB i)]
  have hAi (i : Fin 3) :
      (∫ p, A i p ∂(μ.prod ν)) = fderiv ℝ Q (y, ξ) (0, e i) *
        fderiv ℝ F (y, ξ) (e i, 0) := by
    rw [hQξ, hFy]
    exact integral_prod_mul _ _
  have hBi (i : Fin 3) :
      (∫ p, B i p ∂(μ.prod ν)) = fderiv ℝ Q (y, ξ) (e i, 0) *
        fderiv ℝ F (y, ξ) (0, e i) := by
    rw [hQy, hFξ]
    exact integral_prod_mul _ _
  simp only [hAi, hBi, highSignedHamilton, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [e]
  ring


private theorem spatial_jet_potential_mul
    {a g : Space → ℂ} {A B : ℝ} {m : ℕ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ g)
    (haj : ∀ n ≤ m, ∀ y ∈ tsupport g, ‖iteratedFDeriv ℝ n a y‖ ≤ A)
    (hgj : ∀ n ≤ m, ∀ y, ‖iteratedFDeriv ℝ n g y‖ ≤ B) :
    ∀ n ≤ m, ∀ y, ‖iteratedFDeriv ℝ n (fun x ↦ a x * g x) y‖ ≤ 2 ^ m * A * B := by
  intro n hn y
  by_cases hy : y ∈ tsupport g
  · refine (norm_iteratedFDeriv_mul_le ha hg y (by simp)).trans ?_
    calc
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i a y‖ * ‖iteratedFDeriv ℝ (n - i) g y‖) ≤
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A * B := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (haj i (hi'.trans hn) y hy) (Nat.cast_nonneg _))
            (hgj (n - i) ((Nat.sub_le ..).trans hn) y) (norm_nonneg _) (by positivity)
      _ = 2 ^ n * A * B := by
        simp only [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
          Nat.cast_ofNat]
      _ ≤ 2 ^ m * A * B := by
        gcongr
        norm_num
  · have hz : (fun x ↦ a x * g x) =ᶠ[𝓝 y] (fun _ ↦ (0 : ℂ)) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with x hx
      change g x = 0 at hx
      rw [hx, mul_zero]
    rw [(hz.iteratedFDeriv ℝ n).eq_of_nhds]
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_zero, norm_zero]
      positivity
    | succ n =>
      rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      positivity

/-- The potential Hamilton bracket has a common integrable shift envelope.
Only the spatial derivatives of the inverse-square coefficient on the support
of the Hamilton test enter the estimate. The shift argument is in cycles
and denotes the radian shift obtained by multiplying by twice pi. -/
theorem exists_high_signed_potential_shift_envelope {K : Set Space} (hK : IsCompact K) :
    ∃ W : Space → ℝ, (∀ l, 0 ≤ W l) ∧ Integrable W ∧
      Integrable (fun l ↦ ‖(2 * Real.pi : ℝ) • l‖ ^ 2 * W l) ∧
      ∀ {a g : Space → Space → ℂ} {A B eta N : ℝ},
        0 ≤ A → 0 ≤ B →
        (∀ ξ, ContDiff ℝ ∞ (fun y ↦ a y ξ)) →
        (∀ ξ, ContDiff ℝ ∞ (fun y ↦ g y ξ)) →
        (∀ ξ, tsupport (fun y ↦ g y ξ) ⊆ K) →
        (∀ ξ n, n ≤ 8 → ∀ y ∈ tsupport (fun x ↦ g x ξ),
          ‖iteratedFDeriv ℝ n (fun x ↦ a x ξ) y‖ ≤ A * (eta * N)⁻¹ ^ 2) →
        (∀ ξ n, n ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ n (fun x ↦ g x ξ) y‖ ≤ B) →
        ∀ l ξ, ‖windowSpatialFourier (fun y ξ ↦ a y ξ * g y ξ) l ξ‖ ≤
          (eta * N)⁻¹ ^ 2 * (A * B * W l) := by
  obtain ⟨C, D, hC, _, henv⟩ := exists_window_spatial_fourier_envelopes hK
  obtain ⟨W₀, _, hW₀, _, _, hW₀pos, _, hW₀i, hW₀₂, _, _, _⟩ :=
    henv (q := fun _ _ ↦ 0) (L := 1) zero_le_one contDiff_const
      (fun _ ↦ by simp) (fun n _ y _ ↦ by simp)
      (fun n _ y _ ↦ by simp) (fun n _ y _ ↦ by simp)
  let W (l : Space) := (2 : ℝ) ^ (8 : ℕ) * W₀ l
  refine ⟨W, fun l ↦ mul_nonneg (by positivity) (hW₀pos l).1, hW₀i.const_mul _, ?_, ?_⟩
  · refine (hW₀₂.const_mul ((2 * Real.pi : ℝ) ^ 2 * 2 ^ (8 : ℕ))).congr (.of_forall fun l ↦ ?_)
    dsimp only [W]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    ring
  · intro a g A B eta N hA hB ha hg hs haj hgj l ξ
    let p (y : Space) := a y ξ * g y ξ
    let L : ℝ := 2 ^ (8 : ℕ) * (A * (eta * N)⁻¹ ^ 2) * B
    have hp : ContDiff ℝ ∞ p := (ha ξ).mul (hg ξ)
    have hps : tsupport p ⊆ K :=
      tsupport_mul_subset_right.trans (hs ξ)
    have hpj : ∀ n ≤ 8, ∀ y, ‖iteratedFDeriv ℝ n p y‖ ≤ L :=
      spatial_jet_potential_mul (mul_nonneg hA (sq_nonneg _)) hB (ha ξ) (hg ξ) (haj ξ) (hgj ξ)
    obtain ⟨W₁, _, hW₁, _, _, _, hbound, _⟩ :=
      henv (q := fun y _ ↦ p y) (L := L) (by dsimp only [L]; positivity)
        (hp.comp contDiff_fst) (fun _ ↦ hps) (fun n hn y _ ↦ hpj n hn y)
        (fun n _ y _ ↦ by simp [show 0 ≤ L from by dsimp only [L]; positivity])
        (fun n _ y _ ↦ by simp [show 0 ≤ L from by dsimp only [L]; positivity])
    change ‖windowSpatialFourier (fun y _ ↦ p y) l ξ‖ ≤ _
    refine ((hbound l ξ).1).trans_eq ?_
    rw [(hW₁ l).1]
    dsimp only [W, L]
    rw [(hW₀ l).1]
    ring


/-- The two diagonal principal entries collect into the free identity matrix
term and the potential correction on the first entry. -/
theorem high_signed_first_correction_matrix {lam : Space × Space → ℝ}
    {q : Space × Space → ℂ} {w : Space × Space} {H V : ℝ}
    (hH : H ≠ 0) (hl : lam w ≠ 0) (hd : DifferentiableAt ℝ lam w) :
    Matrix.diagonal ![
      -(1 / 2 : ℂ) * highSignedHamilton (fun z ↦ (highSignedProfile H V (lam z) : ℂ)) q w,
      -(1 / 2 : ℂ) * highSignedHamilton (fun z ↦ (lam z : ℂ)) q w] =
    (-(1 / 2 : ℂ) * highSignedHamilton (fun z ↦ (lam z : ℂ)) q w) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      Matrix.diagonal ![((V / (2 * (H * lam w) ^ 2) : ℝ) : ℂ) *
        highSignedHamilton (fun z ↦ (lam z : ℂ)) q w, 0] := by
  rw [high_signed_hamilton_profile hH hl hd]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Dividing by the factor of `i` in the Weyl commutator cancels the
generator's imaginary scalar, leaving half of the radian bracket. -/
theorem weyl_pair_poisson_high_signed_div_I {q f : Space → Space → ℂ}
    (h : ∀ z x, DifferentiableAt ℝ (f z) x) (p : Space × Space) (x : Space) :
    weylPairPoissonAmplitude q (fun z ξ ↦ (Complex.I / 2) * f z ξ) p x / Complex.I =
      (1 / 2 : ℂ) * weylPairPoissonAmplitude q f p x := by
  simp only [weylPairPoissonAmplitude, fderiv_const_mul (h p.2 x),
    smul_apply, smul_eq_mul]
  field_simp [Complex.I_ne_zero]

/-- Spatial Fourier inversion in cycles synthesizes the potential correction
with actual radian shifts. -/
theorem radian_synthesis_window_spatial_fourier {g : Space → Space → ℂ} (y ξ : Space)
    (hg : ContDiff ℝ 8 (fun x ↦ g x ξ)) (hs : HasCompactSupport (fun x ↦ g x ξ)) :
    Integrable (fun l ↦ windowSpatialFourier g l ξ) ∧
      (∫ l, radianPhase y ((2 * Real.pi : ℝ) • l) * windowSpatialFourier g l ξ) = g y ξ := by
  obtain ⟨_, _, hdecay⟩ := exists_cubic_fourier_moment_le
  obtain ⟨_, _, _, hi, hinv⟩ := hdecay hg hs
  refine ⟨hi, ?_⟩
  rw [← congrFun hinv y, Real.fourierInv_eq']
  apply integral_congr_ae
  refine .of_forall fun l ↦ ?_
  simp only [radianPhase, real_inner_smul_right, real_inner_comm y l, windowSpatialFourier,
    smul_eq_mul]

/-- A two-shift correction and a one-shift symbol with equal radian syntheses
give the same tested operator on spatial Schwartz functions. -/
theorem integral_weyl_pairing_eq_of_radian_symbols_eq
    {Z Z' : Type*} [MeasurableSpace Z] [MeasurableSpace Z']
    {μ : Measure Z} {ν : Measure Z'} [SFinite μ] [SFinite ν]
    {a : Z → Space → ℂ} {b : Z' → Space → ℂ} {s : Z → Space} {r : Z' → Space}
    (hs : Measurable s) (hr : Measurable r)
    (ha : ∀ η, Integrable (fun z ↦ a z η) μ)
    (hb : ∀ η, Integrable (fun z ↦ b z η) ν)
    (heq : ∀ η y, (∫ z, radianPhase y (s z) * a z η ∂μ) =
      ∫ z, radianPhase y (r z) * b z η ∂ν)
    (f g : SchwartzMap Space ℂ)
    (hA : Integrable (fun p : Z × Space ↦ a p.1 (p.2 - (1 / 2 : ℝ) • s p.1) *
      (f (p.2 - s p.1) * star (g p.2))) (μ.prod volume))
    (hB : Integrable (fun p : Z' × Space ↦ b p.1 (p.2 - (1 / 2 : ℝ) • r p.1) *
      (f (p.2 - r p.1) * star (g p.2))) (ν.prod volume)) :
    (∫ ξ, (∫ z, a z (ξ - (1 / 2 : ℝ) • s z) * f (ξ - s z) ∂μ) * star (g ξ)) =
      ∫ ξ, (∫ z, b z (ξ - (1 / 2 : ℝ) • r z) * f (ξ - r z) ∂ν) * star (g ξ) := by
  apply integral_weyl_pairing_eq_of_inverse_symbol_eq hs hr ha hb _ f g hA hB
  intro η y
  have hp (z : Space) : shiftPhase z y = radianPhase ((2 * Real.pi : ℝ) • y) z := by
    simp only [shiftPhase, radianPhase, real_inner_smul_left, real_inner_comm y z]
  simpa only [hp] using heq η ((2 * Real.pi : ℝ) • y)


/-- Spatial jets of the inverse-square coefficient inherit the high-frequency
gain from relative spatial jets of the magnitude. The potential is a constant
parameter on each spatial slice. -/
theorem exists_high_signed_inverse_square_jet_bound (m : ℕ) (D : ℝ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {k : Space → ℝ} {y : Space} {eta N V : ℝ},
        ContDiff ℝ ∞ k → (∀ x, 0 < k x) → 0 < eta * N → eta * N ≤ k y →
        (∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i k y‖ ≤ D * k y) →
        ∀ n ≤ m, ‖iteratedFDeriv ℝ n (fun x ↦ ((V / (2 * k x ^ 2) : ℝ) : ℂ)) y‖ ≤
          C * |V| * (eta * N)⁻¹ ^ 2 := by
  let φ (s : ℝ) : ℂ := (((s ^ 2)⁻¹ : ℝ) : ℂ)
  let U : Set ℝ := Set.Ioi 0
  have hφ : ContDiffOn ℝ ∞ φ U := by
    refine Complex.ofRealCLM.contDiff.comp_contDiffOn ((contDiff_id.pow 2).contDiffOn.inv ?_)
    intro s hs
    exact pow_ne_zero 2 (ne_of_gt hs)
  let M : ℝ := ∑ i ∈ Finset.range (m + 1), ‖iteratedFDerivWithin ℝ i φ U 1‖
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)
  refine ⟨m.factorial * M * D ^ m / 2, by positivity, ?_⟩
  intro k y eta N V hk hkp hpos hky hj n hn
  let f : Space → ℝ := (k y)⁻¹ • k
  have hf : ContDiff ℝ ∞ f := ContDiff.const_smul (k y)⁻¹ hk
  have hfy : f y = 1 := inv_mul_cancel₀ (hkp y).ne'
  have hfU : Set.range f ⊆ U := by
    rintro _ ⟨x, rfl⟩
    exact mul_pos (inv_pos.mpr (hkp y)) (hkp x)
  have hdf (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDeriv ℝ i f y‖ ≤ D ^ i := by
    dsimp only [f]
    rw [iteratedFDeriv_const_smul_apply (hk.contDiffAt.of_le (by simp)), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hkp y).le)]
    calc
      _ ≤ (k y)⁻¹ * (D * k y) :=
        mul_le_mul_of_nonneg_left (hj i hi (hin.trans hn)) (inv_nonneg.mpr (hkp y).le)
      _ = D := by rw [mul_left_comm, inv_mul_cancel₀ (hkp y).ne', mul_one]
      _ ≤ D ^ i := by
        simpa only [pow_one] using pow_le_pow_right₀ hD hi
  have hMjet (i : ℕ) (hi : i ≤ n) : ‖iteratedFDerivWithin ℝ i φ U (f y)‖ ≤ M := by
    rw [hfy]
    exact Finset.single_le_sum (f := fun j ↦ ‖iteratedFDerivWithin ℝ j φ U 1‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hi.trans hn)))
  have hpjet := norm_iteratedFDeriv_comp_le' hfU isOpen_Ioi.uniqueDiffOn hφ hf
    (by exact_mod_cast (show (n : ℕ∞) ≤ ⊤ from le_top)) y hMjet hdf
  have hp : ContDiff ℝ ∞ (φ ∘ f) := by
    rw [← contDiffOn_univ]
    exact hφ.comp hf.contDiffOn (fun x _ ↦ hfU ⟨x, rfl⟩)
  let c : ℂ := ((V / (2 * k y ^ 2) : ℝ) : ℂ)
  have he : (fun x ↦ ((V / (2 * k x ^ 2) : ℝ) : ℂ)) = c • (φ ∘ f) := by
    funext x
    change ((V / (2 * k x ^ 2) : ℝ) : ℂ) =
      ((V / (2 * k y ^ 2) : ℝ) : ℂ) * (((( (k y)⁻¹ * k x) ^ 2)⁻¹ : ℝ) : ℂ)
    push_cast
    have hx' : (k x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hkp x).ne'
    have hy' : (k y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hkp y).ne'
    field_simp
  rw [he, iteratedFDeriv_const_smul_apply (hp.contDiffAt.of_le (by simp)), norm_smul]
  have hc := norm_high_signed_potential_coefficient_le (V := V) hpos hky
  calc
    _ ≤ (|V| / 2 * (eta * N)⁻¹ ^ 2) * (n.factorial * M * D ^ n) :=
      mul_le_mul hc hpjet (norm_nonneg _) (by positivity)
    _ ≤ (|V| / 2 * (eta * N)⁻¹ ^ 2) * (m.factorial * M * D ^ m) := by
      gcongr
    _ = _ := by ring


/-- The tested scalar generator commutator has the Weyl action of its physical
first correction plus the quadratic remainder. The scalar generators in the
two matrix entries are supplied by multiplication by the Hill current. -/
theorem integral_high_signed_commutator_eq {μ ν ρ : Measure Space}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SFinite ρ]
    {q f b : Space → Space → ℂ}
    (hq : WeylAmplitudeBounds q 0) (hf : WeylAmplitudeBounds f 1)
    (hμ : Integrable (weylPairMoment (-1) (-1)) μ)
    (hν : Integrable (weylPairMoment (-1) (-1)) ν)
    (v g : SchwartzMap Space ℂ) (hvs : HasCompactSupport (v : Space → ℂ))
    (ha : ∀ η, Integrable (fun p ↦ weylPairPoissonAmplitude q f p η / Complex.I) (μ.prod ν))
    (hb : ∀ η, Integrable (fun z ↦ b z η) ρ)
    (hrec : ∀ y η, weylPairShiftSymbol μ ν
      (fun p x ↦ weylPairPoissonAmplitude q f p x / Complex.I) y η =
      weylShiftSymbol ρ b y η)
    (hA : Integrable (fun p : (Space × Space) × Space ↦
      (weylPairPoissonAmplitude q f p.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) / Complex.I) *
        (v (p.2 - (p.1.1 + p.1.2)) * star (g p.2))) ((μ.prod ν).prod volume))
    (hB : Integrable (fun p : Space × Space ↦ b p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      (v (p.2 - p.1) * star (g p.2))) (ρ.prod volume)) :
    (∫ x, (weylFourierOp μ q (weylFourierOp ν f v) x -
      weylFourierOp ν f (weylFourierOp μ q v) x) * star (g x)) =
      (∫ x, weylFourierOp ρ b v x * star (g x)) +
        ∫ x, weylCommutatorRemainder μ ν q f v x * star (g x) := by
  let a (p : Space × Space) (x : Space) := weylPairPoissonAmplitude q f p x / Complex.I
  let P := weylPairIntegral μ ν a v
  let R := weylCommutatorRemainder μ ν q f v
  obtain ⟨he, hR, _⟩ := high_signed_commutator_expansion hq hf hμ hν v.continuous hvs
  have hPg : Integrable (fun x ↦ P x * star (g x)) := by
    apply hA.integral_prod_right.congr
    refine .of_forall fun x ↦ ?_
    simp only [P, weylPairIntegral, ← integral_mul_const, mul_assoc, a]
  have hg : MemLp (fun x ↦ star (g x)) 2 volume :=
    (g.memLp 2 (by norm_num) volume).mono (continuous_star.comp g.continuous).aestronglyMeasurable
      (.of_forall fun _ ↦ (norm_star _).le)
  have hRg : Integrable (fun x ↦ R x * star (g x)) := hR.integrable_mul (q := 2) hg
  have hp := integral_weyl_pairing_eq_of_radian_symbols_eq
    (s := fun p : Space × Space ↦ p.1 + p.2) (r := id)
    (measurable_fst.add measurable_snd) measurable_id ha hb (fun η y ↦ hrec y η)
    v g hA hB
  change (∫ x, P x * star (g x)) = ∫ x, weylFourierOp ρ b v x * star (g x) at hp
  simp_rw [he, add_mul]
  rw [integral_add hPg hRg, hp]

/-- The integrated signed pairing error tends to zero for an order-zero
potential correction and a uniformly bounded quadratic Weyl remainder. The
time integral can be taken after the spatial pairing. -/
theorem tendsto_iterated_integral_high_signed_errors {τ : Measure ℝ} [SFinite τ]
    {ν : Measure Space} [SFinite ν]
    {u R : ℕ → ℝ × Space → ℂ} {b : ℕ → ℝ × Space × Space → ℂ}
    {A : Space → ℝ} {eta : ℝ} {N : ℕ → ℝ} {C : ℝ}
    (hu : free_of_bounded_frequencies (τ.prod volume) u)
    (huMeas : ∀ n, Measurable (u n)) (hR : ∀ n, MemLp (R n) 2 (τ.prod volume))
    (hRbound : ∀ n, lpNorm (R n) 2 (τ.prod volume) ≤
      C * lpNorm (spatialFourierWeight (-1) (u n)) 2 (τ.prod volume))
    (hb : ∀ n, Measurable (b n)) (hA₀ : ∀ z, 0 ≤ A z) (hA : Integrable A ν)
    (hpot : ∀ n, ∀ᵐ a ∂τ, ∀ᵐ z ∂ν, ∀ x,
      ‖b n (a, z, x)‖ ≤ (eta * N n)⁻¹ ^ 2 * A z)
    (heta : 0 < eta) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n ↦ ∫ a, ∫ x,
      (timeWeylShiftIntegral ν (b n) (u n) (a, x) + R n (a, x)) * star (u n (a, x)) ∂volume ∂τ)
      atTop (𝓝 0) := by
  apply (tendsto_integral_high_signed_errors hu huMeas hR hRbound hb hA₀ hA hpot heta hN).congr
  intro n
  have hs : MemLp (fun p ↦ star (u n p)) 2 (τ.prod volume) :=
    (hu.1 n).mono (continuous_star.comp_aestronglyMeasurable (hu.1 n).aestronglyMeasurable)
      (.of_forall fun _ ↦ (norm_star _).le)
  have hm : Integrable (fun z ↦ (eta * N n)⁻¹ ^ 2 * A z *
      (2 * japaneseBracket z) ^ (|(0 : ℝ) - 0| + |(0 : ℝ)|)) ν := by
    simpa only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one] using
      hA.const_mul ((eta * N n)⁻¹ ^ 2)
  have hdom : ∀ᵐ a ∂τ, ∀ᵐ z ∂ν, ∀ x,
      ‖b n (a, z, x)‖ ≤ (eta * N n)⁻¹ ^ 2 * A z * japaneseBracket x ^ (0 : ℝ) := by
    simpa only [Real.rpow_zero, mul_one] using hpot n
  have hmem : MemLp (spatialFourierWeight 0 (u n)) 2 (τ.prod volume) := by
    simpa only [spatialFourierWeight_zero] using hu.1 n
  obtain ⟨hP, _⟩ := memLp_timeWeylShiftIntegral 0 0 (hb n) (huMeas n) hdom hm
    (integral_nonneg fun z ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (hA₀ z))
      (Real.rpow_nonneg (mul_nonneg (by norm_num) (japaneseBracket_pos z).le) _)) le_rfl hmem
  rw [sub_zero, spatialFourierWeight_zero] at hP
  exact integral_prod _ ((hP.add (hR n)).integrable_mul (q := 2) hs)


/-- The shift envelope of the actual potential correction follows from relative
jets of the positive magnitude and ordinary jets of the Hamilton test on its
compact spatial support. The bound holds for every covector. -/
theorem exists_high_signed_potential_envelope_of_magnitude
    {K : Set Space} (hK : IsCompact K) {D : ℝ} (hD : 1 ≤ D) :
    ∃ W : Space → ℝ, (∀ l, 0 ≤ W l) ∧ Integrable W ∧
      Integrable (fun l ↦ ‖(2 * Real.pi : ℝ) • l‖ ^ 2 * W l) ∧
      ∀ {k : Space → Space → ℝ} {g : Space → Space → ℂ} {B eta N V : ℝ},
        0 ≤ B → 0 < eta * N →
        (∀ ξ, ContDiff ℝ ∞ (fun y ↦ k y ξ)) → (∀ y ξ, 0 < k y ξ) →
        (∀ ξ, ContDiff ℝ ∞ (fun y ↦ g y ξ)) →
        (∀ ξ, tsupport (fun y ↦ g y ξ) ⊆ K) →
        (∀ ξ y, y ∈ tsupport (fun x ↦ g x ξ) → eta * N ≤ k y ξ) →
        (∀ ξ i, 1 ≤ i → i ≤ 8 → ∀ y ∈ tsupport (fun x ↦ g x ξ),
          ‖iteratedFDeriv ℝ i (fun x ↦ k x ξ) y‖ ≤ D * k y ξ) →
        (∀ ξ n, n ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ n (fun x ↦ g x ξ) y‖ ≤ B) →
        ∀ l ξ, ‖windowSpatialFourier
          (fun y ξ ↦ ((V / (2 * k y ξ ^ 2) : ℝ) : ℂ) * g y ξ) l ξ‖ ≤
            (eta * N)⁻¹ ^ 2 * (|V| * B * W l) := by
  obtain ⟨A, hA, hjet⟩ := exists_high_signed_inverse_square_jet_bound 8 D hD
  obtain ⟨W, hW, hWi, hW₂, henv⟩ := exists_high_signed_potential_shift_envelope hK
  refine ⟨fun l ↦ A * W l, fun l ↦ mul_nonneg hA (hW l), hWi.const_mul _, ?_, ?_⟩
  · exact (hW₂.const_mul A).congr (.of_forall fun l ↦ by dsimp; ring)
  · intro k g B eta N V hB hpos hk hkp hg hgs hks hd hgj l ξ
    have ha (ξ : Space) : ContDiff ℝ ∞ (fun y ↦ ((V / (2 * k y ξ ^ 2) : ℝ) : ℂ)) := by
      apply Complex.ofRealCLM.contDiff.comp
      exact contDiff_const.div (contDiff_const.mul ((hk ξ).pow 2))
        (fun y ↦ mul_ne_zero (by norm_num) (pow_ne_zero _ (hkp y ξ).ne'))
    refine (henv (A := A * |V|) (eta := eta) (N := N) (mul_nonneg hA (abs_nonneg V))
      hB ha hg hgs (fun ξ n hn y hy ↦ ?_) hgj l ξ).trans_eq ?_
    · exact hjet (hk ξ) (fun x ↦ hkp x ξ) hpos (hks ξ y hy)
        (fun i hi hi' ↦ hd ξ i hi hi' y hy) n hn
    · ring


/-- The synthesized first Weyl correction of the current-weighted entry has
the factor minus one half multiplying the physical Hamilton derivative. -/
theorem weyl_pair_shift_symbol_high_signed
    {μ ν : Measure Space} {q f : Space → Space → ℂ} {F Q : Space × Space → ℂ}
    (y ξ : Space) (hf : ∀ z x, DifferentiableAt ℝ (f z) x)
    (hP : weylPairShiftSymbol μ ν (weylPairPoissonAmplitude q f) y ξ =
      -highSignedHamilton F Q (y, ξ)) :
    weylPairShiftSymbol μ ν (fun p x ↦
      weylPairPoissonAmplitude q (fun z η ↦ (Complex.I / 2) * f z η) p x / Complex.I) y ξ =
      -(1 / 2 : ℂ) * highSignedHamilton F Q (y, ξ) := by
  simp_rw [weyl_pair_poisson_high_signed_div_I hf]
  unfold weylPairShiftSymbol at hP ⊢
  simp_rw [mul_left_comm (radianPhase y _) (1 / 2 : ℂ), integral_const_mul, hP, mul_neg,
    neg_mul]

/-- Where the low cutoff is locally inactive, the upper diagonal correction
has the free part and the inverse-square potential part. At a point where the
test vanishes locally, both Hamilton terms are zero for any cutoff. -/
theorem high_signed_hamilton_cutoff
    {lam : Space × Space → ℝ} {f q : Space × Space → ℂ} {w : Space × Space} {H V : ℝ}
    (hH : H ≠ 0) (hl : lam w ≠ 0) (hd : DifferentiableAt ℝ lam w)
    (hcut : w ∈ tsupport q →
      f =ᶠ[𝓝 w] fun z ↦ (highSignedProfile H V (lam z) : ℂ)) :
    -(1 / 2 : ℂ) * highSignedHamilton f q w =
      -(1 / 2 : ℂ) * highSignedHamilton (fun z ↦ (lam z : ℂ)) q w +
        ((V / (2 * (H * lam w) ^ 2) : ℝ) : ℂ) *
          highSignedHamilton (fun z ↦ (lam z : ℂ)) q w := by
  by_cases hw : w ∈ tsupport q
  · have he : fderiv ℝ f w =
        fderiv ℝ (fun z ↦ (highSignedProfile H V (lam z) : ℂ)) w := (hcut hw).fderiv_eq
    simpa only [highSignedHamilton, he] using high_signed_hamilton_profile (q := q) hH hl hd
  · have hq : q =ᶠ[𝓝 w] (fun _ ↦ (0 : ℂ)) := notMem_tsupport_iff_eventuallyEq.mp hw
    have he : fderiv ℝ q w = 0 := by
      rw [hq.fderiv_eq]
      simp
    simp [highSignedHamilton, he]


/-- Subtracting the tested free Hamilton term leaves the tested potential and
the quadratic remainder. The two shift densities here realize the respective
parts of the diagonal correction on a spatial slice. -/
theorem integral_high_signed_commutator_sub_free {μ ν ρ : Measure Space}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SFinite ρ]
    {q f b₀ b₁ : Space → Space → ℂ}
    (hq : WeylAmplitudeBounds q 0) (hf : WeylAmplitudeBounds f 1)
    (hμ : Integrable (weylPairMoment (-1) (-1)) μ)
    (hν : Integrable (weylPairMoment (-1) (-1)) ν)
    (v g : SchwartzMap Space ℂ) (hvs : HasCompactSupport (v : Space → ℂ))
    (ha : ∀ η, Integrable (fun p ↦ weylPairPoissonAmplitude q f p η / Complex.I) (μ.prod ν))
    (hb₀ : ∀ η, Integrable (fun z ↦ b₀ z η) ρ) (hb₁ : ∀ η, Integrable (fun z ↦ b₁ z η) ρ)
    (hrec : ∀ y η, weylPairShiftSymbol μ ν
      (fun p x ↦ weylPairPoissonAmplitude q f p x / Complex.I) y η =
      weylShiftSymbol ρ b₀ y η + weylShiftSymbol ρ b₁ y η)
    (hA : Integrable (fun p : (Space × Space) × Space ↦
      (weylPairPoissonAmplitude q f p.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) / Complex.I) *
        (v (p.2 - (p.1.1 + p.1.2)) * star (g p.2))) ((μ.prod ν).prod volume))
    (hB₀ : Integrable (fun p : Space × Space ↦ b₀ p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      (v (p.2 - p.1) * star (g p.2))) (ρ.prod volume))
    (hB₁ : Integrable (fun p : Space × Space ↦ b₁ p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      (v (p.2 - p.1) * star (g p.2))) (ρ.prod volume)) :
    (∫ x, (weylFourierOp μ q (weylFourierOp ν f v) x -
      weylFourierOp ν f (weylFourierOp μ q v) x) * star (g x)) -
      (∫ x, weylFourierOp ρ b₀ v x * star (g x)) =
      (∫ x, weylFourierOp ρ b₁ v x * star (g x)) +
        ∫ x, weylCommutatorRemainder μ ν q f v x * star (g x) := by
  let b (z ξ : Space) := b₀ z ξ + b₁ z ξ
  have hB : Integrable (fun p : Space × Space ↦ b p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      (v (p.2 - p.1) * star (g p.2))) (ρ.prod volume) := by
    apply (hB₀.add hB₁).congr
    exact .of_forall fun p ↦ by
      change _ + _ = b p.1 (p.2 - (1 / 2 : ℝ) • p.1) * _
      simp only [b, add_mul]
  have hb (η : Space) : Integrable (fun z ↦ b z η) ρ := (hb₀ η).add (hb₁ η)
  have hsum (y η : Space) :
      weylShiftSymbol ρ b y η = weylShiftSymbol ρ b₀ y η + weylShiftSymbol ρ b₁ y η := by
    have hm : Measurable (radianPhase y) := by unfold radianPhase; fun_prop
    have hi (c : Space → ℂ) (hc : Integrable c ρ) :
        Integrable (fun z ↦ radianPhase y z * c z) ρ :=
      hc.norm.mono' (hm.aestronglyMeasurable.mul hc.aestronglyMeasurable)
        (.of_forall fun z ↦ by rw [norm_mul, norm_radianPhase, one_mul])
    simp only [weylShiftSymbol, b, mul_add]
    exact integral_add (hi _ (hb₀ η)) (hi _ (hb₁ η))
  have he := integral_high_signed_commutator_eq hq hf hμ hν v g hvs ha hb
    (fun y η ↦ (hrec y η).trans (hsum y η).symm) hA hB
  have hsplit :
      (∫ x, weylFourierOp ρ b v x * star (g x)) =
        (∫ x, weylFourierOp ρ b₀ v x * star (g x)) +
          ∫ x, weylFourierOp ρ b₁ v x * star (g x) := by
    simp only [weylFourierOp, ← integral_mul_const, mul_assoc]
    rw [← integral_add hB₀.integral_prod_right hB₁.integral_prod_right]
    apply integral_congr_ae
    filter_upwards [hB₀.prod_left_ae, hB₁.prod_left_ae] with x hx₀ hx₁
    simp only [b, add_mul]
    exact integral_add hx₀ hx₁
  rw [he, hsplit]
  abel


/-- The integrated tested generator, with the free Hamilton pairing subtracted,
tends to zero on bounded-frequency-free Fourier fields. This is the scalar
entry version, so it applies to the upper diagonal including the potential
and to the lower diagonal with zero potential. -/
theorem tendsto_integral_high_signed_commutator_sub_free
    {τ : Measure ℝ} [SFinite τ] {μ ν ρ : Measure Space}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SFinite ρ]
    {q f : ℕ → ℝ → Space → Space → ℂ}
    {b₀ b₁ : ℕ → ℝ × Space × Space → ℂ}
    {v : ℕ → ℝ → SchwartzMap Space ℂ}
    {A : Space → ℝ} {eta C : ℝ} {N : ℕ → ℝ}
    (hq : ∀ n t, WeylAmplitudeBounds (q n t) 0)
    (hf : ∀ n t, WeylAmplitudeBounds (f n t) 1)
    (hμ : Integrable (weylPairMoment (-1) (-1)) μ)
    (hν : Integrable (weylPairMoment (-1) (-1)) ν)
    (hC : 0 ≤ C)
    (hcoeff : ∀ n t, 2 * ((((hq n t).C₂ * (hf n t).C₀ + (hq n t).C₀ * (hf n t).C₂) / 8 +
        (hq n t).C₁ * (hf n t).C₁ / 4) *
      ((∫ z, weylPairMoment (-1) (-1) z ∂μ) *
        (∫ z, weylPairMoment (-1) (-1) z ∂ν))) ≤ C)
    (hv : free_of_bounded_frequencies (τ.prod volume) (fun n p ↦ v n p.1 p.2))
    (hvm : ∀ n, Measurable (fun p : ℝ × Space ↦ v n p.1 p.2))
    (hvs : ∀ n t, HasCompactSupport (v n t : Space → ℂ))
    (hRm : ∀ n, AEStronglyMeasurable (fun p : ℝ × Space ↦
      weylCommutatorRemainder μ ν (q n p.1) (f n p.1) (v n p.1) p.2) (τ.prod volume))
    (hb : ∀ n, Measurable (b₁ n)) (hA₀ : ∀ z, 0 ≤ A z) (hA : Integrable A ρ)
    (hpot : ∀ n, ∀ᵐ a ∂τ, ∀ᵐ z ∂ρ, ∀ x, ‖b₁ n (a, z, x)‖ ≤ (eta * N n)⁻¹ ^ 2 * A z)
    (heta : 0 < eta) (hN : Tendsto N atTop atTop)
    (ha : ∀ n t η,
      Integrable (fun p ↦ weylPairPoissonAmplitude (q n t) (f n t) p η / Complex.I) (μ.prod ν))
    (hb₀ : ∀ n t η, Integrable (fun z ↦ b₀ n (t, z, η)) ρ)
    (hb₁ : ∀ n t η, Integrable (fun z ↦ b₁ n (t, z, η)) ρ)
    (hrec : ∀ n t y η, weylPairShiftSymbol μ ν
      (fun p x ↦ weylPairPoissonAmplitude (q n t) (f n t) p x / Complex.I) y η =
      weylShiftSymbol ρ (fun z x ↦ b₀ n (t, z, x)) y η +
        weylShiftSymbol ρ (fun z x ↦ b₁ n (t, z, x)) y η)
    (hK : ∀ n t, Integrable (fun p : (Space × Space) × Space ↦
      (weylPairPoissonAmplitude (q n t) (f n t) p.1
        (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) / Complex.I) *
        (v n t (p.2 - (p.1.1 + p.1.2)) * star (v n t p.2))) ((μ.prod ν).prod volume))
    (hB₀ : ∀ n t, Integrable (fun p : Space × Space ↦
      b₀ n (t, p.1, p.2 - (1 / 2 : ℝ) • p.1) * (v n t (p.2 - p.1) * star (v n t p.2)))
      (ρ.prod volume))
    (hB₁ : ∀ n t, Integrable (fun p : Space × Space ↦
      b₁ n (t, p.1, p.2 - (1 / 2 : ℝ) • p.1) * (v n t (p.2 - p.1) * star (v n t p.2)))
      (ρ.prod volume)) :
    Tendsto (fun n ↦ ∫ t,
      ((∫ x, (weylFourierOp μ (q n t) (weylFourierOp ν (f n t) (v n t)) x -
        weylFourierOp ν (f n t) (weylFourierOp μ (q n t) (v n t)) x) * star (v n t x)) -
        ∫ x, weylFourierOp ρ (fun z y ↦ b₀ n (t, z, y)) (v n t) x * star (v n t x)) ∂τ)
      atTop (𝓝 0) := by
  let u (n : ℕ) (p : ℝ × Space) := v n p.1 p.2
  let R (n : ℕ) (p : ℝ × Space) := weylCommutatorRemainder μ ν (q n p.1) (f n p.1) (v n p.1) p.2
  have hjoint (n : ℕ) := memLp_high_signed_commutator_remainder
    (hq n) (hf n) hμ hν hC (hcoeff n) (hv.1 n) (hvm n) (hRm n)
  have hlim := tendsto_iterated_integral_high_signed_errors (u := u) (R := R) hv hvm
    (fun n ↦ (hjoint n).1) (fun n ↦ (hjoint n).2) hb hA₀ hA hpot heta hN
  apply hlim.congr
  intro n
  apply integral_congr_ae
  refine .of_forall fun t ↦ ?_
  let P := weylFourierOp ρ (fun z y ↦ b₁ n (t, z, y)) (v n t)
  have hP : Integrable (fun x ↦ P x * star (v n t x)) := by
    apply (hB₁ n t).integral_prod_right.congr
    exact .of_forall fun x ↦ by simp only [P, weylFourierOp, ← integral_mul_const, mul_assoc]
  have hR := (high_signed_commutator_expansion (hq n t) (hf n t) hμ hν
    (v n t).continuous (hvs n t)).2.1
  have hvL : MemLp (fun x ↦ star (v n t x)) 2 volume :=
    ((v n t).memLp 2 (by norm_num) volume).mono
      (continuous_star.comp (v n t).continuous).aestronglyMeasurable
      (.of_forall fun _ ↦ (norm_star _).le)
  have hr : Integrable (fun x ↦ R n (t, x) * star (v n t x)) :=
    hR.integrable_mul (q := 2) hvL
  change (∫ x, (P x + R n (t, x)) * star (v n t x)) = _
  simp_rw [add_mul]
  rw [integral_add hP hr]
  exact (integral_high_signed_commutator_sub_free (hq n t) (hf n t) hμ hν
    (v n t) (v n t) (hvs n t) (ha n t) (hb₀ n t) (hb₁ n t) (hrec n t)
    (hK n t) (hB₀ n t) (hB₁ n t)).symm


/-- The signed correction on the upper entry synthesizes to the free Hamilton
test plus the inverse-square potential term, with the low-frequency extension
affecting neither term on the test support. -/
theorem weyl_pair_shift_symbol_high_signed_cutoff
    {μ ν : Measure Space} {q f : Space → Space → ℂ}
    {lam : Space × Space → ℝ} {F Q : Space × Space → ℂ} {H V : ℝ}
    (y ξ : Space) (hf : ∀ z x, DifferentiableAt ℝ (f z) x)
    (hP : weylPairShiftSymbol μ ν (weylPairPoissonAmplitude q f) y ξ =
      -highSignedHamilton F Q (y, ξ))
    (hH : H ≠ 0) (hl : lam (y, ξ) ≠ 0) (hd : DifferentiableAt ℝ lam (y, ξ))
    (hcut : (y, ξ) ∈ tsupport Q →
      F =ᶠ[𝓝 (y, ξ)] fun z ↦ (highSignedProfile H V (lam z) : ℂ)) :
    weylPairShiftSymbol μ ν (fun p x ↦
      weylPairPoissonAmplitude q (fun z η ↦ (Complex.I / 2) * f z η) p x / Complex.I) y ξ =
      -(1 / 2 : ℂ) * highSignedHamilton (fun z ↦ (lam z : ℂ)) Q (y, ξ) +
        ((V / (2 * (H * lam (y, ξ)) ^ 2) : ℝ) : ℂ) *
          highSignedHamilton (fun z ↦ (lam z : ℂ)) Q (y, ξ) := by
  rw [weyl_pair_shift_symbol_high_signed y ξ hf hP]
  exact high_signed_hamilton_cutoff hH hl hd hcut


/-- Lebesgue measure on cycle shifts transported to the radian convention. -/
@[expose] noncomputable def radianShiftMeasure : Measure Space :=
  volume.map (fun x : Space ↦ (2 * Real.pi : ℝ) • x)

private theorem measurableEmbedding_radianShift :
    MeasurableEmbedding (fun x : Space ↦ (2 * Real.pi : ℝ) • x) :=
  (Homeomorph.smulOfNeZero (α := Space) (2 * Real.pi : ℝ)
    (by positivity : 2 * Real.pi ≠ 0)).toMeasurableEquiv.measurableEmbedding

/-- The zeroth and second shift moments transfer to the genuine radian shift
variable without creating any factor depending on the high-frequency scale. -/
theorem integrable_radian_shift_envelope {W : Space → ℝ} (hW : Integrable W)
    (hW₂ : Integrable (fun l ↦ ‖(2 * Real.pi : ℝ) • l‖ ^ 2 * W l)) :
    Integrable (fun z ↦ W ((2 * Real.pi : ℝ)⁻¹ • z)) radianShiftMeasure ∧
      Integrable (fun z ↦ ‖z‖ ^ 2 * W ((2 * Real.pi : ℝ)⁻¹ • z)) radianShiftMeasure := by
  have hc : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  unfold radianShiftMeasure
  constructor
  · apply measurableEmbedding_radianShift.integrable_map_iff.mpr
    simpa only [Function.comp_def, inv_smul_smul₀ hc] using hW
  · apply measurableEmbedding_radianShift.integrable_map_iff.mpr
    simpa only [Function.comp_def, inv_smul_smul₀ hc] using hW₂

/-- The radian shift measure and the rescaled Fourier density synthesize the
original compact spatial symbol. -/
theorem weylShiftSymbol_radian_window_fourier {g : Space → Space → ℂ} (y ξ : Space)
    (hg : ContDiff ℝ 8 (fun x ↦ g x ξ)) (hs : HasCompactSupport (fun x ↦ g x ξ)) :
    Integrable (fun z ↦ windowSpatialFourier g ((2 * Real.pi : ℝ)⁻¹ • z) ξ)
      radianShiftMeasure ∧
    weylShiftSymbol radianShiftMeasure
      (fun z η ↦ windowSpatialFourier g ((2 * Real.pi : ℝ)⁻¹ • z) η) y ξ = g y ξ := by
  have hc : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  obtain ⟨hi, he⟩ := radian_synthesis_window_spatial_fourier y ξ hg hs
  unfold radianShiftMeasure weylShiftSymbol
  refine ⟨measurableEmbedding_radianShift.integrable_map_iff.mpr ?_, ?_⟩
  · simpa only [Function.comp_def, inv_smul_smul₀ hc] using hi
  · rw [measurableEmbedding_radianShift.integral_map]
    simpa only [inv_smul_smul₀ hc] using he

end NLW
