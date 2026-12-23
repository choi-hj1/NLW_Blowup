module

public import NLW.Scalar.HighSignedGenerator
public import NLW.Scalar.HighQuadraticTransport
public import NLW.Scalar.LowWeylDiagonal

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Mixed high-frequency Weyl tests -/

public section

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal Topology ContDiff Matrix

namespace NLW

/-- The quotient test cancels the positive frequency in both ordered
principal products. The condition on the support allows the frequency to
vanish in the low-frequency extension. -/
theorem high_cross_principal_products {Q : ℂ} {lam k eta N : ℝ}
    (hs : Q ≠ 0 → eta * N ≤ k) (hlam : eta * N ≤ k → lam ≠ 0) :
    Q / (lam : ℂ) * (lam : ℂ) = Q ∧ (lam : ℂ) * (Q / (lam : ℂ)) = Q := by
  by_cases hQ : Q = 0
  · simp [hQ]
  have he := div_mul_cancel₀ Q (Complex.ofReal_ne_zero.mpr (hlam (hs hQ)))
  exact ⟨he, (mul_comm _ _).trans he⟩

/-- The order-zero principal product with the potential retains inverse-square
decay throughout the support of the slow test. -/
theorem norm_high_cross_principal_potential_le {Q : ℂ} {lam k eta N V : ℝ}
    (hpos : 0 < eta * N) (hs : Q ≠ 0 → eta * N ≤ k)
    (hlam : eta * N ≤ k → lam ≠ 0) :
    ‖Q / (lam : ℂ) * ((lam : ℂ) * ((V / (2 * k ^ 2) : ℝ) : ℂ))‖ ≤
      (‖Q‖ * (|V| / 2)) * (eta * N)⁻¹ ^ 2 := by
  rw [← mul_assoc, (high_cross_principal_products hs hlam).1, norm_mul, mul_assoc]
  by_cases hQ : Q = 0
  · simp [hQ]
  exact mul_le_mul_of_nonneg_left
    (norm_high_signed_potential_coefficient_le hpos (hs hQ)) (norm_nonneg _)

/-- In the free sum the linear corrections cancel after exchanging shifts.
The remaining radian synthesis is twice the imaginary unit times the
pointwise product of the symbols. -/
theorem high_cross_free_taylor_symbol
    {μ ν : Measure Space} [SFinite μ] [SFinite ν] (q f : Space → Space → ℂ)
    (y ξ : Space) :
    weylPairShiftSymbol μ ν
      (fun p x ↦ Complex.I *
        (weylPairTaylorAmplitude q f p x + weylPairTaylorAmplitude f q p.swap x)) y ξ =
      (2 * Complex.I) * (weylShiftSymbol μ q y ξ * weylShiftSymbol ν f y ξ) := by
  have he (p : Space × Space) (x : Space) :
      Complex.I * (weylPairTaylorAmplitude q f p x + weylPairTaylorAmplitude f q p.swap x) =
        (2 * Complex.I) * (q p.1 x * f p.2 x) := by
    simp only [weylPairTaylorAmplitude, Prod.fst_swap, Prod.snd_swap]
    rw [weyl_shift_correction_swap (q p.1) (f p.2) x p.1 p.2]
    ring
  simp_rw [he]
  rw [← low_weyl_pair_zero_order_symbol]
  simp only [weylPairShiftSymbol, mul_left_comm (radianPhase y _), integral_const_mul]

/-- The two free Weyl products contribute the sum of their midpoint Taylor
actions and the sum of their quadratic remainders. -/
theorem high_cross_free_weyl_products
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q f : Space → Space → ℂ} {u : Space → ℂ}
    (hq : WeylAmplitudeBounds q (-1)) (hf : WeylAmplitudeBounds f 1)
    (hμ : Integrable (weylPairMoment (-1) (-2)) μ)
    (hν : Integrable (weylPairMoment (-1) (-2)) ν)
    (hu : Continuous u) (hs : HasCompactSupport u) (x : Space) :
    Complex.I * (weylFourierOp μ q (weylFourierOp ν f u) x +
        weylFourierOp ν f (weylFourierOp μ q u) x) =
      Complex.I * (weylPairIntegral μ ν (weylPairTaylorAmplitude q f) u x +
        weylPairIntegral ν μ (weylPairTaylorAmplitude f q) u x) +
      Complex.I * (weylPairIntegral μ ν (weylPairRemainderAmplitude q f) u x +
        weylPairIntegral ν μ (weylPairRemainderAmplitude f q) u x) := by
  obtain ⟨D, hD⟩ := hu.bounded_above_of_compact_support hs
  have hj : (-1 : ℝ) ∈ Set.Icc (-2 : ℝ) 3 := by norm_num
  have hk : (1 : ℝ) ∈ Set.Icc (-2 : ℝ) 3 := by norm_num
  have h₁ : (-1 : ℝ) + 1 - 2 = -2 := by norm_num
  have h₂ : (1 : ℝ) + (-1) - 2 = -2 := by norm_num
  rw [weyl_fourier_op_comp_eq_pair_taylor_add_remainder (-1) hq hf hj hk
      (by rwa [h₁]) (by rwa [h₁]) hu.measurable hs hD,
    weyl_fourier_op_comp_eq_pair_taylor_add_remainder (-1) hf hq hk hj
      (by rwa [h₂]) (by rwa [h₂]) hu.measurable hs hD]
  ring

private theorem norm_high_cross_integral_le {X : Type*} [MeasurableSpace X]
    {σ : Measure X} {w v : X → ℂ} (hw : MemLp w 2 σ) (hv : MemLp v 2 σ) :
    ‖∫ p, w p * conj (v p) ∂σ‖ ≤ lpNorm w 2 σ * lpNorm v 2 σ := by
  have ht : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (ht.symm ▸ hw) (ht.symm ▸ hv)
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, Complex.norm_conj]
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top
      hw.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top
      hv.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat, one_div] using h

/-- Strong convergence of the applied test in joint square norm gives vanishing
pairings against a bounded sequence. -/
theorem tendsto_integral_high_cross_of_lpNorm {X : Type*} [MeasurableSpace X]
    {σ : Measure X} {w v : ℕ → X → ℂ} {M : ℝ}
    (hw : ∀ n, MemLp (w n) 2 σ) (hv : ∀ n, MemLp (v n) 2 σ)
    (hM : ∀ n, lpNorm (v n) 2 σ ≤ M)
    (hlim : Tendsto (fun n ↦ lpNorm (w n) 2 σ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ p, w n p * conj (v n p) ∂σ) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (g := fun n ↦ lpNorm (w n) 2 σ * M) (fun _ ↦ norm_nonneg _)
    (fun n ↦ (norm_high_cross_integral_le (hw n) (hv n)).trans
      (mul_le_mul_of_nonneg_left (hM n) lpNorm_nonneg))
    (by simpa only [zero_mul] using hlim.mul_const M)

/-- An inverse-order Weyl test on a field escaping bounded frequencies gives
a vanishing pairing against any bounded field. -/
theorem tendsto_integral_high_cross_order_neg_one
    {τ : Measure ℝ} [SFinite τ] {ν : Measure Space} [SFinite ν]
    {q : ℕ → ℝ × Space × Space → ℂ} {A : ℕ → Space → ℝ}
    {u v : ℕ → ℝ × Space → ℂ} {C M : ℝ}
    (hu : free_of_bounded_frequencies (τ.prod volume) u)
    (hum : ∀ n, Measurable (u n)) (hv : ∀ n, MemLp (v n) 2 (τ.prod volume))
    (hM : ∀ n, lpNorm (v n) 2 (τ.prod volume) ≤ M)
    (hq : ∀ n, Measurable (q n))
    (hA : ∀ n, ∀ᵐ t ∂τ, ∀ᵐ z ∂ν, ∀ x,
      ‖q n (t, z, x)‖ ≤ A n z * japaneseBracket x ^ (-1 : ℝ))
    (hm : ∀ n, Integrable (fun z ↦ A n z * (2 * japaneseBracket z)) ν)
    (hC : 0 ≤ C) (hbound : ∀ n, (∫ z, A n z * (2 * japaneseBracket z) ∂ν) ≤ C) :
    Tendsto (fun n ↦ ∫ p, timeWeylShiftIntegral ν (q n) (u n) p * conj (v n p)
      ∂(τ.prod volume)) atTop (𝓝 0) := by
  obtain ⟨hw, hlim⟩ := tendsto_timeWeylShiftIntegral_order_neg_one hu hum hq hA hm hC hbound
  apply tendsto_integral_high_cross_of_lpNorm hw hv hM
  simpa only [Lp.norm_toLp, toReal_eLpNorm, norm_zero] using hlim.norm

/-- The first Weyl commutator amplitude for the inverse-frequency test and
an order-one symbol carries one inverse power of the spatial frequency. -/
theorem norm_high_cross_poisson_amplitude_le
    {q f : Space → Space → ℂ} (hq : WeylAmplitudeBounds q (-1))
    (hf : WeylAmplitudeBounds f 1) (z w ξ : Space) :
    ‖weylPairPoissonAmplitude q f (z, w) ξ / Complex.I‖ ≤
      (hq.C₁ * hf.C₀ * ‖w‖ + hq.C₀ * hf.C₁ * ‖z‖) * japaneseBracket ξ ^ (-1 : ℝ) := by
  have hq₀ := hq.norm_le z ξ
  have hq₁ := hq.norm_fderiv_le z ξ
  have hf₀ := hf.norm_le w ξ
  have hf₁ := hf.norm_fderiv_le w ξ
  have hsub : (-1 : ℝ) - 1 = -2 := by norm_num
  simp only [sub_self, Real.rpow_zero, Real.rpow_one, mul_one] at hf₀ hf₁
  rw [hsub] at hq₁
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_right hq₁ (norm_nonneg w)) hf₀
    (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hq₁) (norm_nonneg w))
  have h₂ := mul_le_mul hq₀ (mul_le_mul_of_nonneg_right hf₁ (norm_nonneg z))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans hq₀)
  rw [norm_div, Complex.norm_I, div_one, weylPairPoissonAmplitude]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_I, one_mul]
  calc
    _ ≤ (‖fderiv ℝ (q z) ξ‖ * ‖w‖) * ‖f w ξ‖ +
        ‖q z ξ‖ * (‖fderiv ℝ (f w) ξ‖ * ‖z‖) := by
      gcongr
      · exact (fderiv ℝ (q z) ξ).le_opNorm w
      · exact (fderiv ℝ (f w) ξ).le_opNorm z
    _ ≤ _ := (add_le_add h₁ h₂).trans_eq (by
      have hpow : japaneseBracket ξ ^ (-2 : ℝ) * japaneseBracket ξ =
          japaneseBracket ξ ^ (-1 : ℝ) := by
        rw [← Real.rpow_add_one (japaneseBracket_pos ξ).ne']
        norm_num
      calc
        _ = hq.C₁ * hf.C₀ * ‖w‖ * (japaneseBracket ξ ^ (-2 : ℝ) * japaneseBracket ξ) +
            hq.C₀ * hf.C₁ * ‖z‖ * japaneseBracket ξ ^ (-1 : ℝ) := by ring
        _ = _ := by rw [hpow]; ring)

/-- Each ordered product with an order-one symbol has an inverse-order
linear correction. This also applies to the products with the cut-off
potential before the quadratic remainder is added. -/
theorem norm_high_cross_first_correction_le
    {q f : Space → Space → ℂ} (hq : WeylAmplitudeBounds q (-1))
    (hf : WeylAmplitudeBounds f 1) (z w ξ : Space) :
    ‖weylShiftCorrection (q z) (f w) ξ z w‖ ≤
      (hq.C₁ * hf.C₀ * ‖w‖ + hq.C₀ * hf.C₁ * ‖z‖) / 2 * japaneseBracket ξ ^ (-1 : ℝ) := by
  have h := (weyl_pair_taylor_sub_swap q f (z, w) ξ).1.symm.trans
    (weyl_pair_taylor_sub_swap q f (z, w) ξ).2
  have hb := norm_high_cross_poisson_amplitude_le hq hf z w ξ
  rw [← h, norm_mul] at hb
  have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [htwo] at hb
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by rwa [mul_comm])

/-- The drift acts through a single commutator, so its zeroth products
cancel before taking any estimates. -/
theorem high_cross_drift_commutator
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q f : Space → Space → ℂ} {u : Space → ℂ}
    (hq : WeylAmplitudeBounds q (-1)) (hf : WeylAmplitudeBounds f 1)
    (hμ : Integrable (weylPairMoment (-1) (-2)) μ)
    (hν : Integrable (weylPairMoment (-1) (-2)) ν)
    (hu : Continuous u) (hs : HasCompactSupport u) :
    (∀ x, weylFourierOp μ q (weylFourierOp ν f u) x -
      weylFourierOp ν f (weylFourierOp μ q u) x =
      weylPairIntegral μ ν (fun p y ↦ weylPairPoissonAmplitude q f p y / Complex.I) u x +
        weylCommutatorRemainder μ ν q f u x) ∧
    ∀ z w ξ, ‖weylPairPoissonAmplitude q f (z, w) ξ / Complex.I‖ ≤
      (hq.C₁ * hf.C₀ * ‖w‖ + hq.C₀ * hf.C₁ * ‖z‖) * japaneseBracket ξ ^ (-1 : ℝ) := by
  have horder : (-1 : ℝ) + 1 - 2 = -2 := by norm_num
  exact ⟨(weyl_fourier_commutator_expansion (-1) hq hf (by norm_num) (by norm_num)
    (by rwa [horder]) (by rwa [horder]) hu hs).1, norm_high_cross_poisson_amplitude_le hq hf⟩


/-- A differentiable compactly supported complex time pairing has zero
integrated derivative. -/
theorem integral_high_cross_derivative_eq_zero {F D : ℝ → ℂ}
    (hs : HasCompactSupport F) (hd : ∀ t, HasDerivAt F (D t) t)
    (hi : Integrable D) : (∫ t, D t) = 0 := by
  obtain ⟨R, hR, hbound⟩ := hs.isBounded.exists_pos_norm_le
  let a := - (R + 1)
  let b := R + 1
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hout (t : ℝ) (ht : t ∉ tsupport F) : D t = 0 :=
    (hd t).unique (HasDerivAt.of_notMem_tsupport ht)
  have ha : a ∉ tsupport F := by
    intro h
    have ha := hbound a h
    simp only [a, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < R + 1)] at ha
    linarith
  have hb : b ∉ tsupport F := by
    intro h
    have hb := hbound b h
    simp only [b, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < R + 1)] at hb
    linarith
  have hsub : tsupport F ⊆ Set.Ioc a b := by
    intro t ht
    have h := abs_le.mp (by simpa only [Real.norm_eq_abs] using hbound t ht)
    exact ⟨by dsimp [a]; linarith [h.1], by dsimp [b]; linarith [h.2]⟩
  calc
    (∫ t, D t) = ∫ t in a..b, D t := by
      rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Set.Ioc a b
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht, hout t (fun h ↦ ht (hsub h))]
    _ = F b - F a := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      hi.intervalIntegrable
    _ = 0 := by rw [image_eq_zero_of_notMem_tsupport ha, image_eq_zero_of_notMem_tsupport hb, sub_zero]

/-- The Weyl action of the radian quotient test paired with the two free
generator products has principal term twice the imaginary unit times the
pairing with the slow test. The equality identifies the actual integrated
Taylor terms by radian synthesis. -/
theorem integral_high_cross_free_taylor_eq
    {μ ν ρ : Measure Space} [SFinite μ] [SFinite ν] [SFinite ρ]
    {q f Q : Space → Space → ℂ} {lam k : Space → Space → ℝ} {eta N : ℝ}
    (hQ : ∀ y x, weylShiftSymbol ρ Q y x ≠ 0 → eta * N ≤ k y x)
    (hlam : ∀ y x, eta * N ≤ k y x → lam y x ≠ 0)
    (hq : ∀ y x, weylShiftSymbol μ q y x = weylShiftSymbol ρ Q y x / (lam y x : ℂ))
    (hf : ∀ y x, weylShiftSymbol ν f y x = (lam y x : ℂ))
    (v g : SchwartzMap Space ℂ)
    (hqa : ∀ x, Integrable (fun z ↦ q z x) μ)
    (hfa : ∀ x, Integrable (fun z ↦ f z x) ν)
    (hQa : ∀ x, Integrable (fun z ↦ Q z x) ρ)
    (hA : Integrable (fun p : (Space × Space) × Space ↦
      (q p.1.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
        f p.1.2 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2))) *
        (v (p.2 - (p.1.1 + p.1.2)) * star (g p.2))) ((μ.prod ν).prod volume))
    (hB : Integrable (fun p : Space × Space ↦ Q p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      (v (p.2 - p.1) * star (g p.2))) (ρ.prod volume)) :
    (∫ x, weylPairIntegral μ ν (fun p y ↦ Complex.I *
        (weylPairTaylorAmplitude q f p y + weylPairTaylorAmplitude f q p.swap y)) v x *
      star (g x)) = (2 * Complex.I) * (∫ x, weylFourierOp ρ Q v x * star (g x)) := by
  let c : ℂ := 2 * Complex.I
  let a (p : Space × Space) (x : Space) := Complex.I *
    (weylPairTaylorAmplitude q f p x + weylPairTaylorAmplitude f q p.swap x)
  have ha (p : Space × Space) (x : Space) : a p x = c * (q p.1 x * f p.2 x) := by
    simp only [a, c, weylPairTaylorAmplitude, Prod.fst_swap, Prod.snd_swap]
    rw [weyl_shift_correction_swap (q p.1) (f p.2) x p.1 p.2]
    ring
  have hrec (x y : Space) :
      weylPairShiftSymbol μ ν a y x = weylShiftSymbol ρ (fun z x ↦ c * Q z x) y x := by
    rw [show a = _ from rfl, high_cross_free_taylor_symbol, hq, hf,
      (high_cross_principal_products (hQ y x) (hlam y x)).1]
    simp only [weylShiftSymbol, mul_left_comm (radianPhase y _), integral_const_mul, c]
  have hab (x : Space) : Integrable (fun p ↦ a p x) (μ.prod ν) := by
    simp_rw [ha]
    exact ((hqa x).mul_prod (hfa x)).const_mul c
  have hAb : Integrable (fun p : (Space × Space) × Space ↦
      a p.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
        (v (p.2 - (p.1.1 + p.1.2)) * star (g p.2))) ((μ.prod ν).prod volume) := by
    simp_rw [ha, mul_assoc]
    simpa only [mul_assoc] using hA.const_mul c
  have hBb : Integrable (fun p : Space × Space ↦ (c * Q p.1 (p.2 - (1 / 2 : ℝ) • p.1)) *
      (v (p.2 - p.1) * star (g p.2))) (ρ.prod volume) := by
    simpa only [mul_assoc] using hB.const_mul c
  have he := integral_weyl_pairing_eq_of_radian_symbols_eq
    (s := fun p : Space × Space ↦ p.1 + p.2) (r := id)
    (measurable_fst.add measurable_snd) measurable_id hab (fun x ↦ (hQa x).const_mul c)
    hrec v g hAb hBb
  change (∫ x, weylPairIntegral μ ν a v x * star (g x)) = _ at he
  rw [he]
  simp only [id_eq, mul_assoc, integral_const_mul, weylFourierOp, c]

/-- An order-zero potential product with a uniform inverse-square shift
envelope has vanishing pairing against a distinct bounded field. -/
theorem tendsto_integral_high_cross_potential
    {τ : Measure ℝ} [SFinite τ] {ν : Measure Space} [SFinite ν]
    {q : ℕ → ℝ × Space × Space → ℂ} {A : Space → ℝ} {N : ℕ → ℝ}
    {u v : ℕ → ℝ × Space → ℂ} {eta M B : ℝ}
    (heta : 0 < eta) (hN : Tendsto N atTop atTop)
    (hu : ∀ n, MemLp (u n) 2 (τ.prod volume)) (hum : ∀ n, Measurable (u n))
    (hB : ∀ n, lpNorm (u n) 2 (τ.prod volume) ≤ B)
    (hv : ∀ n, MemLp (v n) 2 (τ.prod volume))
    (hM : ∀ n, lpNorm (v n) 2 (τ.prod volume) ≤ M)
    (hq : ∀ n, Measurable (q n)) (hA₀ : ∀ z, 0 ≤ A z) (hm : Integrable A ν)
    (hA : ∀ n, ∀ᵐ t ∂τ, ∀ᵐ z ∂ν, ∀ x, ‖q n (t, z, x)‖ ≤ (eta * N n)⁻¹ ^ 2 * A z) :
    Tendsto (fun n ↦ ∫ p, timeWeylShiftIntegral ν (q n) (u n) p * conj (v n p)
      ∂(τ.prod volume)) atTop (𝓝 0) := by
  let d (n : ℕ) := (eta * N n)⁻¹ ^ 2
  have hC (n : ℕ) : 0 ≤ d n * ∫ z, A z ∂ν := mul_nonneg (sq_nonneg _) (integral_nonneg hA₀)
  have h (n : ℕ) := memLp_timeWeylShiftIntegral 0 0 (hq n) (hum n)
    (A := fun z ↦ d n * A z)
    (by simpa only [Real.rpow_zero, mul_one] using hA n)
    (by simpa only [sub_self, abs_zero, add_zero, Real.rpow_zero, mul_one] using hm.const_mul (d n))
    (hC n)
    (by simp only [sub_self, abs_zero, add_zero, Real.rpow_zero, mul_one, integral_const_mul, le_refl])
    (by simpa only [spatialFourierWeight_zero] using hu n)
  simp only [sub_self, spatialFourierWeight_zero] at h
  apply tendsto_integral_high_cross_of_lpNorm (fun n ↦ (h n).1) hv hM
  refine squeeze_zero (g := fun n ↦ (d n * ∫ z, A z ∂ν) * B) (fun _ ↦ lpNorm_nonneg)
    (fun n ↦ (h n).2.trans (mul_le_mul_of_nonneg_left (hB n) (hC n))) ?_
  have hd : Tendsto d atTop (𝓝 0) := by
    have hscale := (tendsto_const_mul_atTop_of_pos heta).2 hN
    simpa only [d, Pi.inv_apply, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      hscale.inv_tendsto_atTop.pow 2
  simpa only [zero_mul] using (hd.mul_const (∫ z, A z ∂ν)).mul_const B

/-- An inverse-order Weyl amplitude may retain several shifts as parameters.
Pushing its nonnegative envelope to the total shift reduces joint convergence
to the one-shift inverse-order estimate. -/
theorem tendsto_integral_high_cross_parametric_order_neg_one
    {P : Type*} [MeasurableSpace P] {σ : Measure P} [SFinite σ]
    {τ : Measure ℝ} [SFinite τ] {s : P → Space} {A : P → ℝ}
    {q : ℕ → ℝ × P × Space → ℂ} {u v : ℕ → ℝ × Space → ℂ} {M : ℝ}
    (hs : Measurable s) (hAm : Measurable A) (hA₀ : ∀ p, 0 ≤ A p)
    (hAi : Integrable A σ) (hm : Integrable (fun p ↦ A p * (2 * japaneseBracket (s p))) σ)
    (hq : ∀ n, Measurable (q n))
    (hA : ∀ n t p x, ‖q n (t, p, x)‖ ≤ A p * japaneseBracket x ^ (-1 : ℝ))
    (hu : free_of_bounded_frequencies (τ.prod volume) u) (hum : ∀ n, Measurable (u n))
    (hub : ∀ n t, ∃ D : ℝ, ∀ x, ‖u n (t, x)‖ ≤ D)
    (hv : ∀ n, MemLp (v n) 2 (τ.prod volume))
    (hM : ∀ n, lpNorm (v n) 2 (τ.prod volume) ≤ M) :
    Tendsto (fun n ↦ ∫ p, (∫ z, q n (p.1, z, p.2 - (1 / 2 : ℝ) • s z) *
      u n (p.1, p.2 - s z) ∂σ) * conj (v n p) ∂(τ.prod volume)) atTop (𝓝 0) := by
  let ν₀ := σ.withDensity (fun z ↦ ENNReal.ofReal (A z))
  let ν := ν₀.map s
  let b (_ : ℕ) (p : ℝ × Space × Space) : ℂ := (japaneseBracket p.2.2 ^ (-1 : ℝ) : ℝ)
  let U (n : ℕ) (p : ℝ × Space) : ℂ := (‖u n p‖ : ℝ)
  let W (n : ℕ) (p : ℝ × Space) := timeWeylShiftIntegral ν (b n) (U n) p
  let K (n : ℕ) (p : ℝ × Space) (z : P) :=
    q n (p.1, z, p.2 - (1 / 2 : ℝ) • s z) * u n (p.1, p.2 - s z)
  let w (n : ℕ) (p : ℝ × Space) := ∫ z, K n p z ∂σ
  have : IsFiniteMeasure ν₀ := isFiniteMeasure_withDensity_ofReal hAi.hasFiniteIntegral
  have : IsFiniteMeasure ν := ν₀.isFiniteMeasure_map s
  have hUm (n : ℕ) : Measurable (U n) := Complex.continuous_ofReal.measurable.comp (hum n).norm
  have hUn (n : ℕ) (p : ℝ × Space) : ‖U n p‖ = ‖u n p‖ := by
    change ‖(‖u n p‖ : ℂ)‖ = ‖u n p‖
    exact Complex.norm_of_nonneg (norm_nonneg _)
  have hU (n : ℕ) : MemLp (U n) 2 (τ.prod volume) :=
    (hu.1 n).mono (hUm n).aestronglyMeasurable (.of_forall fun p ↦ (hUn n p).le)
  have hweight (r : ℝ) (n : ℕ) :
      lpNorm (spatialFourierWeight r (U n)) 2 (τ.prod volume) =
        lpNorm (spatialFourierWeight r (u n)) 2 (τ.prod volume) := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_norm_ae
    · exact (((continuous_japaneseBracket_rpow r).measurable.comp measurable_snd).smul
        (hUm n)).aestronglyMeasurable
    · exact (((continuous_japaneseBracket_rpow r).measurable.comp measurable_snd).smul
        (hum n)).aestronglyMeasurable
    · exact .of_forall fun p ↦ by simp only [spatialFourierWeight, norm_smul, hUn]
  have hn (n : ℕ) : lpNorm (U n) 2 (τ.prod volume) = lpNorm (u n) 2 (τ.prod volume) := by
    simpa only [spatialFourierWeight_zero] using hweight 0 n
  obtain ⟨B, hB⟩ := hu.2.1
  have hUB : ∃ B, ∀ n, lpNorm (U n) 2 (τ.prod volume) ≤ B :=
    ⟨B, fun n ↦ (hn n).trans_le (hB n)⟩
  have hnegative : (-1 : ℝ) < 0 := by norm_num
  have hUfree := (free_of_bounded_frequencies_iff_tendsto_spatialFourierWeight
    hnegative hU hUB).2 (by
      simpa only [hweight] using
        (free_of_bounded_frequencies_iff_tendsto_spatialFourierWeight hnegative hu.1 hu.2.1).1 hu)
  have hν : Integrable (fun z ↦ 2 * japaneseBracket z) ν := by
    have hz := (continuous_japaneseBracket_rpow 1).const_mul 2
    have hz' : Continuous (fun z : Space ↦ 2 * japaneseBracket z) := by
      simpa only [Real.rpow_one] using hz
    apply (integrable_map_measure hz'.aestronglyMeasurable hs.aemeasurable).2
    apply (integrable_withDensity_iff_integrable_smul' hAm.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).2
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (hA₀ _), smul_eq_mul] using hm
  have hbm (n : ℕ) : Measurable (b n) :=
    Complex.continuous_ofReal.measurable.comp
      ((continuous_japaneseBracket_rpow (-1)).measurable.comp (measurable_snd.comp measurable_snd))
  obtain ⟨hW, hWlim⟩ := tendsto_timeWeylShiftIntegral_order_neg_one
    (q := b) (A := fun _ _ ↦ 1) hUfree hUm hbm
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ x ↦ by
      change ‖((japaneseBracket x ^ (-1 : ℝ) : ℝ) : ℂ)‖ ≤
        1 * japaneseBracket x ^ (-1 : ℝ)
      rw [Complex.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos x).le _), one_mul])
    (fun _ ↦ by simpa only [one_mul] using hν)
    (integral_nonneg fun z ↦ mul_nonneg (by norm_num) (japaneseBracket_pos z).le :
      0 ≤ ∫ z, 2 * japaneseBracket z ∂ν)
    (fun _ ↦ by simp only [one_mul, le_refl])
  have hmajor (n : ℕ) (p : ℝ × Space) :
      ‖w n p‖ ≤ ‖W n p‖ := by
    let J (z : Space) := japaneseBracket (p.2 - (1 / 2 : ℝ) • z) ^ (-1 : ℝ) *
      ‖u n (p.1, p.2 - z)‖
    have hJ : Measurable J :=
      ((continuous_japaneseBracket_rpow (-1)).measurable.comp (by fun_prop)).mul
        ((hum n).norm.comp (by fun_prop))
    have hJ₀ (z : Space) : 0 ≤ J z :=
      mul_nonneg (Real.rpow_nonneg (japaneseBracket_pos _).le _) (norm_nonneg _)
    have hW_eq : W n p = Complex.ofReal (∫ z, A z * J (s z) ∂σ) := by
      change (∫ z, b n (p.1, z, p.2 - (1 / 2 : ℝ) • z) * U n (p.1, p.2 - z) ∂ν) = _
      change (∫ z, ((japaneseBracket (p.2 - (1 / 2 : ℝ) • z) ^ (-1 : ℝ) : ℝ) : ℂ) *
        (‖u n (p.1, p.2 - z)‖ : ℂ) ∂ν) = _
      simp only [← Complex.ofReal_mul]
      change (∫ z, Complex.ofReal (J z) ∂ν) = _
      rw [integral_complex_ofReal, integral_map hs.aemeasurable hJ.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hAm.ennreal_ofReal
          (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (hA₀ _), smul_eq_mul]
    have hnonneg : 0 ≤ ∫ z, A z * J (s z) ∂σ :=
      integral_nonneg fun z ↦ mul_nonneg (hA₀ z) (hJ₀ _)
    rw [hW_eq, Complex.norm_real, Real.norm_of_nonneg hnonneg]
    obtain ⟨D, hD⟩ := hub n p.1
    have hi : Integrable (fun z ↦ A z * J (s z)) σ := by
      refine (hAi.mul_const D).mono' (hAm.mul (hJ.comp hs)).aestronglyMeasurable
        (.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hA₀ z) (hJ₀ _))]
      apply mul_le_mul_of_nonneg_left _ (hA₀ z)
      exact (mul_le_mul_of_nonneg_right
        (Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket _) (by norm_num))
        (norm_nonneg _)).trans (by rw [one_mul]; exact hD _)
    have hk : Measurable (K n p) :=
      ((hq n).comp (by fun_prop)).mul ((hum n).comp (by fun_prop))
    have hdom (z : P) : ‖K n p z‖ ≤ A z * J (s z) := by
      change ‖q n (p.1, z, p.2 - (1 / 2 : ℝ) • s z) * u n (p.1, p.2 - s z)‖ ≤ _
      dsimp only [J]
      rw [norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hA n _ _ _) (norm_nonneg _)
    have hKi := hi.mono' hk.aestronglyMeasurable (.of_forall hdom)
    exact (norm_integral_le_integral_norm _).trans (integral_mono hKi.norm hi hdom)
  have hwm (n : ℕ) : Measurable (w n) := by
    have hK : Measurable (Function.uncurry (K n)) :=
      ((hq n).comp (by fun_prop)).mul ((hum n).comp (by fun_prop))
    exact hK.stronglyMeasurable.integral_prod_right'.measurable
  have hw (n : ℕ) : MemLp (w n) 2 (τ.prod volume) :=
    (hW n).mono (hwm n).aestronglyMeasurable (.of_forall (hmajor n))
  apply tendsto_integral_high_cross_of_lpNorm hw hv hM
  have hlim : Tendsto (fun n ↦ lpNorm (W n) 2 (τ.prod volume)) atTop (𝓝 0) := by
    simpa only [W, Lp.norm_toLp, toReal_eLpNorm, norm_zero] using hWlim.norm
  refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) hlim
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono (hW n).eLpNorm_ne_top
    (eLpNorm_mono_ae (hw n).aestronglyMeasurable (.of_forall (hmajor n)))

/-- The scalar midpoint kernel of the entry testing the plus field against
the minus field, in the coordinate order (minus, plus). -/
@[expose] noncomputable def highCrossWeylKernel (q : Space → Space → ℂ)
    (u v : Space → ℂ) (p : Space × Space) : ℂ :=
  q p.1 (p.2 - (1 / 2 : ℝ) • p.1) * u (p.2 - p.1) * conj (v p.2)

/-- The complex pairing that detects the mixed high-frequency measure. -/
@[expose] noncomputable def highCrossWeylPairing (μ : Measure Space)
    (q : Space → Space → ℂ) (u v : Space → ℂ) : ℂ :=
  ∫ p, highCrossWeylKernel q u v p ∂(μ.prod volume)

/-- Fubini identifies the mixed kernel pairing with the tested Weyl action. -/
theorem high_cross_weyl_pairing_eq_integral {μ : Measure Space} [SFinite μ]
    {q : Space → Space → ℂ} {u v : Space → ℂ}
    (hi : Integrable (highCrossWeylKernel q u v) (μ.prod volume)) :
    highCrossWeylPairing μ q u v = ∫ x, weylFourierOp μ q u x * conj (v x) := by
  rw [highCrossWeylPairing, integral_prod_symm _ hi]
  simp only [highCrossWeylKernel, weylFourierOp, integral_mul_const]

private def crossMatrix (q : Space → Space → ℂ) (z x : Space) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j ↦ if i = 0 ∧ j = 1 then q z x else 0

private def crossVector (u v : Space → ℂ) (i : Fin 2) : Space → ℂ :=
  if i = 1 then u else v

private theorem high_quadratic_kernel_crossMatrix (q : Space → Space → ℂ)
    (u v u' v' : Space → ℂ) (i j : Fin 2) (p : Space × Space) :
    highQuadraticKernel (crossMatrix q) (crossVector u v) (crossVector u' v') i j p =
      if i = 0 ∧ j = 1 then highCrossWeylKernel q u v' p else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [highQuadraticKernel, highCrossWeylKernel, crossMatrix, crossVector]

private theorem high_quadratic_pairing_crossMatrix (μ : Measure Space)
    (q : Space → Space → ℂ) (u v u' v' : Space → ℂ) :
    highQuadraticPairing μ (crossMatrix q) (crossVector u v) (crossVector u' v') =
      highCrossWeylPairing μ q u v' := by
  simp [highQuadraticPairing, highCrossWeylPairing, Fin.sum_univ_two,
    high_quadratic_kernel_crossMatrix]

/-- Specialization of quadratic differentiation to the off-diagonal Weyl
test. The quotient amplitude and its slow derivative can be inserted as the
two scalar amplitudes. -/
theorem hasDerivAt_high_cross_weyl_pairing
    {μ : Measure Space} {q qt : ℝ → Space → Space → ℂ}
    {u ut v vt : ℝ → Space → ℂ} {a : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 a)
    (hq : ∀ z ξ, ∀ t ∈ s, HasDerivAt (fun r ↦ q r z ξ) (qt t z ξ) t)
    (hu : ∀ x, ∀ t ∈ s, HasDerivAt (fun r ↦ u r x) (ut t x) t)
    (hv : ∀ x, ∀ t ∈ s, HasDerivAt (fun r ↦ v r x) (vt t x) t)
    (hm : ∀ᶠ t in 𝓝 a, AEStronglyMeasurable
      (highCrossWeylKernel (q t) (u t) (v t)) (μ.prod volume))
    (hi : Integrable (highCrossWeylKernel (q a) (u a) (v a)) (μ.prod volume))
    (hi₁ : Integrable (highCrossWeylKernel (qt a) (u a) (v a)) (μ.prod volume))
    (hi₂ : Integrable (highCrossWeylKernel (q a) (ut a) (v a)) (μ.prod volume))
    (hi₃ : Integrable (highCrossWeylKernel (q a) (u a) (vt a)) (μ.prod volume))
    {B : Space × Space → ℝ} (hBi : Integrable B (μ.prod volume))
    (hB : ∀ᵐ p ∂(μ.prod volume), ∀ t ∈ s,
      ‖highCrossWeylKernel (qt t) (u t) (v t) p +
        highCrossWeylKernel (q t) (ut t) (v t) p +
        highCrossWeylKernel (q t) (u t) (vt t) p‖ ≤ B p) :
    HasDerivAt (fun t ↦ highCrossWeylPairing μ (q t) (u t) (v t))
      (highCrossWeylPairing μ (qt a) (u a) (v a) +
        highCrossWeylPairing μ (q a) (ut a) (v a) +
        highCrossWeylPairing μ (q a) (u a) (vt a)) a := by
  have hq' (i j : Fin 2) (z ξ : Space) (t : ℝ) (ht : t ∈ s) :
      HasDerivAt (fun r ↦ crossMatrix (q r) z ξ i j) (crossMatrix (qt t) z ξ i j) t := by
    by_cases hij : i = 0 ∧ j = 1
    · simpa only [crossMatrix, ite_eq_left hij] using hq z ξ t ht
    · simpa only [crossMatrix, ite_eq_right hij] using hasDerivAt_const t (0 : ℂ)
  have hu' (i : Fin 2) (x : Space) (t : ℝ) (ht : t ∈ s) :
      HasDerivAt (fun r ↦ crossVector (u r) (v r) i x)
        (crossVector (ut t) (vt t) i x) t := by
    by_cases hij : i = 1
    · simpa only [crossVector, ite_eq_left hij] using hu x t ht
    · simpa only [crossVector, ite_eq_right hij] using hv x t ht
  have hkernel (q : Space → Space → ℂ) (u v : Space → ℂ) (i j : Fin 2) :
      highQuadraticKernel (crossMatrix q) (crossVector u v) (crossVector u v) i j =
        if i = 0 ∧ j = 1 then highCrossWeylKernel q u v else 0 := by
    funext p
    rw [high_quadratic_kernel_crossMatrix]
    split <;> rfl
  have hmeas (i j : Fin 2) :
      ∀ᶠ t in 𝓝 a, AEStronglyMeasurable
        (highQuadraticKernel (crossMatrix (q t)) (crossVector (u t) (v t))
          (crossVector (u t) (v t)) i j) (μ.prod volume) := by
    simp only [hkernel]
    split
    · exact hm
    · exact .of_forall fun _ ↦ aestronglyMeasurable_zero
  have hint (q : Space → Space → ℂ) (u v u' v' : Space → ℂ)
      (h : Integrable (highCrossWeylKernel q u v') (μ.prod volume)) (i j : Fin 2) :
      Integrable (highQuadraticKernel (crossMatrix q) (crossVector u v) (crossVector u' v')
        i j) (μ.prod volume) := by
    by_cases hij : i = 0 ∧ j = 1
    · convert h using 1
      funext p
      rw [high_quadratic_kernel_crossMatrix, ite_eq_left hij]
    · rw [show highQuadraticKernel (crossMatrix q) (crossVector u v) (crossVector u' v') i j =
          0 by funext p; rw [high_quadratic_kernel_crossMatrix, ite_eq_right hij]; rfl]
      exact integrable_zero _ _ _
  have hBi' (i j : Fin 2) : Integrable (if i = 0 ∧ j = 1 then B else 0) (μ.prod volume) := by
    split
    · exact hBi
    · exact integrable_zero _ _ _
  have h :=
    hasDerivAt_high_quadratic_pairing hs hq' hu' hu' hmeas (hint _ _ _ _ _ hi)
      (hint _ _ _ _ _ hi₁) (hint _ _ _ _ _ hi₂) (hint _ _ _ _ _ hi₃) hBi' (fun i j ↦ by
        by_cases hij : i = 0 ∧ j = 1
        · simpa only [high_quadratic_kernel_crossMatrix, ite_eq_left hij] using hB
        · exact .of_forall fun p t ht ↦ by
            simp only [high_quadratic_kernel_crossMatrix, ite_eq_right hij, add_zero, norm_zero,
              Pi.zero_apply, le_refl])
  simpa only [high_quadratic_pairing_crossMatrix] using h

/-- Compact time support of the output field removes the endpoints of the
integrated differentiated mixed pairing. -/
theorem integral_high_cross_weyl_derivative_eq_zero
    {μ : Measure Space} {q : ℝ → Space → Space → ℂ}
    {u v : ℝ → Space → ℂ} {D : ℝ → ℂ}
    (hs : HasCompactSupport v)
    (hd : ∀ t, HasDerivAt (fun r ↦ highCrossWeylPairing μ (q r) (u r) (v r)) (D t) t)
    (hi : Integrable D) : (∫ t, D t) = 0 := by
  refine integral_high_cross_derivative_eq_zero (hs.mono fun t ht ↦ ?_) hd hi
  intro h
  apply ht
  simp only [h, highCrossWeylPairing, highCrossWeylKernel,
    Pi.zero_apply, map_zero, mul_zero, integral_zero]

/-- Combining the two Taylor actions uses the same midpoint after exchanging
the two shift variables. -/
theorem high_cross_free_taylor_actions_eq
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    (q f : Space → Space → ℂ) (u : Space → ℂ) (x : Space)
    (hq : Integrable (fun p : Space × Space ↦
      weylPairTaylorAmplitude q f p (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
        u (x - (p.1 + p.2))) (μ.prod ν))
    (hf : Integrable (fun p : Space × Space ↦
      weylPairTaylorAmplitude f q p (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
        u (x - (p.1 + p.2))) (ν.prod μ)) :
    Complex.I * (weylPairIntegral μ ν (weylPairTaylorAmplitude q f) u x +
      weylPairIntegral ν μ (weylPairTaylorAmplitude f q) u x) =
    weylPairIntegral μ ν (fun p y ↦ Complex.I *
      (weylPairTaylorAmplitude q f p y + weylPairTaylorAmplitude f q p.swap y)) u x := by
  let K (p : Space × Space) := weylPairTaylorAmplitude f q p
    (x - (1 / 2 : ℝ) • (p.1 + p.2)) * u (x - (p.1 + p.2))
  change Complex.I * ((∫ p, _ ∂(μ.prod ν)) + ∫ p, K p ∂(ν.prod μ)) = _
  have hK : Integrable (fun p ↦ K p.swap) (μ.prod ν) := hf.swap
  rw [← integral_prod_swap K, ← integral_add hq hK, ← integral_const_mul]
  unfold weylPairIntegral
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [K, Prod.fst_swap, Prod.snd_swap, add_comm p.2 p.1, add_mul, mul_assoc]

/-- The real free and drift symbols can be moved across the mixed pairing.
For the signed imaginary generators this produces an anticommutator in
the free part and a commutator in the drift. -/
theorem integral_high_cross_free_drift_adjoints
    {μ ν ρ : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    {q f b : Space → Space → ℂ} {u v : Space → ℂ}
    (hf : WeylAmplitudeBounds f 1) (hb : WeylAmplitudeBounds b 1)
    (hq : WeylAmplitudeBounds q (-1))
    (hν : ν.map (fun z : Space ↦ -z) = ν)
    (hρ : ρ.map (fun z : Space ↦ -z) = ρ)
    (hfreal : ∀ z x, conj (f (-z) x) = f z x)
    (hbreal : ∀ z x, conj (b (-z) x) = b z x)
    (hνmom : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ (1 : ℕ)) ν)
    (hρmom : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ (1 : ℕ)) ρ)
    (hu : Measurable u) {D : ℝ} (huD : ∀ x, ‖u x‖ ≤ D)
    (hv : Continuous v) (hvs : HasCompactSupport v) :
    (∫ x, weylFourierOp μ q u x * conj (weylFourierOp ν f v x)) =
      ∫ x, weylFourierOp ν f (weylFourierOp μ q u) x * conj (v x) ∧
    (∫ x, weylFourierOp μ q u x * conj (weylFourierOp ρ b v x)) =
      ∫ x, weylFourierOp ρ b (weylFourierOp μ q u) x * conj (v x) := by
  have hwM : Measurable (weylFourierOp μ q u) := by
    have hm := measurable_timeWeylShiftIntegral (ν := μ) (T := ℝ)
      (q := fun p ↦ q p.2.1 p.2.2) (u := fun p ↦ u p.2)
      (hq.measurable.comp measurable_snd) (hu.comp measurable_snd)
    exact hm.comp (measurable_const (a := (0 : ℝ)) |>.prodMk measurable_id)
  have hqC : 0 ≤ hq.C₀ := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hq.norm_le 0 0)) (Real.rpow_pos_of_pos (japaneseBracket_pos _) _)
  have hwB (x : Space) : ‖weylFourierOp μ q u x‖ ≤ (∫ _ : Space, hq.C₀ * D ∂μ) := by
    unfold weylFourierOp
    refine (norm_integral_le_of_norm_le_const (μ := μ) (C := hq.C₀ * D) (Eventually.of_forall fun z ↦ ?_)).trans_eq ?_
    · rw [norm_mul]
      refine mul_le_mul ((hq.norm_le _ _).trans ?_) (huD _) (norm_nonneg _) hqC
      exact (mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket _) (by norm_num)) hqC).trans_eq
          (mul_one _)
    · rw [integral_const, smul_eq_mul, mul_comm]
  have hadjoint {κ : Measure Space} [IsFiniteMeasure κ] {F : Space → Space → ℂ}
      (hF : WeylAmplitudeBounds F 1) (hκ : κ.map (fun z : Space ↦ -z) = κ)
      (hreal : ∀ z x, conj (F (-z) x) = F z x)
      (hmom : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ (1 : ℕ)) κ) :
      (∫ x, weylFourierOp μ q u x * conj (weylFourierOp κ F v x)) =
        ∫ x, weylFourierOp κ F (weylFourierOp μ q u) x * conj (v x) := by
    have hF₀ : 0 ≤ hF.C₀ := nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (hF.norm_le 0 0)) (Real.rpow_pos_of_pos (japaneseBracket_pos _) _)
    have hgrow (z x : Space) : ‖F z x‖ ≤ hF.C₀ * (1 + ‖z‖ + ‖x‖) ^ (1 : ℕ) := by
      rw [pow_one]
      refine (hF.norm_le z x).trans ?_
      rw [Real.rpow_one]
      refine mul_le_mul_of_nonneg_left ?_ hF₀
      have hzero : japaneseBracket (0 : Space) = 1 := by simp [japaneseBracket]
      have h := japaneseBracket_add_le (0 : Space) x
      rw [zero_add, hzero] at h
      exact h.trans (add_le_add_left (le_add_of_nonneg_right (norm_nonneg z)) _)
    have he := weyl_fourier_op_adjoint hF.measurable hwM hv hvs hF₀ hgrow hwB hmom
    rw [hκ] at he
    simp_rw [hreal] at he
    exact he.symm
  exact ⟨hadjoint hf hν hfreal hνmom, hadjoint hb hρ hbreal hρmom⟩

/-- The actual quadratic product error for an order-minus-one test and
an order-one generator vanishes in the mixed pairing. The envelope keeps
both shifts and requires a first moment in their sum. -/
theorem tendsto_integral_high_cross_weyl_remainder
    {μ ν : Measure Space} [SFinite μ] [SFinite ν] {τ : Measure ℝ} [SFinite τ]
    {q f : ℕ → ℝ → Space → Space → ℂ} {u v : ℕ → ℝ × Space → ℂ} {C M : ℝ}
    (hq : ∀ n t, WeylAmplitudeBounds (q n t) (-1))
    (hf : ∀ n t, WeylAmplitudeBounds (f n t) 1)
    (hC : 0 ≤ C)
    (hcoeff : ∀ n t, ((hq n t).C₂ * (hf n t).C₀ + (hq n t).C₀ * (hf n t).C₂) / 8 +
        (hq n t).C₁ * (hf n t).C₁ / 4 ≤ C)
    (hμ : Integrable (fun z : Space ↦ (2 * japaneseBracket z) ^ (7 : ℕ)) μ)
    (hν : Integrable (fun z : Space ↦ (2 * japaneseBracket z) ^ (7 : ℕ)) ν)
    (hm : ∀ n, Measurable (fun p : ℝ × (Space × Space) × Space ↦
      weylPairRemainderAmplitude (q n p.1) (f n p.1) p.2.1 p.2.2))
    (hu : free_of_bounded_frequencies (τ.prod volume) u) (hum : ∀ n, Measurable (u n))
    (hub : ∀ n t, ∃ D : ℝ, ∀ x, ‖u n (t, x)‖ ≤ D)
    (hv : ∀ n, MemLp (v n) 2 (τ.prod volume))
    (hM : ∀ n, lpNorm (v n) 2 (τ.prod volume) ≤ M) :
    Tendsto (fun n ↦ ∫ p, weylPairIntegral μ ν
      (weylPairRemainderAmplitude (q n p.1) (f n p.1)) (fun x ↦ u n (p.1, x)) p.2 *
      conj (v n p) ∂(τ.prod volume)) atTop (𝓝 0) := by
  let W (z : Space) := 2 * japaneseBracket z
  let A (p : Space × Space) := C * (W p.1 ^ (6 : ℕ) * W p.2 ^ (6 : ℕ))
  have hW : Continuous W := by
    simpa only [Real.rpow_one] using (continuous_japaneseBracket_rpow (1 : ℝ)).const_mul 2
  have hW₀ (z : Space) : 0 ≤ W z := mul_nonneg (by norm_num) (japaneseBracket_pos z).le
  have hW₁ (z : Space) : 1 ≤ W z :=
    (one_le_japaneseBracket z).trans (by unfold W; linarith [japaneseBracket_pos z])
  have hA₀ (p : Space × Space) : 0 ≤ A p :=
    mul_nonneg hC (mul_nonneg (pow_nonneg (hW₀ _) _) (pow_nonneg (hW₀ _) _))
  have hAm : Measurable A := measurable_const.mul
    (((hW.measurable.comp measurable_fst).pow_const _).mul
      ((hW.measurable.comp measurable_snd).pow_const _))
  have hsum (p : Space × Space) : W (p.1 + p.2) ≤ W p.1 * W p.2 := by
    have h := japaneseBracket_add_le_mul p.1 p.2
    dsimp only [W]
    nlinarith only [h, mul_nonneg (japaneseBracket_pos p.1).le (japaneseBracket_pos p.2).le]
  have hmaj (p : Space × Space) :
      A p * W (p.1 + p.2) ≤ C * (W p.1 ^ (7 : ℕ) * W p.2 ^ (7 : ℕ)) := by
    refine (mul_le_mul_of_nonneg_left (hsum p) (hA₀ p)).trans_eq ?_
    dsimp only [A]
    ring
  have hi := (hμ.mul_prod hν).const_mul C
  have hA₁ : Integrable A (μ.prod ν) := by
    refine hi.mono' hAm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (hA₀ p)]
    exact (le_mul_of_one_le_right (hA₀ p) (hW₁ _)).trans (hmaj p)
  have hA₂ : Integrable (fun p : Space × Space ↦ A p * W (p.1 + p.2)) (μ.prod ν) := by
    apply hi.mono' (hAm.mul (hW.measurable.comp (measurable_fst.add measurable_snd))).aestronglyMeasurable
    refine .of_forall fun p ↦ ?_
    change ‖A p * W (p.1 + p.2)‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (hA₀ p) (hW₀ _))]
    exact hmaj p
  apply tendsto_integral_high_cross_parametric_order_neg_one
    (s := fun p : Space × Space ↦ p.1 + p.2) (measurable_fst.add measurable_snd)
    hAm hA₀ hA₁ hA₂ hm ?_ hu hum hub hv hM
  intro n t p x
  have horder : (-1 : ℝ) + 1 - 2 = -2 := by norm_num
  have h := norm_weyl_pair_remainder_amplitude_le (hq n t) (hf n t)
    (by norm_num) (by norm_num) p x
  rw [horder] at h
  refine h.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hcoeff n t)
      (mul_nonneg (pow_nonneg (hW₀ _) _) (pow_nonneg (hW₀ _) _)))
    (Real.rpow_nonneg (japaneseBracket_pos x).le _)).trans ?_)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket x) (by norm_num)) (hA₀ p)

/-- The full free contribution tested against the other component is
the slow pairing with coefficient twice the imaginary unit, plus both
ordered quadratic remainders. -/
theorem integral_high_cross_free_weyl_eq
    {μ ν ρ : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SFinite ρ]
    {q f Q : Space → Space → ℂ} {lam k : Space → Space → ℝ} {eta N : ℝ}
    (hQ : ∀ y x, weylShiftSymbol ρ Q y x ≠ 0 → eta * N ≤ k y x)
    (hlam : ∀ y x, eta * N ≤ k y x → lam y x ≠ 0)
    (hq : ∀ y x, weylShiftSymbol μ q y x = weylShiftSymbol ρ Q y x / (lam y x : ℂ))
    (hf : ∀ y x, weylShiftSymbol ν f y x = (lam y x : ℂ))
    (hqB : WeylAmplitudeBounds q (-1)) (hfB : WeylAmplitudeBounds f 1)
    (hμ : Integrable (weylPairMoment (-1) (-2)) μ)
    (hν : Integrable (weylPairMoment (-1) (-2)) ν)
    (u v : SchwartzMap Space ℂ) (hs : HasCompactSupport (u : Space → ℂ))
    (hqa : ∀ x, Integrable (fun z ↦ q z x) μ)
    (hfa : ∀ x, Integrable (fun z ↦ f z x) ν)
    (hQa : ∀ x, Integrable (fun z ↦ Q z x) ρ)
    (hA : Integrable (fun p : (Space × Space) × Space ↦
      (q p.1.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
        f p.1.2 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2))) *
        (u (p.2 - (p.1.1 + p.1.2)) * star (v p.2))) ((μ.prod ν).prod volume))
    (hB : Integrable (fun p : Space × Space ↦ Q p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      (u (p.2 - p.1) * star (v p.2))) (ρ.prod volume))
    (hT₁ : ∀ᵐ x ∂(volume : Measure Space), Integrable (fun p : Space × Space ↦
      weylPairTaylorAmplitude q f p (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
        u (x - (p.1 + p.2))) (μ.prod ν))
    (hT₂ : ∀ᵐ x ∂(volume : Measure Space), Integrable (fun p : Space × Space ↦
      weylPairTaylorAmplitude f q p (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
        u (x - (p.1 + p.2))) (ν.prod μ)) :
    (∫ x, (Complex.I * (weylFourierOp μ q (weylFourierOp ν f u) x +
      weylFourierOp ν f (weylFourierOp μ q u) x)) * star (v x)) =
      (2 * Complex.I) * (∫ x, weylFourierOp ρ Q u x * star (v x)) +
      ∫ x, (Complex.I * (weylPairIntegral μ ν (weylPairRemainderAmplitude q f) u x +
        weylPairIntegral ν μ (weylPairRemainderAmplitude f q) u x)) * star (v x) := by
  let T (x : Space) := weylPairIntegral μ ν (fun p y ↦ Complex.I *
    (weylPairTaylorAmplitude q f p y + weylPairTaylorAmplitude f q p.swap y)) u x
  let R₁ := weylPairIntegral μ ν (weylPairRemainderAmplitude q f) u
  let R₂ := weylPairIntegral ν μ (weylPairRemainderAmplitude f q) u
  have ht : Integrable (fun x ↦ T x * star (v x)) := by
    have hc (p : Space × Space) (y : Space) :
        Complex.I * (weylPairTaylorAmplitude q f p y + weylPairTaylorAmplitude f q p.swap y) =
          (2 * Complex.I) * (q p.1 y * f p.2 y) := by
      simp only [weylPairTaylorAmplitude, Prod.fst_swap, Prod.snd_swap]
      rw [weyl_shift_correction_swap (q p.1) (f p.2) y p.1 p.2]
      ring
    apply (hA.const_mul (2 * Complex.I)).integral_prod_right.congr
    exact .of_forall fun x ↦ by
      simp only [T, weylPairIntegral, hc, ← integral_mul_const, integral_const_mul, mul_assoc]
  have hj : (-1 : ℝ) ∈ Set.Icc (-2 : ℝ) 3 := by norm_num
  have hk : (1 : ℝ) ∈ Set.Icc (-2 : ℝ) 3 := by norm_num
  have hm₁ : (-1 : ℝ) + 1 - 2 = -2 := by norm_num
  have hm₂ : (1 : ℝ) + (-1) - 2 = -2 := by norm_num
  have hu : MemLp (fun x ↦ japaneseBracket x ^ (-1 : ℝ) • u x) 2 volume :=
    ((continuous_japaneseBracket_rpow (-1)).smul u.continuous).memLp_of_hasCompactSupport hs.smul_left
  have hr₁ := (memLp_weyl_pair_remainder (μ := μ) (ν := ν) (-1) hqB hfB hj hk
    (by rwa [hm₁]) (by rwa [hm₁]) u.continuous.measurable hu).2.1
  have hr₂ := (memLp_weyl_pair_remainder (μ := ν) (ν := μ) (-1) hfB hqB hk hj
    (by rwa [hm₂]) (by rwa [hm₂]) u.continuous.measurable hu).2.1
  have hLp (R : Space → ℂ) (h : MemLp (fun x ↦ japaneseBracket x ^ (1 : ℝ) • R x) 2 volume) :
      MemLp R 2 volume := by
    have hR : AEStronglyMeasurable R volume := by
      have ha := ((continuous_japaneseBracket_rpow (-1)).measurable.aestronglyMeasurable.smul
        h.aestronglyMeasurable)
      exact ha.congr (.of_forall fun x ↦ by
        change japaneseBracket x ^ (-1 : ℝ) • (japaneseBracket x ^ (1 : ℝ) • R x) = R x
        rw [smul_smul, Real.rpow_neg (japaneseBracket_pos x).le, inv_mul_cancel₀
          (Real.rpow_pos_of_pos (japaneseBracket_pos x) _).ne', one_smul])
    exact h.mono hR (.of_forall fun x ↦ by
      rw [norm_smul, Real.rpow_one, Real.norm_of_nonneg (japaneseBracket_pos x).le]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_japaneseBracket x))
  have hd₁ : (-1 : ℝ) - ((-1) + 1 - 2) = 1 := by norm_num
  have hd₂ : (-1 : ℝ) - (1 + (-1) - 2) = 1 := by norm_num
  rw [hd₁] at hr₁
  rw [hd₂] at hr₂
  have hv : MemLp (fun x ↦ star (v x)) 2 volume :=
    (v.memLp 2 (by norm_num) volume).mono (continuous_star.comp v.continuous).aestronglyMeasurable
      (.of_forall fun _ ↦ (norm_star _).le)
  have hr : Integrable (fun x ↦ (Complex.I * (R₁ x + R₂ x)) * star (v x)) :=
    (((hLp R₁ hr₁).add (hLp R₂ hr₂)).const_smul Complex.I).integrable_mul (q := 2) hv
  rw [← integral_high_cross_free_taylor_eq hQ hlam hq hf u v hqa hfa hQa hA hB]
  change _ = (∫ x, T x * star (v x)) + ∫ x, (Complex.I * (R₁ x + R₂ x)) * star (v x)
  rw [← integral_add ht hr]
  apply integral_congr_ae
  filter_upwards [hT₁, hT₂] with x h₁ h₂
  rw [high_cross_free_weyl_products hqB hfB hμ hν u.continuous hs,
    high_cross_free_taylor_actions_eq q f u x h₁ h₂]
  exact add_mul _ _ _

/-- The principal radian synthesis of an inverse-frequency test composed
with the cut-off potential has inverse-square size. It suffices to identify
the cut-off potential where the slow test is supported. -/
theorem norm_high_cross_potential_product_symbol_le
    {μ ν ρ : Measure Space} [SFinite μ] [SFinite ν] [SFinite ρ]
    {q p Q : Space → Space → ℂ} {lam k : Space → Space → ℝ} {eta N V : ℝ}
    (hpos : 0 < eta * N) (y x : Space)
    (hs : weylShiftSymbol ρ Q y x ≠ 0 → eta * N ≤ k y x)
    (hlam : eta * N ≤ k y x → lam y x ≠ 0)
    (hq : weylShiftSymbol μ q y x = weylShiftSymbol ρ Q y x / (lam y x : ℂ))
    (hp : eta * N ≤ k y x → weylShiftSymbol ν p y x =
      (lam y x : ℂ) * ((V / (2 * k y x ^ 2) : ℝ) : ℂ)) :
    ‖weylPairShiftSymbol μ ν (fun w ξ ↦ q w.1 ξ * p w.2 ξ) y x‖ ≤
      (‖weylShiftSymbol ρ Q y x‖ * (|V| / 2)) * (eta * N)⁻¹ ^ 2 := by
  rw [low_weyl_pair_zero_order_symbol, hq]
  by_cases h : weylShiftSymbol ρ Q y x = 0
  · simp [h]
  rw [hp (hs h)]
  exact norm_high_cross_principal_potential_le hpos hs hlam

/-- The potential principal product paired between two bounded fields tends
to zero in the radian Fourier convention. Its shift envelope follows from
spatial jets of the slow test and relative jets of the magnitude on its
support. -/
theorem tendsto_integral_high_cross_radian_potential
    {τ : Measure ℝ} [SFinite τ] {K : Set Space} (hK : IsCompact K)
    {k : ℕ → ℝ → Space → Space → ℝ} {Q : ℕ → ℝ → Space → Space → ℂ}
    {V : ℕ → ℝ → ℝ} {N : ℕ → ℝ} {eta B D M U W : ℝ}
    (heta : 0 < eta) (hN : Tendsto N atTop atTop) (hN₀ : ∀ n, 0 < N n)
    (hB : 0 ≤ B) (hD : 1 ≤ D) (hM : 0 ≤ M) (hV : ∀ n t, |V n t| ≤ M)
    (hk : ∀ n t ξ, ContDiff ℝ ∞ (fun y ↦ k n t y ξ)) (hk₀ : ∀ n t y ξ, 0 < k n t y ξ)
    (hQ : ∀ n t ξ, ContDiff ℝ ∞ (fun y ↦ Q n t y ξ))
    (hs : ∀ n t ξ, tsupport (fun y ↦ Q n t y ξ) ⊆ K)
    (hhi : ∀ n t ξ y, y ∈ tsupport (fun x ↦ Q n t x ξ) → eta * N n ≤ k n t y ξ)
    (hkj : ∀ n t ξ i, 1 ≤ i → i ≤ 8 → ∀ y ∈ tsupport (fun x ↦ Q n t x ξ),
      ‖iteratedFDeriv ℝ i (fun x ↦ k n t x ξ) y‖ ≤ D * k n t y ξ)
    (hQj : ∀ n t ξ i, i ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ i (fun x ↦ Q n t x ξ) y‖ ≤ B)
    {u v : ℕ → ℝ × Space → ℂ} (hum : ∀ n, Measurable (u n))
    (hu : ∀ n, MemLp (u n) 2 (τ.prod volume)) (hv : ∀ n, MemLp (v n) 2 (τ.prod volume))
    (hU : ∀ n, lpNorm (u n) 2 (τ.prod volume) ≤ U)
    (hW : ∀ n, lpNorm (v n) 2 (τ.prod volume) ≤ W) :
    let b (n : ℕ) (p : ℝ × Space × Space) :=
      windowSpatialFourier (fun y ξ ↦ ((V n p.1 / (2 * k n p.1 y ξ ^ 2) : ℝ) : ℂ) *
        Q n p.1 y ξ) ((2 * Real.pi : ℝ)⁻¹ • p.2.1) p.2.2
    (∀ n, Measurable (b n)) →
    Tendsto (fun n ↦ ∫ p, timeWeylShiftIntegral radianShiftMeasure (b n) (u n) p *
      conj (v n p) ∂(τ.prod volume)) atTop (𝓝 0) := by
  intro b hbm
  have : SigmaFinite radianShiftMeasure :=
    (Homeomorph.smulOfNeZero (α := Space) (2 * Real.pi : ℝ)
      (by positivity : 2 * Real.pi ≠ 0)).toMeasurableEquiv.sigmaFinite_map
  obtain ⟨A, hA₀, hAi, hA₂, hAdom⟩ := exists_high_signed_potential_envelope_of_magnitude hK hD
  have henv := (integrable_radian_shift_envelope hAi hA₂).1
  apply tendsto_integral_high_cross_potential heta hN hu hum hU hv hW hbm
    (A := fun z ↦ (M * B) * A ((2 * Real.pi : ℝ)⁻¹ • z))
    (fun z ↦ mul_nonneg (mul_nonneg hM hB) (hA₀ _)) (henv.const_mul (M * B))
  exact fun n ↦ .of_forall fun t ↦ .of_forall fun z ξ ↦ by
    have h := hAdom (V := V n t) hB (mul_pos heta (hN₀ n)) (hk n t) (hk₀ n t)
      (hQ n t) (hs n t) (hhi n t) (hkj n t) (hQj n t) ((2 * Real.pi : ℝ)⁻¹ • z) ξ
    exact h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hV n t) hB) (hA₀ _))
      (sq_nonneg _))

/-- The time integral of an inverse-order Weyl pairing may be taken after
the frequency integral. -/
theorem tendsto_iterated_integral_high_cross_order_neg_one
    {τ : Measure ℝ} [SFinite τ] {ν : Measure Space} [SFinite ν]
    {q : ℕ → ℝ × Space × Space → ℂ} {A : ℕ → Space → ℝ}
    {u v : ℕ → ℝ × Space → ℂ} {C M : ℝ}
    (hu : free_of_bounded_frequencies (τ.prod volume) u)
    (hum : ∀ n, Measurable (u n)) (hv : ∀ n, MemLp (v n) 2 (τ.prod volume))
    (hM : ∀ n, lpNorm (v n) 2 (τ.prod volume) ≤ M)
    (hq : ∀ n, Measurable (q n))
    (hA : ∀ n, ∀ᵐ t ∂τ, ∀ᵐ z ∂ν, ∀ x,
      ‖q n (t, z, x)‖ ≤ A n z * japaneseBracket x ^ (-1 : ℝ))
    (hm : ∀ n, Integrable (fun z ↦ A n z * (2 * japaneseBracket z)) ν)
    (hC : 0 ≤ C) (hbound : ∀ n, (∫ z, A n z * (2 * japaneseBracket z) ∂ν) ≤ C) :
    Tendsto (fun n ↦ ∫ t, (∫ x : Space, weylFourierOp ν (fun z ξ ↦ q n (t, z, ξ))
      (fun y ↦ u n (t, y)) x * conj (v n (t, x))) ∂τ) atTop (𝓝 0) := by
  obtain ⟨hw, _⟩ := tendsto_timeWeylShiftIntegral_order_neg_one hu hum hq hA hm hC hbound
  apply (tendsto_integral_high_cross_order_neg_one hu hum hv hM hq hA hm hC hbound).congr
  intro n
  have hvc : MemLp (fun p ↦ conj (v n p)) 2 (τ.prod volume) :=
    (hv n).mono (Complex.continuous_conj.comp_aestronglyMeasurable (hv n).aestronglyMeasurable)
      (.of_forall fun _ ↦ (Complex.norm_conj _).le)
  exact integral_prod _ ((hw n).integrable_mul (q := 2) hvc)

private theorem integral_high_cross_source_adjoint
    {μ : Measure Space} [IsFiniteMeasure μ] {q : Space → Space → ℂ} {u F : Space → ℂ}
    {C D : ℝ} (hμ : μ.map (fun z : Space ↦ -z) = μ)
    (hq : Measurable (Function.uncurry q)) (hFm : Measurable F)
    (huc : Continuous u) (hus : HasCompactSupport u) (hC : 0 ≤ C)
    (hb : ∀ z x, ‖q z x‖ ≤ C * japaneseBracket x ^ (-1 : ℝ)) (hD : ∀ x, ‖F x‖ ≤ D) :
    conj (∫ x, weylFourierOp μ (fun z ξ ↦ conj (q (-z) ξ)) u x * conj (F x)) =
      ∫ x, weylFourierOp μ q F x * conj (u x) := by
  have hgrow (z x : Space) : ‖q z x‖ ≤ C * (1 + ‖z‖ + ‖x‖) ^ (0 : ℕ) := by
    rw [pow_zero, mul_one]
    exact (hb z x).trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket _) (by norm_num))
      hC).trans_eq (mul_one _))
  have hmass : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ (0 : ℕ)) μ := by
    simpa only [pow_zero] using integrable_const (μ := μ) (1 : ℝ)
  have he := weyl_fourier_op_adjoint (μ := μ) (q := q) (v := F) (w := u) (m := 0)
    hq hFm huc hus hC hgrow hD hmass
  rw [hμ] at he
  rw [← integral_conj, he]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by simp only [map_mul, Complex.conj_conj, mul_comm]

/-- A bounded forcing or lower matrix output in the input slot pairs to zero.
Taking the adjoint first puts the inverse-order test on the field that escapes
bounded frequencies. -/
theorem tendsto_integral_high_cross_source
    {τ : Measure ℝ} [SFinite τ] {μ : Measure Space} [IsFiniteMeasure μ]
    {q : ℕ → ℝ × Space × Space → ℂ} {u F : ℕ → ℝ × Space → ℂ} {C M : ℝ}
    (hμ : μ.map (fun z : Space ↦ -z) = μ)
    (hm : Integrable (fun z ↦ 2 * japaneseBracket z) μ)
    (hu : free_of_bounded_frequencies (τ.prod volume) u) (hum : ∀ n, Measurable (u n))
    (hus : ∀ n t, HasCompactSupport (fun x ↦ u n (t, x)))
    (huc : ∀ n t, Continuous (fun x ↦ u n (t, x)))
    (hFm : ∀ n, Measurable (F n)) (hF : ∀ n, MemLp (F n) 2 (τ.prod volume))
    (hFM : ∀ n, lpNorm (F n) 2 (τ.prod volume) ≤ M)
    (hFs : ∀ n t, ∃ D : ℝ, ∀ x, ‖F n (t, x)‖ ≤ D)
    (hq : ∀ n, Measurable (q n)) (hC : 0 ≤ C)
    (hb : ∀ n t z x, ‖q n (t, z, x)‖ ≤ C * japaneseBracket x ^ (-1 : ℝ)) :
    Tendsto (fun n ↦ ∫ t, (∫ x : Space, weylFourierOp μ (fun z ξ ↦ q n (t, z, ξ))
      (fun y ↦ F n (t, y)) x * conj (u n (t, x))) ∂τ) atTop (𝓝 0) := by
  let q' (n : ℕ) (p : ℝ × Space × Space) := conj (q n (p.1, -p.2.1, p.2.2))
  have hqm (n : ℕ) : Measurable (q' n) :=
    Complex.continuous_conj.measurable.comp ((hq n).comp (by fun_prop))
  have hm' : Integrable (fun z ↦ C * (2 * japaneseBracket z)) μ := hm.const_mul C
  have hb' (n : ℕ) : ∀ᵐ t ∂τ, ∀ᵐ z ∂μ, ∀ x,
      ‖q' n (t, z, x)‖ ≤ C * japaneseBracket x ^ (-1 : ℝ) :=
    .of_forall fun t ↦ .of_forall fun z x ↦ (Complex.norm_conj _).trans_le (hb n t (-z) x)
  have hmass : 0 ≤ ∫ z, C * (2 * japaneseBracket z) ∂μ :=
    integral_nonneg fun z ↦ mul_nonneg hC (mul_nonneg (by norm_num) (japaneseBracket_pos z).le)
  have hlim := tendsto_iterated_integral_high_cross_order_neg_one
    (τ := τ) (ν := μ) (q := q') (A := fun _ _ ↦ C) (u := u) (v := F)
    hu hum hF hFM hqm hb' (fun _ ↦ hm') hmass (fun _ ↦ le_rfl)
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using Complex.continuous_conj.tendsto (0 : ℂ)
  apply (hc.comp hlim).congr
  intro n
  change conj (∫ t, (∫ x : Space, weylFourierOp μ (fun z ξ ↦ q' n (t, z, ξ))
    (fun y ↦ u n (t, y)) x * conj (F n (t, x))) ∂τ) = _
  rw [← integral_conj]
  apply integral_congr_ae
  refine .of_forall fun t ↦ ?_
  obtain ⟨D, hFD⟩ := hFs n t
  have hqmt : Measurable (Function.uncurry (fun z ξ ↦ q n (t, z, ξ))) :=
    (hq n).comp (measurable_const.prodMk measurable_id)
  exact integral_high_cross_source_adjoint hμ hqmt ((hFm n).comp measurable_prodMk_left)
    (huc n t) (hus n t) hC (hb n t) hFD

/-- Both zeroth Weyl products in the free coordinates give the off-diagonal
slow test with coefficient twice the imaginary unit. All other entries
share the same inverse-square potential factor. -/
theorem high_cross_angle_matrix_principal {H lam V : ℝ} (hH : H ≠ 0) (hl : lam ≠ 0)
    (Q : ℂ) :
    let k := H * lam
    let A := H⁻¹ • riccatiAngleMatrix k (V / (2 * k))
    let T : Matrix (Fin 2) (Fin 2) ℂ := !![0, Q / (lam : ℂ); 0, 0]
    Aᴴ * T + T * A =
      (2 * Complex.I * Q) • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) +
      (Complex.I * Q * ((V / (2 * k ^ 2) : ℝ) : ℂ)) •
        (!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hH' : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH
  have hl' : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      riccatiAngleMatrix, Complex.real_smul, Complex.conj_I]
  all_goals
    try simp only [map_ofNat]
    field_simp [hH', hl']
  ring

/-- The leading drift commutator paired between the two coordinates vanishes.
Its envelope is linear in the absolute Fourier shifts because only one
midpoint derivative enters. -/
theorem tendsto_integral_high_cross_drift_poisson
    {μ ν : Measure Space} [SFinite μ] [SFinite ν] {τ : Measure ℝ} [SFinite τ]
    {q b : ℕ → ℝ → Space → Space → ℂ} {u v : ℕ → ℝ × Space → ℂ} {C M : ℝ}
    (hq : ∀ n t, WeylAmplitudeBounds (q n t) (-1))
    (hb : ∀ n t, WeylAmplitudeBounds (b n t) 1)
    (hC : 0 ≤ C)
    (h₁ : ∀ n t, (hq n t).C₁ * (hb n t).C₀ ≤ C)
    (h₀ : ∀ n t, (hq n t).C₀ * (hb n t).C₁ ≤ C)
    (hμ : Integrable (fun z : Space ↦ (2 * japaneseBracket z) ^ (2 : ℕ)) μ)
    (hν : Integrable (fun z : Space ↦ (2 * japaneseBracket z) ^ (2 : ℕ)) ν)
    (hm : ∀ n, Measurable (fun p : ℝ × (Space × Space) × Space ↦
      weylPairPoissonAmplitude (q n p.1) (b n p.1) p.2.1 p.2.2 / Complex.I))
    (hu : free_of_bounded_frequencies (τ.prod volume) u) (hum : ∀ n, Measurable (u n))
    (hub : ∀ n t, ∃ D : ℝ, ∀ x, ‖u n (t, x)‖ ≤ D)
    (hv : ∀ n, MemLp (v n) 2 (τ.prod volume))
    (hM : ∀ n, lpNorm (v n) 2 (τ.prod volume) ≤ M) :
    Tendsto (fun n ↦ ∫ p, weylPairIntegral μ ν
      (fun r y ↦ weylPairPoissonAmplitude (q n p.1) (b n p.1) r y / Complex.I)
      (fun x ↦ u n (p.1, x)) p.2 * conj (v n p) ∂(τ.prod volume)) atTop (𝓝 0) := by
  let A (p : Space × Space) := C * (2 * japaneseBracket p.1) * (2 * japaneseBracket p.2)
  have hm' : Continuous (fun z : Space ↦ 2 * japaneseBracket z) := by
    simpa only [Real.rpow_one] using (continuous_japaneseBracket_rpow (1 : ℝ)).const_mul 2
  have hA : Measurable A := (measurable_const.mul (hm'.measurable.comp measurable_fst)).mul
    (hm'.measurable.comp measurable_snd)
  have hA₀ (p : Space × Space) : 0 ≤ A p :=
    mul_nonneg (mul_nonneg hC (mul_nonneg (by norm_num) (japaneseBracket_pos _).le))
      (mul_nonneg (by norm_num) (japaneseBracket_pos _).le)
  have hdom (p : Space × Space) :
      A p * (2 * japaneseBracket (p.1 + p.2)) ≤
        C * ((2 * japaneseBracket p.1) ^ (2 : ℕ) * (2 * japaneseBracket p.2) ^ (2 : ℕ)) := by
    have hj := japaneseBracket_add_le_mul p.1 p.2
    calc
      _ ≤ A p * (2 * ((2 * japaneseBracket p.2) * japaneseBracket p.1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj (by norm_num)) (hA₀ p)
      _ = _ := by dsimp only [A]; ring
  have hi := (hμ.mul_prod hν).const_mul C
  have hAi : Integrable A (μ.prod ν) := by
    refine hi.mono' hA.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (hA₀ p)]
    have htwo : 1 ≤ 2 * japaneseBracket (p.1 + p.2) := by
      linarith only [one_le_japaneseBracket (p.1 + p.2)]
    exact (le_mul_of_one_le_right (hA₀ p) htwo).trans (hdom p)
  have hA₂ : Integrable (fun p : Space × Space ↦ A p * (2 * japaneseBracket (p.1 + p.2)))
      (μ.prod ν) := by
    apply hi.mono' (hA.mul (hm'.measurable.comp (measurable_fst.add measurable_snd))).aestronglyMeasurable
    refine .of_forall fun p ↦ ?_
    change ‖A p * (2 * japaneseBracket (p.1 + p.2))‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (hA₀ _) (mul_nonneg (by norm_num) (japaneseBracket_pos _).le))]
    exact hdom p
  apply tendsto_integral_high_cross_parametric_order_neg_one
    (s := fun p : Space × Space ↦ p.1 + p.2) (measurable_fst.add measurable_snd)
    hA hA₀ hAi hA₂ hm ?_ hu hum hub hv hM
  intro n t p x
  refine (norm_high_cross_poisson_amplitude_le (hq n t) (hb n t) p.1 p.2 x).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (japaneseBracket_pos _).le _)
  calc
    _ ≤ C * ‖p.2‖ + C * ‖p.1‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (h₁ n t) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (h₀ n t) (norm_nonneg _))
    _ ≤ C * (japaneseBracket p.2 + japaneseBracket p.1) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_left (norm_le_japaneseBracket _) hC)
        (mul_le_mul_of_nonneg_left (norm_le_japaneseBracket _) hC)
    _ ≤ A p := by
      have hz := one_le_japaneseBracket p.1
      have hw := one_le_japaneseBracket p.2
      have hzw : japaneseBracket p.2 + japaneseBracket p.1 ≤
          (2 * japaneseBracket p.1) * (2 * japaneseBracket p.2) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hw)]
      exact (mul_le_mul_of_nonneg_left hzw hC).trans_eq (mul_assoc _ _ _).symm

/-- Weyl reconstruction identifies the two-shift principal potential product
with the spatial Fourier density of the slow test times the inverse-square
coefficient. On the support of the test the extension of the potential is
equal to the actual inverse-square coefficient. -/
theorem high_cross_potential_product_symbol_eq
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q p Q : Space → Space → ℂ} {lam k : Space → Space → ℝ} {eta N V : ℝ}
    (hs : ∀ y x, Q y x ≠ 0 → eta * N ≤ k y x)
    (hlam : ∀ y x, eta * N ≤ k y x → lam y x ≠ 0)
    (hq : ∀ y x, weylShiftSymbol μ q y x = Q y x / (lam y x : ℂ))
    (hp : ∀ y x, eta * N ≤ k y x → weylShiftSymbol ν p y x =
      (lam y x : ℂ) * ((V / (2 * k y x ^ 2) : ℝ) : ℂ))
    (hk : ∀ x, ContDiff ℝ 8 (fun y ↦ k y x)) (hk₀ : ∀ y x, k y x ≠ 0)
    (hQ : ∀ x, ContDiff ℝ 8 (fun y ↦ Q y x))
    (hQs : ∀ x, HasCompactSupport (fun y ↦ Q y x)) (y x : Space) :
    weylPairShiftSymbol μ ν (fun w ξ ↦ q w.1 ξ * p w.2 ξ) y x =
      weylShiftSymbol radianShiftMeasure
        (fun z ξ ↦ windowSpatialFourier
          (fun v ξ ↦ ((V / (2 * k v ξ ^ 2) : ℝ) : ℂ) * Q v ξ)
          ((2 * Real.pi : ℝ)⁻¹ • z) ξ) y x := by
  let P (y x : Space) : ℂ := ((V / (2 * k y x ^ 2) : ℝ) : ℂ) * Q y x
  have hP : ContDiff ℝ 8 (fun y ↦ P y x) :=
    (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.div (contDiff_const.mul ((hk x).pow 2))
        (fun y ↦ mul_ne_zero (by norm_num) (pow_ne_zero _ (hk₀ y x))))).mul (hQ x)
  have hPs : HasCompactSupport (fun y ↦ P y x) := (hQs x).mul_left
  rw [show weylShiftSymbol radianShiftMeasure _ y x = P y x from
    (weylShiftSymbol_radian_window_fourier (g := P) y x hP hPs).2,
    low_weyl_pair_zero_order_symbol, hq]
  by_cases hz : Q y x = 0
  · simp [P, hz]
  rw [hp y x (hs y x hz), ← mul_assoc, (high_cross_principal_products (hs y x) (hlam y x)).1]
  exact mul_comm _ _

end NLW
