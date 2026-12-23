module

public import NLW.Scalar.HighRiccatiWeylEnvelope
public import NLW.Scalar.HighCrossSchwartzKernels
public import NLW.Scalar.PositiveWeakSliceTransfer
import NLW.Scalar.PositivePairingCore
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-! # Integrated Weyl currents on the separated high sheets -/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff Convolution Matrix Matrix.Norms.Elementwise NNReal Topology

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

/-- On the high support, the angle derivative of the glued test and both
zeroth generator products are a single Riccati defect. -/
theorem high_separated_fast_products_eq (other : Bool) (a : ℝ) (V : ℂ → ℂ)
    {H N θ k Q : ℝ} (hN : 0 < N) (hk : 10 * N < k) :
    let T := fun s ↦ highRiccatiTest other a V N s k Q
    let A := H⁻¹ • riccatiAngleMatrix k ((V θ).re / (2 * k))
    H⁻¹ • deriv T θ + Aᴴ * T θ + T θ * A =
      highRiccatiFastDefect other a V H θ k Q := by
  intro T A
  let M := fun s ↦ riccatiSignMetric other
    (wienerEval (riccatiSolution a (stripFourierCoeff V) k) s)
  have hT : T = fun s ↦ (Q : ℂ) • M s := by
    funext s
    change highRiccatiTest other a V N s k Q = (Q : ℂ) • M s
    rw [high_riccati_test_eq_on_high_support other a V N s k Q hN hk]
    ext i j
    simp [M, Matrix.smul_apply, Complex.real_smul]
  have hD : deriv (fun s ↦ (Q : ℂ) • M s) θ = (Q : ℂ) • deriv M θ := by
    exact deriv_fun_const_smul_field (Q : ℂ) M
  rw [hT, hD, smul_comm (H⁻¹ : ℝ) (Q : ℂ)]
  have hf := high_quadratic_frozen_products_eq other a V k θ H (Q : ℂ)
  change _ = Q • (H⁻¹ • riccatiFrozenMetricError other a V k θ)
  rw [← show (Q : ℂ) • (H⁻¹ • riccatiFrozenMetricError other a V k θ) =
      Q • (H⁻¹ • riccatiFrozenMetricError other a V k θ) by
        ext i j
        simp [Matrix.smul_apply, Complex.real_smul]]
  exact hf

/-- Integration of the real matrix current for a differentiable regularization.
The three midpoint kernels are the test derivative and the two field
derivatives. A test with zero endpoint values has zero integrated rate. -/
theorem integral_high_separated_regularized_product_rule
    {μ : Measure Space} {q qt : ℝ → Space → Space → Mat}
    {u ut : ℝ → Fin 2 → Space → ℂ} {a b : ℝ}
    (hq : ∀ i j z ξ t, HasDerivAt (fun r ↦ q r z ξ i j) (qt t z ξ i j) t)
    (hu : ∀ j ξ t, HasDerivAt (fun r ↦ u r j ξ) (ut t j ξ) t)
    (hm : ∀ i j t, AEStronglyMeasurable
      (highQuadraticKernel (q t) (u t) (u t) i j) (μ.prod volume))
    (hi : ∀ i j t, Integrable (highQuadraticKernel (q t) (u t) (u t) i j) (μ.prod volume))
    (hi₁ : ∀ i j t, Integrable (highQuadraticKernel (qt t) (u t) (u t) i j) (μ.prod volume))
    (hi₂ : ∀ i j t, Integrable (highQuadraticKernel (q t) (ut t) (u t) i j) (μ.prod volume))
    (hi₃ : ∀ i j t, Integrable (highQuadraticKernel (q t) (u t) (ut t) i j) (μ.prod volume))
    (hdom : ∀ t ∈ uIcc a b, ∃ s ∈ 𝓝 t, ∃ B : Fin 2 → Fin 2 → Space × Space → ℝ,
      (∀ i j, Integrable (B i j) (μ.prod volume)) ∧
      (∀ i j, ∀ᵐ p ∂(μ.prod volume), ∀ r ∈ s,
        ‖highQuadraticKernel (qt r) (u r) (u r) i j p +
          highQuadraticKernel (q r) (ut r) (u r) i j p +
          highQuadraticKernel (q r) (u r) (ut r) i j p‖ ≤ B i j p))
    (hD : IntervalIntegrable (fun t ↦ (highQuadraticPairing μ (qt t) (u t) (u t) +
      highQuadraticPairing μ (q t) (ut t) (u t) +
      highQuadraticPairing μ (q t) (u t) (ut t)).re) volume a b)
    (ha : q a = 0) (hb : q b = 0) :
    (∫ t in a..b, (highQuadraticPairing μ (qt t) (u t) (u t) +
      highQuadraticPairing μ (q t) (ut t) (u t) +
      highQuadraticPairing μ (q t) (u t) (ut t)).re) = 0 := by
  refine integral_high_quadratic_derivative_eq_zero (μ := μ) (u := u) (fun t ht ↦ ?_) hD ha hb
  obtain ⟨s, hs, B, hBi, hB⟩ := hdom t ht
  exact hasDerivAt_high_quadratic_pairing hs
    (fun i j z ξ r _ ↦ hq i j z ξ r) (fun j ξ r _ ↦ hu j ξ r)
    (fun i ξ r _ ↦ hu i ξ r) (fun i j ↦ Eventually.of_forall (hm i j))
    (fun i j ↦ hi i j t) (fun i j ↦ hi₁ i j t) (fun i j ↦ hi₂ i j t)
    (fun i j ↦ hi₃ i j t) hBi hB

/-- At either sign, the projected lower term consists of the selected diagonal
rate and the same symmetric off-diagonal test. The latter retains its full
factor of the slow test. -/
theorem high_separated_lower_symbol (other : Bool) (r c Q : ℝ) :
    let L : Mat := !![((r - 2 * c) / 2 : ℝ), ((r + 2 * c) / 2 : ℝ);
      ((r + 2 * c) / 2 : ℝ), ((r - 2 * c) / 2 : ℝ)]
    let P := highRiccatiTestAtInfinity other Q
    Lᴴ * P + P * L =
      highRiccatiTestAtInfinity other ((r - 2 * c) * Q) +
        (((((r + 2 * c) / 2) * Q : ℝ) : ℂ) • (!![0, 1; 1, 0] : Mat)) := by
  intro L P
  have hL := high_quadratic_lower_products other r c
  change Lᴴ * riccatiSignMetric other 0 + riccatiSignMetric other 0 * L = _ at hL
  change Lᴴ * (Q • riccatiSignMetric other 0) + (Q • riccatiSignMetric other 0) * L = _
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hL, smul_add]
  ext i j
  simp only [highRiccatiTestAtInfinity, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
    Complex.ofReal_mul, smul_eq_mul]
  ring

private theorem high_separated_pair_norm_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, f x * conj (g x) ∂μ‖ ≤ lpNorm f 2 μ * lpNorm g 2 μ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, Complex.norm_conj]
  have h₂ : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (h₂.symm ▸ hf)
    (h₂.symm ▸ hg)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable, lpNorm_eq_integral_norm_rpow_toReal (by norm_num)
    ENNReal.ofNat_ne_top hg.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat, one_div] using h

/-- The integral of each entry of the combined fast term tends to zero
against any two uniformly bounded square-integrable Fourier fields.
The same constant in the spatial amplitude estimate applies to both signs
and all covectors on the test support. -/
theorem tendsto_integral_high_separated_fast_entry
    {K : Set Space} (hK : IsCompact K) {a : ℝ} {V : ℂ → ℂ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ ↦ V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (hreal : ∀ θ : ℝ, (V θ).im = 0) {B D M : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    {q g : ℕ → ℝ → Space → Space → ℝ} {q₀ g₀ : ℕ → ℝ → Space → ℝ}
    {N h : ℕ → ℝ} {H θ : ℕ → ℝ → ℝ}
    (hN : ∀ n, max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))) < 10 * N n)
    (hH : ∀ n t, 0 < H n t ∧ H n t ≤ 1 ∧ H n t ≤ h n)
    (hh : Tendsto h atTop (𝓝 0))
    (hlog : ∀ n t, 9 * Real.log (1 / H n t) ≤ a * (10 * N n))
    (hq : ∀ n t ξ, ContDiff ℝ ∞ (fun y ↦ q n t y ξ))
    (hg : ∀ n t ξ, ContDiff ℝ ∞ (fun y ↦ g n t y ξ))
    (hext : ∀ n t ξ y, y ∉ K → q n t y ξ = q₀ n t ξ ∧ g n t y ξ = g₀ n t ξ)
    (hs : ∀ n t ξ y, y ∈ tsupport (fun x ↦ q n t x ξ) → 10 * N n < Real.exp (g n t y ξ))
    (hqB : ∀ n t ξ y, y ∈ tsupport (fun x ↦ q n t x ξ) → ∀ m ≤ 12,
      ‖iteratedFDeriv ℝ m (fun x ↦ q n t x ξ) y‖ ≤ B)
    (hgD : ∀ n t ξ y, y ∈ tsupport (fun x ↦ q n t x ξ) → ∀ m, 1 ≤ m → m ≤ 12 →
      ‖iteratedFDeriv ℝ m (fun x ↦ g n t x ξ) y‖ ≤ D ^ m)
    (other : Bool) (i j : Fin 2)
    {τ : Measure ℝ} [SFinite τ] {u v : ℕ → ℝ × Space → ℂ}
    (hum : ∀ n, Measurable (u n)) (hu : ∀ n, MemLp (u n) 2 (τ.prod volume))
    (hv : ∀ n, MemLp (v n) 2 (τ.prod volume))
    (huB : ∀ n, lpNorm (u n) 2 (τ.prod volume) ≤ M)
    (hvB : ∀ n, lpNorm (v n) 2 (τ.prod volume) ≤ M) :
    let A (n : ℕ) (p : ℝ × Space × Space) := highRiccatiShiftAmplitude
      (fun y ξ ↦ highRiccatiFastDefect other a V (H n p.1) (θ n p.1)
        (Real.exp (g n p.1 y ξ)) (q n p.1 y ξ))
      (fun ξ ↦ highRiccatiFastDefect other a V (H n p.1) (θ n p.1)
        (Real.exp (g₀ n p.1 ξ)) (q₀ n p.1 ξ)) i j p.2.1 p.2.2
    (∀ n, Measurable (A n)) →
    Tendsto (fun n ↦ ∫ x, timeWeylShiftIntegral highSignedShiftMeasure (A n) (u n) x *
      conj (v n x) ∂(τ.prod volume)) atTop (𝓝 0) := by
  intro A hAm
  obtain ⟨C, hC, hfast⟩ := exists_high_riccati_fast_amplitude_bound hK ha hV hper hreal hB hD
  let m := highSignedShiftMeasure.real univ
  have hm : 0 ≤ m := measureReal_nonneg
  have hM : 0 ≤ M := lpNorm_nonneg.trans (huB 0)
  let ε (n : ℕ) := C * h n ^ (7 / 2 : ℝ)
  have hε (n : ℕ) : 0 ≤ ε n :=
    mul_nonneg hC (Real.rpow_nonneg ((hH n 0).1.le.trans (hH n 0).2.2) _)
  have hA n t z ξ : ‖A n (t, z, ξ)‖ ≤ ε n := by
    refine (hfast (q n t) (g n t) (q₀ n t) (g₀ n t) (N n) (H n t) (θ n t) other
      (hN n) (hH n t).1 (hH n t).2.1 (hlog n t) (hq n t) (hg n t)
      (hext n t) (hs n t) (hqB n t) (hgD n t) i j z ξ).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hH n t).1.le (hH n t).2.2 (by norm_num)) hC
  have hW n : MemLp (timeWeylShiftIntegral highSignedShiftMeasure (A n) (u n)) 2
        (τ.prod volume) ∧
      lpNorm (timeWeylShiftIntegral highSignedShiftMeasure (A n) (u n)) 2 (τ.prod volume) ≤
        (m * ε n) * lpNorm (u n) 2 (τ.prod volume) := by
    have hw := memLp_timeWeylShiftIntegral (ν := highSignedShiftMeasure) (τ := τ)
      (A := fun _ ↦ ε n) 0 0 (hAm n) (hum n) (C := m * ε n)
      (.of_forall fun t ↦ .of_forall fun z ξ ↦ by
        simpa only [Real.rpow_zero, mul_one] using hA n t z ξ)
      (by simpa only [sub_self, abs_zero, add_zero, Real.rpow_zero, mul_one] using
        (integrable_const (ε n) : Integrable (fun _ ↦ ε n) highSignedShiftMeasure))
      (mul_nonneg hm (hε n)) (by simp [m, integral_const])
      (by simpa only [spatialFourierWeight_zero] using hu n)
    simpa only [sub_self, spatialFourierWeight_zero] using hw
  refine squeeze_zero_norm (a := fun n ↦ (m * ε n) * M * M) (fun n ↦ ?_) ?_
  · exact (high_separated_pair_norm_le (hW n).1 (hv n)).trans
      (mul_le_mul ((hW n).2.trans (mul_le_mul_of_nonneg_left (huB n) (mul_nonneg hm (hε n))))
        (hvB n) lpNorm_nonneg (mul_nonneg (mul_nonneg hm (hε n)) hM))
  · have hz : Tendsto (fun n ↦ h n ^ (7 / 2 : ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuousAt_rpow_const 0 (7 / 2)
        (Or.inr (by norm_num))).tendsto.comp hh
    simpa only [mul_zero, zero_mul] using
      ((tendsto_const_nhds.mul (tendsto_const_nhds.mul hz)).mul_const M).mul_const M

/-- The high metric support gap makes the actual matrix-test forcing pairing
vanish entrywise. The localization is on the forcing before it is paired
with the full Weyl test. -/
theorem tendsto_integral_high_separated_forcing_entry
    {a b D M : ℝ} {V : ℂ → ℂ} (other : Bool) (i j : Fin 2)
    {lam Q : ℕ → ℝ → Space → Space → ℝ} {lam₀ Q₀ : ℕ → ℝ → Space → ℝ}
    {N h : ℕ → ℝ} {H θ : ℕ → ℝ → ℝ}
    (hD : 0 < D) (h₀ : ∀ n, 0 ≤ h n) (hh : Tendsto h atTop (𝓝 0))
    (hH : ∀ n t, 0 ≤ H n t ∧ H n t ≤ h n) (hHm : ∀ n, Measurable (H n))
    (hN : ∀ n, D * (b + 2) ≤ 10 * N n)
    (hlam : ∀ n t y ξ, lam n t y ξ ≤ D * japaneseBracket ξ)
    (hlam₀ : ∀ n t ξ, lam₀ n t ξ ≤ D * japaneseBracket ξ)
    (hs : ∀ n t y ξ, Q n t y ξ ≠ 0 → 10 * N n < H n t * lam n t y ξ)
    (hs₀ : ∀ n t ξ, Q₀ n t ξ ≠ 0 → 10 * N n < H n t * lam₀ n t ξ)
    {τ : Measure ℝ} [SFinite τ] {u F : ℕ → ℝ × Space → ℂ}
    (hum : ∀ n, Measurable (u n)) (hu : ∀ n, MemLp (u n) 2 (τ.prod volume))
    (hF : ∀ n, MemLp (F n) 2 (τ.prod volume))
    (huM : ∀ n, lpNorm (u n) 2 (τ.prod volume) ≤ M)
    (hFM : ∀ n, lpNorm (F n) 2 (τ.prod volume) ≤ M)
    {A : Space → ℝ} (hA₀ : ∀ z, 0 ≤ A z) (hAm : Measurable A)
    (hi₀ : Integrable A highSignedShiftMeasure)
    (hi₁ : Integrable (fun z ↦ A z * ‖z‖) highSignedShiftMeasure)
    (hloc : Tendsto (fun n ↦ lpNorm
      (fun x ↦ (highRiccatiForcingCutoff b (H n) x : ℂ) * F n x) 2 (τ.prod volume))
      atTop (𝓝 0)) :
    let T (n : ℕ) (p : ℝ × Space × Space) := highRiccatiTestAmplitude other a V
      (H n p.1) (N n) (θ n p.1) (lam n p.1) (Q n p.1) (lam₀ n p.1) (Q₀ n p.1)
      i j p.2.1 p.2.2
    (∀ n, Measurable (T n)) → (∀ n t z ξ, ‖T n (t, z, ξ)‖ ≤ A z) →
    Tendsto (fun n ↦ ∫ x, F n x *
      conj (timeWeylShiftIntegral highSignedShiftMeasure (T n) (u n) x)
      ∂(τ.prod volume)) atTop (𝓝 0) := by
  intro T hTm hTb
  apply tendsto_integral_high_riccati_forcing h₀ hh hH _ hHm hTm hum hu hF huM hFM
    hA₀ hTb hAm hi₀ hi₁ hloc
  intro n t z ξ hz
  exact high_riccati_test_shift_support other (lam n t) (lam₀ n t) (Q n t) (Q₀ n t)
    hD (hH n t).1 (hN n) (hlam n t) (hlam₀ n t) (hs n t) (hs₀ n t) i j z ξ hz

/-- Time convolution of a weak evolution differentiates to convolution of
its weak rate. This applies to the fixed spatial Fourier truncation before
the cutoff is sent to infinity. -/
theorem hasDerivAt_high_separated_time_mollification
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ρ : ℝ → ℝ} {u v : ℝ → E}
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hu : LocallyIntegrable u volume)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ s, deriv φ s • u s) = -(∫ s, φ s • v s)) (t : ℝ) :
    HasDerivAt (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)
      ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) t) t := by
  obtain ⟨r, hr⟩ := hρc.isBounded.subset_closedBall (0 : ℝ)
  have hs : tsupport ρ ⊆ Icc (-r) r := by
    simpa only [Real.closedBall_eq_Icc, zero_sub, zero_add] using hr
  have hd := hasDerivAt_time_convolution_of_weak_deriv hu hρ hs
    (sub_one_lt (t - r)) (lt_add_one (t + r)) (fun φ hφ hφc _ ↦ hweak φ hφ hφc)
  have he : (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) =
      (fun x ↦ ∫ s, ρ (x - s) • u s) := funext fun _ ↦ convolution_lsmul_swap
  rw [he, convolution_lsmul_swap]
  exact hd

/-- A compactly timed bounded operator test of a mollified field has zero
integral of the full real product rule. The two field derivatives both
pair with the original test. -/
theorem integral_high_separated_mollified_operator_rate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {ρ : ℝ → ℝ} {u v : ℝ → E} {T T' : ℝ → E →L[ℝ] E} {a b : ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ s, deriv φ s • u s) = -(∫ s, φ s • v s))
    (hT : ContDiff ℝ 1 T) (hT' : T' = deriv T)
    (ha : T a = 0) (hb : T b = 0) :
    let U := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
    let W := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v
    let R (t : ℝ) := (inner ℂ (U t) (T' t (U t)) +
      inner ℂ (U t) (T t (W t)) + inner ℂ (W t) (T t (U t))).re
    (∫ t in a..b, R t) = 0 := by
  intro U W R
  have hUc : Continuous U :=
    hρc.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ.continuous hu
  have hWc : Continuous W :=
    hρc.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ.continuous hv
  have hTc : Continuous T' := hT'.symm ▸ hT.continuous_deriv le_rfl
  have hc : Continuous R := Complex.continuous_re.comp
    (((hUc.inner (hTc.clm_apply hUc)).add (hUc.inner (hT.continuous.clm_apply hWc))).add
      (hWc.inner (hT.continuous.clm_apply hUc)))
  have hd (t : ℝ) (_ : t ∈ uIcc a b) :
      HasDerivAt (fun s ↦ (inner ℂ (U s) (T s (U s))).re) (R t) t := by
    have hU : HasDerivAt U (W t) t :=
      hasDerivAt_high_separated_time_mollification hρ hρc hu hweak t
    have hTd : HasDerivAt T (T' t) t := hT'.symm ▸ (hT.differentiable one_ne_zero t).hasDerivAt
    have hTU := hTd.clm_apply hU
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hU.inner ℂ hTU)
    change HasDerivAt (fun s ↦ (inner ℂ (U s) (T s (U s))).re)
      (inner ℂ (U t) (T' t (U t) + T t (W t)) + inner ℂ (W t) (T t (U t))).re t at h
    simpa only [R, inner_add_right] using h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _), ha, hb]
  simp

/-- The slow correction has an inverse-square bound for base and time
derivatives, with an extra inverse fiber scale for a covector derivative.
This bound requires only a lower cutoff for the actual high frequency. -/
theorem exists_high_separated_metric_first_derivative_bound
    {a : ℝ} {V : ℂ → ℂ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ ↦ V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C ≥ (0 : ℝ), ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {q g : TorusRayPhase E → ℝ} {z : TorusRayPhase E} {N θ R : ℝ} (other : Bool),
      0 < R →
      ContDiffAt ℝ ∞ q (torusRayFiberScale R z) →
      ContDiffAt ℝ ∞ g (torusRayFiberScale R z) →
      max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))) < 10 * N →
      10 * N < Real.exp (g (torusRayFiberScale R z)) →
      |q (torusRayFiberScale R z)| ≤ B →
      ‖fderiv ℝ (q ∘ torusRayFiberScale R) z‖ ≤ B →
      ‖fderiv ℝ (g ∘ torusRayFiberScale R) z‖ ≤ D →
      let F := fun y ↦ highRiccatiTest other a V N θ (Real.exp (g y)) (q y) -
        highRiccatiTestAtInfinity other (q y)
      ∀ (w : TorusRayPhase E) (fiber : Bool),
        (if fiber then w.1 = 0 ∧ w.2.1 = 0 else w.2.2 = 0) →
        ‖fderiv ℝ F (torusRayFiberScale R z) w‖ ≤
          (if fiber then R⁻¹ else 1) * ((C / (Real.exp (g (torusRayFiberScale R z))) ^ 2) * ‖w‖) := by
  obtain ⟨C, hC, hj⟩ := exists_high_riccati_correction_mixed_jet_bound ha hV hper 1 hB hD
  refine ⟨4 * C, mul_nonneg (by norm_num) hC, ?_⟩
  intro E _ _ q g z N θ R other hR hq hg hN hk hq₀ hq₁ hg₁ F w fiber hw
  have hqu (n : ℕ) (hn : n ≤ 1) :
      ‖iteratedFDeriv ℝ n (q ∘ torusRayFiberScale R) z‖ ≤ B := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · simpa only [norm_iteratedFDeriv_zero, Function.comp_apply, Real.norm_eq_abs] using hq₀
    · simpa only [norm_iteratedFDeriv_one] using hq₁
  have hgu (n : ℕ) (h₁ : 1 ≤ n) (h₂ : n ≤ 1) :
      ‖iteratedFDeriv ℝ n (g ∘ torusRayFiberScale R) z‖ ≤ D ^ n := by
    have hn : n = 1 := h₂.antisymm h₁
    subst n
    simpa only [norm_iteratedFDeriv_one, pow_one] using hg₁
  let x := torusRayFiberScale R z
  let k := Real.exp (g x)
  let N' := (10 * N + k) / 20
  have hN₀ : 0 < N := by
    have h₁ := (le_max_left (1 : ℝ) _).trans_lt hN
    linarith
  have hkN : 10 * N < k := hk
  have hNN' : N < N' := by dsimp only [N']; linarith only [hkN]
  have hN'₀ : 0 < N' := hN₀.trans hNN'
  have hN' : max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))) < 10 * N' :=
    hN.trans (mul_lt_mul_of_pos_left hNN' (by norm_num))
  have hk' : 10 * N' < k := by dsimp only [N']; linarith only [hkN]
  let F' := fun y ↦ highRiccatiTest other a V N' θ (Real.exp (g y)) (q y) -
    highRiccatiTestAtInfinity other (q y)
  have hnear := (Real.continuous_exp.continuousAt.comp hg.continuousAt).preimage_mem_nhds
    (Ioi_mem_nhds hk')
  have he : F =ᶠ[𝓝 x] F' := by
    filter_upwards [hnear] with y hy
    change 10 * N' < Real.exp (g y) at hy
    have hy₀ := (mul_lt_mul_of_pos_left hNN' (by norm_num : (0 : ℝ) < 10)).trans hy
    dsimp only [F, F']
    rw [high_riccati_test_eq_on_high_support other a V N θ _ _ hN₀ hy₀,
      high_riccati_test_eq_on_high_support other a V N' θ _ _ hN'₀ hy]
  have h := hj (θ := θ) other hR hq hg hN' hk' hqu hgu (fun _ ↦ w) (fun _ ↦ fiber) (fun _ ↦ hw)
  simp only [iteratedFDeriv_one_apply, Fin.prod_univ_one] at h
  change ‖fderiv ℝ F x w‖ ≤ _
  rw [he.fderiv_eq]
  refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) ?_)
  · have hhalf : k / 2 ≤ 10 * N' := by dsimp only [N']; linarith
    calc
      C / (10 * N') ^ 2 ≤ C / (k / 2) ^ 2 :=
        div_le_div_of_nonneg_left hC (pow_pos (half_pos (Real.exp_pos _)) 2)
          (pow_le_pow_left₀ (half_pos (Real.exp_pos _)).le hhalf 2)
      _ = (4 * C) / k ^ 2 := by
        have hk₀ : k ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hk₀]
        ring
  · cases fiber
    · exact zero_le_one
    · exact inv_nonneg.mpr hR.le

/-- The two nonfree first Weyl terms retain the inverse-square scale of
the metric and generator corrections, uniformly in their midpoint. -/
theorem norm_high_separated_nonfree_first_correction_le
    {q f q₀ f₀ e d : Space → Space → ℂ}
    (hq : ∀ z, q z = q₀ z + e z) (hf : ∀ w, f w = f₀ w + d w)
    (hq₀ : WeylAmplitudeBounds q₀ 0) (hf₀ : WeylAmplitudeBounds f₀ 1)
    (he : WeylAmplitudeBounds e 0) (hd : WeylAmplitudeBounds d 1)
    (hfB : WeylAmplitudeBounds f 1) {B C k : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hQ : hq₀.C₀ ≤ B ∧ hq₀.C₁ ≤ B) (hF : hfB.C₀ ≤ B ∧ hfB.C₁ ≤ B)
    (hE : he.C₀ ≤ C / k ^ 2 ∧ he.C₁ ≤ C / k ^ 2)
    (hD : hd.C₀ ≤ C / k ^ 2 ∧ hd.C₁ ≤ C / k ^ 2) (ξ z w : Space) :
    ‖weylShiftCorrection (q z) (f w) ξ z w -
        weylShiftCorrection (q₀ z) (f₀ w) ξ z w‖ ≤
      (B * C / k ^ 2) * (‖z‖ + ‖w‖) := by
  let ε := C / k ^ 2
  have hε : 0 ≤ ε := div_nonneg hC (sq_nonneg k)
  have hnonneg {x m : ℝ} (hx : 0 ≤ x) (h : x ≤ m * japaneseBracket (0 : Space) ^ (0 : ℝ)) :
      0 ≤ m := hx.trans (by simpa only [Real.rpow_zero, mul_one] using h)
  have hq₀' : 0 ≤ hq₀.C₀ := hnonneg (norm_nonneg _) (hq₀.norm_le 0 0)
  have hd₁ : 0 ≤ hd.C₁ := by
    have h := (norm_nonneg _).trans (hd.norm_fderiv_le 0 0)
    simpa only [sub_self, Real.rpow_zero, mul_one] using h
  have hf₀' : 0 ≤ hfB.C₀ := by
    have h := (norm_nonneg _).trans (hfB.norm_le 0 0)
    exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos (japaneseBracket_pos _) _)
  have hf₁' : 0 ≤ hfB.C₁ := by
    have h := (norm_nonneg _).trans (hfB.norm_fderiv_le 0 0)
    simpa only [sub_self, Real.rpow_zero, mul_one] using h
  have hq₁' : 0 ≤ hq₀.C₁ := by
    have h := (norm_nonneg _).trans (hq₀.norm_fderiv_le 0 0)
    exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos (japaneseBracket_pos _) _)
  have bound := norm_high_quadratic_first_correction_sub_free_le hq hf hq₀ hf₀ he hd hfB ξ z w
  have h₁ := mul_le_mul hE.2 hF.1 hf₀' hε
  have h₂ := mul_le_mul hE.1 hF.2 hf₁' hε
  have h₃ := (mul_comm hq₀.C₁ hd.C₀).trans_le (mul_le_mul hD.1 hQ.2 hq₁' hε)
  have h₄ := mul_le_mul hQ.1 hD.2 hd₁ hB
  refine bound.trans ((add_le_add
    (div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_right h₁ (norm_nonneg w))
      (mul_le_mul_of_nonneg_right h₂ (norm_nonneg z))) (by norm_num))
    (div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_right h₃ (norm_nonneg w))
      (mul_le_mul_of_nonneg_right h₄ (norm_nonneg z))) (by norm_num))).trans_eq ?_)
  ring

/-- Projection onto one free coordinate reduces the matrix current to
the scalar Weyl pairing on that same coordinate. -/
theorem high_separated_projected_pairing (μ : Measure Space)
    (other : Bool) (L : Space → Space → ℂ) (u : Fin 2 → Space → ℂ) :
    let v := u (if other then 1 else 0)
    highQuadraticPairing μ (fun z ξ ↦ L z ξ • riccatiSignMetric other 0) u u =
      highCrossWeylPairing μ L v v := by
  cases other <;>
    simp [highQuadraticPairing, highQuadraticKernel, highCrossWeylPairing, highCrossWeylKernel,
      Fin.sum_univ_two, Matrix.smul_apply, riccatiSignMetric, riccatiOtherMetric,
      riccatiMetric, riccatiCurrent]

/-- The off-diagonal lower test contributes exactly the two mixed Weyl
pairings with the same scalar amplitude. -/
theorem high_separated_off_diagonal_pairing (μ : Measure Space)
    (L : Space → Space → ℂ) (u : Fin 2 → Space → ℂ) :
    highQuadraticPairing μ (fun z ξ ↦ L z ξ • (!![0, 1; 1, 0] : Mat)) u u =
      highCrossWeylPairing μ L (u 1) (u 0) +
        highCrossWeylPairing μ L (u 0) (u 1) := by
  simp [highQuadraticPairing, highQuadraticKernel, highCrossWeylPairing, highCrossWeylKernel,
    Fin.sum_univ_two, Matrix.smul_apply]

/-- The selected free generator commutator gives the signed principal
Poisson amplitude and an inverse-order error on that same coordinate.
The sign is positive for the plus generator and negative for the minus
generator. -/
theorem high_separated_free_commutator
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q f : Space → Space → ℂ} {u : Fin 2 → Space → ℂ}
    (other : Bool)
    (hq : WeylAmplitudeBounds q 0) (hf : WeylAmplitudeBounds f 1)
    (hμ : Integrable (weylPairMoment (-1) (-1)) μ)
    (hν : Integrable (weylPairMoment (-1) (-1)) ν)
    (hu : ∀ i, Continuous (u i)) (hus : ∀ i, HasCompactSupport (u i)) :
    let v := u (if other then 1 else 0)
    let sign : ℝ := if other then 1 else -1
    let S (x : Space) := (sign : ℂ) * Complex.I *
      (weylFourierOp μ q (weylFourierOp ν f v) x -
        weylFourierOp ν f (weylFourierOp μ q v) x)
    let P (x : Space) := (sign : ℂ) * weylPairIntegral μ ν (weylPairPoissonAmplitude q f) v x
    MemLp (S - P) 2 volume ∧
      lpNorm (S - P) 2 volume ≤
        (2 * (((hq.C₂ * hf.C₀ + hq.C₀ * hf.C₂) / 8 + hq.C₁ * hf.C₁ / 4) *
          ((∫ z, weylPairMoment (-1) (-1) z ∂μ) *
            (∫ z, weylPairMoment (-1) (-1) z ∂ν)))) *
          lpNorm (fun x ↦ japaneseBracket x ^ (-1 : ℝ) • v x) 2 volume := by
  intro v sign S P
  obtain ⟨he, hmem, hbound⟩ := high_quadratic_free_commutator hq hf hμ hν
    (hu (if other then 1 else 0)) (hus (if other then 1 else 0)) sign
  let R := weylCommutatorRemainder μ ν q f v
  have h : S - P = ((sign : ℂ) * Complex.I) • R := by
    funext x
    change S x - P x = ((sign : ℂ) * Complex.I) * R x
    have hx : S x = P x + ((sign : ℂ) * Complex.I) * R x := he x
    rw [hx]
    ring
  have hsign : ‖(sign : ℂ) * Complex.I‖ = 1 := by
    cases other <;> simp [sign]
  rw [h]
  refine ⟨hmem.const_smul _, ?_⟩
  rw [lpNorm_const_smul]
  change ‖(sign : ℂ) * Complex.I‖ * lpNorm R 2 volume ≤ _
  rw [hsign, one_mul]
  exact hbound

/-- The radial part of the signed transport test has a uniform bound all the
way to reciprocal magnitude zero. The endpoint value follows from the
vanishing normal coefficient. -/
theorem high_separated_reciprocal_radial_bound {Q : ℝ → ℝ} {r rate M B : ℝ}
    (hr : r ∈ Icc 0 (1 / 10 : ℝ)) (hM : |rate| ≤ M) (hB : |deriv Q r| ≤ B) :
    |rate * (-r * deriv Q r)| ≤ M * B / 10 := by
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hr.1]
  have hM₀ := (abs_nonneg rate).trans hM
  calc
    _ ≤ M * ((1 / 10 : ℝ) * B) :=
      mul_le_mul hM (mul_le_mul hr.2 hB (abs_nonneg _) (by norm_num))
        (mul_nonneg hr.1 (abs_nonneg _)) hM₀
    _ = _ := by ring

/-- Reflection of the shift and translation of the output covector exchange
the two entries of a real scalar cross test. -/
theorem high_separated_cross_pairing_conj {μ : Measure Space} [SFinite μ]
    {L : Space → Space → ℂ} (hμ : μ.map (fun z : Space ↦ -z) = μ)
    (hL : ∀ z ξ, conj (L (-z) ξ) = L z ξ) (u v : Space → ℂ) :
    conj (highCrossWeylPairing μ L u v) = highCrossWeylPairing μ L v u := by
  let e := ((MeasurableEquiv.neg Space).prodCongr (MeasurableEquiv.refl Space)).trans
    (MeasurableEquiv.shearAddRight Space)
  have hneg : MeasurePreserving (fun z : Space ↦ -z) μ μ := ⟨measurable_neg, hμ⟩
  have he : MeasurePreserving e (μ.prod (volume : Measure Space)) (μ.prod volume) :=
    (measurePreserving_prod_add μ volume).comp (hneg.prod (MeasurePreserving.id volume))
  unfold highCrossWeylPairing
  rw [← integral_conj, ← he.integral_comp']
  apply integral_congr_ae
  refine .of_forall fun ⟨z, x⟩ ↦ ?_
  have hz : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z = z := by
    rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
  have hreflect : x - z + (1 / 2 : ℝ) • z = x - (1 / 2 : ℝ) • z := by
    calc
      _ = x - ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z) + (1 / 2 : ℝ) • z := by rw [hz]
      _ = _ := by abel
  have heval : e (z, x) = (-z, x - z) := by
    change (-z, -z + x) = _
    rw [neg_add_eq_sub]
  change conj (highCrossWeylKernel L u v (e (z, x))) = _
  rw [heval]
  simp only [highCrossWeylKernel, smul_neg, sub_neg_eq_add,
    sub_add_cancel, hreflect, map_mul, Complex.conj_conj, hL]
  ring

/-- The lower off-diagonal residual is twice the real part of the mixed
radian Weyl test, with its scalar amplitude kept inside the operator. -/
theorem high_separated_off_diagonal_pairing_re {μ : Measure Space} [SFinite μ]
    {L : Space → Space → ℂ} (hμ : μ.map (fun z : Space ↦ -z) = μ)
    (hL : ∀ z ξ, conj (L (-z) ξ) = L z ξ) (u : Fin 2 → Space → ℂ) :
    (highQuadraticPairing μ (fun z ξ ↦ L z ξ • (!![0, 1; 1, 0] : Mat)) u u).re =
      2 * (highCrossWeylPairing μ L (u 1) (u 0)).re := by
  rw [high_separated_off_diagonal_pairing, ← high_separated_cross_pairing_conj hμ hL (u 1) (u 0),
    Complex.add_re, Complex.conj_re, two_mul]

section CompactTransport

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The signed transport test in the actual graph chart. The two entries
of `highGraphChartTransport` are the Hamilton and slow derivatives, in
that order. The logarithmic metric rate enters the diagonal lower term. -/
@[expose] noncomputable def highSeparatedTransportTest
    (b : P × (TorusPhase × E) → E →L[ℝ] E) (B : P × (TorusPhase × E) → E)
    (Q : ResolvedRayPhase E → ℝ) (Ω : ℝ × ℝ) (δ c : ℝ)
    (rate : (((P × ℝ × ℝ) × P × ℝ) × TorusRayPhase E) → ℝ)
    (other : Bool) (s : ((P × ℝ × ℝ) × P × ℝ) × TorusRayPhase E) : ℝ :=
  let D := highGraphChartTransport b B Q Ω δ s
  D.2 - (if other then 1 else -1) * D.1 +
    (rate s - 2 * c) * highGraphChartTest b Q (s.1.1, s.2)

/-- Both signed transport tests are continuous and uniformly bounded on
any compact positive-metric chart with nonnegative reciprocal magnitude,
including the zero face. -/
theorem high_separated_transport_test_bounded_on_compact
    {b : P × (TorusPhase × E) → E →L[ℝ] E} {B : P × (TorusPhase × E) → E}
    {Q : ResolvedRayPhase E → ℝ} (Ω : ℝ × ℝ) (δ c : ℝ)
    {rate : (((P × ℝ × ℝ) × P × ℝ) × TorusRayPhase E) → ℝ}
    (hb : ContDiff ℝ 1 b) (hB : ContDiff ℝ 1 B) (hQ : ContDiff ℝ 1 Q)
    {K : Set (((P × ℝ × ℝ) × P × ℝ) × TorusRayPhase E)}
    (hK : IsCompact K) (hrate : ContinuousOn rate K)
    (hpos : ∀ s ∈ K, s.2.2.2 ≠ 0 ∧ 0 ≤ s.1.1.2.1 ∧
      0 < s.1.1.2.2 + inner ℝ (b (s.1.1.1, s.2.1, s.2.2.1) s.2.2.2) s.2.2.2) :
    (∀ other, ContinuousOn (highSeparatedTransportTest b B Q Ω δ c rate other) K) ∧
      ∃ M ≥ (0 : ℝ), ∀ other s, s ∈ K →
        |highSeparatedTransportTest b B Q Ω δ c rate other s| ≤ M := by
  have hc : ∀ other, ContinuousOn (highSeparatedTransportTest b B Q Ω δ c rate other) K := by
    intro other s hs
    obtain ⟨hξ, hτ, hp⟩ := hpos s hs
    have hT := (contDiffAt_highGraphChartTransport (Ω := Ω) (δ := δ) (s := s) (n := 0)
      hb hB hQ hξ hp hτ).continuousAt.continuousWithinAt (s := K)
    let J (t : ((P × ℝ × ℝ) × P × ℝ) × TorusRayPhase E) := (t.1.1, t.2)
    have hJ : Continuous J := continuous_fst.fst.prodMk continuous_snd
    have hU := ((contDiffAt_highGraphChartTest (s := J s) hb hQ hξ hp hτ).continuousAt.comp
      hJ.continuousAt).continuousWithinAt (s := K)
    exact (hT.snd.sub (continuousWithinAt_const.mul hT.fst)).add
      (((hrate s hs).sub continuousWithinAt_const).mul hU)
  refine ⟨hc, ?_⟩
  obtain ⟨mminus, hmminus⟩ := hK.bddAbove_image (hc false).abs
  obtain ⟨mplus, hmplus⟩ := hK.bddAbove_image (hc true).abs
  refine ⟨max 0 (max mminus mplus), le_max_left _ _, ?_⟩
  intro other s hs
  cases other
  · exact (hmminus (mem_image_of_mem _ hs)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hmplus (mem_image_of_mem _ hs)).trans ((le_max_right _ _).trans (le_max_right _ _))

end CompactTransport

/-- A bounded spatial projection can be applied before taking the weak
time derivative and mollifying. This preserves the weak rate at fixed
cutoff, including all projected source terms. -/
theorem hasDerivAt_high_separated_projected_mollification
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (P : E →L[ℝ] F) {ρ : ℝ → ℝ} {u v : ℝ → E}
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ s, deriv φ s • u s) = -(∫ s, φ s • v s)) (t : ℝ) :
    HasDerivAt (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (P ∘ u))
      ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (P ∘ v)) t) t := by
  refine hasDerivAt_high_separated_time_mollification hρ hρc ?_ ?_ t
  · exact locallyIntegrable_iff.mpr fun K hK ↦ P.integrable_comp (hu.integrableOn_isCompact hK)
  intro φ hφ hφc
  have h₁ := hu.integrable_smul_left_of_hasCompactSupport
    ((contDiff_infty_iff_deriv.mp hφ).2.continuous) hφc.deriv
  have h₂ := hv.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
  simp only [Function.comp_apply, ← P.map_smul]
  rw [P.integral_comp_comm h₁, P.integral_comp_comm h₂, hweak φ hφ hφc, map_neg]

/-- For each fixed physical scale, a common upper spatial Fourier cutoff
can be removed strongly in the weighted spacetime norm of each sign. -/
theorem tendsto_high_separated_fourier_truncation
    {τ : Measure ℝ} {u : Fin 2 → ℝ × Space → ℂ} {m : ℝ × Space → ℝ}
    (hu : ∀ i, MemLp (fun z ↦ m z • u i z) 2 (τ.prod volume)) :
    Tendsto (fun n ↦ ∑ i, lpNorm
      (fun z ↦ m z • (positiveUpperTruncation n (u i) z - u i z)) 2 (τ.prod volume))
      atTop (𝓝 0) := by
  simpa only [Fin.sum_univ_two, add_zero] using
    (tendsto_lpNorm_positiveUpperTruncation_sub (hu 0)).add
      (tendsto_lpNorm_positiveUpperTruncation_sub (hu 1))

/-- The real integral of the off-diagonal matrix term vanishes whenever
the corresponding mixed radian Weyl test tends to zero. The scalar
test is the one appearing in the radian cross evolution. -/
theorem tendsto_integral_high_separated_off_diagonal
    {τ : Measure ℝ} {μ : Measure Space} [SFinite μ]
    {L : ℕ → ℝ → Space → Space → ℂ} {u : ℕ → ℝ → Fin 2 → Space → ℂ}
    (hμ : μ.map (fun z : Space ↦ -z) = μ)
    (hL : ∀ n t z ξ, conj (L n t (-z) ξ) = L n t z ξ)
    (hi : ∀ n, Integrable (fun t ↦ highCrossWeylPairing μ (L n t) (u n t 1) (u n t 0)) τ)
    (hker : ∀ n t, Integrable (highCrossWeylKernel (L n t) (u n t 1) (u n t 0)) (μ.prod volume))
    (hc : Tendsto (fun n ↦ ∫ t, ∫ x,
      weylFourierOp μ (L n t) (u n t 1) x * conj (u n t 0 x) ∂volume ∂τ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ t, (highQuadraticPairing μ
      (fun z ξ ↦ L n t z ξ • (!![0, 1; 1, 0] : Mat)) (u n t) (u n t)).re ∂τ) atTop (𝓝 0) := by
  have hc' : Tendsto (fun n ↦ ∫ t, highCrossWeylPairing μ (L n t)
      (u n t 1) (u n t 0) ∂τ) atTop (𝓝 0) :=
    hc.congr fun n ↦ integral_congr_ae (.of_forall fun t ↦
      (high_cross_weyl_pairing_eq_integral (hker n t)).symm)
  have h := ((Complex.continuous_re.tendsto (0 : ℂ)).comp hc').const_mul (2 : ℝ)
  simp only [Complex.zero_re, mul_zero] at h
  refine h.congr fun n ↦ ?_
  simp_rw [high_separated_off_diagonal_pairing_re hμ (hL n _) (u n _)]
  simp only [Function.comp_apply]
  rw [integral_const_mul]
  exact congrArg (fun x : ℝ ↦ 2 * x) (integral_re (hi n)).symm

/-- The commutator of the common upper Fourier cutoff with the full
order-one matrix generator vanishes in the spacetime norm at fixed
physical scale. Each of the four input-output entries is controlled
before taking the matrix sum. -/
theorem tendsto_high_separated_upper_cutoff_commutators
    {τ : Measure ℝ} [SFinite τ] {μ : Measure Space} [SFinite μ]
    {a b A : ℝ} {L : ℝ≥0} {χ : ℝ → ℝ}
    {q : ℝ → Space → Space → Mat} {u : Fin 2 → ℝ × Space → ℂ}
    (ha : 0 < a) (hb : 0 ≤ b) (hA : 0 ≤ A)
    (hL : LipschitzWith L χ) (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hone : ∀ t, t ≤ a → χ t = 1) (hz : ∀ t, b ≤ t → χ t = 0)
    (hqm : ∀ i j, Measurable (fun p : (ℝ × Space) × Space ↦ q p.1.1 p.1.2 p.2 i j))
    (hqb : ∀ i j, ∀ᵐ t ∂τ, ∀ z x, ‖q t z x i j‖ ≤ A * japaneseBracket x)
    (hμ : Integrable (fun z : Space ↦ ‖z‖) μ)
    (hum : ∀ j, Measurable (u j)) (hu : ∀ j, MemLp (u j) 2 (τ.prod volume)) :
    Tendsto (fun R : ℝ ↦ ∑ i : Fin 2, ∑ j : Fin 2, lpNorm
      (fun p : ℝ × Space ↦ ∫ z, highCutoffCommutatorKernel R⁻¹ χ (fun _ ↦ 1)
        (fun z ξ ↦ q p.1 z ξ i j) (fun x ↦ u j (p.1, x)) p.2 z ∂μ)
      2 (τ.prod volume)) atTop (𝓝 0) := by
  have hentry (i j : Fin 2) :=
    tendsto_lpNorm_upper_cutoff_commutator_spacetime ha hb hA hL hχ hone hz
      (hqm i j) (hqb i j) hμ (hum j) (hu j)
  simpa only [Fin.sum_univ_two, add_zero] using
    ((hentry 0 0).add (hentry 0 1)).add ((hentry 1 0).add (hentry 1 1))

/-- Differentiation of a high matrix Weyl test of joint Schwartz rows.
The order-one local majorant for the test and its derivative suffices
for all four terms of each of the two signed matrix currents. -/
theorem hasDerivAt_high_separated_schwartz_current
    {μ : Measure Space} {q qt : ℝ → Space → Space → Mat}
    (U : Fin 2 → SchwartzMap (ℝ × Space) ℂ) {a : ℝ} {s : Set ℝ} {A : ℝ}
    (hμ : Integrable (fun z : Space ↦ 2 * japaneseBracket z) μ)
    (hs : s ∈ 𝓝 a) (hA : 0 ≤ A)
    (hqm : ∀ i j, Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2 i j))
    (hqtm : ∀ i j, Measurable (fun p : ℝ × Space × Space ↦ qt p.1 p.2.1 p.2.2 i j))
    (hqb : ∀ i j t, t ∈ s → ∀ z x, ‖q t z x i j‖ ≤ A * japaneseBracket x)
    (hqtb : ∀ i j t, t ∈ s → ∀ z x, ‖qt t z x i j‖ ≤ A * japaneseBracket x)
    (hq : ∀ i j z ξ t, t ∈ s → HasDerivAt (fun r ↦ q r z ξ i j) (qt t z ξ i j) t) :
    let u (t : ℝ) (j : Fin 2) (x : Space) := U j (t, x)
    let ut (t : ℝ) (j : Fin 2) (x : Space) := highCrossSchwartzTimeDerivative (U j) (t, x)
    HasDerivAt (fun t ↦ highQuadraticPairing μ (q t) (u t) (u t))
      (highQuadraticPairing μ (qt a) (u a) (u a) +
        highQuadraticPairing μ (q a) (ut a) (u a) +
        highQuadraticPairing μ (q a) (u a) (ut a)) a := by
  intro u ut
  have hd (i j : Fin 2) :
      HasDerivAt (fun t ↦ ∫ p, highQuadraticKernel (q t) (u t) (u t) i j p ∂(μ.prod volume))
        ((∫ p, highQuadraticKernel (qt a) (u a) (u a) i j p ∂(μ.prod volume)) +
          (∫ p, highQuadraticKernel (q a) (ut a) (u a) i j p ∂(μ.prod volume)) +
          ∫ p, highQuadraticKernel (q a) (u a) (ut a) i j p ∂(μ.prod volume)) a := by
    have hr := hasDerivAt_high_cross_radian_joint_schwartz
      (ν := (0 : Measure Space)) (f := 0) (b := 0) (p := 0)
      (Lu := fun t x ↦ ut t j x) (Lv := fun t x ↦ ut t i x)
      (U j) (U i) hμ hs hA (hqm i j) (hqtm i j) (hqb i j) (hqtb i j) (hq i j)
    simp only [highCrossRadianRate, weylFourierOp, integral_zero_measure,
      add_zero, mul_zero, sub_zero, zero_add] at hr
    have h := hr (fun x t _ ↦ hasDerivAt_high_cross_schwartz_slice (U j) t x)
      (fun x t _ ↦ hasDerivAt_high_cross_schwartz_slice (U i) t x)
    have hzero (f b p : Space → Space → ℂ) (sign : Bool) (v w l : Space → ℂ) (x : Space) :
        highCrossRadianRate (0 : Measure Space) f b p sign v w l x = l x := by
      simp [highCrossRadianRate, weylFourierOp]
    simpa only [highCrossWeylPairing, highCrossWeylKernel, highQuadraticKernel, u, hzero] using h
  simpa only [highQuadraticPairing, Finset.sum_add_distrib] using
    (HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) ↦
      HasDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) ↦ hd i j)

end NLW
