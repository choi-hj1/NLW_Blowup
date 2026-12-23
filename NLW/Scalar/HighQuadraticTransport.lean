module

public import NLW.Scalar.RiccatiFrozenMetric
public import NLW.Scalar.RiccatiMetricOrder
public import NLW.Scalar.WeylCommutator
public import NLW.Scalar.FreeFrequency
import NLW.Scalar.LowWeylDiagonal
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import NLW.Scalar.StripFourier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # High-frequency quadratic Weyl tests

The quadratic pairing is differentiated in the two free complex coordinates.
The frozen angle terms are combined before taking norms, and the free
diagonal part uses the scalar Weyl commutator.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate Matrix Matrix.Norms.Elementwise Topology

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

/-- The midpoint Fourier kernel for one entry of a mixed Weyl pairing. -/
@[expose] noncomputable def highQuadraticKernel (q : Space → Space → Mat)
    (u v : Fin 2 → Space → ℂ) (i j : Fin 2) (p : Space × Space) : ℂ :=
  q p.1 (p.2 - (1 / 2 : ℝ) • p.1) i j * u j (p.2 - p.1) * conj (v i p.2)

/-- The matrix Weyl pairing in the order `(Y₋, Y₊)`, before taking its real part.
The kernel uses the Fourier shift as its first product-measure variable. -/
@[expose] noncomputable def highQuadraticPairing (μ : Measure Space)
    (q : Space → Space → Mat) (u v : Fin 2 → Space → ℂ) : ℂ :=
  ∑ i, ∑ j, ∫ p, highQuadraticKernel q u v i j p ∂(μ.prod volume)

/-- Fubini identifies the pairing with the sum of the two tested components
of the Weyl action in the free coordinates. -/
theorem high_quadratic_pairing_eq_weyl (μ : Measure Space) [SFinite μ]
    (q : Space → Space → Mat) (u v : Fin 2 → Space → ℂ)
    (hi : ∀ i j, Integrable (highQuadraticKernel q u v i j) (μ.prod volume)) :
    highQuadraticPairing μ q u v =
      ∑ i, ∑ j, ∫ x, weylFourierOp μ (fun z ξ ↦ q z ξ i j) (u j) x * conj (v i x) := by
  unfold highQuadraticPairing
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    _ = ∫ p, highQuadraticKernel q u v i j p.swap ∂(volume.prod μ) :=
      (integral_prod_swap _).symm
    _ = ∫ x, ∫ z, highQuadraticKernel q u v i j (z, x) ∂μ :=
      integral_prod _ (hi i j).swap
    _ = _ := by
      apply integral_congr_ae
      refine .of_forall fun x ↦ ?_
      simp only [highQuadraticKernel, weylFourierOp, integral_mul_const]

/-- Product differentiation of the actual two-component Weyl pairing. A local
integrable majorant on the differentiated midpoint integrand permits
differentiating both fields and the symbol under the integral. -/
theorem hasDerivAt_high_quadratic_pairing
    {μ : Measure Space} {q qt : ℝ → Space → Space → Mat}
    {u ut v vt : ℝ → Fin 2 → Space → ℂ} {a : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 a)
    (hq : ∀ i j z ξ, ∀ t ∈ s, HasDerivAt (fun r ↦ q r z ξ i j) (qt t z ξ i j) t)
    (hu : ∀ j ξ, ∀ t ∈ s, HasDerivAt (fun r ↦ u r j ξ) (ut t j ξ) t)
    (hv : ∀ i ξ, ∀ t ∈ s, HasDerivAt (fun r ↦ v r i ξ) (vt t i ξ) t)
    (hm : ∀ i j, ∀ᶠ t in 𝓝 a, AEStronglyMeasurable
      (highQuadraticKernel (q t) (u t) (v t) i j) (μ.prod volume))
    (hi : ∀ i j, Integrable (highQuadraticKernel (q a) (u a) (v a) i j) (μ.prod volume))
    (hi₁ : ∀ i j, Integrable (highQuadraticKernel (qt a) (u a) (v a) i j) (μ.prod volume))
    (hi₂ : ∀ i j, Integrable (highQuadraticKernel (q a) (ut a) (v a) i j) (μ.prod volume))
    (hi₃ : ∀ i j, Integrable (highQuadraticKernel (q a) (u a) (vt a) i j) (μ.prod volume))
    {B : Fin 2 → Fin 2 → Space × Space → ℝ}
    (hBi : ∀ i j, Integrable (B i j) (μ.prod volume))
    (hB : ∀ i j, ∀ᵐ p ∂(μ.prod volume), ∀ t ∈ s,
      ‖highQuadraticKernel (qt t) (u t) (v t) i j p +
        highQuadraticKernel (q t) (ut t) (v t) i j p +
        highQuadraticKernel (q t) (u t) (vt t) i j p‖ ≤ B i j p) :
    HasDerivAt (fun t ↦ highQuadraticPairing μ (q t) (u t) (v t))
      (highQuadraticPairing μ (qt a) (u a) (v a) +
        highQuadraticPairing μ (q a) (ut a) (v a) +
        highQuadraticPairing μ (q a) (u a) (vt a)) a := by
  have hd (i j : Fin 2) :
      HasDerivAt (fun t ↦ ∫ p, highQuadraticKernel (q t) (u t) (v t) i j p ∂(μ.prod volume))
        ((∫ p, highQuadraticKernel (qt a) (u a) (v a) i j p ∂(μ.prod volume)) +
          (∫ p, highQuadraticKernel (q a) (ut a) (v a) i j p ∂(μ.prod volume)) +
          ∫ p, highQuadraticKernel (q a) (u a) (vt a) i j p ∂(μ.prod volume)) a := by
    have ht := ((hi₁ i j).add (hi₂ i j)).add (hi₃ i j)
    have hpoint (p : Space × Space) (t : ℝ) (hts : t ∈ s) :
        HasDerivAt (fun r ↦ highQuadraticKernel (q r) (u r) (v r) i j p)
          (highQuadraticKernel (qt t) (u t) (v t) i j p +
            highQuadraticKernel (q t) (ut t) (v t) i j p +
            highQuadraticKernel (q t) (u t) (vt t) i j p) t := by
      have hc : HasDerivAt (fun r ↦ conj (v r i p.2)) (conj (vt t i p.2)) t :=
        Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hv i p.2 t hts)
      simpa only [highQuadraticKernel, add_mul] using
        (((hq i j p.1 (p.2 - (1 / 2 : ℝ) • p.1) t hts).fun_mul
          (hu j (p.2 - p.1) t hts)).fun_mul hc)
    have h :=
      hasDerivAt_integral_of_dominated_loc_of_deriv_le hs (hm i j) (hi i j)
        ht.aestronglyMeasurable (hB i j) (hBi i j) (Eventually.of_forall hpoint)
    have heq : (∫ p, highQuadraticKernel (qt a) (u a) (v a) i j p +
          highQuadraticKernel (q a) (ut a) (v a) i j p +
          highQuadraticKernel (q a) (u a) (vt a) i j p ∂(μ.prod volume)) = _ :=
      (integral_add ((hi₁ i j).add (hi₂ i j)) (hi₃ i j)).trans
        (congrArg (· + _) (integral_add (hi₁ i j) (hi₂ i j)))
    exact heq ▸ h.2
  simpa only [highQuadraticPairing, Finset.sum_add_distrib] using
    (HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) ↦
      HasDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) ↦ hd i j)

/-- The real quadratic pairing has zero integrated derivative when its test
vanishes at the two ends of the integration interval. -/
theorem integral_high_quadratic_derivative_eq_zero
    {μ : Measure Space} {q : ℝ → Space → Space → Mat}
    {u : ℝ → Fin 2 → Space → ℂ} {D : ℝ → ℂ} {a b : ℝ}
    (h : ∀ t ∈ uIcc a b, HasDerivAt
      (fun r ↦ highQuadraticPairing μ (q r) (u r) (u r)) (D t) t)
    (hD : IntervalIntegrable (fun t ↦ (D t).re) volume a b)
    (ha : q a = 0) (hb : q b = 0) :
    (∫ t in a..b, (D t).re) = 0 := by
  have hr (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun r ↦ (highQuadraticPairing μ (q r) (u r) (u r)).re) (D t).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h t ht)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hr hD]
  simp only [ha, hb, highQuadraticPairing, highQuadraticKernel, Pi.zero_apply,
    Matrix.zero_apply, zero_mul, integral_zero, Finset.sum_const_zero, Complex.zero_re, sub_zero]

/-- The physical fast derivative and both zeroth generator products form the
single frozen error, including the factor of the slow test. -/
theorem high_quadratic_frozen_products_eq (other : Bool) (a : ℝ) (V : ℂ → ℂ)
    (k θ H : ℝ) (Q : ℂ) :
    let M := fun t ↦ riccatiSignMetric other
      (wienerEval (riccatiSolution a (stripFourierCoeff V) k) t)
    let A := H⁻¹ • riccatiAngleMatrix k ((V θ).re / (2 * k))
    Q • (H⁻¹ • deriv M θ) + Aᴴ * (Q • M θ) + (Q • M θ) * A =
      Q • (H⁻¹ • riccatiFrozenMetricError other a V k θ) := by
  simp only [riccatiFrozenMetricError, Matrix.conjTranspose_smul, star_trivial,
    Matrix.mul_smul, Matrix.smul_mul, smul_add]
  rw [smul_comm (H⁻¹ : ℝ) Q]

/-- On the entire high test region all fixed logarithmic jets of the combined
fast and zeroth terms have size `H ^ (7/2)`. The bound depends on a lower
threshold for `k` and holds for arbitrarily large `k`. -/
theorem exists_high_quadratic_frozen_jet_bound
    {a : ℝ} {V : ℂ → ℂ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ ↦ V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (hreal : ∀ θ : ℝ, (V θ).im = 0) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ k N H θ : ℝ, ∀ other : Bool,
      max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))) < 10 * N →
      10 * N < k → 0 < H → H ≤ 1 → 9 * Real.log (1 / H) ≤ a * (10 * N) →
      ‖iteratedLogDeriv n (fun q ↦ H⁻¹ • riccatiFrozenMetricError other a V q θ) k‖ ≤
        C * H ^ (7 / 2 : ℝ) := by
  obtain ⟨C, hC, hb⟩ :=
    exists_norm_iteratedLogDeriv_riccati_frozen_metric_error_div_le ha hV hper hreal n
  refine ⟨C, hC, fun k N H θ other hN hk hH hH₁ hlog ↦ ?_⟩
  exact hb k (hN.trans hk) θ other H hH hH₁
    (hlog.trans (mul_le_mul_of_nonneg_left hk.le ha.le))

/-- Both Riccati sign tests can be replaced at the level of fixed angle and
logarithmic jets by their coordinate projections with inverse-square error. -/
theorem exists_high_quadratic_metric_jet_bound
    {a : ℝ} {V : ℂ → ℂ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ ↦ V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (m n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ θ k N : ℝ, ∀ other : Bool,
      max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))) < 10 * N →
      10 * N < k →
      ‖iteratedLogDeriv n (fun q ↦ iteratedDeriv m (fun t ↦
        riccatiSignMetric other (wienerEval (riccatiSolution a (stripFourierCoeff V) q) t) -
          riccatiSignMetric other 0) θ) k‖ ≤ C / (10 * N) ^ 2 := by
  have hsum := summable_weighted_stripFourierCoeff ha hV hper
  obtain ⟨C, hC, hb⟩ :=
    exists_norm_iteratedLogDeriv_iteratedDeriv_riccati_solution_metric_sub_zero_le ha hsum m n
  refine ⟨C, hC, fun θ k N other hN hk ↦ ?_⟩
  have h₁ : (1 : ℝ) < 10 * N := (le_max_left _ _).trans_lt hN
  have hdiv : C / k ^ 2 ≤ C / (10 * N) ^ 2 :=
    div_le_div_of_nonneg_left hC (pow_pos (zero_lt_one.trans h₁) 2)
      (pow_le_pow_left₀ (zero_lt_one.trans h₁).le hk.le 2)
  cases other
  · exact (hb θ k (hN.trans hk)).1.trans hdiv
  · exact (hb θ k (hN.trans hk)).2.trans hdiv

/-- The free scalar commutator, in the order of the tested coordinate and the
free generator. With the sign multiplying the imaginary generator, the Poisson
amplitude carries that same sign. The remainder has spatial order minus one
as an operator from the inverse-order input norm to the unweighted output. -/
theorem high_quadratic_free_commutator
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q f : Space → Space → ℂ} {u : Space → ℂ}
    (hq : WeylAmplitudeBounds q 0) (hf : WeylAmplitudeBounds f 1)
    (hμ : Integrable (weylPairMoment (-1) (-1)) μ)
    (hν : Integrable (weylPairMoment (-1) (-1)) ν)
    (hu : Continuous u) (hus : HasCompactSupport u) (sign : ℝ) :
    (∀ x, ((sign : ℂ) * Complex.I) *
      (weylFourierOp μ q (weylFourierOp ν f u) x -
        weylFourierOp ν f (weylFourierOp μ q u) x) =
      (sign : ℂ) * weylPairIntegral μ ν (weylPairPoissonAmplitude q f) u x +
        ((sign : ℂ) * Complex.I) * weylCommutatorRemainder μ ν q f u x) ∧
      MemLp (weylCommutatorRemainder μ ν q f u) 2 volume ∧
      lpNorm (weylCommutatorRemainder μ ν q f u) 2 volume ≤
        (2 * (((hq.C₂ * hf.C₀ + hq.C₀ * hf.C₂) / 8 + hq.C₁ * hf.C₁ / 4) *
          ((∫ z, weylPairMoment (-1) (-1) z ∂μ) *
            (∫ z, weylPairMoment (-1) (-1) z ∂ν)))) *
          lpNorm (fun x ↦ japaneseBracket x ^ (-1 : ℝ) • u x) 2 volume := by
  have horder : (0 : ℝ) + 1 - 2 = -1 := by norm_num
  obtain ⟨he, hR, hb⟩ :=
    weyl_fourier_commutator_expansion (μ := μ) (ν := ν) (-1) hq hf
      (by norm_num) (by norm_num) (by rw [horder]; exact hμ) (by rw [horder]; exact hν) hu hus
  refine ⟨fun x ↦ ?_, ?_, ?_⟩
  · have hi : weylPairIntegral μ ν (fun p y ↦ weylPairPoissonAmplitude q f p y / Complex.I) u x =
        weylPairIntegral μ ν (weylPairPoissonAmplitude q f) u x * Complex.I⁻¹ := by
      unfold weylPairIntegral
      rw [← integral_mul_const]
      apply integral_congr_ae
      exact .of_forall fun _ ↦ by dsimp only; rw [div_eq_mul_inv, mul_right_comm]
    rw [he, hi]
    field_simp [Complex.I_ne_zero]
  · simpa only [horder, sub_self, Real.rpow_zero, one_smul] using hR
  · simpa only [horder, sub_self, Real.rpow_zero, one_smul] using hb

/-- The fixed high cutoff is already one over the entire support when the
scaled physical covector dominates `k` and the logarithmic threshold is large. -/
theorem high_quadratic_forcing_cutoff_eq_one {k N s b : ℝ}
    (hk : 10 * N < k) (hs : k ≤ s) (hb : b + 1 ≤ 10 * N) :
    Real.smoothTransition (s - b) = 1 :=
  Real.smoothTransition.one_of_one_le (le_sub_iff_add_le.mpr (by
    simpa only [add_comm] using hb.trans (hk.le.trans hs)))

/-- The logarithmic radial derivative in the reciprocal chart has coefficient
`-r`, so its action on a smooth test extends to the endpoint. -/
theorem high_quadratic_reciprocal_derivative {Q : ℝ → ℝ} {l q' : ℝ} (hl : 0 < l)
    (hQ : HasDerivAt Q q' l⁻¹) :
    l * deriv (fun z ↦ Q z⁻¹) l = -l⁻¹ * q' := by
  change l * deriv (Q ∘ Inv.inv) l = _
  rw [(hQ.comp l (hasDerivAt_inv hl.ne')).deriv]
  field_simp [hl.ne']

/-- The radial coefficient in reciprocal magnitude vanishes at infinity and
gives a continuous derivative contribution through that endpoint. -/
theorem continuous_high_quadratic_reciprocal_derivative {Q : ℝ → ℝ}
    (hQ : Continuous (deriv Q)) :
    Continuous (fun r ↦ -r * deriv Q r) ∧ (- (0 : ℝ) * deriv Q 0) = 0 := by
  exact ⟨continuous_id.neg.mul hQ, by simp⟩

/-- The output cutoff (1-\chi) has vanishing norm on a family of high Weyl
tests. Here `χ` is fixed as a function of the scaled Japanese bracket and the
test amplitudes have a uniform first shift moment. -/
theorem tendsto_high_quadratic_discarded_forcing_cutoff
    {τ : Measure ℝ} {ν : Measure Space} [SFinite τ] [SFinite ν]
    {q : ℕ → ℝ × Space × Space → ℂ} {u : ℕ → ℝ × Space → ℂ}
    {A : Space → ℝ} {H : ℕ → ℝ → ℝ} {b B : ℝ} {h : ℕ → ℝ}
    (hh : ∀ n, 0 ≤ h n) (hzero : Tendsto h atTop (𝓝 0))
    (hH : ∀ n t, 0 ≤ H n t ∧ H n t ≤ h n)
    (hs : ∀ n t z η, q n (t, z, η) ≠ 0 → b + 2 ≤ H n t * japaneseBracket η)
    (hqm : ∀ n, Measurable (q n)) (hum : ∀ n, Measurable (u n))
    (hu : ∀ n, MemLp (u n) 2 (τ.prod volume))
    (hB : ∀ n, lpNorm (u n) 2 (τ.prod volume) ≤ B)
    (hHm : ∀ n, Measurable (H n))
    (hA₀ : ∀ z, 0 ≤ A z) (hA : ∀ n t z η, ‖q n (t, z, η)‖ ≤ A z)
    (hAm : Measurable A) (hi : Integrable (fun z ↦ A z * ‖z‖) ν) :
    Tendsto (fun n ↦ lpNorm (fun p : ℝ × Space ↦
      ((1 - Real.smoothTransition (H n p.1 * japaneseBracket p.2 - b) : ℝ) : ℂ) *
        timeWeylShiftIntegral ν (q n) (u n) p) 2 (τ.prod volume)) atTop (𝓝 0) := by
  let ℓ (n : ℕ) (p : ℝ × Space) : ℂ :=
    ((1 - Real.smoothTransition (H n p.1 * japaneseBracket p.2 - b) : ℝ) : ℂ)
  have hℓ : ∀ n t x, ℓ n (t, x) ≠ 0 → H n t * japaneseBracket x ≤ b + 1 := by
    intro n t x hx
    by_contra! hlt
    have hplateau : 1 ≤ H n t * japaneseBracket x - b := by linarith
    exact hx (by simp only [ℓ, Real.smoothTransition.one_of_one_le hplateau,
      sub_self, Complex.ofReal_zero])
  have hℓm (n : ℕ) : Measurable (ℓ n) := by
    dsimp only [ℓ]
    exact Complex.continuous_ofReal.measurable.comp
      (measurable_const.sub (Real.smoothTransition.continuous.measurable.comp
        (((hHm n).comp measurable_fst).mul
          (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd) |>.sub_const b)))
  have hℓb (n : ℕ) (t : ℝ) (x : Space) : ‖ℓ n (t, x)‖ ≤ 1 := by
    dsimp only [ℓ]
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
    exact sub_le_self _ (Real.smoothTransition.nonneg _)
  exact tendsto_low_weyl_separated_cutoff (by linarith : b + 1 < b + 2) hh hzero hH
    (fun _ _ ↦ lipschitzWith_japaneseBracket) hℓ hs hℓm hqm hum hu hB hℓb hA₀ hA hAm hi

/-- The order-zero lower symbol contributes the full diagonal rate on the
selected sheet and exactly two off-diagonal entries. The latter are the terms
tested against cross pairings. -/
theorem high_quadratic_lower_products (other : Bool) (r c : ℝ) :
    let L : Mat := !![((r - 2 * c) / 2 : ℝ), ((r + 2 * c) / 2 : ℝ);
      ((r + 2 * c) / 2 : ℝ), ((r - 2 * c) / 2 : ℝ)]
    let P := riccatiSignMetric other 0
    Lᴴ * P + P * L =
      ((r - 2 * c : ℝ) : ℂ) • P +
        ((((r + 2 * c) / 2 : ℝ) : ℂ) • (!![0, 1; 1, 0] : Mat)) := by
  cases other <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [riccatiSignMetric, riccatiOtherMetric, riccatiMetric, riccatiCurrent,
      Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]

/-- The bound for a linear midpoint correction uses one derivative and one
undifferentiated factor in each summand. A small bound in either factor
therefore multiplies the whole first correction by the same small scale. -/
theorem norm_high_quadratic_first_correction_le
    {q f : Space → ℂ} (ξ z w : Space) :
    ‖weylShiftCorrection q f ξ z w‖ ≤
      (‖fderiv ℝ q ξ‖ * ‖w‖ * ‖f ξ‖ +
        ‖q ξ‖ * (‖fderiv ℝ f ξ‖ * ‖z‖)) / 2 := by
  rw [weylShiftCorrection, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h₁ := mul_le_mul_of_nonneg_right ((fderiv ℝ q ξ).le_opNorm w) (norm_nonneg (f ξ))
  have h₂ := mul_le_mul_of_nonneg_left ((fderiv ℝ f ξ).le_opNorm z) (norm_nonneg (q ξ))
  have h := (norm_sub_le (fderiv ℝ q ξ w * f ξ) (q ξ * fderiv ℝ f ξ z)).trans
    (by simpa only [norm_mul] using add_le_add h₁ h₂)
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by ring)

/-- Extend the Riccati correction below its region of use by blending it with
the coordinate projection between relative magnitudes eight and nine. -/
@[expose] noncomputable def highQuadraticMetric (other : Bool) (g : ℂ) (l : ℝ) : Mat :=
  riccatiSignMetric other 0 +
    Real.smoothTransition (l - 8) • (riccatiSignMetric other g - riccatiSignMetric other 0)

/-- The low end of the extension is the unperturbed coordinate projection. -/
theorem high_quadratic_metric_eq_projection (other : Bool) (g : ℂ) {l : ℝ} (hl : l ≤ 8) :
    highQuadraticMetric other g l = riccatiSignMetric other 0 := by
  rw [highQuadraticMetric, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hl),
    zero_smul, add_zero]

/-- On the high plateau the extended test equals the selected Riccati metric. -/
theorem high_quadratic_metric_eq_sign (other : Bool) (g : ℂ) {l : ℝ} (hl : 9 ≤ l) :
    highQuadraticMetric other g l = riccatiSignMetric other g := by
  rw [highQuadraticMetric, Real.smoothTransition.one_of_one_le (by linarith), one_smul,
    add_sub_cancel]

private theorem norm_integral_high_quadratic_pairing_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, f x * conj (g x) ∂μ‖ ≤ lpNorm f 2 μ * lpNorm g 2 μ := by
  have h := norm_integral_le_integral_norm (μ := μ) (fun x ↦ f x * conj (g x))
  simp only [norm_mul, Complex.norm_conj] at h
  refine h.trans ?_
  have hexp : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hp := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (hexp.symm ▸ hf) (hexp.symm ▸ hg)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top
      hg.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat, one_div] using hp

/-- Inserting a real output cutoff on the Weyl test transfers it to the
forcing. The pairing is bounded by the localized forcing and the discarded
test, each multiplied by the norm of the other unlocalized field. -/
theorem norm_integral_high_quadratic_forcing_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {F W : X → ℂ} {χ : X → ℝ}
    (hF : MemLp F 2 μ) (hW : MemLp W 2 μ)
    (hcut : MemLp (fun x ↦ (χ x : ℂ) * F x) 2 μ)
    (hdiscard : MemLp (fun x ↦ ((1 - χ x : ℝ) : ℂ) * W x) 2 μ) :
    ‖∫ x, F x * conj (W x) ∂μ‖ ≤
      lpNorm (fun x ↦ (χ x : ℂ) * F x) 2 μ * lpNorm W 2 μ +
        lpNorm F 2 μ * lpNorm (fun x ↦ ((1 - χ x : ℝ) : ℂ) * W x) 2 μ := by
  have hWc : MemLp (fun x ↦ conj (W x)) 2 μ :=
    hW.mono (Complex.continuous_conj.comp_aestronglyMeasurable hW.aestronglyMeasurable)
      (.of_forall fun x ↦ (Complex.norm_conj (W x)).le)
  have hdiscardc : MemLp (fun x ↦ conj (((1 - χ x : ℝ) : ℂ) * W x)) 2 μ :=
    hdiscard.mono (Complex.continuous_conj.comp_aestronglyMeasurable hdiscard.aestronglyMeasurable)
      (.of_forall fun x ↦ (Complex.norm_conj _).le)
  have hi₁ : Integrable (fun x ↦ ((χ x : ℂ) * F x) * conj (W x)) μ :=
    hcut.integrable_mul (q := 2) hWc
  have hi₂ : Integrable (fun x ↦ F x * conj (((1 - χ x : ℝ) : ℂ) * W x)) μ :=
    hF.integrable_mul (q := 2) hdiscardc
  have he :
      (∫ x, F x * conj (W x) ∂μ) =
        (∫ x, ((χ x : ℂ) * F x) * conj (W x) ∂μ) +
          ∫ x, F x * conj (((1 - χ x : ℝ) : ℂ) * W x) ∂μ := by
    rw [← integral_add hi₁ hi₂]
    apply integral_congr_ae
    refine .of_forall fun x ↦ ?_
    have hc : conj (((1 - χ x : ℝ) : ℂ)) = ((1 - χ x : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    dsimp only
    rw [map_mul, hc, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_integral_high_quadratic_pairing_le hcut hW)
    (norm_integral_high_quadratic_pairing_le hF hdiscard))

/-- For order-zero and order-one symbols the powers of the spatial frequency
cancel in the first midpoint correction. A factor (k^{-2}) in the
coefficients of either symbol is preserved by this bound. -/
theorem norm_high_quadratic_order_zero_first_correction_le
    {q f : Space → Space → ℂ} (hq : WeylAmplitudeBounds q 0) (hf : WeylAmplitudeBounds f 1)
    (ξ z w : Space) :
    ‖weylShiftCorrection (q z) (f w) ξ z w‖ ≤
      (hq.C₁ * hf.C₀ * ‖w‖ + hq.C₀ * hf.C₁ * ‖z‖) / 2 := by
  have hq₀ := hq.norm_le z ξ
  have hq₁ := hq.norm_fderiv_le z ξ
  have hf₀ := hf.norm_le w ξ
  have hf₁ := hf.norm_fderiv_le w ξ
  simp only [sub_self, Real.rpow_zero, mul_one] at hf₁
  simp only [Real.rpow_one] at hf₀
  simp only [zero_sub, Real.rpow_neg_one] at hq₁
  simp only [Real.rpow_zero, mul_one] at hq₀
  have hq₀' := (norm_nonneg _).trans hq₀
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_right hq₁ (norm_nonneg w)) hf₀
    (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hq₁) (norm_nonneg w))
  have h₂ := mul_le_mul hq₀ (mul_le_mul_of_nonneg_right hf₁ (norm_nonneg z))
    (mul_nonneg (norm_nonneg _) (norm_nonneg z)) hq₀'
  refine (norm_high_quadratic_first_correction_le ξ z w).trans ?_
  refine (div_le_div_of_nonneg_right (add_le_add h₁ h₂) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  field_simp [(japaneseBracket_pos ξ).ne']

private theorem high_quadratic_first_correction_add_left {q e f : Space → ℂ} (ξ z w : Space)
    (hq : DifferentiableAt ℝ q ξ) (he : DifferentiableAt ℝ e ξ) :
    weylShiftCorrection (q + e) f ξ z w =
      weylShiftCorrection q f ξ z w + weylShiftCorrection e f ξ z w := by
  simp only [weylShiftCorrection, fderiv_add hq he, add_apply,
    Pi.add_apply, Complex.real_smul]
  ring

private theorem high_quadratic_first_correction_add_right {q f e : Space → ℂ} (ξ z w : Space)
    (hf : DifferentiableAt ℝ f ξ) (he : DifferentiableAt ℝ e ξ) :
    weylShiftCorrection q (f + e) ξ z w =
      weylShiftCorrection q f ξ z w + weylShiftCorrection q e ξ z w := by
  simp only [weylShiftCorrection, fderiv_add hf he, add_apply,
    Pi.add_apply, Complex.real_smul]
  ring

/-- Replacing both factors of a first correction by their free parts leaves
two corrections, each containing a difference. The coefficients controlling
these two terms give a uniform order-zero bound with both smallness gains. -/
theorem norm_high_quadratic_first_correction_sub_free_le
    {q f q₀ f₀ e d : Space → Space → ℂ}
    (hq : ∀ z, q z = q₀ z + e z) (hf : ∀ w, f w = f₀ w + d w)
    (hq₀ : WeylAmplitudeBounds q₀ 0) (hf₀ : WeylAmplitudeBounds f₀ 1)
    (he : WeylAmplitudeBounds e 0) (hd : WeylAmplitudeBounds d 1)
    (hfB : WeylAmplitudeBounds f 1) (ξ z w : Space) :
    ‖weylShiftCorrection (q z) (f w) ξ z w -
      weylShiftCorrection (q₀ z) (f₀ w) ξ z w‖ ≤
      (he.C₁ * hfB.C₀ * ‖w‖ + he.C₀ * hfB.C₁ * ‖z‖) / 2 +
        (hq₀.C₁ * hd.C₀ * ‖w‖ + hq₀.C₀ * hd.C₁ * ‖z‖) / 2 := by
  have hleft : weylShiftCorrection (q z) (f w) ξ z w =
      weylShiftCorrection (q₀ z) (f w) ξ z w + weylShiftCorrection (e z) (f w) ξ z w := by
    rw [hq z]
    exact high_quadratic_first_correction_add_left ξ z w
      ((hq₀.contDiff z).differentiable (by norm_num) ξ)
      ((he.contDiff z).differentiable (by norm_num) ξ)
  have hright : weylShiftCorrection (q₀ z) (f w) ξ z w =
      weylShiftCorrection (q₀ z) (f₀ w) ξ z w + weylShiftCorrection (q₀ z) (d w) ξ z w := by
    rw [hf w]
    exact high_quadratic_first_correction_add_right ξ z w
      ((hf₀.contDiff w).differentiable (by norm_num) ξ)
      ((hd.contDiff w).differentiable (by norm_num) ξ)
  have hdiff : weylShiftCorrection (q z) (f w) ξ z w -
      weylShiftCorrection (q₀ z) (f₀ w) ξ z w =
      weylShiftCorrection (e z) (f w) ξ z w + weylShiftCorrection (q₀ z) (d w) ξ z w := by
    rw [hleft, hright]
    ring
  rw [hdiff]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_high_quadratic_order_zero_first_correction_le he hfB ξ z w)
      (norm_high_quadratic_order_zero_first_correction_le hq₀ hd ξ z w))

end NLW
