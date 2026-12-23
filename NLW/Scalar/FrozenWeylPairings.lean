module

public import NLW.Scalar.FrozenDomain
public import NLW.Scalar.AdjointCarrierBounds
public import NLW.Scalar.PositiveMetricDrift
public import NLW.Scalar.FreeFrequency
public import NLW.Scalar.LowWeylDiagonal
public import NLW.Scalar.WeylJointExtraction

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Weyl pairings for frozen covariance

Time differentiation is at a fixed physical frequency. The two ordered
generator products have distinct shift variables and distinct errors.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise Topology

namespace NLW

/-- Differentiate the slow-time and fast-angle arguments along the physical
time path. The two coordinate directions are evaluated with all other
arguments fixed. -/
theorem hasDerivAt_frozen_test_path
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {q : ℝ × ℝ → V} {θ : ℝ → ℝ} {a H : ℝ}
    {D : (ℝ × ℝ) →L[ℝ] V}
    (hq : HasFDerivAt q D (a, θ a)) (hθ : HasDerivAt θ H⁻¹ a) :
    HasDerivAt (fun t ↦ q (t, θ t)) (H⁻¹ • D (0, 1) + D (1, 0)) a := by
  have hp : HasDerivAt (fun t ↦ (t, θ t)) (1, H⁻¹) a :=
    HasDerivAt.prodMk (hasDerivAt_id a) hθ
  have h := hq.comp_hasDerivAt a hp
  change HasDerivAt (fun t ↦ q (t, θ t)) (D (1, H⁻¹)) a at h
  rw [← show D (1, H⁻¹) = H⁻¹ • D (0, 1) + D (1, 0) from ?_]
  · exact h
  · rw [show ((1 : ℝ), H⁻¹) = H⁻¹ • ((0 : ℝ), (1 : ℝ)) + (1, 0) by
      ext <;> simp]
    rw [map_add, map_smul]

/-- For an annular test the scaled radial variable is differentiated as
`H λ` with physical covector held fixed. The angle derivative is the only
term multiplied by `H⁻¹`. -/
theorem hasDerivAt_frozen_annular_test
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {q : ℝ × ℝ × ℝ → V} {θ H lam : ℝ → ℝ} {a H' lam' : ℝ}
    {D : (ℝ × ℝ × ℝ) →L[ℝ] V}
    (hq : HasFDerivAt q D (a, θ a, H a * lam a))
    (hθ : HasDerivAt θ (H a)⁻¹ a)
    (hH : HasDerivAt H H' a) (hlam : HasDerivAt lam lam' a) :
    HasDerivAt (fun t ↦ q (t, θ t, H t * lam t))
      ((H a)⁻¹ • D (0, 1, 0) + D (1, 0, H' * lam a + H a * lam')) a := by
  have hp := HasDerivAt.prodMk (hasDerivAt_id a) (HasDerivAt.prodMk hθ (hH.mul hlam))
  have h := hq.comp_hasDerivAt a hp
  change HasDerivAt (fun t ↦ q (t, θ t, H t * lam t))
    (D (1, (H a)⁻¹, H' * lam a + H a * lam')) a at h
  rw [← show D (1, (H a)⁻¹, H' * lam a + H a * lam') =
    (H a)⁻¹ • D (0, 1, 0) + D (1, 0, H' * lam a + H a * lam') from ?_]
  · exact h
  · rw [show ((1 : ℝ), (H a)⁻¹, H' * lam a + H a * lam') =
        (H a)⁻¹ • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + (1, 0, H' * lam a + H a * lam') by
      ext <;> simp]
    rw [map_add, map_smul]

/-- The reconstructed test has its fast derivative divided by the scale,
with differentiation at fixed physical covector. -/
theorem hasDerivAt_frozen_weylShiftSymbol
    {ν : Measure Space} {q qθ qs : ℝ → Space → Space → ℂ}
    {H : ℝ → ℝ} {a : ℝ} {s : Set ℝ} {bound : Space → ℝ}
    (y ξ : Space) (hs : s ∈ 𝓝 a)
    (hq : ∀ᶠ t in 𝓝 a, AEStronglyMeasurable (fun z ↦ q t z ξ) ν)
    (hi : Integrable (fun z ↦ q a z ξ) ν)
    (hθ : Integrable (fun z ↦ qθ a z ξ) ν)
    (hslow : Integrable (fun z ↦ qs a z ξ) ν)
    (hb : ∀ᵐ z ∂ν, ∀ t ∈ s, ‖(H t)⁻¹ • qθ t z ξ + qs t z ξ‖ ≤ bound z)
    (hbi : Integrable bound ν)
    (hd : ∀ᵐ z ∂ν, ∀ t ∈ s, HasDerivAt (fun r ↦ q r z ξ)
      ((H t)⁻¹ • qθ t z ξ + qs t z ξ) t) :
    HasDerivAt (fun t ↦ weylShiftSymbol ν (q t) y ξ)
      ((H a)⁻¹ • weylShiftSymbol ν (qθ a) y ξ + weylShiftSymbol ν (qs a) y ξ) a := by
  have hp : Measurable (radianPhase y) := by unfold radianPhase; fun_prop
  have integrable_phase {f : Space → ℂ} (hf : Integrable f ν) :
      Integrable (fun z ↦ radianPhase y z * f z) ν :=
    hf.norm.mono' (hp.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (.of_forall fun z ↦ by rw [norm_mul, norm_radianPhase, one_mul])
  have h := hasDerivAt_weylShiftSymbol_time (qt := fun t z ξ ↦ (H t)⁻¹ • qθ t z ξ + qs t z ξ)
    y ξ hs hq hi
    ((hθ.fun_smul (H a)⁻¹).add hslow).aestronglyMeasurable hb hbi hd
  convert h using 1
  simp only [weylShiftSymbol, mul_add, mul_smul_comm]
  rw [integral_add ((integrable_phase hθ).fun_smul (H a)⁻¹) (integrable_phase hslow),
    integral_smul]

/-- The two ordered products in the frozen evolution expand independently.
The Taylor actions retain the order of their factors. -/
theorem frozen_weyl_ordered_products
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q f g : Space → Space → ℂ} {u : Space → ℂ}
    (hq : WeylAmplitudeBounds q 0) (hf : WeylAmplitudeBounds f 0)
    (hg : WeylAmplitudeBounds g 0)
    (hμ : Integrable (weylPairMoment (-1) (-2)) μ)
    (hν : Integrable (weylPairMoment (-1) (-2)) ν)
    (hu : Continuous u) (hs : HasCompactSupport u) (x : Space) :
    weylFourierOp ν g (weylFourierOp μ q u) x +
        weylFourierOp μ q (weylFourierOp ν f u) x =
      (weylPairIntegral ν μ (weylPairTaylorAmplitude g q) u x +
        weylPairIntegral μ ν (weylPairTaylorAmplitude q f) u x) +
      (weylPairIntegral ν μ (weylPairRemainderAmplitude g q) u x +
        weylPairIntegral μ ν (weylPairRemainderAmplitude q f) u x) := by
  obtain ⟨B, hB⟩ := hu.bounded_above_of_compact_support hs
  have horder : (0 : ℝ) + 0 - 2 = -2 := by norm_num
  rw [weyl_fourier_op_comp_eq_pair_taylor_add_remainder (-1) hg hq
      (by norm_num) (by norm_num) (by rwa [horder]) (by rwa [horder]) hu.measurable hs hB,
    weyl_fourier_op_comp_eq_pair_taylor_add_remainder (-1) hq hf
      (by norm_num) (by norm_num) (by rwa [horder]) (by rwa [horder]) hu.measurable hs hB]
  ring

/-- The reconstructed zeroth midpoint product is the product of the
reconstructed symbols at the same physical covector. -/
theorem weylPairShiftSymbol_principal_product
    {μ ν : Measure Space} [SFinite μ] [SFinite ν] (q f : Space → Space → ℂ) (y ξ : Space) :
    weylPairShiftSymbol μ ν (fun p η ↦ q p.1 η * f p.2 η) y ξ =
      weylShiftSymbol μ q y ξ * weylShiftSymbol ν f y ξ := by
  simp only [weylPairShiftSymbol, weylShiftSymbol, radianPhase_add, mul_mul_mul_comm]
  exact integral_prod_mul (f := fun z ↦ radianPhase y z * q z ξ)
    (g := fun z ↦ radianPhase y z * f z ξ)

/-- A double-shift inverse-order error on escaping data tends to zero in
joint time-frequency norm. Push forward the absolute envelope by the sum
of the two shifts to apply the single-shift estimate. -/
theorem tendsto_lpNorm_frozen_weyl_pair_error
    {τ : Measure ℝ} [SFinite τ] {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {e : ℕ → ℝ × (Space × Space) × Space → ℂ} {u : ℕ → ℝ × Space → ℂ}
    {A : Space × Space → ℝ}
    (hu : free_of_bounded_frequencies (τ.prod volume) u) (hum : ∀ n, Measurable (u n))
    (hub : ∀ n t, ∃ B : ℝ, ∀ x, ‖u n (t, x)‖ ≤ B)
    (he : ∀ n, Measurable (e n)) (hA : Measurable A) (hA₀ : ∀ z, 0 ≤ A z)
    (hAm : Integrable (fun z ↦ A z * (2 * japaneseBracket (z.1 + z.2))) (μ.prod ν))
    (hE : ∀ n t z ξ, ‖e n (t, z, ξ)‖ ≤ A z * japaneseBracket ξ ^ (-1 : ℝ)) :
    let r := fun n (p : ℝ × Space) ↦
      weylPairIntegral μ ν (fun z ξ ↦ e n (p.1, z, ξ)) (fun x ↦ u n (p.1, x)) p.2
    (∀ n, MemLp (r n) 2 (τ.prod volume)) ∧
      Tendsto (fun n ↦ lpNorm (r n) 2 (τ.prod volume)) atTop (𝓝 0) := by
  intro r
  let s (z : Space × Space) := z.1 + z.2
  have hs : Measurable s := measurable_fst.add measurable_snd
  let σ := (μ.prod ν).withDensity (fun z ↦ ENNReal.ofReal (A z))
  let ρ := σ.map s
  have hσ (g : Space × Space → ℝ) :
      (∫ z, g z ∂σ) = ∫ z, A z * g z ∂(μ.prod ν) := by
    rw [show σ = _ from rfl, integral_withDensity_eq_integral_toReal_smul hA.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) g]
    simp only [ENNReal.toReal_ofReal, hA₀, smul_eq_mul]
  have hσi (g : Space × Space → ℝ)
      (hi : Integrable (fun z ↦ A z * g z) (μ.prod ν)) : Integrable g σ := by
    apply (integrable_withDensity_iff_integrable_smul₀' hA.ennreal_ofReal.aemeasurable
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).2
    · simpa only [ENNReal.toReal_ofReal, hA₀, smul_eq_mul] using hi
  have hAm₀ : Integrable A (μ.prod ν) := by
    refine hAm.mono' hA.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hA₀ z)]
    exact le_mul_of_one_le_right (hA₀ z)
      ((one_le_japaneseBracket (s z)).trans (le_mul_of_one_le_left
        (japaneseBracket_pos (s z)).le (by norm_num)))
  have hσfinite : IsFiniteMeasure σ :=
    ⟨by simpa only [σ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      Real.eNorm_eq_ofReal (hA₀ _)]
      using (hasFiniteIntegral_def A (μ.prod ν)).mp hAm₀.hasFiniteIntegral⟩
  have : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map σ s
  have hmoment : Integrable (fun z : Space ↦ 2 * japaneseBracket z) ρ := by
    have hm : Measurable (fun z : Space ↦ 2 * japaneseBracket z) :=
      lipschitzWith_japaneseBracket.continuous.measurable.const_mul _
    exact (integrable_map_measure hm.aestronglyMeasurable hs.aemeasurable).2
      (hσi _ hAm)
  let j (_ : ℕ) (p : ℝ × Space × Space) : ℂ := (japaneseBracket p.2.2 ^ (-1 : ℝ) : ℝ)
  let v (n : ℕ) (p : ℝ × Space) : ℂ := (‖u n p‖ : ℝ)
  have hvm n : Measurable (v n) := Complex.continuous_ofReal.measurable.comp (hum n).norm
  have hjm n : Measurable (j n) :=
    Complex.continuous_ofReal.measurable.comp
      ((continuous_japaneseBracket_rpow (-1)).measurable.comp (measurable_snd.comp measurable_snd))
  have hv : free_of_bounded_frequencies (τ.prod volume) v := by
    have hnorm n : ∀ p, ‖v n p‖ = ‖u n p‖ := fun p ↦ by simp [v]
    have hLp n : MemLp (v n) 2 (τ.prod volume) :=
      (hu.1 n).mono (hvm n).aestronglyMeasurable (.of_forall fun p ↦ (hnorm n p).le)
    have hlp n : lpNorm (v n) 2 (τ.prod volume) = lpNorm (u n) 2 (τ.prod volume) :=
      by rw [← toReal_eLpNorm, ← toReal_eLpNorm,
        eLpNorm_congr_norm_ae (hvm n).aestronglyMeasurable (hum n).aestronglyMeasurable
          (.of_forall (hnorm n))]
    refine ⟨hLp, ?_, fun R ↦ ?_⟩
    · obtain ⟨B, hB⟩ := hu.2.1
      exact ⟨B, fun n ↦ hlp n ▸ hB n⟩
    · have hset : MeasurableSet {p : ℝ × Space | japaneseBracket p.2 ≤ R} :=
        measurableSet_le (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd)
          measurable_const
      apply (hu.2.2 R).congr
      intro n
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      congr 1
      apply eLpNorm_congr_norm_ae ((hum n).indicator hset).aestronglyMeasurable
        ((hvm n).indicator hset).aestronglyMeasurable
      exact .of_forall fun p ↦ by
        by_cases hp : p ∈ {p : ℝ × Space | japaneseBracket p.2 ≤ R}
        · simpa only [Set.indicator_of_mem hp] using (hnorm n p).symm
        · simp only [Set.indicator_of_notMem hp]
  have hm₀ : 0 ≤ ∫ z : Space, 2 * japaneseBracket z ∂ρ :=
    integral_nonneg fun _ ↦ mul_nonneg (by norm_num) (japaneseBracket_pos _).le
  obtain ⟨hW, hlim⟩ := tendsto_timeWeylShiftIntegral_order_neg_one
    (ν := ρ) (q := j) (A := fun _ _ ↦ 1) hv hvm hjm
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ξ ↦ by
      simp [j, abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos ξ).le _)])
    (fun _ ↦ by simpa only [one_mul] using hmoment)
    hm₀ (fun _ ↦ by simp only [one_mul, le_refl])
  have hdom n (p : ℝ × Space) : ‖r n p‖ ≤ ‖timeWeylShiftIntegral ρ (j n) (v n) p‖ := by
    let g (z : Space) := japaneseBracket (p.2 - (1 / 2 : ℝ) • z) ^ (-1 : ℝ) *
      ‖u n (p.1, p.2 - z)‖
    have hg : Measurable g := by
      exact ((continuous_japaneseBracket_rpow (-1)).measurable.comp (by fun_prop)).mul
        ((hum n).norm.comp (by fun_prop))
    have hg₀ (z : Space) : 0 ≤ g z :=
      mul_nonneg (Real.rpow_nonneg (japaneseBracket_pos _).le _) (norm_nonneg _)
    obtain ⟨B, hB⟩ := hub n p.1
    have hi : Integrable (fun z ↦ A z * g (s z)) (μ.prod ν) := by
      refine (hAm₀.mul_const B).mono' (hA.mul (hg.comp hs)).aestronglyMeasurable
        (.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hA₀ z) (hg₀ _))]
      apply mul_le_mul_of_nonneg_left _ (hA₀ z)
      exact (mul_le_mul_of_nonneg_right
        (Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket _) (by norm_num))
        (norm_nonneg _)).trans (by simpa only [one_mul] using hB (p.2 - s z))
    have hgρ : Integrable g ρ :=
      (integrable_map_measure hg.aestronglyMeasurable hs.aemeasurable).2 (hσi _ hi)
    have hW' : timeWeylShiftIntegral ρ (j n) (v n) p = ((∫ z, g z ∂ρ) : ℝ) := by
      simpa only [timeWeylShiftIntegral, weylShiftIntegral, j, v, g, Complex.ofReal_mul] using
        (integral_complex_ofReal (μ := ρ) (f := g))
    rw [hW', Complex.norm_real, Real.norm_of_nonneg (integral_nonneg hg₀),
      integral_map hs.aemeasurable hgρ.aestronglyMeasurable, hσ]
    apply norm_integral_le_of_norm_le hi
    exact .of_forall fun z ↦ by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hE n p.1 z _) (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
  have hr n : Measurable (r n) := by
    have hearg : Measurable (fun p : (ℝ × Space) × (Space × Space) ↦
        (p.1.1, p.2, p.1.2 - (1 / 2 : ℝ) • s p.2)) := by fun_prop
    have huarg : Measurable (fun p : (ℝ × Space) × (Space × Space) ↦
        (p.1.1, p.1.2 - s p.2)) := by fun_prop
    exact ((he n).comp hearg |>.mul ((hum n).comp huarg)).stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨fun n ↦ (hW n).mono (hr n).aestronglyMeasurable (.of_forall (hdom n)), ?_⟩
  have hb n : lpNorm (r n) 2 (τ.prod volume) ≤ lpNorm (timeWeylShiftIntegral ρ (j n) (v n))
      2 (τ.prod volume) := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono (hW n).eLpNorm_ne_top
      (eLpNorm_mono (hr n).aestronglyMeasurable (hdom n))
  have hlim' := tendsto_zero_iff_norm_tendsto_zero.mp hlim
  rw [show (fun n ↦ ‖(hW n).toLp (timeWeylShiftIntegral ρ (j n) (v n))‖) =
      fun n ↦ lpNorm (timeWeylShiftIntegral ρ (j n) (v n)) 2 (τ.prod volume) by
    funext n
    rw [Lp.norm_toLp, toReal_eLpNorm]] at hlim'
  exact squeeze_zero (fun _ ↦ lpNorm_nonneg) hb hlim'

/-- The actual ordered composition minus the principal product tends to
zero. The coefficient bound controls the two products of zeroth and first
frequency jet constants. -/
theorem tendsto_lpNorm_frozen_order_zero_product
    {τ : Measure ℝ} [SFinite τ] {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q f : ℕ → ℝ → Space → Space → ℂ} {u : ℕ → ℝ × Space → ℂ} {C : ℝ}
    (hq : ∀ n t, WeylAmplitudeBounds (q n t) 0)
    (hf : ∀ n t, WeylAmplitudeBounds (f n t) 0)
    (hC : 0 ≤ C)
    (h₁ : ∀ n t, (hq n t).C₀ * (hf n t).C₁ ≤ C)
    (h₂ : ∀ n t, (hq n t).C₁ * (hf n t).C₀ ≤ C)
    (hqm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2))
    (hfm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ f n p.1 p.2.1 p.2.2))
    (hu : free_of_bounded_frequencies (τ.prod volume) u) (hum : ∀ n, Measurable (u n))
    (hub : ∀ n t, ∃ B : ℝ, ∀ x, ‖u n (t, x)‖ ≤ B)
    (hm : Integrable (fun z : Space × Space ↦
      ((2 * japaneseBracket z.1) * ‖z.1‖ + (2 * japaneseBracket z.2) * ‖z.2‖) *
        (2 * japaneseBracket (z.1 + z.2))) (μ.prod ν)) :
    let r := fun n (p : ℝ × Space) ↦
      weylFourierOp μ (q n p.1) (weylFourierOp ν (f n p.1) (fun x ↦ u n (p.1, x))) p.2 -
      weylPairIntegral μ ν (fun z ξ ↦ q n p.1 z.1 ξ * f n p.1 z.2 ξ) (fun x ↦ u n (p.1, x)) p.2
    (∀ n, MemLp (r n) 2 (τ.prod volume)) ∧
      Tendsto (fun n ↦ lpNorm (r n) 2 (τ.prod volume)) atTop (𝓝 0) := by
  intro r
  let A (z : Space × Space) :=
    C * ((2 * japaneseBracket z.1) * ‖z.1‖ + (2 * japaneseBracket z.2) * ‖z.2‖)
  let e (n : ℕ) (p : ℝ × (Space × Space) × Space) :=
    metricFactorErrorAmplitude (q n p.1) (f n p.1) p.2.1 p.2.2
  have hbr := lipschitzWith_japaneseBracket (E := Space) |>.continuous.measurable
  have hA : Measurable A := measurable_const.mul
    (((hbr.comp measurable_fst).const_mul 2 |>.mul measurable_fst.norm).add
      ((hbr.comp measurable_snd).const_mul 2 |>.mul measurable_snd.norm))
  have hz (x : Space) : 0 ≤ 2 * japaneseBracket x :=
    mul_nonneg (by norm_num) (japaneseBracket_pos x).le
  have hA₀ (z : Space × Space) : 0 ≤ A z :=
    mul_nonneg hC (add_nonneg (mul_nonneg (hz _) (norm_nonneg _))
      (mul_nonneg (hz _) (norm_nonneg _)))
  have he n : Measurable (e n) := by
    simp only [e, metricFactorErrorAmplitude, weylComposeAmplitude]
    let P := ℝ × (Space × Space) × Space
    have hq₁ : Measurable (fun p : P ↦ (p.1, p.2.1.1, p.2.2 + (1 / 2 : ℝ) • p.2.1.2)) := by fun_prop
    have hf₁ : Measurable (fun p : P ↦ (p.1, p.2.1.2, p.2.2 - (1 / 2 : ℝ) • p.2.1.1)) := by fun_prop
    have hq₀ : Measurable (fun p : P ↦ (p.1, p.2.1.1, p.2.2)) := by fun_prop
    have hf₀ : Measurable (fun p : P ↦ (p.1, p.2.1.2, p.2.2)) := by fun_prop
    exact (((hqm n).comp hq₁).mul ((hfm n).comp hf₁)).sub
      (((hqm n).comp hq₀).mul ((hfm n).comp hf₀))
  have hbound n t z ξ : ‖e n (t, z, ξ)‖ ≤ A z * japaneseBracket ξ ^ (-1 : ℝ) := by
    refine (norm_low_weyl_order_zero_product_error (hq n t) (hf n t) z ξ).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (japaneseBracket_pos ξ).le _)
    rw [show A z = C * (2 * japaneseBracket z.1) * ‖z.1‖ +
      C * (2 * japaneseBracket z.2) * ‖z.2‖ by dsimp only [A]; ring]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h₁ n t) (hz _))
        (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h₂ n t) (hz _))
        (norm_nonneg _))
  have hr : r = fun n (p : ℝ × Space) ↦
      weylPairIntegral μ ν (fun z ξ ↦ e n (p.1, z, ξ)) (fun x ↦ u n (p.1, x)) p.2 := by
    funext n p
    obtain ⟨B, hB⟩ := hub n p.1
    have hv : Measurable (fun x ↦ u n (p.1, x)) :=
      (hum n).comp (measurable_const.prodMk measurable_id)
    dsimp only [r, e]
    rw [low_weyl_order_zero_comp_eq (hq n p.1) (hf n p.1) hv hB, add_sub_cancel_left]
  rw [hr]
  exact tendsto_lpNorm_frozen_weyl_pair_error hu hum hub he hA hA₀
    (by simpa only [A, mul_assoc] using hm.const_mul C) hbound

section TimeTests

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Op" => E →L[ℂ] E
local notation "μ[" a "," b "]" => volume.restrict (Ioc a b)

/-- A bounded linear quantization of a differentiable test family preserves
the fast-angle derivative. Time support strictly inside the integration
interval makes the weighted quadratic boundary term zero. -/
theorem frozen_weyl_time_test_of_quantization
    {a b : ℕ → ℝ} {H θ : ℕ → ℝ → ℝ} {Y : ℕ → ℝ → E}
    (W : ℕ → V →L[ℝ] Op) (q : ℕ → ℝ × ℝ → V)
    (D : ℕ → ℝ → (ℝ × ℝ) →L[ℝ] V)
    (hq : ∀ n t, t ∈ uIcc (a n) (b n) →
      HasFDerivAt (q n) (D n t) (t, θ n t))
    (hθ : ∀ n t, t ∈ uIcc (a n) (b n) → HasDerivAt (θ n) (H n t)⁻¹ t)
    (hs : ∀ n, tsupport (fun t ↦ q n (t, θ n t)) ⊆ Ioo (a n) (b n))
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hW : ∀ n, ‖W n‖ ≤ M)
    (hslow : ∀ n, AEStronglyMeasurable (fun t ↦ D n t (1, 0)) (μ[a n,b n]))
    (hslowBound : ∀ n t, t ∈ Ioc (a n) (b n) → ‖D n t (1, 0)‖ ≤ N) :
    let Q := fun n t ↦ W n (q n (t, θ n t))
    let T := fun n t ↦ W n (D n t (0, 1))
    ∃ (R : ℕ → ℝ → Op) (C : ℝ), 0 ≤ C ∧
      (∀ n, AEStronglyMeasurable (R n) (μ[a n,b n])) ∧
      (∀ n t, t ∈ Ioc (a n) (b n) → ‖R n t‖ ≤ C) ∧
      (∀ n t, t ∈ uIcc (a n) (b n) →
        HasDerivAt (Q n) ((H n t)⁻¹ • T n t + R n t) t) ∧
      Tendsto (fun n ↦ ‖inner ℂ (Y n (b n)) (H n (b n) • Q n (b n) (Y n (b n))) -
        inner ℂ (Y n (a n)) (H n (a n) • Q n (a n) (Y n (a n)))‖) atTop (𝓝 0) := by
  intro Q T
  refine ⟨fun n t ↦ W n (D n t (1, 0)), M * N, mul_nonneg hM hN,
    fun n ↦ (W n).continuous.comp_aestronglyMeasurable (hslow n), ?_, ?_, ?_⟩
  · intro n t ht
    exact ((W n).le_opNorm _).trans
      (mul_le_mul (hW n) (hslowBound n t ht) (norm_nonneg _) hM)
  · intro n t ht
    simpa only [Q, T, Function.comp_def, map_add, map_smul] using
      (W n).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_frozen_test_path (hq n t ht) (hθ n t ht))
  · have ha n : q n (a n, θ n (a n)) = 0 := by
      by_contra hn
      exact (lt_irrefl (a n)) ((hs n (subset_tsupport _ hn)).1)
    have hb n : q n (b n, θ n (b n)) = 0 := by
      by_contra hn
      exact (lt_irrefl (b n)) ((hs n (subset_tsupport _ hn)).2)
    have hzero (x : E) : (0 : Op) x = 0 := rfl
    simpa only [Q, ha, hb, map_zero, hzero, smul_zero,
      inner_zero_right, sub_zero, norm_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))

end TimeTests

section Drift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "Op" => E →L[ℂ] E
local notation "⟪" u ", " v "⟫" => inner ℂ u v

/-- Differentiate the weighted quadratic form on the generator and drift
domains. The two drift actions occur with opposite signs inside one
commutator, which retains its factor of the scale. -/
theorem hasDerivAt_frozen_quadratic_with_drift
    {H : ℝ → ℝ} {Y : ℝ → E} {Q : ℝ → Op} {T R : Op}
    {v w b c F : E} {t H' : ℝ}
    (hH : HasDerivAt H H' t) (hH₀ : H t ≠ 0)
    (hY : HasDerivAt Y ((H t)⁻¹ • v + b + F) t)
    (hQ : HasDerivAt Q ((H t)⁻¹ • T + R) t)
    (hA : ⟪v, Q t (Y t)⟫ = ⟪Y t, w⟫)
    (hB : ⟪b, Q t (Y t)⟫ = -⟪Y t, c⟫) :
    HasDerivAt (fun s ↦ ⟪Y s, H s • Q s (Y s)⟫)
      (⟪Y t, T (Y t) + w + Q t v⟫ +
        ⟪Y t, H' • Q t (Y t) + H t • (R (Y t) + (Q t b - c) + Q t F)⟫ +
        ⟪F, H t • Q t (Y t)⟫) t := by
  let restrict := (ContinuousLinearMap.restrictScalarsIsometry ℂ E E ℝ ℝ).toContinuousLinearMap
  have hQr : HasDerivAt (fun s ↦ (Q s).restrictScalars ℝ)
      (((H t)⁻¹ • T + R).restrictScalars ℝ) t :=
    restrict.hasFDerivAt.comp_hasDerivAt t hQ
  have h_app : HasDerivAt (fun s ↦ Q s (Y s))
      (((H t)⁻¹ • T + R) (Y t) + Q t ((H t)⁻¹ • v + b + F)) t :=
    hQr.clm_apply hY
  refine (hY.inner ℂ (hH.smul h_app)).congr_deriv ?_
  have hT : ((H t)⁻¹ • T + R) (Y t) = (H t)⁻¹ • T (Y t) + R (Y t) := rfl
  have hscale : Q t ((H t)⁻¹ • v) = (H t)⁻¹ • Q t v :=
    map_smul ((Q t).restrictScalars ℝ) _ _
  have hleft : ⟪(H t)⁻¹ • v, H t • Q t (Y t)⟫ = ⟪Y t, w⟫ := by
    rw [inner_smul_left_eq_smul, ← inner_smul_right_eq_smul, smul_smul,
      inv_mul_cancel₀ hH₀, one_smul, hA]
  have hbleft : ⟪b, H t • Q t (Y t)⟫ = -⟪Y t, H t • c⟫ := by
    rw [inner_smul_right_eq_smul, inner_smul_right_eq_smul, hB, smul_neg]
  change ⟪Y t, H t • (((H t)⁻¹ • T + R) (Y t) +
    Q t ((H t)⁻¹ • v + b + F)) + H' • Q t (Y t)⟫ +
    ⟪(H t)⁻¹ • v + b + F, H t • Q t (Y t)⟫ = _
  simp only [hT, map_add, hscale, smul_add, smul_sub, smul_smul, mul_inv_cancel₀ hH₀, one_smul,
    inner_add_left, inner_add_right, inner_sub_right, hleft, hbleft]
  abel

/-- The defect in the localized evolution consists of the two ordered
product defects and the scaled drift commutator. The inputs are the
generator and drift actions on the evolving and tested vectors. -/
theorem frozen_weyl_covariance_defect_eq
    {Q : Op} {T L vA wA b c left right : E} (H : ℝ)
    (hL : L = T + (left + right)) :
    T + (wA - H • c) + Q (vA + H • b) - L =
      (Q vA - right) + (wA - left) + H • (Q b - c) := by
  have hsmul : Q (H • b) = H • Q b := map_smul (Q.restrictScalars ℝ) H b
  rw [hL, map_add, hsmul, smul_sub]
  abel

/-- An order-one scalar drift enters the tested order-zero matrix entries
through scalar Weyl commutators. The leading constant product cancels
before taking norms. -/
theorem frozen_weyl_drift_commutator
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q d : Space → Space → ℂ} {u : Space → ℂ}
    (hq : WeylAmplitudeBounds q 0) (hd : WeylAmplitudeBounds d 1)
    (hμ : Integrable (weylPairMoment (-1) (-1)) μ)
    (hν : Integrable (weylPairMoment (-1) (-1)) ν)
    (hu : Continuous u) (hs : HasCompactSupport u) (x : Space) :
    weylFourierOp μ q (weylFourierOp ν d u) x -
      weylFourierOp ν d (weylFourierOp μ q u) x =
      weylPairIntegral μ ν (fun z ξ ↦ weylPairPoissonAmplitude q d z ξ / Complex.I) u x +
        weylCommutatorRemainder μ ν q d u x := by
  have hm : (0 : ℝ) + 1 - 2 = -1 := by norm_num
  exact (weyl_fourier_commutator_expansion (-1) hq hd (by norm_num) (by norm_num)
    (by rwa [hm]) (by rwa [hm]) hu hs).1 x

/-- The scale multiplies the exact order-zero drift commutator on a spatial
slice. The bound uses only the unweighted norm of the evolving vector. -/
theorem lpNorm_frozen_scaled_drift_commutator
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {d q : Space → Space → ℂ} {A B : Space → ℝ} {u : Space → ℂ} (H : ℝ)
    (hdm : Measurable (Function.uncurry d)) (hqm : Measurable (Function.uncurry q))
    (hAm : Measurable A) (hBm : Measurable B)
    (hA : ∀ z, 0 ≤ A z) (hB : ∀ z, 0 ≤ B z)
    (hd : ∀ z, Differentiable ℝ (d z)) (hq : ∀ z, Differentiable ℝ (q z))
    (hd₀ : ∀ z x, ‖d z x‖ ≤ A z * japaneseBracket x)
    (hd₁ : ∀ z x, ‖fderiv ℝ (d z) x‖ ≤ A z)
    (hq₀ : ∀ z x, ‖q z x‖ ≤ B z)
    (hq₁ : ∀ z x, ‖fderiv ℝ (q z) x‖ ≤ B z * (japaneseBracket x)⁻¹)
    (hAi : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 2) μ)
    (hBi : Integrable (fun z ↦ B z * (2 * japaneseBracket z)) ν)
    (hum : Measurable u) (hu : MemLp u 2 volume) :
    let c := weylPairIntegral μ ν (adjointWeylCommutatorAmplitude d q) u
    MemLp (H • c) 2 volume ∧
      lpNorm (H • c) 2 volume ≤
        |H| * (2 * ((∫ z, A z * (2 * japaneseBracket z) ^ 2 ∂μ) *
          (∫ z, B z * (2 * japaneseBracket z) ∂ν))) * lpNorm u 2 volume := by
  intro c
  obtain ⟨hi, hb⟩ := memLp_adjoint_weyl_commutator hdm hqm hAm hBm hA hB hd hq
    hd₀ hd₁ hq₀ hq₁ hAi hBi hum hu
  refine ⟨hi.const_smul H, ?_⟩
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg H)

/-- A uniformly bounded commutator output gains the vanishing time
weight in the joint norm. -/
theorem tendsto_lpNorm_frozen_scaled_commutator
    {τ : Measure ℝ} {H : ℕ → ℝ → ℝ} {v : ℕ → ℝ × Space → ℂ}
    {δ : ℕ → ℝ} {C : ℝ} (hδ : ∀ n, 0 ≤ δ n)
    (hδlim : Tendsto δ atTop (𝓝 0))
    (hHm : ∀ n, Measurable (H n))
    (hH : ∀ n, ∀ᵐ t ∂τ.prod (volume : Measure Space), |H n t.1| ≤ δ n)
    (hv : ∀ n, MemLp (v n) 2 (τ.prod volume))
    (hbound : ∀ n, lpNorm (v n) 2 (τ.prod volume) ≤ C) :
    let d := fun n (p : ℝ × Space) ↦ H n p.1 • v n p
    (∀ n, MemLp (d n) 2 (τ.prod volume)) ∧
      Tendsto (fun n ↦ lpNorm (d n) 2 (τ.prod volume)) atTop (𝓝 0) := by
  intro d
  have hm n : AEStronglyMeasurable (d n) (τ.prod volume) :=
    ((hHm n).comp measurable_fst).aestronglyMeasurable.smul (hv n).aestronglyMeasurable
  have hdom n : ∀ᵐ p ∂τ.prod (volume : Measure Space), ‖d n p‖ ≤ ‖(δ n • v n) p‖ :=
    (hH n).mono fun p hp ↦ by
      change ‖H n p.1 • v n p‖ ≤ ‖δ n • v n p‖
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (hδ n)]
      exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  have hMaj n := (hv n).const_smul (δ n)
  refine ⟨fun n ↦ (hMaj n).mono (hm n) (hdom n), ?_⟩
  have hb n : lpNorm (d n) 2 (τ.prod volume) ≤ δ n * C := by
    have hle : lpNorm (d n) 2 (τ.prod volume) ≤ lpNorm (δ n • v n) 2 (τ.prod volume) := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono (hMaj n).eLpNorm_ne_top (eLpNorm_mono_ae (hm n) (hdom n))
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (hδ n)] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (hbound n) (hδ n))
  have hl : Tendsto (fun n ↦ δ n * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using hδlim.mul_const C
  exact squeeze_zero (fun _ ↦ lpNorm_nonneg) hb hl

end Drift

private theorem lpNorm_two_eq_sqrt_integral {α : Type*} [MeasurableSpace α]
    {m : Measure α} {V : Type*} [NormedAddCommGroup V] {f : α → V}
    (hf : AEStronglyMeasurable f m) :
    lpNorm f 2 m = Real.sqrt (∫ x, ‖f x‖ ^ (2 : ℕ) ∂m) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]

/-- Joint square integrability controls the temporal norm of the spatial
slice norms, including slices defined by almost-everywhere representatives. -/
theorem lpNorm_frozen_slice_norm {τ : Measure ℝ} [SFinite τ]
    {v : ℝ × Space → ℂ} (hv : MemLp v 2 (τ.prod volume)) :
    let g (t : ℝ) := lpNorm (fun x ↦ v (t, x)) 2 volume
    MemLp g 2 τ ∧ lpNorm g 2 τ = lpNorm v 2 (τ.prod volume) := by
  intro g
  let G (t : ℝ) := ∫ x : Space, ‖v (t, x)‖ ^ (2 : ℕ)
  have hG₀ (t : ℝ) : 0 ≤ G t := integral_nonneg fun _ ↦ sq_nonneg _
  have hvg := hv.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hGi : Integrable G τ := hvg.integral_prod_left
  have hEq : g =ᵐ[τ] fun t ↦ Real.sqrt (G t) :=
    hv.aestronglyMeasurable.prodMk_left.mono fun t ht ↦ by
      change lpNorm (fun x ↦ v (t, x)) 2 (volume : Measure Space) =
        Real.sqrt (∫ x : Space, ‖v (t, x)‖ ^ (2 : ℕ))
      exact lpNorm_two_eq_sqrt_integral ht
  have hg : AEStronglyMeasurable g τ :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hGi.aestronglyMeasurable).congr hEq.symm
  have hgEq : (fun t ↦ ‖g t‖ ^ (2 : ℕ)) =ᵐ[τ] G := hEq.mono fun t ht ↦ by
    change ‖g t‖ ^ (2 : ℕ) = G t
    rw [ht, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hG₀ t)]
  have hgi := hGi.congr hgEq.symm
  refine ⟨(integrable_norm_rpow_iff hg (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top).mp (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hgi), ?_⟩
  rw [lpNorm_two_eq_sqrt_integral hg, lpNorm_two_eq_sqrt_integral hv.aestronglyMeasurable,
    integral_congr_ae hgEq, integral_prod _ hvg]

section MatrixProducts

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

/-- The zeroth midpoint product of matrix amplitudes reconstructs the
ordinary ordered matrix product. -/
theorem weylPairShiftSymbol_matrix_principal_product
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (q f : Space → Space → Mat) (y ξ : Space) (i l : Fin 2)
    {C D : ℝ} (hq : ∀ z j, ‖q z ξ i j‖ ≤ C) (hf : ∀ z j, ‖f z ξ j l‖ ≤ D)
    (hqm : ∀ j, Measurable (fun z ↦ q z ξ i j)) (hfm : ∀ j, Measurable (fun z ↦ f z ξ j l)) :
    weylPairShiftSymbol μ ν (fun z η ↦ (q z.1 η * f z.2 η) i l) y ξ =
      (Matrix.of (fun i j ↦ weylShiftSymbol μ (fun z η ↦ q z η i j) y ξ) *
        Matrix.of (fun i j ↦ weylShiftSymbol ν (fun z η ↦ f z η i j) y ξ)) i l := by
  have hp : Measurable (radianPhase y) := by unfold radianPhase; fun_prop
  change weylPairShiftSymbol μ ν (fun z η ↦ (q z.1 η * f z.2 η) i l) y ξ =
    ∑ j, weylShiftSymbol μ (fun z η ↦ q z η i j) y ξ *
      weylShiftSymbol ν (fun z η ↦ f z η j l) y ξ
  unfold weylPairShiftSymbol
  simp only [Matrix.mul_apply]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum (μ := μ.prod ν) Finset.univ]
  · exact Finset.sum_congr rfl fun j _ ↦
      weylPairShiftSymbol_principal_product (μ := μ) (ν := ν) (fun z η ↦ q z η i j) (fun z η ↦ f z η j l) y ξ
  · intro j _
    have ha : Measurable (fun z : Space × Space ↦ radianPhase y (z.1 + z.2)) :=
      hp.comp (measurable_fst.add measurable_snd)
    refine (integrable_const (C * D)).mono' (ha.mul
      (((hqm j).comp measurable_fst).mul ((hfm j).comp measurable_snd))).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [norm_mul, norm_radianPhase, one_mul, norm_mul]
    exact mul_le_mul (hq _ _) (hf _ _) (norm_nonneg _) ((norm_nonneg _).trans (hq 0 j))

/-- Reconstruction identifies the fast derivative and the two principal
products with a single frozen covariance symbol. The adjoint amplitude
is reconstructed separately, so its Fourier shifts need not coincide
with those of the generator. -/
theorem weylShiftSymbol_frozen_covariance
    {μ ν νstar : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsFiniteMeasure νstar] (q qθ f fstar : Space → Space → Mat)
    (y ξ : Space) (Q Qθ A : Mat)
    (hQ : ∀ i j, weylShiftSymbol μ (fun z η ↦ q z η i j) y ξ = Q i j)
    (hQθ : ∀ i j, weylShiftSymbol μ (fun z η ↦ qθ z η i j) y ξ = Qθ i j)
    (hA : ∀ i j, weylShiftSymbol ν (fun z η ↦ f z η i j) y ξ = A i j)
    (hAstar : ∀ i j, weylShiftSymbol νstar (fun z η ↦ fstar z η i j) y ξ = (star A) i j)
    {C D Dstar : ℝ} (hq : ∀ z i j, ‖q z ξ i j‖ ≤ C) (hf : ∀ z i j, ‖f z ξ i j‖ ≤ D)
    (hstar : ∀ z i j, ‖fstar z ξ i j‖ ≤ Dstar)
    (hqm : ∀ i j, Measurable (fun z ↦ q z ξ i j))
    (hfm : ∀ i j, Measurable (fun z ↦ f z ξ i j))
    (hstarm : ∀ i j, Measurable (fun z ↦ fstar z ξ i j)) (i l : Fin 2) :
    weylShiftSymbol μ (fun z η ↦ qθ z η i l) y ξ +
      (weylPairShiftSymbol νstar μ (fun z η ↦ (fstar z.1 η * q z.2 η) i l) y ξ +
        weylPairShiftSymbol μ ν (fun z η ↦ (q z.1 η * f z.2 η) i l) y ξ) =
    (Qθ + (star A * Q + Q * A)) i l := by
  rw [hQθ,
    weylPairShiftSymbol_matrix_principal_product fstar q y ξ i l
      (fun z j ↦ hstar z i j) (fun z j ↦ hq z j l) (hstarm i) (fun j ↦ hqm j l),
    weylPairShiftSymbol_matrix_principal_product q f y ξ i l
      (fun z j ↦ hq z i j) (fun z j ↦ hf z j l) (hqm i) (fun j ↦ hfm j l)]
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.add_apply, hAstar, hQ, hA]

/-- The row of an ordered matrix Weyl product after subtracting the
quantization of its principal matrix product. -/
@[expose] noncomputable def frozenWeylProductDefect (μ ν : Measure Space)
    (q f : Space → Space → Mat) (u : Fin 2 → Space → ℂ) (i : Fin 2) (x : Space) : ℂ :=
  ∑ j, ∑ l, (weylFourierOp μ (fun z ξ ↦ q z ξ i j)
    (weylFourierOp ν (fun z ξ ↦ f z ξ j l) (u l)) x -
      weylPairIntegral μ ν (fun z ξ ↦ q z.1 ξ i j * f z.2 ξ j l) (u l) x)

/-- The matrix Weyl action in physical Fourier coordinates, evaluated on
the two scalar input representatives. -/
@[expose] noncomputable def frozenWeylMatrixAction (μ : Measure Space)
    (q : Space → Space → Mat) (u : Fin 2 → Space → ℂ) (i : Fin 2) (x : Space) : ℂ :=
  ∑ j, weylFourierOp μ (fun z ξ ↦ q z ξ i j) (u j) x

/-- The individual entry defects add to the exact difference between
matrix composition and quantization of the principal matrix product. -/
theorem frozenWeylProductDefect_eq
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (q f : Space → Space → Mat) (u : Fin 2 → Space → ℂ) (i : Fin 2) (x : Space)
    {C D B : ℝ}
    (hq : ∀ z ξ j, ‖q z ξ i j‖ ≤ C) (hf : ∀ z ξ j l, ‖f z ξ j l‖ ≤ D)
    (hqm : ∀ j, Measurable (Function.uncurry fun z ξ ↦ q z ξ i j))
    (hfm : ∀ j l, Measurable (Function.uncurry fun z ξ ↦ f z ξ j l))
    (hu : ∀ l, Measurable (u l)) (hub : ∀ l ξ, ‖u l ξ‖ ≤ B) :
    frozenWeylProductDefect μ ν q f u i x =
      frozenWeylMatrixAction μ q (frozenWeylMatrixAction ν f u) i x -
        ∑ l, weylPairIntegral μ ν (fun z ξ ↦ (q z.1 ξ * f z.2 ξ) i l) (u l) x := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hq 0 0 0)
  have hD : 0 ≤ D := (norm_nonneg _).trans (hf 0 0 0 0)
  have houter (j l : Fin 2) : Integrable (fun z ↦
      q z (x - (1 / 2 : ℝ) • z) i j *
        weylFourierOp ν (fun z ξ ↦ f z ξ j l) (u l) (x - z)) μ := by
    have h := integrable_weyl_compose_integrand (μ := μ) (ν := ν) (m := 0) (n := 0)
      (hqm j) (hfm j l) (hu l) hC hD
      (fun z ξ ↦ by simpa only [pow_zero, mul_one] using hq z ξ j)
      (fun z ξ ↦ by simpa only [pow_zero, mul_one] using hf z ξ j l)
      (hub l) (by simpa only [Nat.zero_add, pow_zero] using integrable_const (1 : ℝ))
      (by simpa only [pow_zero] using integrable_const (1 : ℝ)) x
    have hmid (z w : Space) :
        x - (1 / 2 : ℝ) • (z + w) + (1 / 2 : ℝ) • w = x - (1 / 2 : ℝ) • z := by module
    have hmid' (z w : Space) :
        x - (1 / 2 : ℝ) • (z + w) - (1 / 2 : ℝ) • z = x - z - (1 / 2 : ℝ) • w := by module
    simpa only [weylComposeAmplitude, weylFourierOp, hmid, hmid', sub_add_eq_sub_sub,
      ← integral_const_mul, mul_assoc] using h.integral_prod_left
  have hprincipal (j l : Fin 2) : Integrable (fun p : Space × Space ↦
      q p.1 (x - (1 / 2 : ℝ) • (p.1 + p.2)) i j *
        f p.2 (x - (1 / 2 : ℝ) • (p.1 + p.2)) j l * u l (x - (p.1 + p.2))) (μ.prod ν) := by
    let m (p : Space × Space) := x - (1 / 2 : ℝ) • (p.1 + p.2)
    have hqarg : Measurable (fun p : Space × Space ↦ (p.1, m p)) := by dsimp [m]; fun_prop
    have hfarg : Measurable (fun p : Space × Space ↦ (p.2, m p)) := by dsimp [m]; fun_prop
    have huarg : Measurable (fun p : Space × Space ↦ x - (p.1 + p.2)) := by fun_prop
    refine (integrable_const (C * D * B)).mono' ?_ (.of_forall fun p ↦ ?_)
    · exact ((((hqm j).comp hqarg).mul ((hfm j l).comp hfarg)).mul
        ((hu l).comp huarg)).aestronglyMeasurable
    · simp only [norm_mul]
      exact mul_le_mul (mul_le_mul (hq _ _ _) (hf _ _ _ _) (norm_nonneg _) hC)
        (hub _ _) (norm_nonneg _) (mul_nonneg hC hD)
  have hprod j : weylFourierOp μ (fun z ξ ↦ q z ξ i j) (frozenWeylMatrixAction ν f u j) x =
      ∑ l, weylFourierOp μ (fun z ξ ↦ q z ξ i j)
        (weylFourierOp ν (fun z ξ ↦ f z ξ j l) (u l)) x := by
    conv_lhs => unfold weylFourierOp frozenWeylMatrixAction
    simp_rw [Finset.mul_sum]
    exact integral_finsetSum Finset.univ (fun l _ ↦ houter j l)
  have hz l : weylPairIntegral μ ν (fun z ξ ↦ (q z.1 ξ * f z.2 ξ) i l) (u l) x =
      ∑ j, weylPairIntegral μ ν (fun z ξ ↦ q z.1 ξ i j * f z.2 ξ j l) (u l) x := by
    simp only [weylPairIntegral, Matrix.mul_apply]
    simp_rw [Finset.sum_mul]
    exact integral_finsetSum Finset.univ (fun j _ ↦ hprincipal j l)
  simp only [frozenWeylProductDefect, frozenWeylMatrixAction, hprod, hz, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun j l ↦
    weylPairIntegral μ ν (fun z ξ ↦ q z.1 ξ i j * f z.2 ξ j l) (u l) x)]

/-- The Fourier row of the covariance defect. Both ordered products
use the common midpoint convention, and the drift is scaled after forming
its commutator. -/
@[expose] noncomputable def frozenWeylCovarianceDefect (μ ν : Measure Space)
    (q f fstar : Space → Space → Mat) (u : Fin 2 → Space → ℂ)
    (H : ℝ) (c : Space → ℂ) (i : Fin 2) (x : Space) : ℂ :=
  frozenWeylProductDefect μ ν q f u i x + frozenWeylProductDefect ν μ fstar q u i x + H • c x

/-- The exact row uses the two matrix compositions from the differentiated
quadratic form. Their principal actions use the symbols of `QA` and
`A*Q` at the same midpoint. -/
theorem frozenWeylCovarianceDefect_eq
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (q f fstar : Space → Space → Mat) (u : Fin 2 → Space → ℂ)
    (H : ℝ) (c : Space → ℂ) (i : Fin 2) (x : Space)
    {C D Dstar B : ℝ} (hq : ∀ z ξ j l, ‖q z ξ j l‖ ≤ C)
    (hf : ∀ z ξ j l, ‖f z ξ j l‖ ≤ D) (hstar : ∀ z ξ j, ‖fstar z ξ i j‖ ≤ Dstar)
    (hqm : ∀ j l, Measurable (Function.uncurry fun z ξ ↦ q z ξ j l))
    (hfm : ∀ j l, Measurable (Function.uncurry fun z ξ ↦ f z ξ j l))
    (hstarm : ∀ j, Measurable (Function.uncurry fun z ξ ↦ fstar z ξ i j))
    (hu : ∀ l, Measurable (u l)) (hub : ∀ l ξ, ‖u l ξ‖ ≤ B) :
    frozenWeylCovarianceDefect μ ν q f fstar u H c i x =
      frozenWeylMatrixAction μ q (frozenWeylMatrixAction ν f u) i x +
        frozenWeylMatrixAction ν fstar (frozenWeylMatrixAction μ q u) i x + H • c x -
      ((∑ l, weylPairIntegral μ ν (fun z ξ ↦ (q z.1 ξ * f z.2 ξ) i l) (u l) x) +
        (∑ l, weylPairIntegral ν μ (fun z ξ ↦ (fstar z.1 ξ * q z.2 ξ) i l) (u l) x)) := by
  rw [frozenWeylCovarianceDefect,
    frozenWeylProductDefect_eq q f u i x (fun z ξ j ↦ hq z ξ i j) hf (hqm i) hfm hu hub,
    frozenWeylProductDefect_eq fstar q u i x hstar hq hstarm hqm hu hub]
  abel

/-- Summing the individual ordered Weyl-product defects over matrix entries
preserves strong convergence in the spacetime norm. -/
theorem tendsto_lpNorm_frozen_weyl_matrix_row_defect
    {τ : Measure ℝ} [SFinite τ] {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (q f : ℕ → ℝ → Space → Space → Mat) (u : Fin 2 → ℕ → ℝ × Space → ℂ) (i : Fin 2)
    (hq : ∀ n t j, WeylAmplitudeBounds (fun z ξ ↦ q n t z ξ i j) 0)
    (hf : ∀ n t j l, WeylAmplitudeBounds (fun z ξ ↦ f n t z ξ j l) 0)
    {C : ℝ} (hC : 0 ≤ C)
    (h₁ : ∀ n t j l, (hq n t j).C₀ * (hf n t j l).C₁ ≤ C)
    (h₂ : ∀ n t j l, (hq n t j).C₁ * (hf n t j l).C₀ ≤ C)
    (hqm : ∀ n j, Measurable (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2 i j))
    (hfm : ∀ n j l, Measurable (fun p : ℝ × Space × Space ↦ f n p.1 p.2.1 p.2.2 j l))
    (hu : ∀ l, free_of_bounded_frequencies (τ.prod volume) (u l))
    (hum : ∀ n l, Measurable (u l n))
    (hub : ∀ n t l, ∃ B : ℝ, ∀ x, ‖u l n (t, x)‖ ≤ B)
    (hm : Integrable (fun z : Space × Space ↦
      ((2 * japaneseBracket z.1) * ‖z.1‖ + (2 * japaneseBracket z.2) * ‖z.2‖) *
        (2 * japaneseBracket (z.1 + z.2))) (μ.prod ν)) :
    let r := fun n (p : ℝ × Space) ↦
      frozenWeylProductDefect μ ν (q n p.1) (f n p.1) (fun l x ↦ u l n (p.1, x)) i p.2
    (∀ n, MemLp (r n) 2 (τ.prod volume)) ∧
      Tendsto (fun n ↦ lpNorm (r n) 2 (τ.prod volume)) atTop (𝓝 0) := by
  intro r
  let d := fun j l n (p : ℝ × Space) ↦
    weylFourierOp μ (fun z ξ ↦ q n p.1 z ξ i j)
      (weylFourierOp ν (fun z ξ ↦ f n p.1 z ξ j l) (fun x ↦ u l n (p.1, x))) p.2 -
    weylPairIntegral μ ν (fun z ξ ↦ q n p.1 z.1 ξ i j * f n p.1 z.2 ξ j l)
      (fun x ↦ u l n (p.1, x)) p.2
  have hd j l : (∀ n, MemLp (d j l n) 2 (τ.prod volume)) ∧
      Tendsto (fun n ↦ lpNorm (d j l n) 2 (τ.prod volume)) atTop (𝓝 0) :=
    tendsto_lpNorm_frozen_order_zero_product
      (fun n t ↦ hq n t j) (fun n t ↦ hf n t j l) hC
      (fun n t ↦ h₁ n t j l) (fun n t ↦ h₂ n t j l)
      (fun n ↦ hqm n j) (fun n ↦ hfm n j l) (hu l) (fun n ↦ hum n l)
      (fun n t ↦ hub n t l) hm
  have hm' n j : MemLp (∑ l, d j l n) 2 (τ.prod volume) :=
    memLp_finsetSum' _ fun l _ ↦ (hd j l).1 n
  have hr n : r n = ∑ j, ∑ l, d j l n := by
    funext p
    simp only [r, d, frozenWeylProductDefect, Finset.sum_apply]
  refine ⟨fun n ↦ hr n ▸ memLp_finsetSum' _ (fun j _ ↦ hm' n j), ?_⟩
  have hb n : lpNorm (r n) 2 (τ.prod volume) ≤
      ∑ j, ∑ l, lpNorm (d j l n) 2 (τ.prod volume) := by
    rw [hr n]
    refine (lpNorm_sum_le (fun j _ ↦ hm' n j) (by norm_num)).trans ?_
    exact Finset.sum_le_sum fun j _ ↦ lpNorm_sum_le (fun l _ ↦ (hd j l).1 n) (by norm_num)
  refine squeeze_zero (fun _ ↦ lpNorm_nonneg) hb ?_
  simpa only [Finset.sum_const_zero] using
    (tendsto_finsetSum Finset.univ fun j _ ↦ tendsto_finsetSum Finset.univ fun l _ ↦ (hd j l).2)

/-- The two ordered defects of the frozen matrix test and the scaled
drift commutator form a strongly vanishing row. The adjoint amplitude is
the Fourier amplitude of the pointwise adjoint generator symbol. -/
theorem tendsto_lpNorm_frozen_weyl_covariance_row
    {τ : Measure ℝ} [SFinite τ] {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (q f fstar : ℕ → ℝ → Space → Space → Mat) (u : Fin 2 → ℕ → ℝ × Space → ℂ)
    (i : Fin 2) {H : ℕ → ℝ → ℝ} {v : ℕ → ℝ × Space → ℂ}
    {δ : ℕ → ℝ} {C B : ℝ}
    (hq : ∀ n t j l, WeylAmplitudeBounds (fun z ξ ↦ q n t z ξ j l) 0)
    (hf : ∀ n t j l, WeylAmplitudeBounds (fun z ξ ↦ f n t z ξ j l) 0)
    (hstar : ∀ n t j, WeylAmplitudeBounds (fun z ξ ↦ fstar n t z ξ i j) 0)
    (hC : 0 ≤ C)
    (h₁ : ∀ n t j l, (hq n t i j).C₀ * (hf n t j l).C₁ ≤ C)
    (h₂ : ∀ n t j l, (hq n t i j).C₁ * (hf n t j l).C₀ ≤ C)
    (h₃ : ∀ n t j l, (hstar n t j).C₀ * (hq n t j l).C₁ ≤ C)
    (h₄ : ∀ n t j l, (hstar n t j).C₁ * (hq n t j l).C₀ ≤ C)
    (hqm : ∀ n j l, Measurable (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2 j l))
    (hfm : ∀ n j l, Measurable (fun p : ℝ × Space × Space ↦ f n p.1 p.2.1 p.2.2 j l))
    (hstarm : ∀ n j, Measurable (fun p : ℝ × Space × Space ↦ fstar n p.1 p.2.1 p.2.2 i j))
    (hu : ∀ l, free_of_bounded_frequencies (τ.prod volume) (u l))
    (hum : ∀ n l, Measurable (u l n))
    (hub : ∀ n t l, ∃ B : ℝ, ∀ x, ‖u l n (t, x)‖ ≤ B)
    (hm : Integrable (fun z : Space × Space ↦
      ((2 * japaneseBracket z.1) * ‖z.1‖ + (2 * japaneseBracket z.2) * ‖z.2‖) *
        (2 * japaneseBracket (z.1 + z.2))) (μ.prod ν))
    (hδ : ∀ n, 0 ≤ δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (hHm : ∀ n, Measurable (H n))
    (hH : ∀ n, ∀ᵐ t ∂τ.prod (volume : Measure Space), |H n t.1| ≤ δ n)
    (hv : ∀ n, MemLp (v n) 2 (τ.prod volume))
    (hbound : ∀ n, lpNorm (v n) 2 (τ.prod volume) ≤ B) :
    let r := fun n (p : ℝ × Space) ↦
      frozenWeylCovarianceDefect μ ν (q n p.1) (f n p.1) (fstar n p.1)
        (fun l x ↦ u l n (p.1, x)) (H n p.1) (fun x ↦ v n (p.1, x)) i p.2
    (∀ n, MemLp (r n) 2 (τ.prod volume)) ∧
      Tendsto (fun n ↦ lpNorm (r n) 2 (τ.prod volume)) atTop (𝓝 0) := by
  intro r
  have hm' : Integrable (fun z : Space × Space ↦
      ((2 * japaneseBracket z.1) * ‖z.1‖ + (2 * japaneseBracket z.2) * ‖z.2‖) *
      (2 * japaneseBracket (z.1 + z.2))) (ν.prod μ) := by
    simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap, add_comm] using hm.swap
  obtain ⟨hR, hRl⟩ := tendsto_lpNorm_frozen_weyl_matrix_row_defect q f u i
    (fun n t j ↦ hq n t i j) hf hC h₁ h₂ (fun n j ↦ hqm n i j) hfm hu hum hub hm
  obtain ⟨hL, hLl⟩ := tendsto_lpNorm_frozen_weyl_matrix_row_defect fstar q u i
    hstar hq hC h₃ h₄ hstarm hqm hu hum hub hm'
  obtain ⟨hD, hDl⟩ := tendsto_lpNorm_frozen_scaled_commutator hδ hδlim hHm hH hv hbound
  refine ⟨fun n ↦ ((hR n).add (hL n)).add (hD n), ?_⟩
  let rR := fun n (p : ℝ × Space) ↦
    frozenWeylProductDefect μ ν (q n p.1) (f n p.1) (fun l x ↦ u l n (p.1, x)) i p.2
  let rL := fun n (p : ℝ × Space) ↦
    frozenWeylProductDefect ν μ (fstar n p.1) (q n p.1) (fun l x ↦ u l n (p.1, x)) i p.2
  let rD := fun n (p : ℝ × Space) ↦ H n p.1 • v n p
  have hLim : Tendsto (fun n ↦ lpNorm (rR n) 2 (τ.prod volume) +
      lpNorm (rL n) 2 (τ.prod volume) + lpNorm (rD n) 2 (τ.prod volume)) atTop (𝓝 0) := by
    simpa only [add_zero] using (hRl.add hLl).add hDl
  refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) hLim
  exact (lpNorm_add_le ((hR n).add (hL n)) (by norm_num)).trans
    (add_le_add_left (lpNorm_add_le (hR n) (by norm_num)) _)

/-- The two component Fourier realizations of a product defect transfer
their joint strong convergence to the time norm of the Hilbert vector. -/
theorem tendsto_lpNorm_frozen_matrix_of_rows
    {τ : Measure ℝ} [SFinite τ]
    {e : ℕ → ℝ → PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))}
    {r : Fin 2 → ℕ → ℝ × Space → ℂ}
    (hem : ∀ n, AEStronglyMeasurable (e n) τ)
    (hr : ∀ i n, MemLp (r i n) 2 (τ.prod volume))
    (hlim : ∀ i, Tendsto (fun n ↦ lpNorm (r i n) 2 (τ.prod volume)) atTop (𝓝 0))
    (he : ∀ n i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), (e n t i) x = r i n (t, x)) :
    (∀ n, MemLp (e n) 2 τ) ∧ Tendsto (fun n ↦ lpNorm (e n) 2 τ) atTop (𝓝 0) := by
  let normRow (i : Fin 2) (n : ℕ) (t : ℝ) := lpNorm (fun x ↦ r i n (t, x)) 2 volume
  have hn i n : MemLp (normRow i n) 2 τ ∧
      lpNorm (normRow i n) 2 τ = lpNorm (r i n) 2 (τ.prod volume) :=
    lpNorm_frozen_slice_norm (hr i n)
  have hrow n i : ∀ᵐ t ∂τ, ‖e n t i‖ = normRow i n t :=
    (he n i).mono fun t ht ↦ by
      change ‖e n t i‖ = lpNorm (fun x ↦ r i n (t, x)) 2 volume
      rw [Lp.norm_def, ← toReal_eLpNorm, eLpNorm_congr_ae ht]
  have hdom n : ∀ᵐ t ∂τ, ‖e n t‖ ≤ (normRow 0 n + normRow 1 n) t := by
    filter_upwards [hrow n 0, hrow n 1] with t h₀ h₁
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two, h₀, h₁, Pi.add_apply]
    apply (Real.sqrt_le_left (add_nonneg lpNorm_nonneg lpNorm_nonneg)).2
    nlinarith only [mul_nonneg (show 0 ≤ normRow 0 n t from lpNorm_nonneg)
      (show 0 ≤ normRow 1 n t from lpNorm_nonneg)]
  have hsum n := (hn 0 n).1.add (hn 1 n).1
  refine ⟨fun n ↦ (hsum n).mono' (hem n) (hdom n), ?_⟩
  have hb n : lpNorm (e n) 2 τ ≤
      lpNorm (r 0 n) 2 (τ.prod volume) + lpNorm (r 1 n) 2 (τ.prod volume) := by
    rw [← (hn 0 n).2, ← (hn 1 n).2]
    refine le_trans ?_ (lpNorm_add_le (hn 0 n).1 (by norm_num))
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono (hsum n).eLpNorm_ne_top (eLpNorm_mono_ae_real (hem n) (hdom n))
  refine squeeze_zero (fun _ ↦ lpNorm_nonneg) hb ?_
  simpa only [add_zero] using (hlim 0).add (hlim 1)

end MatrixProducts

section Prelimit

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "E" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))
local notation "Op" => E →L[ℂ] E
local notation "⟪" u ", " v "⟫" => inner ℂ u v
local notation "μ[" a "," b "]" => volume.restrict (Ioc a b)

/-- The frozen pairing tends to zero for a localized evolution specified
on the operator domains. The Fourier realization of the applied defect
uses the two actual ordered Weyl products and the scaled drift commutator.
The same bounded linear quantization evaluates the test and its angle
and slow derivatives. -/
theorem tendsto_frozen_weyl_pairing
    {a b : ℝ} (hab : a ≤ b) {H H' θ : ℕ → ℝ → ℝ} {Y F : ℕ → ℝ → E}
    {δ : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hδ : ∀ n, 0 ≤ δ n)
    (hδlim : Tendsto δ atTop (𝓝 0))
    (hH : ∀ n t, t ∈ uIcc a b → HasDerivAt (H n) (H' n t) t)
    (hH₀ : ∀ n t, t ∈ uIcc a b → H n t ≠ 0)
    (hweight : ∀ n t, t ∈ Ioc a b → |H n t| ≤ δ n ∧ |H' n t| ≤ δ n)
    (hHm : ∀ n, Measurable (H n))
    (hH'm : ∀ n, AEStronglyMeasurable (H' n) (μ[a,b]))
    (hY : ∀ n, MemLp (Y n) 2 (μ[a,b])) (hF : ∀ n, MemLp (F n) 2 (μ[a,b]))
    (hsize : ∀ n, lpNorm (Y n) 2 (μ[a,b]) ≤ K ∧ lpNorm (F n) 2 (μ[a,b]) ≤ K)
    {L : ℕ → ℝ → Op} {v w : ℕ → ℝ → E}
    (hevol : ∀ n t, t ∈ uIcc a b →
      HasDerivAt (Y n) ((H n t)⁻¹ • v n t + F n t) t)
    (W : ℕ → V →L[ℝ] Op) (q : ℕ → ℝ × ℝ → V)
    (hcompat : ∀ n t, t ∈ uIcc a b →
      ⟪W n (q n (t, θ n t)) (Y n t), v n t⟫ = ⟪w n t, Y n t⟫ ∧
        (Y n t = 0 → v n t = 0) ∧ (W n (q n (t, θ n t)) (Y n t) = 0 → w n t = 0))
    (D : ℕ → ℝ → (ℝ × ℝ) →L[ℝ] V)
    (hq : ∀ n t, t ∈ uIcc a b → HasFDerivAt (q n) (D n t) (t, θ n t))
    (hθ : ∀ n t, t ∈ uIcc a b → HasDerivAt (θ n) (H n t)⁻¹ t)
    (hs : ∀ n, tsupport (fun t ↦ q n (t, θ n t)) ⊆ Ioo a b)
    {M N J B : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hJ : 0 ≤ J)
    (hW : ∀ n, ‖W n‖ ≤ M)
    (hqm : ∀ n, AEStronglyMeasurable (fun t ↦ q n (t, θ n t)) (μ[a,b]))
    (hqBound : ∀ n t, t ∈ Ioc a b → ‖q n (t, θ n t)‖ ≤ J)
    (hslow : ∀ n, AEStronglyMeasurable (fun t ↦ D n t (1, 0)) (μ[a,b]))
    (hslowBound : ∀ n t, t ∈ Ioc a b → ‖D n t (1, 0)‖ ≤ N)
    (hLm : ∀ n, AEStronglyMeasurable (L n) (μ[a,b]))
    (hLBound : ∀ n t, t ∈ Ioc a b → ‖L n t‖ ≤ B)
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (qAmp AAmp AstarAmp : ℕ → ℝ → Space → Space → Matrix (Fin 2) (Fin 2) ℂ)
    (u : Fin 2 → ℕ → ℝ × Space → ℂ) {c : Fin 2 → ℕ → ℝ × Space → ℂ}
    (hqAmp : ∀ n t i j, WeylAmplitudeBounds (fun z ξ ↦ qAmp n t z ξ i j) 0)
    (hAAmp : ∀ n t i j, WeylAmplitudeBounds (fun z ξ ↦ AAmp n t z ξ i j) 0)
    (hAstarAmp : ∀ n t i j, WeylAmplitudeBounds (fun z ξ ↦ AstarAmp n t z ξ i j) 0)
    {Cprod Cdrift : ℝ} (hCprod : 0 ≤ Cprod)
    (h₁ : ∀ n t i j l, (hqAmp n t i j).C₀ * (hAAmp n t j l).C₁ ≤ Cprod)
    (h₂ : ∀ n t i j l, (hqAmp n t i j).C₁ * (hAAmp n t j l).C₀ ≤ Cprod)
    (h₃ : ∀ n t i j l, (hAstarAmp n t i j).C₀ * (hqAmp n t j l).C₁ ≤ Cprod)
    (h₄ : ∀ n t i j l, (hAstarAmp n t i j).C₁ * (hqAmp n t j l).C₀ ≤ Cprod)
    (hqmAmp : ∀ n i j, Measurable (fun p : ℝ × Space × Space ↦ qAmp n p.1 p.2.1 p.2.2 i j))
    (hAmAmp : ∀ n i j, Measurable (fun p : ℝ × Space × Space ↦ AAmp n p.1 p.2.1 p.2.2 i j))
    (hAstarmAmp : ∀ n i j,
      Measurable (fun p : ℝ × Space × Space ↦ AstarAmp n p.1 p.2.1 p.2.2 i j))
    (hu : ∀ i, free_of_bounded_frequencies ((μ[a,b]).prod volume) (u i))
    (hum : ∀ n i, Measurable (u i n))
    (hub : ∀ n t i, ∃ B : ℝ, ∀ x, ‖u i n (t, x)‖ ≤ B)
    (hshift : Integrable (fun z : Space × Space ↦
      ((2 * japaneseBracket z.1) * ‖z.1‖ + (2 * japaneseBracket z.2) * ‖z.2‖) *
        (2 * japaneseBracket (z.1 + z.2))) (μ.prod ν))
    (hc : ∀ i n, MemLp (c i n) 2 ((μ[a,b]).prod volume))
    (hcBound : ∀ i n, lpNorm (c i n) 2 ((μ[a,b]).prod volume) ≤ Cdrift)
    (hrows :
      let e := fun n t ↦ W n (D n t (0, 1)) (Y n t) + w n t +
        W n (q n (t, θ n t)) (v n t) - L n t (Y n t)
      (∀ n, AEStronglyMeasurable (e n) (μ[a,b])) ∧
        ∀ n i, ∀ᵐ t ∂μ[a,b], ∀ᵐ x ∂(volume : Measure Space),
          (e n t i) x = frozenWeylCovarianceDefect μ ν (qAmp n t) (AAmp n t) (AstarAmp n t)
            (fun l x ↦ u l n (t, x)) (H n t) (fun x ↦ c i n (t, x)) i x) :
    Tendsto (fun n ↦ ∫ t in a..b, ⟪Y n t, L n t (Y n t)⟫) atTop (𝓝 0) := by
  let Q n t := W n (q n (t, θ n t))
  let T n t := W n (D n t (0, 1))
  let e := fun n t ↦ T n t (Y n t) + w n t + Q n t (v n t) - L n t (Y n t)
  obtain ⟨G, hG⟩ := exists_bounded_substitute_on (s := fun _ ↦ uIcc a b) hcompat
  have hevolG n t (ht : t ∈ uIcc a b) :
      HasDerivAt (Y n) ((H n t)⁻¹ • G n t (Y n t) + F n t) t := by
    rw [(hG n t ht).1]
    exact hevol n t ht
  let eG := fun n t ↦ T n t (Y n t) + (G n t).adjoint (Q n t (Y n t)) +
    Q n t (G n t (Y n t)) - L n t (Y n t)
  have heG n : eG n =ᵐ[μ[a,b]] e n := (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
    obtain ⟨hv, hw⟩ := hG n t (Icc_subset_uIcc (Ioc_subset_Icc_self ht))
    simp only [eG, e, hv, show (G n t).adjoint (Q n t (Y n t)) = w n t from hw]
  let endpoint := fun n ↦ ‖⟪Y n b, H n b • Q n b (Y n b)⟫ -
    ⟪Y n a, H n a • Q n a (Y n a)⟫‖
  obtain ⟨R, C, hC, hRm, hRb, hQderiv, hend⟩ :=
    frozen_weyl_time_test_of_quantization (Y := Y) (a := fun _ ↦ a) (b := fun _ ↦ b)
      W q D hq hθ hs hM hN hW hslow hslowBound
  have hHprod n : ∀ᵐ t ∂(μ[a,b]).prod (volume : Measure Space), |H n t.1| ≤ δ n :=
    (Measure.quasiMeasurePreserving_fst (μ := μ[a,b]) (ν := (volume : Measure Space))).ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ (hweight n t ht).1)
  have hrow i := tendsto_lpNorm_frozen_weyl_covariance_row qAmp AAmp AstarAmp u i
    hqAmp hAAmp (fun n t j ↦ hAstarAmp n t i j) hCprod
    (fun n t j l ↦ h₁ n t i j l) (fun n t j l ↦ h₂ n t i j l)
    (fun n t j l ↦ h₃ n t i j l) (fun n t j l ↦ h₄ n t i j l)
    hqmAmp hAmAmp (fun n j ↦ hAstarmAmp n i j) hu hum hub hshift hδ hδlim
    hHm hHprod (hc i) (hcBound i)
  have hd := tendsto_lpNorm_frozen_matrix_of_rows (e := e) hrows.1
    (fun i ↦ (hrow i).1) (fun i ↦ (hrow i).2) hrows.2
  have hQb n t (ht : t ∈ Ioc a b) : ‖Q n t‖ ≤ M * J :=
    ((W n).le_opNorm _).trans (mul_le_mul (hW n) (hqBound n t ht) (norm_nonneg _) hM)
  have hQm n : AEStronglyMeasurable (Q n) (μ[a,b]) :=
    (W n).continuous.comp_aestronglyMeasurable (hqm n)
  have hLY n : MemLp (fun t ↦ L n t (Y n t)) 2 (μ[a,b]) := by
    refine ((hY n).norm.const_smul B).mono' ?_ ?_
    · exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((hLm n).prodMk (hY n).aestronglyMeasurable)
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
        ((L n t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hLBound n t ht) (norm_nonneg _))
  have hb n : ‖∫ t in a..b, ⟪Y n t, L n t (Y n t)⟫‖ ≤
      endpoint n + K * (lpNorm (e n) 2 (μ[a,b]) + δ n * (((M * J + C) + 2 * (M * J)) * K)) := by
    have hb₁ := norm_integral_frozen_principal_le hab (hδ n) (mul_nonneg hM hJ) hC
      (hH n) (hH₀ n) (hevolG n) (hQderiv n) (hweight n)
      (fun t ht ↦ ⟨hQb n t ht, hRb n t ht⟩)
      (hHm n).aestronglyMeasurable (hH'm n) (hQm n) (hRm n) (hY n) (hF n) (hLY n)
      ((memLp_congr_ae (heG n)).2 (hd.1 n))
    change _ ≤ endpoint n + lpNorm (Y n) 2 (μ[a,b]) * (lpNorm (eG n) 2 (μ[a,b]) +
      δ n * (M * J + C) * lpNorm (Y n) 2 (μ[a,b]) +
      2 * δ n * (M * J) * lpNorm (F n) 2 (μ[a,b])) at hb₁
    have hnorm : lpNorm (eG n) 2 (μ[a,b]) = lpNorm (e n) 2 (μ[a,b]) := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae (heG n)]
    rw [hnorm] at hb₁
    refine hb₁.trans (add_le_add_right ?_ (endpoint n))
    have h₀ : 0 ≤ δ n * (M * J + C) := mul_nonneg (hδ n) (add_nonneg (mul_nonneg hM hJ) hC)
    have h₁ : 0 ≤ 2 * δ n * (M * J) :=
      mul_nonneg (mul_nonneg (by norm_num) (hδ n)) (mul_nonneg hM hJ)
    refine (mul_le_mul (hsize n).1 (add_le_add (add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_left (hsize n).1 h₀))
      (mul_le_mul_of_nonneg_left (hsize n).2 h₁)) ?_ hK).trans_eq (by ring)
    exact add_nonneg (add_nonneg lpNorm_nonneg (mul_nonneg h₀ lpNorm_nonneg))
      (mul_nonneg h₁ lpNorm_nonneg)
  have hlimit : Tendsto (fun n ↦ endpoint n +
      K * (lpNorm (e n) 2 (μ[a,b]) + δ n * (((M * J + C) + 2 * (M * J)) * K))) atTop (𝓝 0) := by
    change Tendsto endpoint atTop (𝓝 0) at hend
    simpa only [zero_mul, add_zero, mul_zero] using
      hend.add ((hd.2.add (hδlim.mul_const (((M * J + C) + 2 * (M * J)) * K))).const_mul K)
  exact squeeze_zero_norm hb hlimit

/-- The extracted matrix pairing of the principal frozen symbol vanishes
when its actual prelimit Weyl pairing tends to zero. -/
theorem frozen_matrix_pairing_eq_zero_of_weyl_limit
    {X : Type*} [TopologicalSpace X]
    (Λ : C(X, Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] ℝ)
    (Q Qθ A : C(X, Matrix (Fin 2) (Fin 2) ℂ)) {p : ℕ → ℂ}
    (h₀ : Tendsto p atTop (𝓝 0))
    (hmeasure : Tendsto (fun n ↦ (p n).re) atTop (𝓝 (Λ (Qθ + (star A * Q + Q * A))))) :
    Λ (Qθ + (star A * Q + Q * A)) = 0 := by
  exact tendsto_nhds_unique hmeasure (Complex.continuous_re.continuousAt.tendsto.comp h₀)

end Prelimit

section MatrixMeasure

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

/-- The real trace pairing with the matrix measure obtained from the four
polarization measures. Each scalar integrand pairs the test with the
matrix associated with the corresponding coordinate measure. -/
@[expose] noncomputable def weylMatrixMeasureTraceIntegral
    {X : Type*} [MeasurableSpace X] (μ : Fin 4 → Measure X) (B : X → Mat) : ℝ :=
  ∑ j, ∫ x, (Matrix.trace (B x * weylPolarizationMatrix (Pi.single j 1))).re ∂(μ j)

/-- On an indicator times a constant matrix the trace integral is the
trace against the matrix mass of that set. -/
theorem weylMatrixMeasureTraceIntegral_indicator
    {X : Type*} [MeasurableSpace X] (μ : Fin 4 → Measure X) (B : Mat)
    (S : Set X) (hS : MeasurableSet S) :
    weylMatrixMeasureTraceIntegral μ (S.indicator (fun _ ↦ B)) =
      (Matrix.trace (B * weylMatrixMeasure μ S)).re := by
  classical
  unfold weylMatrixMeasureTraceIntegral
  have he (j : Fin 4) :
      (fun x ↦ (Matrix.trace (S.indicator (fun _ ↦ B) x *
        weylPolarizationMatrix (Pi.single j 1))).re) =
      S.indicator (fun _ ↦ (Matrix.trace (B * weylPolarizationMatrix (Pi.single j 1))).re) := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx]
  simp_rw [he, integral_indicator hS, setIntegral_const, smul_eq_mul]
  simp [weylMatrixMeasure, weylPolarizationMatrix, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_succ, Pi.single_apply, Complex.mul_re, Complex.add_re]
  ring

/-- Componentwise convergence of the extracted polarizations identifies
the limit of the real Weyl trace pairing. -/
theorem weylMatrixMeasureTraceIntegral_eq_zero
    {X : Type*} [MeasurableSpace X] (μ : Fin 4 → Measure X)
    (Q Qθ A : X → Mat) {p : ℕ → ℂ} {L : ℕ → Fin 4 → ℝ}
    (h₀ : Tendsto p atTop (𝓝 0)) (hp : ∀ n, (p n).re = ∑ j, L n j)
    (hL : ∀ j, Tendsto (fun n ↦ L n j) atTop
      (𝓝 (∫ x, (Matrix.trace ((Qθ x + (star (A x) * Q x + Q x * A x)) *
        weylPolarizationMatrix (Pi.single j 1))).re ∂(μ j)))) :
    weylMatrixMeasureTraceIntegral μ (fun x ↦ Qθ x + (star (A x) * Q x + Q x * A x)) = 0 := by
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin 4)) fun j _ ↦ hL j
  have h' := h.congr (fun n ↦ (hp n).symm)
  exact tendsto_nhds_unique h' (Complex.continuous_re.continuousAt.tendsto.comp h₀)

end MatrixMeasure

end NLW
