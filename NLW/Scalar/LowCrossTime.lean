module

public import NLW.Scalar.LowFourierTransport
public import NLW.Scalar.HighSignedGenerator
public import NLW.Scalar.WeylGradientMeasure

import NLW.Scalar.TerminalMoment
import NLW.Scalar.FourierField
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Time differentiation of low cross Weyl tests -/

public section

open Filter MeasureTheory Set
open scoped Topology FourierTransform ContDiff

namespace NLW

/-- Time derivative of the cross denominator at fixed spatial position and physical covector.
The two derivatives of the scaled frequency come from the scale and the metric dispersion. -/
theorem hasDerivAt_lowCrossDenominator {H lam b : ℝ → ℝ} {a H' lam' b' j t : ℝ}
    (hH : HasDerivAt H H' a) (hlam : HasDerivAt lam lam' a)
    (hb : HasDerivAt b b' (H a * lam a)) :
    HasDerivAt (fun s ↦ lam s * ((j - t) * b (H s * lam s)))
      (lam' * ((j - t) * b (H a * lam a)) +
        lam a * ((j - t) * (b' * (H' * lam a + H a * lam')))) a := by
  have hk : HasDerivAt (fun s ↦ H s * lam s) (H' * lam a + H a * lam') a :=
    hH.mul hlam
  exact hlam.mul ((hb.comp a hk).const_mul (j - t))

/-- Quotient differentiation for the actual constant-harmonic cross test with the scaled
Bloch quotient in its denominator. The derivative is taken with both spatial arguments fixed. -/
theorem hasDerivAt_lowWeylCrossTest
    {H b : ℝ → ℝ} {lam : ℝ → Space → Space → ℝ} {Q : ℝ → Space → Space → ℂ}
    {a H' lam' b' j t : ℝ} {Q' : ℂ} {y ξ : Space}
    (hH : HasDerivAt H H' a) (hlam : HasDerivAt (fun s ↦ lam s y ξ) lam' a)
    (hb : HasDerivAt b b' (H a * lam a y ξ))
    (hQ : HasDerivAt (fun s ↦ Q s y ξ) Q' a)
    (hlam₀ : lam a y ξ ≠ 0) (hjt : j ≠ t) (hb₀ : b (H a * lam a y ξ) ≠ 0) :
    let D := lam a y ξ * ((j - t) * b (H a * lam a y ξ))
    let D' := lam' * ((j - t) * b (H a * lam a y ξ)) +
      lam a y ξ * ((j - t) * (b' * (H' * lam a y ξ + H a * lam')))
    HasDerivAt (fun s ↦ lowWeylCrossTest j t (lam s)
      (fun x η ↦ b (H s * lam s x η)) (Q s) y ξ)
      ((Q' - (D' / D : ℝ) * Q a y ξ) / (D : ℂ)) a := by
  let D : ℝ → ℝ := fun s ↦ lam s y ξ * ((j - t) * b (H s * lam s y ξ))
  have hD₀ : D a ≠ 0 := mul_ne_zero hlam₀ (mul_ne_zero (sub_ne_zero.mpr hjt) hb₀)
  let D' := lam' * ((j - t) * b (H a * lam a y ξ)) +
    lam a y ξ * ((j - t) * (b' * (H' * lam a y ξ + H a * lam')))
  have hD : HasDerivAt D D' a := hasDerivAt_lowCrossDenominator hH hlam hb
  change HasDerivAt (fun s ↦ Q s y ξ / (D s : ℂ))
    ((Q' - (D' / D a : ℝ) * Q a y ξ) / (D a : ℂ)) a
  have hinv : HasDerivAt (fun s ↦ ((D s : ℂ)⁻¹))
      (-(D' : ℂ) * ((D a : ℂ) ^ 2)⁻¹) a := by
    simpa only [Pi.inv_apply, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_div, div_eq_mul_inv] using (hD.inv hD₀).ofReal_comp
  rw [show (fun s ↦ Q s y ξ / (D s : ℂ)) = (fun s ↦ Q s y ξ * (D s : ℂ)⁻¹)
    from funext fun s ↦ div_eq_mul_inv _ _]
  convert hQ.mul hinv using 1
  push_cast
  have hc : (D a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD₀
  field_simp [hc]
  ring

/-- An elliptic cross denominator supplies one power of inverse spatial frequency.
The relative derivative of the denominator preserves this gain after differentiation. -/
theorem norm_low_cross_quotients_le {D D' c M L B : ℝ} {Q Q' : ℂ} (ξ : Space)
    (hc : 0 < c) (hD : c * japaneseBracket ξ ≤ |D|)
    (hD' : |D'| ≤ M * |D|) (hQ : ‖Q‖ ≤ B) (hQ' : ‖Q'‖ ≤ L) :
    ‖Q / (D : ℂ)‖ ≤ (B / c) * japaneseBracket ξ ^ (-1 : ℝ) ∧
    ‖(Q' - (D' / D : ℝ) * Q) / (D : ℂ)‖ ≤
      ((L + M * B) / c) * japaneseBracket ξ ^ (-1 : ℝ) := by
  have hpos := (mul_pos hc (japaneseBracket_pos ξ)).trans_le hD
  have hrel : |D' / D| ≤ M := by
    rw [abs_div]
    exact (div_le_iff₀ hpos).2 hD'
  have hweight : |D|⁻¹ ≤ (c * japaneseBracket ξ)⁻¹ := by
    exact inv_anti₀ (mul_pos hc (japaneseBracket_pos ξ)) hD
  have bound (v : ℂ) (K : ℝ) (hv : ‖v‖ ≤ K) :
      ‖v / (D : ℂ)‖ ≤ (K / c) * japaneseBracket ξ ^ (-1 : ℝ) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv, Real.rpow_neg_one]
    calc
      _ ≤ K * (c * japaneseBracket ξ)⁻¹ :=
        mul_le_mul hv hweight (inv_nonneg.mpr hpos.le) ((norm_nonneg _).trans hv)
      _ = _ := by rw [mul_inv_rev, div_eq_mul_inv]; ring
  refine ⟨bound Q B hQ, bound _ _ ((norm_sub_le _ _).trans (add_le_add hQ' ?_))⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul hrel hQ (norm_nonneg _) ((abs_nonneg _).trans hrel)


/-- The first shift moment of the spatial Fourier decay envelope in radians. -/
private theorem integrable_lowCrossShiftWeight :
    Integrable (fun z : Space ↦
      japaneseBracket ((2 * Real.pi : ℝ)⁻¹ • z) ^ (-8 : ℤ) *
        (2 * japaneseBracket z)) radianShiftMeasure := by
  let k : ℝ := 2 * Real.pi
  have hk : 0 < k := mul_pos (by norm_num) Real.pi_pos
  let e := (Homeomorph.smulOfNeZero (α := Space) k hk.ne').toMeasurableEquiv
  change Integrable (fun z : Space ↦ japaneseBracket (k⁻¹ • z) ^ (-8 : ℤ) *
    (2 * japaneseBracket z)) (volume.map e)
  apply e.measurableEmbedding.integrable_map_iff.mpr
  change Integrable (fun x : Space ↦ japaneseBracket (k⁻¹ • (k • x)) ^ (-8 : ℤ) *
    (2 * japaneseBracket (k • x))) volume
  simp only [inv_smul_smul₀ hk.ne']
  have hj := (lipschitzWith_japaneseBracket (E := Space)).continuous
  have h₁ : Continuous (fun x : Space ↦ japaneseBracket x ^ (-8 : ℤ)) :=
    hj.zpow₀ _ (fun x ↦ Or.inl (japaneseBracket_pos x).ne')
  have hs : Continuous (fun x : Space ↦ k • x) := continuous_id.const_smul k
  have h₂ : Continuous (fun x : Space ↦ 2 * japaneseBracket (k • x)) :=
    continuous_const.mul (hj.comp hs)
  refine (integrable_japaneseBracket_neg_four.const_mul (2 * (1 + k))).mono'
    (h₁.mul h₂).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have hJ : japaneseBracket (k • x) ≤ (1 + k) * japaneseBracket x := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num)
      (mul_nonneg (by linarith only [hk]) (japaneseBracket_pos x).le)
    rw [mul_pow, japaneseBracket, Real.sq_sqrt (by positivity)]
    rw [japaneseBracket, Real.sq_sqrt (by positivity), norm_smul, Real.norm_of_nonneg hk.le,
      mul_pow]
    have hbase : k ^ 2 ≤ (1 + k) ^ 2 := by nlinarith only [hk]
    have hone : 1 ≤ (1 + k) ^ 2 := by nlinarith only [hk]
    nlinarith only [hone, mul_le_mul_of_nonneg_right hbase (sq_nonneg ‖x‖)]
  have hx := japaneseBracket_pos x
  rw [Real.norm_of_nonneg (mul_nonneg (zpow_nonneg hx.le _) (mul_nonneg (by norm_num) (japaneseBracket_pos (k • x)).le))]
  calc
    _ ≤ japaneseBracket x ^ (-8 : ℤ) * (2 * ((1 + k) * japaneseBracket x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ (by norm_num))
        (zpow_nonneg hx.le _)
    _ = (2 * (1 + k)) * japaneseBracket x ^ (-7 : ℤ) := by
      rw [show (-7 : ℤ) = -8 + 1 by decide, zpow_add_one₀ hx.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right₀ (one_le_japaneseBracket x) (by decide)) (by positivity)

/-- Spatial Fourier amplitude of the cross test, expressed in radians. -/
@[expose] noncomputable def lowCrossAmplitude (q : Space → Space → ℂ)
    (z ξ : Space) : ℂ :=
  windowSpatialFourier q ((2 * Real.pi : ℝ)⁻¹ • z) ξ


/-- Compact spatial support and the order-minus-one spatial symbol jets give an actual
radian Fourier amplitude bound with an even, integrable first-moment envelope. -/
theorem norm_lowCrossAmplitude_le_of_spatial_jets
    {K : Set Space} (hK : IsCompact K) {q : Space → Space → ℂ} {B : ℝ}
    (hq : ∀ ξ, ContDiff ℝ 8 (fun y ↦ q y ξ))
    (hs : ∀ ξ, tsupport (fun y ↦ q y ξ) ⊆ K)
    (hb : ∀ ξ n, n ≤ 8 → ∀ y,
      ‖iteratedFDeriv ℝ n (fun x ↦ q x ξ) y‖ ≤ B * japaneseBracket ξ ^ (-1 : ℝ))
    (z ξ : Space) :
    ‖lowCrossAmplitude q z ξ‖ ≤
      ((4112 * (9 * volume.real K)) * B *
        japaneseBracket ((2 * Real.pi : ℝ)⁻¹ • z) ^ (-8 : ℤ)) *
          japaneseBracket ξ ^ (-1 : ℝ) := by
  let l : Space := (2 * Real.pi : ℝ)⁻¹ • z
  have hcs : HasCompactSupport (fun y ↦ q y ξ) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hs ξ)
  have hI (n : ℕ) (hn : n ∈ Finset.range 9) :
      (∫ y, ‖iteratedFDeriv ℝ n (fun x ↦ q x ξ) y‖) ≤
        volume.real K * (B * japaneseBracket ξ ^ (-1 : ℝ)) := by
    have hn₈ : n ≤ 8 := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hm := (hq ξ).continuous_iteratedFDeriv (show (n : ℕ∞ω) ≤ 8 by exact_mod_cast hn₈)
    have hi := hm.integrable_of_hasCompactSupport (μ := volume) (hcs.iteratedFDeriv n)
    have hz (y : Space) (hy : y ∉ K) :
        ‖iteratedFDeriv ℝ n (fun x ↦ q x ξ) y‖ = 0 := by
      by_contra he
      exact hy (hs ξ (support_iteratedFDeriv_subset (𝕜 := ℝ) n
        (fun hzero ↦ he (by rw [hzero, norm_zero]))))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    simpa only [setIntegral_const, smul_eq_mul] using
      setIntegral_mono_on hi.norm.integrableOn
        (integrableOn_const (hK.measure_ne_top (μ := volume))) hK.measurableSet
        (fun y _ ↦ hb ξ n hn₈ y)
  have hdec := (japaneseBracket_pow_eight_mul_norm_fourier_le (hq ξ) hcs l).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hI) (by norm_num))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat] at hdec
  change ‖𝓕 (fun y ↦ q y ξ) l‖ ≤ _
  rw [zpow_neg, zpow_ofNat]
  calc
    _ ≤ (4112 * (9 * (volume.real K * (B * japaneseBracket ξ ^ (-1 : ℝ))))) /
          japaneseBracket l ^ (8 : ℕ) :=
      (le_div_iff₀ (pow_pos (japaneseBracket_pos l) _)).mpr
        (by simpa only [mul_comm (japaneseBracket l ^ (8 : ℕ))] using hdec)
    _ = _ := by change _ = _ * (japaneseBracket l ^ (8 : ℕ))⁻¹ * _; ring

/-- The midpoint shift amplitude of the Hilbert adjoint, in the same radian measure. -/
@[expose] noncomputable def lowCrossAdjointAmplitude (q : Space → Space → ℂ)
    (z ξ : Space) : ℂ :=
  star (q (-z) ξ)

private theorem radianShiftMeasure_map_neg :
    radianShiftMeasure.map (fun z : Space ↦ -z) = radianShiftMeasure := by
  unfold radianShiftMeasure
  have hs : Measurable (fun z : Space ↦ (2 * Real.pi : ℝ) • z) := by fun_prop
  rw [Measure.map_map measurable_neg hs]
  have he : Neg.neg ∘ (fun z : Space ↦ (2 * Real.pi : ℝ) • z) =
      (fun z : Space ↦ (2 * Real.pi : ℝ) • z) ∘ Neg.neg :=
    funext fun z ↦ (smul_neg _ z).symm
  rw [he, ← Measure.map_map hs measurable_neg, (Measure.measurePreserving_neg
    (volume : Measure Space)).map_eq]


/-- Joint measurability of the radian amplitude follows from measurability of the
physical symbol as a function of time, position and physical covector. -/
theorem measurable_lowCrossAmplitude {q : ℝ → Space → Space → ℂ}
    (hq : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2)) :
    Measurable (fun p : ℝ × Space × Space ↦ lowCrossAmplitude (q p.1) p.2.1 p.2.2) := by
  have hswap : Measurable (fun p : (ℝ × Space) × Space ↦ (p.1.1, p.2, p.1.2)) :=
    measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)
  have ha : Measurable (fun p : ℝ × Space × Space ↦
      ((p.1, p.2.2), (2 * Real.pi : ℝ)⁻¹ • p.2.1)) :=
    (measurable_fst.prodMk measurable_snd.snd).prodMk
      (measurable_snd.fst.fun_const_smul _)
  let f (p : (ℝ × Space) × Space) := q p.1.1 p.2 p.1.2
  have hf : Measurable f := hq.comp hswap
  change Measurable (fun p : ℝ × Space × Space ↦
    spatialFourierSlices f ((p.1, p.2.2), (2 * Real.pi : ℝ)⁻¹ • p.2.1))
  exact (measurable_spatialFourierSlices (w := f) hf).comp ha

/-- Uniform spatial jets of a compact order-minus-one family give joint square
integrability and a weighted norm bound for the Weyl action and its adjoint.
The constant is independent of the time measure. -/
theorem exists_lowCross_spacetime_bound {K : Set Space} (hK : IsCompact K)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {τ : Measure ℝ} [SFinite τ] {q : ℝ → Space → Space → ℂ},
      Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2) →
      (∀ a ξ, ContDiff ℝ 8 (fun y ↦ q a y ξ)) →
      (∀ a ξ, tsupport (fun y ↦ q a y ξ) ⊆ K) →
      (∀ a ξ n, n ≤ 8 → ∀ y,
        ‖iteratedFDeriv ℝ n (fun x ↦ q a x ξ) y‖ ≤ B * japaneseBracket ξ ^ (-1 : ℝ)) →
      ∀ {u : ℝ × Space → ℂ}, Measurable u → MemLp u 2 (τ.prod volume) →
      ∀ adj : Bool,
        let A := fun p : ℝ × Space × Space ↦
          if adj then lowCrossAdjointAmplitude (lowCrossAmplitude (q p.1)) p.2.1 p.2.2
          else lowCrossAmplitude (q p.1) p.2.1 p.2.2
        let v := timeWeylShiftIntegral radianShiftMeasure A u
        MemLp v 2 (τ.prod volume) ∧
          lpNorm v 2 (τ.prod volume) ≤
            C * lpNorm (spatialFourierWeight (-1) u) 2 (τ.prod volume) := by
  let I (z : Space) := (4112 * (9 * volume.real K)) * B *
    japaneseBracket ((2 * Real.pi : ℝ)⁻¹ • z) ^ (-8 : ℤ)
  let C := ∫ z, I z * (2 * japaneseBracket z) ∂radianShiftMeasure
  have hI₀ (z : Space) : 0 ≤ I z := by
    dsimp only [I]
    positivity
  have hi : Integrable (fun z ↦ I z * (2 * japaneseBracket z)) radianShiftMeasure := by
    simpa only [I, mul_assoc] using
      integrable_lowCrossShiftWeight.const_mul ((4112 * (9 * volume.real K)) * B)
  have hC : 0 ≤ C := integral_nonneg fun z ↦
    mul_nonneg (hI₀ z) (mul_nonneg (by norm_num) (japaneseBracket_pos z).le)
  let _ : SFinite radianShiftMeasure := by unfold radianShiftMeasure; infer_instance
  refine ⟨C, hC, ?_⟩
  intro τ hτ q hqm hq hs hb u hum hu adj
  let A (p : ℝ × Space × Space) :=
    if adj then lowCrossAdjointAmplitude (lowCrossAmplitude (q p.1)) p.2.1 p.2.2
    else lowCrossAmplitude (q p.1) p.2.1 p.2.2
  have hAm : Measurable A := by
    let F (p : ℝ × Space × Space) := lowCrossAmplitude (q p.1) p.2.1 p.2.2
    have hF : Measurable F := measurable_lowCrossAmplitude hqm
    cases adj
    · exact hF
    · let R (p : ℝ × Space × Space) := (p.1, -p.2.1, p.2.2)
      have hR : Measurable R :=
        measurable_fst.prodMk (measurable_snd.fst.neg.prodMk measurable_snd.snd)
      have hc : Measurable (star : ℂ → ℂ) := Complex.continuous_conj.measurable
      change Measurable ((star : ℂ → ℂ) ∘ F ∘ R)
      exact hc.comp (hF.comp hR)
  have hA (a : ℝ) (z ξ : Space) :
      ‖A (a, z, ξ)‖ ≤ I z * japaneseBracket ξ ^ (-1 : ℝ) := by
    cases adj
    · exact norm_lowCrossAmplitude_le_of_spatial_jets hK (hq a) (hs a) (hb a) z ξ
    · change ‖star (lowCrossAmplitude (q a) (-z) ξ)‖ ≤ _
      rw [norm_star]
      simpa only [I, smul_neg, japaneseBracket_neg] using
        norm_lowCrossAmplitude_le_of_spatial_jets hK (hq a) (hs a) (hb a) (-z) ξ
  have h := memLp_timeWeylShiftIntegral (ν := radianShiftMeasure) (τ := τ) (-1) (-1)
    hAm hum (.of_forall fun a ↦ .of_forall fun z ξ ↦ hA a z ξ)
    (by simpa only [sub_self, abs_zero, abs_neg, abs_one, zero_add, Real.rpow_one] using hi)
    hC (by simpa only [sub_self, abs_zero, abs_neg, abs_one, zero_add, Real.rpow_one]
      using (le_refl C))
    (memLp_spatialFourierWeight_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0) hu).1
  simpa only [sub_self, spatialFourierWeight_zero] using h

/-- Escape of bounded frequencies forces joint strong decay for both the Weyl test
and its adjoint. The same statement applies to the symbol of the time derivative. -/
theorem tendsto_lowCross_spacetime_of_free_of_bounded_frequencies
    {K : Set Space} (hK : IsCompact K) {B : ℝ} (hB : 0 ≤ B)
    {τ : Measure ℝ} [SFinite τ] {q : ℕ → ℝ → Space → Space → ℂ}
    (hqm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2))
    (hq : ∀ n a ξ, ContDiff ℝ 8 (fun y ↦ q n a y ξ))
    (hs : ∀ n a ξ, tsupport (fun y ↦ q n a y ξ) ⊆ K)
    (hb : ∀ n a ξ m, m ≤ 8 → ∀ y,
      ‖iteratedFDeriv ℝ m (fun x ↦ q n a x ξ) y‖ ≤ B * japaneseBracket ξ ^ (-1 : ℝ))
    {u : ℕ → ℝ × Space → ℂ} (hum : ∀ n, Measurable (u n))
    (hu : free_of_bounded_frequencies (τ.prod volume) u) (adj : Bool) :
    let v := fun n ↦ timeWeylShiftIntegral radianShiftMeasure
      (fun p : ℝ × Space × Space ↦
        if adj then lowCrossAdjointAmplitude (lowCrossAmplitude (q n p.1)) p.2.1 p.2.2
        else lowCrossAmplitude (q n p.1) p.2.1 p.2.2) (u n)
    (∀ n, MemLp (v n) 2 (τ.prod volume)) ∧
      Tendsto (fun n ↦ lpNorm (v n) 2 (τ.prod volume)) atTop (𝓝 0) := by
  intro v
  obtain ⟨C, hC, hbound⟩ := exists_lowCross_spacetime_bound hK hB
  have h (n : ℕ) := hbound (τ := τ) (hqm n) (hq n) (hs n) (hb n) (hum n) (hu.1 n) adj
  have hneg : (-1 : ℝ) < 0 := by norm_num
  have hlim := (free_of_bounded_frequencies_iff_tendsto_spatialFourierWeight
    hneg hu.1 hu.2.1).mp hu
  refine ⟨fun n ↦ (h n).1, squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ (h n).2) ?_⟩
  simpa only [mul_zero] using hlim.const_mul C


/-- Spatial Fourier transformation commutes with the time derivative at fixed physical
covector. A compact spatial support and a uniform zeroth jet suffice here. -/
theorem hasDerivAt_lowCrossAmplitude
    {K : Set Space} (hK : IsCompact K) {q qt : ℝ → Space → Space → ℂ}
    {a : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 a) {B : ℝ} (z ξ : Space)
    (hm : ∀ t, Measurable (fun y ↦ q t y ξ))
    (hmt : Measurable (fun y ↦ qt a y ξ))
    (hvan : ∀ t y, y ∉ K → q t y ξ = 0)
    (hvant : ∀ t ∈ s, ∀ y, y ∉ K → qt t y ξ = 0)
    (hb₀ : ∀ y, ‖q a y ξ‖ ≤ B)
    (hb₁ : ∀ t ∈ s, ∀ y, ‖qt t y ξ‖ ≤ B)
    (ht : ∀ t ∈ s, ∀ y, HasDerivAt (fun u ↦ q u y ξ) (qt t y ξ) t) :
    HasDerivAt (fun t ↦ lowCrossAmplitude (q t) z ξ) (lowCrossAmplitude (qt a) z ξ) a := by
  let l : Space := (2 * Real.pi : ℝ)⁻¹ • z
  let e (y : Space) : ℂ := Complex.exp ((-2 * Real.pi * inner ℝ y l : ℝ) * Complex.I)
  have he (y : Space) : ‖e y‖ = 1 := by
    dsimp only [e]
    rw [Complex.norm_exp, Complex.mul_re]
    simp
  have hem : Measurable e := by dsimp only [e, l]; fun_prop
  let J (y : Space) : ℝ := K.indicator (fun _ ↦ B) y
  have hJ : Integrable J := by
    rw [integrable_indicator_iff hK.measurableSet]
    exact integrableOn_const (hK.measure_ne_top (μ := volume))
  have hj₀ (y : Space) : ‖e y * q a y ξ‖ ≤ J y := by
    rw [norm_mul, he, one_mul]
    by_cases hy : y ∈ K
    · simpa only [J, indicator_of_mem hy] using hb₀ y
    · simp only [J, indicator_of_notMem hy, hvan a y hy, norm_zero, le_rfl]
  have hj₁ (t : ℝ) (hts : t ∈ s) (y : Space) : ‖e y * qt t y ξ‖ ≤ J y := by
    rw [norm_mul, he, one_mul]
    by_cases hy : y ∈ K
    · simpa only [J, indicator_of_mem hy] using hb₁ t hts y
    · simp only [J, indicator_of_notMem hy, hvant t hts y hy, norm_zero, le_rfl]
  have hmeas (t : ℝ) := (hem.mul (hm t)).aestronglyMeasurable (μ := volume)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun t y ↦ e y * q t y ξ) (F' := fun t y ↦ e y * qt t y ξ) hs
    (.of_forall hmeas) (hJ.mono' (hmeas a) (.of_forall hj₀))
    (hem.mul hmt).aestronglyMeasurable (.of_forall fun y t ht ↦ hj₁ t ht y) hJ
    (.of_forall fun y t ht' ↦ (ht t ht' y).const_mul (e y))
  simpa only [lowCrossAmplitude, windowSpatialFourier, Real.fourier_eq', smul_eq_mul, e, l]
    using h.2

/-- The derivative of the Weyl action on a fixed Fourier input is the action of
the differentiated amplitude. An integrable amplitude envelope supplies the
majorant in the midpoint integral. -/
theorem hasDerivAt_lowCrossWeylAction {μ : Measure Space}
    {q qt : ℝ → Space → Space → ℂ} {u : Space → ℂ}
    {a : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 a) (x : Space) {A : Space → ℝ} {B : ℝ}
    (hu : Measurable u) (hub : ∀ ξ, ‖u ξ‖ ≤ B)
    (hAm : Integrable A μ)
    (hm : ∀ t, Measurable (Function.uncurry (q t)))
    (hmt : Measurable (Function.uncurry (qt a)))
    (hq : ∀ z ξ, ‖q a z ξ‖ ≤ A z)
    (hqt : ∀ t ∈ s, ∀ z ξ, ‖qt t z ξ‖ ≤ A z)
    (ht : ∀ t ∈ s, ∀ z ξ, HasDerivAt (fun r ↦ q r z ξ) (qt t z ξ) t) :
    HasDerivAt (fun t ↦ weylFourierOp μ (q t) u x) (weylFourierOp μ (qt a) u x) a := by
  let U (z : Space) := u (x - z)
  let m (z : Space) := (z, x - (1 / 2 : ℝ) • z)
  have hU : Measurable U := hu.comp (measurable_const.sub measurable_id)
  have hM : Measurable m := measurable_id.prodMk (measurable_const.sub
    (measurable_id.fun_const_smul _))
  have h₀ (z : Space) : ‖q a (m z).1 (m z).2 * U z‖ ≤ A z * B := by
    rw [norm_mul]
    exact mul_le_mul (hq _ _) (hub _) (norm_nonneg _) ((norm_nonneg _).trans (hq z (m z).2))
  have h₁ (t : ℝ) (hts : t ∈ s) (z : Space) :
      ‖qt t (m z).1 (m z).2 * U z‖ ≤ A z * B := by
    rw [norm_mul]
    exact mul_le_mul (hqt t hts _ _) (hub _) (norm_nonneg _)
      ((norm_nonneg _).trans (hqt t hts z (m z).2))
  have hmeas (t : ℝ) := (((hm t).comp hM).mul hU).aestronglyMeasurable (μ := μ)
  have hmaj := hAm.mul_const B
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t z ↦ q t (m z).1 (m z).2 * U z)
    (F' := fun t z ↦ qt t (m z).1 (m z).2 * U z) hs
    (.of_forall hmeas) (hmaj.mono' (hmeas a) (.of_forall h₀))
    ((hmt.comp hM).mul hU).aestronglyMeasurable
    (.of_forall fun z t ht ↦ h₁ t ht z) hmaj
    (.of_forall fun z t hts ↦ (ht t hts (m z).1 (m z).2).mul_const (U z))).2


/-- Midpoint integration respects almost-everywhere equality of measurable Fourier inputs. -/
private theorem weylFourierOp_congr_ae {μ : Measure Space} [SFinite μ]
    {q : Space → Space → ℂ} {v w : Space → ℂ}
    (hv : Measurable v) (hw : Measurable w) (he : v =ᵐ[volume] w) :
    weylFourierOp μ q v =ᵐ[volume] weylFourierOp μ q w := by
  have hs : Measurable (fun p : Space × Space ↦ p.1 - p.2) :=
    measurable_fst.sub measurable_snd
  have hm := measurableSet_eq_fun (hv.comp hs) (hw.comp hs)
  have ht : ∀ᵐ x ∂(volume : Measure Space), ∀ᵐ z ∂μ, v (x - z) = w (x - z) := by
    apply (Measure.ae_ae_comm hm).mpr
    exact .of_forall fun z ↦ (measurePreserving_sub_right volume z).quasiMeasurePreserving.ae he
  filter_upwards [ht] with x hx
  exact integral_congr_ae (hx.mono fun z hz ↦ congrArg
    (fun c ↦ q z (x - (1 / 2 : ℝ) • z) * c) hz)

/-- The midpoint formula defines a bounded operator on spatial Fourier L².
The bound is derived directly from the integrable amplitude envelope. -/
theorem exists_weylFourierOp_clm {μ : Measure Space} [SFinite μ]
    {q : Space → Space → ℂ} {A : Space → ℝ}
    (hq : Measurable (Function.uncurry q)) (hA : Integrable A μ)
    (hb : ∀ᵐ z ∂μ, ∀ ξ, ‖q z ξ‖ ≤ A z) :
    ∃ S : Lp ℂ 2 (volume : Measure Space) →L[ℂ] Lp ℂ 2 (volume : Measure Space),
      (∀ u : Lp ℂ 2 (volume : Measure Space), S u =ᵐ[volume] weylFourierOp μ q u) ∧
      ‖S‖ ≤ ∫ z, A z ∂μ := by
  let L := Lp ℂ 2 (volume : Measure Space)
  let G (u : L) := weylFourierOp μ q u
  have h (u : L) : (∀ᵐ x ∂(volume : Measure Space),
      Integrable (fun z ↦ q z (x - (1 / 2 : ℝ) • z) * u (x - z)) μ) ∧
      MemLp (G u) 2 volume ∧ lpNorm (G u) 2 volume ≤ (∫ z, A z ∂μ) * lpNorm (⇑u) 2 volume := by
    change _ ∧ MemLp (weylShiftIntegral μ q u) 2 volume ∧
      lpNorm (weylShiftIntegral μ q u) 2 volume ≤ (∫ z, A z ∂μ) * lpNorm (⇑u) 2 volume
    simpa only [sub_self, abs_zero, add_zero, Real.rpow_zero, mul_one, one_smul] using
      (memLp_weylShiftIntegral (μ := μ) (A := A) (v := ⇑u) 0 0 hq
        (by simpa only [Real.rpow_zero, mul_one] using hb)
        (by simpa only [sub_self, abs_zero, add_zero, Real.rpow_zero, mul_one] using hA)
        (by simpa only [Real.rpow_zero, one_smul] using Lp.memLp u))
  let F (u : L) : L := (h u).2.1.toLp (G u)
  have hF (u : L) : F u =ᵐ[volume] G u := (h u).2.1.coeFn_toLp
  let R : L →ₗ[ℂ] L :=
    { toFun := F
      map_add' := by
        intro u v
        have he := weylFourierOp_congr_ae (μ := μ) (q := q)
          (Lp.stronglyMeasurable (u + v)).measurable
          ((Lp.stronglyMeasurable u).measurable.add (Lp.stronglyMeasurable v).measurable)
          (Lp.coeFn_add u v)
        apply Lp.ext
        filter_upwards [hF (u + v), hF u, hF v, Lp.coeFn_add (F u) (F v), he,
          (h u).1, (h v).1] with x h₁ h₂ h₃ h₄ h₅ hu hv
        change F (u + v) x = (F u + F v : L) x
        rw [h₁, show (F u + F v : L) x = F u x + F v x from h₄, h₂, h₃]
        rw [show G (u + v) x = weylFourierOp μ q (⇑u + ⇑v) x from h₅]
        simp only [G, weylFourierOp, Pi.add_apply, mul_add, integral_add hu hv]
      map_smul' := by
        intro c u
        have he := weylFourierOp_congr_ae (μ := μ) (q := q)
          (Lp.stronglyMeasurable (c • u)).measurable
          ((Lp.stronglyMeasurable u).measurable.const_smul c) (Lp.coeFn_smul c u)
        apply Lp.ext
        filter_upwards [hF (c • u), hF u, Lp.coeFn_smul c (F u), he] with x h₁ h₂ h₃ h₄
        change F (c • u) x = (c • F u : L) x
        rw [h₁, show (c • F u : L) x = c • F u x from h₃, h₂]
        rw [show G (c • u) x = weylFourierOp μ q (c • ⇑u) x from h₄]
        simp only [G, weylFourierOp, Pi.smul_apply, mul_smul_comm, integral_smul] }
  have hn (u : L) : ‖R u‖ ≤ (∫ z, A z ∂μ) * ‖u‖ := by
    change (eLpNorm (⇑(F u)) 2 volume).toReal ≤
      (∫ z, A z ∂μ) * (eLpNorm (⇑u) 2 volume).toReal
    rw [eLpNorm_congr_ae (hF u), toReal_eLpNorm, toReal_eLpNorm]
    exact (h u).2.2
  have hA₀ : 0 ≤ ∫ z, A z ∂μ :=
    integral_nonneg_of_ae (hb.mono fun z hz ↦ (norm_nonneg _).trans (hz 0))
  let S := R.mkContinuous (∫ z, A z ∂μ) hn
  exact ⟨S, hF, S.opNorm_le_bound hA₀ hn⟩


/-- The reflected-conjugate midpoint amplitude is the adjoint in the Fourier pairing.
Joint integrability follows from the amplitude envelope and the two square-integrable
inputs. -/
theorem integral_lowCross_adjoint
    {q : Space → Space → ℂ} {v w : Space → ℂ} {A : Space → ℝ}
    (hq : Measurable (Function.uncurry q)) (hv : Measurable v) (hw : Measurable w)
    (hv₂ : MemLp v 2 volume) (hw₂ : MemLp w 2 volume)
    (hA : Integrable A radianShiftMeasure)
    (hb : ∀ᵐ z ∂radianShiftMeasure, ∀ ξ, ‖q z ξ‖ ≤ A z) :
    (∫ x, weylFourierOp radianShiftMeasure q v x * star (w x)) =
      ∫ x, v x * star (weylFourierOp radianShiftMeasure (lowCrossAdjointAmplitude q) w x) := by
  let μ := radianShiftMeasure
  let _ : SFinite μ := by dsimp only [μ, radianShiftMeasure]; infer_instance
  let K (p : Space × Space) :=
    q p.1 (p.2 - (1 / 2 : ℝ) • p.1) * v (p.2 - p.1) * star (w p.2)
  let e := MeasurableEquiv.shearAddRight Space
  have he : MeasurePreserving e (μ.prod (volume : Measure Space)) (μ.prod volume) :=
    measurePreserving_prod_add μ volume
  have hev : MeasurePreserving e.symm (μ.prod (volume : Measure Space)) (μ.prod volume) :=
    he.symm
  have hvI := hv₂.integrable_norm_pow (show (2 : ℕ) ≠ 0 by norm_num)
  have hwI := hw₂.integrable_norm_pow (show (2 : ℕ) ≠ 0 by norm_num)
  have hvJ : Integrable (fun p : Space × Space ↦ A p.1 * ‖v (p.2 - p.1)‖ ^ 2) (μ.prod volume) := by
    have h := hev.integrable_comp_of_integrable (hA.mul_prod hvI)
    change Integrable (fun p : Space × Space ↦ A p.1 * ‖v (-p.1 + p.2)‖ ^ 2)
      (μ.prod volume) at h
    simpa only [neg_add_eq_sub] using h
  have hwJ := hA.mul_prod hwI
  have hK : Integrable K (μ.prod volume) := by
    apply (hvJ.add hwJ).mono'
    · have ha : Measurable (fun p : Space × Space ↦ (p.1, p.2 - (1 / 2 : ℝ) • p.1)) :=
        measurable_fst.prodMk (measurable_snd.sub (measurable_fst.fun_const_smul _))
      exact (((hq.comp ha).mul (hv.comp (measurable_snd.sub measurable_fst))).mul
        (Complex.continuous_conj.measurable.comp (hw.comp measurable_snd))).aestronglyMeasurable
    · filter_upwards [((Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Space))).ae hb)] with p hp
      have hA₀ := (norm_nonneg _).trans (hp p.2)
      dsimp only [K]
      rw [norm_mul, norm_mul, norm_star]
      calc
        _ ≤ A p.1 * ‖v (p.2 - p.1)‖ * ‖w p.2‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hp _) (norm_nonneg _))
            (norm_nonneg _)
        _ ≤ _ := by
          change A p.1 * ‖v (p.2 - p.1)‖ * ‖w p.2‖ ≤
            A p.1 * ‖v (p.2 - p.1)‖ ^ 2 + A p.1 * ‖w p.2‖ ^ 2
          rw [mul_assoc, ← mul_add]
          apply mul_le_mul_of_nonneg_left _ hA₀
          nlinarith only [sq_nonneg (‖v (p.2 - p.1)‖ - ‖w p.2‖),
            sq_nonneg ‖v (p.2 - p.1)‖, sq_nonneg ‖w p.2‖]
  have hK' := he.integrable_comp_of_integrable hK
  have hshift (z η : Space) :
      K (e (z, η)) = q z (η + (1 / 2 : ℝ) • z) * v η * star (w (η + z)) := by
    change K (z, z + η) = _
    have hhalf : z + η - (1 / 2 : ℝ) • z = η + (1 / 2 : ℝ) • z := by
      have hz : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z = z := by
        rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
      calc
        _ = ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z) + η - (1 / 2 : ℝ) • z := by rw [hz]
        _ = _ := by abel
    dsimp only [K]
    rw [hhalf, add_sub_cancel_left, add_comm z η]
  have hreflect (η : Space) :
      weylFourierOp μ (lowCrossAdjointAmplitude q) w η =
        ∫ z, star (q z (η + (1 / 2 : ℝ) • z)) * w (η + z) ∂μ := by
    have hm : μ.map (MeasurableEquiv.neg Space) = μ := radianShiftMeasure_map_neg
    change (∫ z, star (q (-z) (η - (1 / 2 : ℝ) • z)) * w (η - z) ∂μ) = _
    nth_rw 1 [← hm]
    rw [integral_map_equiv (MeasurableEquiv.neg Space)]
    apply integral_congr_ae
    exact .of_forall fun z ↦ by
      change star (q (-(-z)) (η - (1 / 2 : ℝ) • (-z))) * w (η - (-z)) = _
      simp only [neg_neg, smul_neg, sub_neg_eq_add]
  calc
    _ = ∫ p, K p ∂(μ.prod volume) := by
      rw [integral_prod_symm _ hK]
      change (∫ x, weylFourierOp μ q v x * star (w x)) = _
      simp only [weylFourierOp, ← integral_mul_const, K]
    _ = ∫ p, (K ∘ e) p ∂(μ.prod volume) := (he.integral_comp' K).symm
    _ = _ := by
      rw [integral_prod_symm _ hK']
      apply integral_congr_ae
      exact .of_forall fun η ↦ by
        change (∫ z, K (e (z, η)) ∂μ) =
          v η * star (weylFourierOp μ (lowCrossAdjointAmplitude q) w η)
        simp only [hshift, hreflect, Complex.star_def, ← integral_conj,
          ← integral_const_mul, map_mul, Complex.conj_conj]
        apply integral_congr_ae
        exact .of_forall fun z ↦ by ring

/-- Fourier inversion recovers the spatial symbol from the actual radian midpoint density. -/
theorem weylShiftSymbol_lowCrossAmplitude {q : Space → Space → ℂ} (y ξ : Space)
    (hq : ContDiff ℝ 8 (fun x ↦ q x ξ)) (hs : HasCompactSupport (fun x ↦ q x ξ)) :
    weylShiftSymbol radianShiftMeasure (lowCrossAmplitude q) y ξ = q y ξ :=
  (weylShiftSymbol_radian_window_fourier y ξ hq hs).2

/-- A compact order-minus-one symbol gives a spatial Fourier operator and its
Hilbert adjoint with a common uniform operator norm bound. -/
theorem exists_lowCross_slice_operator {K : Set Space} (hK : IsCompact K)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q : Space → Space → ℂ},
      Measurable (Function.uncurry (lowCrossAmplitude q)) →
      (∀ ξ, ContDiff ℝ 8 (fun y ↦ q y ξ)) →
      (∀ ξ, tsupport (fun y ↦ q y ξ) ⊆ K) →
      (∀ ξ n, n ≤ 8 → ∀ y,
        ‖iteratedFDeriv ℝ n (fun x ↦ q x ξ) y‖ ≤ B * japaneseBracket ξ ^ (-1 : ℝ)) →
      ∃ S : Lp ℂ 2 (volume : Measure Space) →L[ℂ] Lp ℂ 2 (volume : Measure Space),
        ‖S‖ ≤ C ∧ ‖S.adjoint‖ ≤ C ∧
        (∀ u : Lp ℂ 2 (volume : Measure Space),
          S u =ᵐ[volume] weylFourierOp radianShiftMeasure (lowCrossAmplitude q) u) ∧
        (∀ u : Lp ℂ 2 (volume : Measure Space),
          S.adjoint u =ᵐ[volume] weylFourierOp radianShiftMeasure
            (lowCrossAdjointAmplitude (lowCrossAmplitude q)) u) := by
  let I (z : Space) := (4112 * (9 * volume.real K)) * B *
    japaneseBracket ((2 * Real.pi : ℝ)⁻¹ • z) ^ (-8 : ℤ)
  have hI₀ (z : Space) : 0 ≤ I z := by dsimp only [I]; positivity
  have hi : Integrable I radianShiftMeasure := by
    have h : Integrable (fun z ↦ I z * (2 * japaneseBracket z)) radianShiftMeasure := by
      simpa only [I, mul_assoc] using
        integrable_lowCrossShiftWeight.const_mul ((4112 * (9 * volume.real K)) * B)
    refine h.mono' ?_ (.of_forall fun z ↦ ?_)
    · have hs : Continuous (fun z : Space ↦ (2 * Real.pi : ℝ)⁻¹ • z) :=
        continuous_const_smul _
      have hb : Continuous (fun z : Space ↦ japaneseBracket ((2 * Real.pi : ℝ)⁻¹ • z)) :=
        lipschitzWith_japaneseBracket.continuous.comp hs
      exact (continuous_const.mul (hb.zpow₀ _ (fun z ↦
        Or.inl (japaneseBracket_pos ((2 * Real.pi : ℝ)⁻¹ • z)).ne'))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (hI₀ z)]
      exact le_mul_of_one_le_right (hI₀ z)
        (le_trans (by norm_num : (1 : ℝ) ≤ 2 * 1) (mul_le_mul_of_nonneg_left
          (one_le_japaneseBracket z) (by norm_num)))
  let _ : SFinite radianShiftMeasure := by unfold radianShiftMeasure; infer_instance
  refine ⟨∫ z, I z ∂radianShiftMeasure, integral_nonneg hI₀, ?_⟩
  intro q hqm hq hs hj
  have hb (z ξ : Space) : ‖lowCrossAmplitude q z ξ‖ ≤ I z := by
    refine (norm_lowCrossAmplitude_le_of_spatial_jets hK hq hs hj z ξ).trans ?_
    rw [Real.rpow_neg_one]
    exact mul_le_of_le_one_right (hI₀ z)
      ((inv_le_one₀ (japaneseBracket_pos ξ)).2 (one_le_japaneseBracket ξ))
  have hadm : Measurable (Function.uncurry (lowCrossAdjointAmplitude (lowCrossAmplitude q))) := by
    let R (p : Space × Space) := (-p.1, p.2)
    have hR : Measurable R := measurable_fst.neg.prodMk measurable_snd
    have hc : Measurable (star : ℂ → ℂ) := Complex.continuous_conj.measurable
    change Measurable ((star : ℂ → ℂ) ∘ Function.uncurry (lowCrossAmplitude q) ∘ R)
    exact hc.comp (hqm.comp hR)
  have hadb (z ξ : Space) : ‖lowCrossAdjointAmplitude (lowCrossAmplitude q) z ξ‖ ≤ I z := by
    rw [lowCrossAdjointAmplitude, norm_star]
    simpa only [I, smul_neg, japaneseBracket_neg] using hb (-z) ξ
  obtain ⟨S, hS, hn⟩ := exists_weylFourierOp_clm hqm hi (.of_forall hb)
  obtain ⟨T, hT, _⟩ := exists_weylFourierOp_clm hadm hi (.of_forall hadb)
  have hnAdj : ‖S.adjoint‖ ≤ ∫ z, I z ∂radianShiftMeasure :=
    (ContinuousLinearMap.adjoint.norm_map S).le.trans hn
  refine ⟨S, hn, hnAdj, hS, fun u ↦ ?_⟩
  have heq : S.adjoint u = T u := by
    apply ext_inner_right ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left, MeasureTheory.L2.inner_def,
      MeasureTheory.L2.inner_def]
    simp only [RCLike.inner_apply]
    have hp : (∫ x, weylFourierOp radianShiftMeasure (lowCrossAmplitude q) v x * star (u x)) =
        ∫ x, v x * star (weylFourierOp radianShiftMeasure
          (lowCrossAdjointAmplitude (lowCrossAmplitude q)) u x) :=
      integral_lowCross_adjoint hqm (Lp.stronglyMeasurable v).measurable
        (Lp.stronglyMeasurable u).measurable (Lp.memLp v) (Lp.memLp u) hi (.of_forall hb)
    calc
      _ = _ := integral_congr_ae ((hS v).mono fun x hx ↦ by
        simp only [hx, Complex.star_def])
      _ = _ := hp
      _ = _ := integral_congr_ae ((hT u).mono fun x hx ↦ by
        simp only [hx, Complex.star_def])
  rw [heq]
  exact hT u


/-- In an actual midpoint amplitude, a first-order time Taylor estimate with an
integrable shift majorant implies differentiation in operator norm. -/
theorem hasDerivAt_weylFourierOp_clm_of_taylor {μ : Measure Space} [SFinite μ]
    {q qt : ℝ → Space → Space → ℂ} {A : Space → ℝ} {a : ℝ}
    {S T : ℝ → Lp ℂ 2 (volume : Measure Space) →L[ℂ] Lp ℂ 2 (volume : Measure Space)}
    (hA : Integrable A μ)
    (hqm : ∀ t, Measurable (Function.uncurry (q t)))
    (hqt : Measurable (Function.uncurry (qt a)))
    (hb : ∀ t, ∀ᵐ z ∂μ, ∀ ξ, ‖q t z ξ‖ ≤ A z)
    (hbt : ∀ᵐ z ∂μ, ∀ ξ, ‖qt a z ξ‖ ≤ A z)
    (hS : ∀ t (u : Lp ℂ 2 (volume : Measure Space)),
      S t u =ᵐ[volume] weylFourierOp μ (q t) u)
    (hT : ∀ (u : Lp ℂ 2 (volume : Measure Space)),
      T a u =ᵐ[volume] weylFourierOp μ (qt a) u)
    (hTaylor : ∀ᶠ t in 𝓝 a, ∀ᵐ z ∂μ, ∀ ξ,
      ‖q t z ξ - q a z ξ - (t - a) • qt a z ξ‖ ≤ ‖t - a‖ ^ 2 * A z) :
    HasDerivAt S (T a) a := by
  let L := Lp ℂ 2 (volume : Measure Space)
  have hI {p : Space → Space → ℂ} (hp : Measurable (Function.uncurry p))
      (ha : ∀ᵐ z ∂μ, ∀ ξ, ‖p z ξ‖ ≤ A z) (u : L) :
      ∀ᵐ x ∂(volume : Measure Space),
        Integrable (fun z ↦ p z (x - (1 / 2 : ℝ) • z) * u (x - z)) μ :=
    (memLp_weylShiftIntegral (μ := μ) (A := A) (v := ⇑u) 0 0 hp
      (by simpa only [Real.rpow_zero, mul_one] using ha)
      (by simpa only [sub_self, abs_zero, add_zero, Real.rpow_zero, mul_one] using hA)
      (by simpa only [Real.rpow_zero, one_smul] using Lp.memLp u)).1
  let C := ∫ z, A z ∂μ
  have hC : 0 ≤ C :=
    integral_nonneg_of_ae (hbt.mono fun z hz ↦ (norm_nonneg _).trans (hz 0))
  have hr : ∀ᶠ t in 𝓝 a, ‖S t - S a - (t - a) • T a‖ ≤ ‖t - a‖ ^ 2 * C := by
    filter_upwards [hTaylor] with t ht
    let r (z ξ : Space) := q t z ξ - q a z ξ - (t - a) • qt a z ξ
    have hm : Measurable (Function.uncurry r) :=
      ((hqm t).sub (hqm a)).sub (hqt.fun_const_smul _)
    obtain ⟨R, hR, hn⟩ := exists_weylFourierOp_clm hm
      (hA.const_mul (‖t - a‖ ^ 2)) ht
    have he : S t - S a - (t - a) • T a = R := by
      ext u : 1
      apply Lp.ext
      have hs₁ := Lp.coeFn_sub (S t u) (S a u)
      have hs₂ := Lp.coeFn_smul (t - a) (T a u)
      have hs₃ := Lp.coeFn_sub (S t u - S a u) ((t - a) • T a u)
      filter_upwards [hs₁, hs₂, hs₃, hS t u, hS a u, hT u, hR u,
        hI (hqm t) (hb t) u, hI (hqm a) (hb a) u, hI hqt hbt u] with
        x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
      change ((S t u - S a u) - (t - a) • T a u : L) x = R u x
      rw [show ((S t u - S a u) - (t - a) • T a u : L) x =
        (S t u - S a u : L) x - ((t - a) • T a u : L) x from h₃,
        show (S t u - S a u : L) x = S t u x - S a u x from h₁,
        show ((t - a) • T a u : L) x = (t - a) • T a u x from h₂, h₄, h₅, h₆, h₇]
      simp only [weylFourierOp, r, sub_mul, smul_mul_assoc]
      let f (z : Space) := q t z (x - (1 / 2 : ℝ) • z) * u (x - z)
      let g (z : Space) := q a z (x - (1 / 2 : ℝ) • z) * u (x - z)
      let k (z : Space) := qt a z (x - (1 / 2 : ℝ) • z) * u (x - z)
      change (∫ z, f z ∂μ) - (∫ z, g z ∂μ) - (t - a) • (∫ z, k z ∂μ) =
        ∫ z, ((f - g) - (t - a) • k) z ∂μ
      have hfg : Integrable (f - g) μ := h₈.sub h₉
      have hk : Integrable ((t - a) • k) μ := h₁₀.fun_smul (t - a)
      symm
      calc
        _ = (∫ z, (f - g) z ∂μ) - ∫ z, ((t - a) • k) z ∂μ :=
          integral_sub hfg hk
        _ = _ := by
          rw [show (∫ z, (f - g) z ∂μ) = (∫ z, f z ∂μ) - ∫ z, g z ∂μ from
            integral_sub (show Integrable f μ from h₈) (show Integrable g μ from h₉)]
          exact congrArg (fun r : ℂ ↦ (∫ z, f z ∂μ) - (∫ z, g z ∂μ) - r)
            (integral_smul (t - a) k)
    rw [he]
    exact hn.trans_eq (integral_const_mul _ _)
  apply HasDerivAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have hc₀ : Continuous (fun t : ℝ ↦ ‖t - a‖ * C) := by fun_prop
  have ht₀ := hc₀.continuousAt (x := a)
  have hc : Tendsto (fun t : ℝ ↦ ‖t - a‖ * C) (𝓝 a) (𝓝 0) := by
    simpa only [ContinuousAt, sub_self, norm_zero, zero_mul] using ht₀
  filter_upwards [hr, hc.eventually_lt_const hε] with t ht ht'
  refine ht.trans ?_
  calc
    _ = (‖t - a‖ * C) * ‖t - a‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ht'.le (norm_nonneg _)


/-- The fixed-covector derivative of the divided cross symbol, written using
the time rates of the scale, dispersion and numerator. -/
@[expose] noncomputable def lowWeylCrossTimeDerivative (j t H H' : ℝ) (b b' : ℝ → ℝ)
    (lam lam' : Space → Space → ℝ) (Q Q' : Space → Space → ℂ) (y ξ : Space) : ℂ :=
  let D := lam y ξ * ((j - t) * b (H * lam y ξ))
  let D' := lam' y ξ * ((j - t) * b (H * lam y ξ)) +
    lam y ξ * ((j - t) * (b' (H * lam y ξ) * (H' * lam y ξ + H * lam' y ξ)))
  (Q' y ξ - (D' / D : ℝ) * Q y ξ) / (D : ℂ)

/-- For metric dispersion the frequency held fixed in the cross-test
derivative is the physical covector of the trial metric. -/
theorem hasDerivAt_lowWeylCrossTest_metric
    {g : ℝ → Space → Space →L[ℝ] Space} {g' : Space → Space →L[ℝ] Space}
    {H b b' : ℝ → ℝ} {Q : ℝ → Space → Space → ℂ} {Q' : Space → Space → ℂ}
    {a H' j t : ℝ} (y ξ : Space)
    (hg : HasDerivAt (fun s ↦ g s y ξ) (g' y ξ) a)
    (hpos : 0 < 1 + inner ℝ ξ (g a y ξ)) (hH : HasDerivAt H H' a)
    (hb : HasDerivAt b (b' (H a * metricDispersion g a y ξ))
      (H a * metricDispersion g a y ξ))
    (hQ : HasDerivAt (fun s ↦ Q s y ξ) (Q' y ξ) a)
    (hjt : j ≠ t) (hb₀ : b (H a * metricDispersion g a y ξ) ≠ 0) :
    HasDerivAt (fun s ↦ lowWeylCrossTest j t (metricDispersion g s)
      (fun x η ↦ b (H s * metricDispersion g s x η)) (Q s) y ξ)
      (lowWeylCrossTimeDerivative j t (H a) H' b b' (metricDispersion g a)
        (fun x η ↦ inner ℝ η (g' x η) / (2 * metricDispersion g a x η)) (Q a) Q' y ξ) a := by
  have hg' : HasDerivAt (fun s ↦ inner ℝ ξ (g s y ξ)) (inner ℝ ξ (g' y ξ)) a :=
    (innerSL ℝ ξ).hasFDerivAt.comp_hasDerivAt a hg
  exact hasDerivAt_lowWeylCrossTest hH (hasDerivAt_metricDispersion hg' hpos) hb hQ
    (Real.sqrt_pos.2 hpos).ne' hjt hb₀


private theorem norm_iteratedFDeriv_lowCross_mul_le {f g : Space → ℂ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf₀ : ∀ i ≤ 8, ∀ y, ‖iteratedFDeriv ℝ i f y‖ ≤ A)
    (hg₀ : ∀ i ≤ 8, ∀ y, ‖iteratedFDeriv ℝ i g y‖ ≤ B)
    (n : ℕ) (hn : n ≤ 8) (y : Space) :
    ‖iteratedFDeriv ℝ n (fun x ↦ f x * g x) y‖ ≤ 256 * A * B := by
  refine (norm_iteratedFDeriv_mul_le hf hg y (by simp)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A * B := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hf₀ i (hi'.trans hn) y) (Nat.cast_nonneg _))
        (hg₀ (n - i) ((Nat.sub_le ..).trans hn) y)
        (norm_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ n * A * B := by
      simp only [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
        Nat.cast_ofNat]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn).trans_eq
        (by norm_num)) hA) hB

/-- Bounds on the spatial jets of the normalized positive denominator imply bounds
on the reciprocal jets. The normalization is constant on each physical covector
slice, so this estimate can be used uniformly as the covector tends to infinity. -/
theorem exists_lowCross_reciprocal_spatial_jet_bound {c M : ℝ}
    (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d : Space → ℝ}, ContDiff ℝ ∞ d →
      (∀ y, c ≤ d y) →
      (∀ i ≤ 8, ∀ y, ‖iteratedFDeriv ℝ i d y‖ ≤ M) →
      ∀ i ≤ 8, ∀ y,
        ‖iteratedFDeriv ℝ i (fun x ↦ (((d x)⁻¹ : ℝ) : ℂ)) y‖ ≤ C := by
  let D := max 1 (M / c)
  have hD : 1 ≤ D := le_max_left _ _
  obtain ⟨J, hJ, hj⟩ := exists_high_signed_inverse_square_jet_bound 8 D hD
  let A := J * (2 : ℝ) * c⁻¹ ^ 2
  refine ⟨256 * M * A, by dsimp only [A]; positivity, ?_⟩
  intro d hd hd₀ hdj i hi y
  have hpos (x : Space) := hc.trans_le (hd₀ x)
  have hrel (n : ℕ) (_ : 1 ≤ n) (hn : n ≤ 8) (x : Space) :
      ‖iteratedFDeriv ℝ n d x‖ ≤ D * d x := by
    have hd' : 0 ≤ D := zero_le_one.trans hD
    calc
      _ ≤ M := hdj n hn x
      _ ≤ D * c := (div_le_iff₀ hc).mp (le_max_right _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hd₀ x) hd'
  let f (x : Space) : ℂ := d x
  let g (x : Space) : ℂ := ((2 / (2 * d x ^ 2) : ℝ) : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hd
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp (contDiff_const.div
    (contDiff_const.mul (hd.pow 2)) (fun x ↦ mul_ne_zero (by norm_num) (pow_ne_zero _ (hpos x).ne')))
  have hf₀ (n : ℕ) (hn : n ≤ 8) (x : Space) : ‖iteratedFDeriv ℝ n f x‖ ≤ M := by
    have hh := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (f := d)
      (show ContDiffAt ℝ n d x from hd.contDiffAt.of_le (by simp)) le_rfl
    rw [show f = Complex.ofRealLI ∘ d from rfl, hh]
    exact hdj n hn x
  have hg₀ (n : ℕ) (hn : n ≤ 8) (x : Space) : ‖iteratedFDeriv ℝ n g x‖ ≤ A := by
    have hh := hj (k := d) (y := x) (eta := c) (N := 1) (V := 2) hd hpos
      (by rwa [mul_one]) (by simpa only [mul_one] using hd₀ x)
      (fun j hj hj' ↦ hrel j hj hj' x) n hn
    simpa only [A, mul_one, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] using hh
  have he : (fun x ↦ f x * g x) = fun x ↦ (((d x)⁻¹ : ℝ) : ℂ) := by
    funext x
    change (d x : ℂ) * ((2 / (2 * d x ^ 2) : ℝ) : ℂ) = _
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp [(hpos x).ne']
  rw [← he]
  exact norm_iteratedFDeriv_lowCross_mul_le hM (by dsimp only [A]; positivity)
    hf hg hf₀ hg₀ i hi y


/-- A bound on the second fixed-covector derivative gives a quadratic time
remainder suitable for the operator-norm differentiation estimate. -/
theorem norm_lowCross_amplitude_taylor_le {f ft ftt : ℝ → ℂ} {a b M : ℝ}
    (h : ∀ t ∈ uIcc a b, HasDerivAt f (ft t) t)
    (ht : ∀ t ∈ uIcc a b, HasDerivAt ft (ftt t) t)
    (hM : 0 ≤ M) (hb : ∀ t ∈ uIcc a b, ‖ftt t‖ ≤ M) :
    ‖f b - f a - (b - a) • ft a‖ ≤ ‖b - a‖ ^ 2 * M := by
  have hft (t : ℝ) (hts : t ∈ uIcc a b) : ‖ft t - ft a‖ ≤ M * ‖b - a‖ := by
    have hd := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z hz ↦ (ht z hz).differentiableAt)
      (fun z hz ↦ by rw [(ht z hz).deriv]; exact hb z hz)
      (convex_uIcc a b) left_mem_uIcc hts
    refine hd.trans (mul_le_mul_of_nonneg_left ?_ hM)
    simpa only [Real.norm_eq_abs] using abs_sub_left_of_mem_uIcc hts
  let G (t : ℝ) := f t - (t - a) • ft a
  have hG (t : ℝ) (hts : t ∈ uIcc a b) : HasDerivAt G (ft t - ft a) t := by
    change HasDerivAt (f - fun z ↦ (id z - a) • ft a) (ft t - ft a) t
    simpa only [one_smul] using (h t hts).sub
      (((hasDerivAt_id t).sub_const a).smul_const (ft a))
  have hnorm := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht ↦ (hG t ht).differentiableAt)
    (fun t ht ↦ by rw [(hG t ht).deriv]; exact hft t ht)
    (convex_uIcc a b) left_mem_uIcc right_mem_uIcc
  have he : G b - G a = f b - f a - (b - a) • ft a := by
    simp only [G, sub_self, zero_smul, sub_zero]
    abel
  rw [← he]
  exact hnorm.trans_eq (by ring)

/-- Reflection of the shift and complex conjugation commute with differentiation
in real time, at fixed physical covector. -/
theorem hasDerivAt_lowCrossAdjointAmplitude {q qt : ℝ → Space → Space → ℂ}
    {a : ℝ} {z ξ : Space}
    (h : HasDerivAt (fun t ↦ q t (-z) ξ) (qt a (-z) ξ) a) :
    HasDerivAt (fun t ↦ lowCrossAdjointAmplitude (q t) z ξ)
      (lowCrossAdjointAmplitude (qt a) z ξ) a :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt a h


/-- The divided numerator and its first time derivative inherit order-minus-one
spatial jets from the undivided numerators and the denominator normalized by the
physical spatial bracket. Here the derivative of the normalized denominator
is the time derivative at fixed covector. -/
theorem exists_lowCross_divided_spatial_jet_bound {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ξ : Space) {d : Space → ℝ} {dt Q Qt : Space → ℂ},
      ContDiff ℝ ∞ d → ContDiff ℝ ∞ dt → ContDiff ℝ ∞ Q → ContDiff ℝ ∞ Qt →
      (∀ y, c ≤ d y) →
      (∀ i ≤ 8, ∀ y, ‖iteratedFDeriv ℝ i d y‖ ≤ M) →
      (∀ i ≤ 8, ∀ y, ‖iteratedFDeriv ℝ i dt y‖ ≤ M) →
      (∀ i ≤ 8, ∀ y, ‖iteratedFDeriv ℝ i Q y‖ ≤ M) →
      (∀ i ≤ 8, ∀ y, ‖iteratedFDeriv ℝ i Qt y‖ ≤ M) →
      let w := japaneseBracket ξ ^ (-1 : ℝ)
      let R := fun y ↦ (w : ℂ) * (Q y / (d y : ℂ))
      let Rt := fun y ↦ (w : ℂ) * (Qt y / (d y : ℂ) - dt y * Q y / (d y : ℂ) ^ 2)
      ∀ i ≤ 8, ∀ y, ‖iteratedFDeriv ℝ i R y‖ ≤ C * w ∧
        ‖iteratedFDeriv ℝ i Rt y‖ ≤ C * w := by
  obtain ⟨A, hA, hrec⟩ := exists_lowCross_reciprocal_spatial_jet_bound hc hM
  let J := 256 * M * A
  let Jt := 256 * (256 * M * M) * (256 * A * A)
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hJt : 0 ≤ Jt := by dsimp only [Jt]; positivity
  refine ⟨J + Jt, add_nonneg hJ hJt, ?_⟩
  intro ξ d dt Q Qt hd hdt hQ hQt hpos hdj hdtj hQj hQtj
  let w := japaneseBracket ξ ^ (-1 : ℝ)
  have hw : 0 ≤ w := Real.rpow_nonneg (japaneseBracket_pos ξ).le _
  let v (y : Space) : ℂ := ((d y)⁻¹ : ℝ)
  have hv : ContDiff ℝ ∞ v :=
    Complex.ofRealCLM.contDiff.comp (hd.inv fun y ↦ (hc.trans_le (hpos y)).ne')
  have hvj := hrec hd hpos hdj
  let f (y : Space) := Q y * v y
  let ft (y : Space) := Qt y * v y - (dt y * Q y) * (v y * v y)
  have hf : ContDiff ℝ ∞ f := hQ.mul hv
  have hft : ContDiff ℝ ∞ ft := (hQt.mul hv).sub ((hdt.mul hQ).mul (hv.mul hv))
  have hf₀ := norm_iteratedFDeriv_lowCross_mul_le hM hA hQ hv hQj hvj
  have hft₀ (i : ℕ) (hi : i ≤ 8) (y : Space) : ‖iteratedFDeriv ℝ i ft y‖ ≤ J + Jt := by
    change ‖iteratedFDeriv ℝ i ((fun y ↦ Qt y * v y) -
      fun y ↦ (dt y * Q y) * (v y * v y)) y‖ ≤ J + Jt
    rw [iteratedFDeriv_sub ((hQt.mul hv).of_le (by simp))
      (((hdt.mul hQ).mul (hv.mul hv)).of_le (by simp)), Pi.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add
      (norm_iteratedFDeriv_lowCross_mul_le hM hA hQt hv hQtj hvj i hi y)
      (norm_iteratedFDeriv_lowCross_mul_le (by positivity) (by positivity) (hdt.mul hQ) (hv.mul hv)
        (norm_iteratedFDeriv_lowCross_mul_le hM hM hdt hQ hdtj hQj)
        (norm_iteratedFDeriv_lowCross_mul_le hA hA hv hv hvj hvj) i hi y))
  have scale {p : Space → ℂ} (hp : ContDiff ℝ ∞ p)
      (i : ℕ) (y : Space) (h : ‖iteratedFDeriv ℝ i p y‖ ≤ J + Jt) :
      ‖iteratedFDeriv ℝ i (fun x ↦ (w : ℂ) * p x) y‖ ≤ (J + Jt) * w := by
    change ‖iteratedFDeriv ℝ i (w • p) y‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply (hp.contDiffAt.of_le (by simp)), norm_smul,
      Real.norm_of_nonneg hw, mul_comm w]
    exact mul_le_mul_of_nonneg_right h hw
  dsimp only
  intro i hi y
  have h₁ := scale hf i y ((hf₀ i hi y).trans (le_add_of_nonneg_right hJt))
  have h₂ := scale hft i y (hft₀ i hi y)
  simpa only [f, ft, v, Complex.ofReal_inv, div_eq_mul_inv, pow_two, mul_inv_rev] using And.intro h₁ h₂


/-- Normalizing the cross denominator by the physical bracket extracts the same
inverse bracket from both the test and its fixed-covector time derivative. -/
theorem lowCross_quotients_eq_of_normalized {D D' : ℝ} {Q Q' : ℂ} (ξ : Space)
    (hD : D ≠ 0) :
    let w := japaneseBracket ξ ^ (-1 : ℝ)
    let d := D / japaneseBracket ξ
    let dt := D' / japaneseBracket ξ
    Q / (D : ℂ) = (w : ℂ) * (Q / (d : ℂ)) ∧
    (Q' - (D' / D : ℝ) * Q) / (D : ℂ) =
      (w : ℂ) * (Q' / (d : ℂ) - (dt : ℂ) * Q / (d : ℂ) ^ 2) := by
  dsimp only
  rw [Real.rpow_neg_one]
  push_cast
  have hd : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
  have hξ : (japaneseBracket ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (japaneseBracket_pos ξ).ne'
  constructor
  · field_simp [hd, hξ]
  · field_simp [hd, hξ]


/-- Reversing the cross signs negates the divided test. Thus normalized
positive-denominator estimates apply to either cross orientation. -/
theorem lowWeylCrossTest_swap (j t : ℝ) (lam b : Space → Space → ℝ)
    (Q : Space → Space → ℂ) (y ξ : Space) :
    lowWeylCrossTest t j lam b Q y ξ = -lowWeylCrossTest j t lam b Q y ξ := by
  simp only [lowWeylCrossTest, show t - j = -(j - t) by ring, neg_mul, mul_neg,
    Complex.ofReal_neg, div_neg]


/-- On a real time neighborhood, dominated second fixed-covector derivatives of
the amplitude yield operator-norm differentiability of its midpoint quantization. -/
theorem hasDerivAt_weylFourierOp_clm
    {μ : Measure Space} [SFinite μ] {q qt qtt : ℝ → Space → Space → ℂ}
    {A : Space → ℝ} {a r : ℝ} (hr : 0 < r)
    {S T : ℝ → Lp ℂ 2 (volume : Measure Space) →L[ℂ] Lp ℂ 2 (volume : Measure Space)}
    (hA : Integrable A μ)
    (hqm : ∀ t, Measurable (Function.uncurry (q t)))
    (hqtm : Measurable (Function.uncurry (qt a)))
    (hb : ∀ t, ∀ᵐ z ∂μ, ∀ ξ, ‖q t z ξ‖ ≤ A z)
    (hbt : ∀ᵐ z ∂μ, ∀ ξ, ‖qt a z ξ‖ ≤ A z)
    (hS : ∀ t (u : Lp ℂ 2 (volume : Measure Space)),
      S t u =ᵐ[volume] weylFourierOp μ (q t) u)
    (hT : ∀ (u : Lp ℂ 2 (volume : Measure Space)),
      T a u =ᵐ[volume] weylFourierOp μ (qt a) u)
    (hder : ∀ᵐ z ∂μ, ∀ t ∈ Metric.ball a r, ∀ ξ,
      HasDerivAt (fun s ↦ q s z ξ) (qt t z ξ) t ∧
        HasDerivAt (fun s ↦ qt s z ξ) (qtt t z ξ) t ∧ ‖qtt t z ξ‖ ≤ A z) :
    HasDerivAt S (T a) a := by
  apply hasDerivAt_weylFourierOp_clm_of_taylor hA hqm hqtm hb hbt hS hT
  filter_upwards [Metric.ball_mem_nhds a hr] with t ht
  have hsub : uIcc a t ⊆ Metric.ball a r :=
    (convex_ball a r).ordConnected.uIcc_subset (Metric.mem_ball_self hr) ht
  filter_upwards [hder] with z hz ξ
  have hpos : 0 ≤ A z :=
    (norm_nonneg _).trans (hz a (Metric.mem_ball_self hr) ξ).2.2
  exact norm_lowCross_amplitude_taylor_le
    (fun s hs ↦ (hz s (hsub hs) ξ).1) (fun s hs ↦ (hz s (hsub hs) ξ).2.1)
    hpos (fun s hs ↦ (hz s (hsub hs) ξ).2.2)


/-- Real time differentiation commutes with the Hilbert adjoint in operator norm. -/
theorem hasDerivAt_lowCross_adjoint
    {S : ℝ → Lp ℂ 2 (volume : Measure Space) →L[ℂ] Lp ℂ 2 (volume : Measure Space)}
    {T : Lp ℂ 2 (volume : Measure Space) →L[ℂ] Lp ℂ 2 (volume : Measure Space)}
    {a : ℝ} (h : HasDerivAt S T a) :
    HasDerivAt (fun t ↦ (S t).adjoint) T.adjoint a := by
  apply HasDerivAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  filter_upwards [h.isLittleO.bound hε] with t ht
  have hsmul : ((t - a) • T).adjoint = (t - a) • T.adjoint := by
    change (((t - a : ℝ) : ℂ) • T).adjoint = ((t - a : ℝ) : ℂ) • T.adjoint
    simp only [map_smulₛₗ, Complex.conj_ofReal]
  change ‖(S t).adjoint - (S a).adjoint - (t - a) • T.adjoint‖ ≤ _
  rw [← hsmul, ← map_sub, ← map_sub, ContinuousLinearMap.adjoint.norm_map]
  exact ht

end NLW
