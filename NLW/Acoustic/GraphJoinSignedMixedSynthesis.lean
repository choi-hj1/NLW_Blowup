module

public import NLW.Acoustic.GraphJoinSignedMixedDecay

import all NLW.Acoustic.GraphJoinSignedChartTransport
import all NLW.Acoustic.GraphJoinSignedMaterialRate
import all NLW.Acoustic.GraphJoinSignedMixedRows
import all NLW.Acoustic.GraphJoinSignedMixedDecay
import all NLW.Scalar.LowSignedTimeDomain

/-! # Mixed test synthesis and the realized signed equations -/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology NNReal ENNReal ComplexConjugate SchwartzMap

namespace NLW

local notation "FT" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "S" => 𝓢(Space, ℂ)

/-- Both actual metric products synthesize without a cutoff on the positive
root or the reciprocal. Band separation is only needed later for the
inverse-square estimate. -/
theorem graph_join_metric_gap_pair_synthesis
    (b : Fin 3 → Fin 3 → Space → ℝ) {K : Set Space} (hK : IsCompact K)
    (hb : ∀ i j, ContDiff ℝ ∞ (b i j))
    (hext : ∀ i j y, y ∉ K → b i j y = if i = j then 1 else 0)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hell : ∀ y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b i j y * (ξ i * ξ j))
    {H : ℝ} (hH : 0 < H) (V : ℝ)
    {Q : Space → Space → ℂ} (hQ : ∀ ξ, ContDiff ℝ 8 (fun y ↦ Q y ξ))
    (hQc : ∀ ξ, HasCompactSupport (fun y ↦ Q y ξ)) :
    let ν := highSignedShiftMeasure
    let lam (w : Space × Space) := graphMetricRoot b w.1 ((2 * Real.pi : ℝ)⁻¹ • w.2)
    let q := graphJoinLogGapAmplitude Q lam
    let f := graphJoinMetricSignedAmplitude b false
    let P := graphJoinRapidReciprocalAmplitude b H V
    ∀ y ξ,
      weylPairShiftSymbol ν ν (fun z x ↦ 2 * (q z.1 x * f z.2 x)) y ξ =
        weylShiftSymbol ν (highSignedShiftAmplitude 0 Q) y ξ ∧
      weylPairShiftSymbol ν ν (fun z x ↦ q z.1 x * P z.2 x) y ξ =
        weylShiftSymbol radianShiftMeasure
          (highCrossPotentialAmplitude (fun a x ↦ H * lam (a, x)) (fun a x ↦ Q a x / 2) V) y ξ := by
  intro ν lam q f P y ξ
  refine ⟨?_, graph_join_rapid_reciprocal_principal b hK hb hext hκ hell hH V hQ hQc y ξ⟩
  have hLam : ContDiff ℝ ∞ lam := (contDiff_graphMetricRoot b hb
    (graph_join_metric_quadratic_nonneg b hκ hell)).comp
      (contDiff_fst.prodMk (contDiff_const.fun_smul contDiff_snd))
  have hpos (x : Space × Space) : 0 < lam x :=
    Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg zero_lt_one
      (graph_join_metric_quadratic_nonneg b hκ hell x.1 ((2 * Real.pi : ℝ)⁻¹ • x.2)))
  have hsl : ContDiff ℝ 8 (fun a ↦ lam (a, ξ)) :=
    (hLam.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  have hd₀ : ContDiff ℝ 8 (fun a ↦ ((2 * lam (a, ξ))⁻¹ : ℝ)) :=
    (contDiff_const.mul hsl).inv (fun a ↦ mul_ne_zero (by norm_num) (hpos (a, ξ)).ne')
  have hd : ContDiff ℝ 8 (fun a ↦ Q a ξ / (2 * (lam (a, ξ) : ℂ))) := by
    simpa only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_inv, Complex.ofReal_mul,
      Complex.ofReal_ofNat, ← div_eq_mul_inv] using (hQ ξ).mul (Complex.ofRealCLM.contDiff.comp hd₀)
  have hs : HasCompactSupport (fun a ↦ Q a ξ / (2 * (lam (a, ξ) : ℂ))) := by
    simp only [div_eq_mul_inv]
    exact (hQc ξ).mul_right
  have hq : weylShiftSymbol ν q y ξ = Q y ξ / (2 * (lam (y, ξ) : ℂ)) := by
    simpa only [q, graphJoinLogGapAmplitude, Pi.zero_apply, zero_add] using
      (weylShiftSymbol_highSignedShiftAmplitude
        (a := fun a x ↦ Q a x / (2 * (lam (a, x) : ℂ))) 0 y ξ hd hs).2
  have hf : weylShiftSymbol ν f y ξ = (lam (y, ξ) : ℂ) :=
    ((graph_join_metric_signed_symbol b hK hb hext hκ hell y ξ).1 false).2
  have hQ₀ : weylShiftSymbol ν (highSignedShiftAmplitude 0 Q) y ξ = Q y ξ := by
    simpa only [Pi.zero_apply, zero_add] using
      (weylShiftSymbol_highSignedShiftAmplitude (a := Q) 0 y ξ (hQ ξ) (hQc ξ)).2
  have he : weylPairShiftSymbol ν ν (fun z x ↦ 2 * (q z.1 x * f z.2 x)) y ξ =
      2 * weylPairShiftSymbol ν ν (fun z x ↦ q z.1 x * f z.2 x) y ξ := by
    simp only [weylPairShiftSymbol, mul_left_comm (radianPhase y _), integral_const_mul]
  rw [he, low_weyl_pair_zero_order_symbol, hq, hf, hQ₀]
  field_simp [Complex.ofReal_ne_zero.mpr (hpos (y, ξ)).ne']

/-- A compactly time-supported midpoint amplitude with dominated time jets
has the exact classical operator-norm quantization required by the uncut
balance. The quantization and its time derivative are built together. -/
theorem exists_graph_join_mixed_test_quantization
    {q q₁ q₂ q₃ : ℝ → Space → Space → ℂ} {C : ℝ}
    (hm : ∀ t, Measurable (Function.uncurry (q t)) ∧ Measurable (Function.uncurry (q₁ t)) ∧
      Measurable (Function.uncurry (q₂ t)))
    (hb : ∀ t z x, ‖q t z x‖ ≤ C ∧ ‖q₁ t z x‖ ≤ C)
    (hjet : ∀ a, ∃ r > 0, ∃ D ≥ 0, ∀ z t, t ∈ Metric.ball a r → ∀ x,
      HasDerivAt (fun s ↦ q s z x) (q₁ t z x) t ∧
      HasDerivAt (fun s ↦ q₁ s z x) (q₂ t z x) t ∧
      HasDerivAt (fun s ↦ q₂ s z x) (q₃ t z x) t ∧ ‖q₂ t z x‖ ≤ D ∧ ‖q₃ t z x‖ ≤ D)
    {s : Set ℝ} (hs : IsClosed s) (hqs : ∀ t ∉ s, q t = 0) :
    ∃ A : ℝ → Op, ContDiff ℝ 1 A ∧ tsupport A ⊆ s ∧
      (∀ t w, A t w =ᵐ[volume] weylFourierOp highSignedShiftMeasure (q t) w) ∧
      (∀ t w, deriv A t w =ᵐ[volume] weylFourierOp highSignedShiftMeasure (q₁ t) w) := by
  let ν := highSignedShiftMeasure
  choose A hA _ using fun t ↦ exists_weylFourierOp_clm (μ := ν) (hm t).1
    (integrable_const C) (.of_forall fun z x ↦ (hb t z x).1)
  choose T hT _ using fun t ↦ exists_weylFourierOp_clm (μ := ν) (hm t).2.1
    (integrable_const C) (.of_forall fun z x ↦ (hb t z x).2)
  have h₂ (t : ℝ) : ∃ R : Op, ∀ w : L², R w =ᵐ[volume] weylFourierOp ν (q₂ t) w := by
    obtain ⟨r, hr, D, _, hd⟩ := hjet t
    obtain ⟨R, hR, _⟩ := exists_weylFourierOp_clm (μ := ν) (hm t).2.2
      (integrable_const D) (.of_forall fun z x ↦ (hd z t (Metric.mem_ball_self hr) x).2.2.2.1)
    exact ⟨R, hR⟩
  choose R hR using h₂
  have hder (a : ℝ) : HasDerivAt A (T a) a ∧ HasDerivAt T (R a) a := by
    obtain ⟨r, hr, D, _, hd⟩ := hjet a
    let L := max C D
    have hD := le_max_right C D
    have hCn := le_max_left C D
    constructor
    · exact hasDerivAt_weylFourierOp_clm (qtt := q₂) hr (integrable_const L)
        (fun t ↦ (hm t).1) (hm a).2.1
        (fun t ↦ .of_forall fun z x ↦ (hb t z x).1.trans hCn)
        (.of_forall fun z x ↦ (hb a z x).2.trans hCn) hA (hT a)
        (.of_forall fun z t ht x ↦ ⟨(hd z t ht x).1, (hd z t ht x).2.1, (hd z t ht x).2.2.2.1.trans hD⟩)
    · exact hasDerivAt_weylFourierOp_clm (qtt := q₃) hr (integrable_const L)
        (fun t ↦ (hm t).2.1) (hm a).2.2
        (fun t ↦ .of_forall fun z x ↦ (hb t z x).2.trans hCn)
        (.of_forall fun z x ↦ (hd z a (Metric.mem_ball_self hr) x).2.2.2.1.trans hD) hT (hR a)
        (.of_forall fun z t ht x ↦ ⟨(hd z t ht x).2.1, (hd z t ht x).2.2.1, (hd z t ht x).2.2.2.2.trans hD⟩)
  have hAT : deriv A = T := funext fun a ↦ (hder a).1.deriv
  refine ⟨A, contDiff_one_iff_deriv.mpr ⟨fun a ↦ (hder a).1.differentiableAt,
    hAT ▸ continuous_iff_continuousAt.mpr (fun a ↦ (hder a).2.continuousAt)⟩, ?_, hA, ?_⟩
  · refine closure_minimal (fun t ht ↦ ?_) hs
    by_contra hn
    apply ht
    ext w : 1
    apply Lp.ext
    filter_upwards [hA t w, (Lp.coeFn_zero (α := Space) (E := ℂ) (p := 2) (μ := volume))] with x hx hx₀
    rw [hx, show ((0 : Op) w : L²) x = 0 from hx₀]
    simp only [hqs t hn, weylFourierOp, Pi.zero_apply, zero_mul, integral_zero]
  · simpa only [hAT] using hT

/-- The compact part of the time derivative of the actual angular metric
amplitude. The exterior root is independent of time. -/
@[expose] def graphJoinMetricTimeAmplitude (b : Fin 3 → Fin 3 → FT → ℝ) :
    ℝ → Space → Space → ℂ :=
  fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ ((deriv (fun s ↦ graphMetricRoot
    (fun i j x ↦ b i j (s, x)) y ((2 * Real.pi : ℝ)⁻¹ • ξ)) t : ℝ) : ℂ))

private theorem graph_join_slice_order_one
    {q : Space → Space → ℂ} (hq : WeylAmplitudeBounds q 1) {u : Space → ℂ}
    (hu : MemLp u 2 (volume : Measure Space)) :
    ∀ᵐ x ∂(volume : Measure Space), Integrable (fun z ↦ q z (x - (1 / 2 : ℝ) • z) * u (x - z))
      highSignedShiftMeasure := by
  have hC := nonneg_of_le_bracket (hq.norm_le 0 0) (norm_nonneg _)
  have hW : Integrable (fun z : Space ↦ hq.C₀ * (2 * J z) ^ (2 : ℕ)) highSignedShiftMeasure := by
    refine (graph_join_signedShift_weight_six.const_mul hq.C₀).mono'
      (((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.const_mul 2).pow_const 2
        |>.const_mul hq.C₀ |>.aestronglyMeasurable) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity [japaneseBracket_pos z])]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_graphSignedShiftSize z) (by decide)) hC
  exact (memLp_weylShiftIntegral 0 1 hq.measurable (.of_forall hq.norm_le)
    (by simpa only [zero_sub, abs_neg, abs_one, one_add_one_eq_two, Real.rpow_two] using hW)
    (by simpa only [Real.rpow_zero, one_smul] using hu)).1

/-- The combined remainder in either physical signed row, including the
material factor, both cutoff terms, and the actual shifted residual. -/
@[expose] def graphJoinPhysicalMixedLower
    (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space) (u : CT → ℂ)
    (V : ℝ → ℝ) (W : CT → ℝ) (k δ c : ℝ)
    (b₁ : ℝ → Fin 3 → Fin 3 → S) (plus : Bool) (t : ℝ) (x : Space) : ℂ :=
  let ν := highSignedShiftMeasure
  let χ := fun s ↦ Real.smoothTransition (s - 1)
  let H := carrierScale k δ
  let B₁ (i : Fin 3) (p : CT) : ℝ := B (levelPhysicalCoordinates p) i
  let β (t : ℝ) (i j : Fin 3) (y : Space) := b i j (t, y)
  let m (i j : Fin 3) (p : CT) := b i j (levelPhysicalCoordinates p)
  let d := graphJoinCommonDriftAmplitude B₁
  let q t := graphJoinMetricSignedAmplitude (β t) false
  let p t := graphJoinMetricSignedAmplitude (β t) true
  let r := graphJoinMaterialRateAmplitude b B
  let w (t : ℝ) (x : Space) := physicalCarrierAngularProfile u (t, x)
  let v (t : ℝ) (x : Space) := physicalCarrierAngularProfile (scalarTransport B₁ u) (t, x)
  let U₁ (t : ℝ) (x : Space) := carrierP χ (H t) x • w t x
  let X (t : ℝ) := weylFourierOp ν (q t) (U₁ t)
  let Y (t : ℝ) (x : Space) := carrierP χ (H t) x • v t x
  let Z (plus : Bool) (t : ℝ) (x : Space) :=
    (if plus then highSignPlus else highSignMinus) (X t x) (Y t x)
  let Vfull (z : CT) := V z.1 / H z.1 ^ 2 + W z
  let F (t : ℝ) (x : Space) := carrierP χ (H t) x •
    physicalCarrierAngularProfile (scalarShiftedOperator B₁ m Vfull c u) (t, x)
  let G (t : ℝ) (x : Space) := carrierP χ (H t) x •
    physicalCarrierAngularProfile (fun z ↦ (W z + c ^ 2) • u z) (t, x)
  let F₁ (t : ℝ) (x : Space) :=
    (weylFourierOp ν (q t) (positiveCutoffDrift ν (H t) δ χ (d t) (w t)) +
      metricDriftFactorRemainder ν ν ν (d t) (r t) (q t) (U₁ t)) x
  let F₂ (b₁ : ℝ → Fin 3 → Fin 3 → S) (t : ℝ) (x : Space) :=
    (weylPairIntegral ν ν (weylSquareRemainderAmplitude (q t)) (U₁ t) x -
      positiveMetricFourierCorrection (b₁ t) (U₁ t) x) +
    (V t : ℂ) • ((H t ^ 2)⁻¹ •
      weylPairIntegral ν ν (weylPairRemainderAmplitude (p t) (q t)) (U₁ t) x) +
    F t x - G t x + positiveCutoffDrift ν (H t) δ χ (d t) (v t) x +
    ∑ i, ∑ j, lowCarrierCommutator volume (H t) χ
      (lowCarrierMetricAmplitude (b₁ t i j) i j) (w t) x
  (1 / 2 : ℂ) * weylFourierOp ν (r t) (X t) x -
    (c : ℂ) * (Z plus t x - Z (!plus) t x) +
  (if plus then highSignPlus else highSignMinus) (F₁ t x) (F₂ b₁ t x)

/-- Evaluate both signed rate equations on the physical compact carrier. The
two rows use the same pointwise metric data and the same projected residual.
This also supplies differentiability of each signed slice at every covector. -/
theorem exists_graph_join_physical_signed_rows
    (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space)
    {K : Set Space} (hK : IsCompact K)
    (hb : ∀ i j, ContDiff ℝ ∞ (b i j)) (hB : ContDiff ℝ ∞ B)
    (hsym : ∀ p i j, b i j p = b j i p)
    (hbE : ∀ i j p, p.2 ∉ K → b i j p = if i = j then 1 else 0)
    (hBE : ∀ p, p.2 ∉ K → B p = 0)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hell : ∀ p (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b i j p * (ξ i * ξ j))
    {u : CT → ℂ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (V : ℝ → ℝ) (W : CT → ℝ) (hV : Continuous V) (hW : Continuous W)
    {k : ℝ} (hk : 0 < k) (δ c : ℝ) :
    let ν := highSignedShiftMeasure
    let χ := fun s ↦ Real.smoothTransition (s - 1)
    let H := carrierScale k δ
    let B₁ (i : Fin 3) (p : CT) : ℝ := B (levelPhysicalCoordinates p) i
    let β (t : ℝ) (i j : Fin 3) (y : Space) := b i j (t, y)
    let d := graphJoinCommonDriftAmplitude B₁
    let q t := graphJoinMetricSignedAmplitude (β t) false
    let p t := graphJoinMetricSignedAmplitude (β t) true
    let r := graphJoinMaterialRateAmplitude b B
    let w (t : ℝ) (x : Space) := physicalCarrierAngularProfile u (t, x)
    let v (t : ℝ) (x : Space) := physicalCarrierAngularProfile (scalarTransport B₁ u) (t, x)
    let U₁ (t : ℝ) (x : Space) := carrierP χ (H t) x • w t x
    let X (t : ℝ) := weylFourierOp ν (q t) (U₁ t)
    let Y (t : ℝ) (x : Space) := carrierP χ (H t) x • v t x
    let Z (plus : Bool) (t : ℝ) (x : Space) :=
      (if plus then highSignPlus else highSignMinus) (X t x) (Y t x)
    let L := graphJoinPhysicalMixedLower b B u V W k δ c
    (∀ t, WeylAmplitudeBounds (d t) 1) → (∀ t, WeylAmplitudeBounds (r t) 0) →
    (∀ t, WeylAmplitudeBounds (q t) 1) → (∀ t, WeylAmplitudeBounds (p t) (-1)) →
    (∀ t, WeylAmplitudeBounds (graphJoinMetricTimeAmplitude b t) 1) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t z ξ,
      ‖q t z ξ‖ ≤ C * J ξ ∧ ‖graphJoinMetricTimeAmplitude b t z ξ‖ ≤ C * J ξ) →
    ∃ b₁ : ℝ → Fin 3 → Fin 3 → S,
      (∀ t i j y, ↑(if i = j then (1 : ℝ) else 0) + b₁ t i j y = (β t i j y : ℂ)) ∧
      (∀ plus t x, DifferentiableAt ℝ (fun a ↦ Z plus a x) t) ∧
      ∀ plus t, ∀ᵐ x ∂(volume : Measure Space), HasDerivAt (fun a ↦ Z plus a x)
        (highCrossRadianRate ν (q t) (d t) (graphJoinRapidReciprocalAmplitude (β t) (H t) (V t))
          plus (Z plus t) (Z (!plus) t) (L b₁ plus t) x) t := by
  intro ν χ H B₁ β d q p r w v U₁ X Y Z L hd hr hq hp hqt hC
  have hB₁ (i : Fin 3) : ContDiff ℝ ∞ (B₁ i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp
      (hB.comp levelPhysicalCoordinates.contDiff)
  have hB₁K (i : Fin 3) (t : ℝ) : HasCompactSupport (B₁ i ∘ scalarSliceMap t) := by
    refine hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun y hy ↦ ?_) hK.isClosed)
    by_contra hn
    apply hy
    change B (t, y) i = 0
    rw [hBE (t, y) hn]
    rfl
  have hquad (t : ℝ) (x ξ : Space) := graph_join_metric_quadratic_nonneg (β t) hκ
    (fun y ξ ↦ hell (t, y) ξ) x ξ
  have hqt' (t : ℝ) (z ξ : Space) : HasDerivAt (fun s ↦ q s z ξ) (graphJoinMetricTimeAmplitude b t z ξ) t :=
    hasDerivAt_graph_join_metric_angular_amplitude β hK hb (fun t i j x ↦ hbE i j (t, x)) hquad t z ξ
  obtain ⟨C, hC₀, hCj⟩ := hC
  have hX (t : ℝ) (x : Space) : HasDerivAt (fun s ↦ X s x)
      (weylFourierOp ν (graphJoinMetricTimeAmplitude b t) (U₁ t) x +
        weylFourierOp ν (q t) (fun ξ ↦ deriv (fun s ↦ U₁ s ξ) t) x) t :=
    hasDerivAt_graph_join_cutoff_metric_action (fun t ↦ (hq t).measurable) (fun t ↦ (hqt t).measurable)
      (fun z t ξ ↦ hqt' t z ξ) hC₀ hCj hu huc t k δ x
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hχb (s : ℝ) : χ s ∈ Icc (0 : ℝ) 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ₀ (s : ℝ) (hs : s ≤ 1) : χ s = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs)
  have hχ₁ (s : ℝ) (hs : 2 ≤ s) : χ s = 1 := Real.smoothTransition.one_of_one_le (by linarith only [hs])
  have hY (t : ℝ) (x : Space) : DifferentiableAt ℝ (fun s ↦ Y s x) t :=
    (hasDerivAt_high_physical_projected_velocity hB₁ hu huc (hχ.differentiable (by simp)) k δ t x).differentiableAt
  have hU₁ (t : ℝ) : ∃ U : S, ∀ x, U x = U₁ t x := by
    obtain ⟨U, hU⟩ := exists_schwartz_positive_displacement_of_compact_test hu huc
      hχ hχb hχ₀ hχ₁ (H t) t
    refine ⟨U, fun x ↦ ?_⟩
    rw [hU x, show compactPhysicalAngularFourierSlice hu huc t x = w t x from
      compactPhysicalAngularFourierSlice_apply hu huc t x]
    exact Complex.real_smul.symm
  have hv := isTest_transport hB₁ (show IsTest u from ⟨hu, huc⟩)
  have hY₂ (t : ℝ) : MemLp (Y t) 2 (volume : Measure Space) := by
    obtain ⟨U, hU⟩ := exists_schwartz_positive_displacement_of_compact_test hv.1 hv.2
      hχ hχb hχ₀ hχ₁ (H t) t
    have he : (U : Space → ℂ) = Y t := funext fun x ↦ by
      rw [hU x, show compactPhysicalAngularFourierSlice hv.1 hv.2 t x = v t x from
        compactPhysicalAngularFourierSlice_apply hv.1 hv.2 t x]
      exact Complex.real_smul.symm
    rw [← he]
    exact U.memLp 2 (by norm_num) volume
  have hX₂ (t : ℝ) : MemLp (X t) 2 (volume : Measure Space) := by
    obtain ⟨U, hU⟩ := hU₁ t
    have hU₂ := memLp_japaneseBracket_pow_smul_schwartz U 1
    have hW : Integrable (fun z : Space ↦ (hq t).C₀ * (2 * J z)) ν :=
      graph_join_integrable_const_shift_bracket (hq t).C₀
        (nonneg_of_le_bracket ((hq t).norm_le 0 0) (norm_nonneg _))
    have h := memLp_weylShiftIntegral 1 1 (hq t).measurable
      (.of_forall (hq t).norm_le) (by simpa only [sub_self, abs_zero, abs_one, zero_add, Real.rpow_one] using hW)
      (by simpa only [Real.rpow_one, pow_one] using hU₂)
    have he : (fun x ↦ weylShiftIntegral ν (q t) (U₁ t) x) = X t := by
      funext x
      rfl
    simpa only [sub_self, Real.rpow_zero, one_smul, funext hU, he] using h.2.1
  let Vfull (z : CT) := V z.1 / H z.1 ^ 2 + W z
  let m₀ (i j : Fin 3) (p : CT) := b i j (levelPhysicalCoordinates p)
  let F (t : ℝ) (x : Space) := carrierP χ (H t) x •
    physicalCarrierAngularProfile (scalarShiftedOperator B₁ m₀ Vfull c u) (t, x)
  let G (t : ℝ) (x : Space) := carrierP χ (H t) x •
    physicalCarrierAngularProfile (fun z ↦ (W z + c ^ 2) • u z) (t, x)
  let F₁ (t : ℝ) (x : Space) :=
    (weylFourierOp ν (q t) (positiveCutoffDrift ν (H t) δ χ (d t) (w t)) +
      metricDriftFactorRemainder ν ν ν (d t) (r t) (q t) (U₁ t)) x
  let F₂ (b₁ : ℝ → Fin 3 → Fin 3 → S) (t : ℝ) (x : Space) :=
    (weylPairIntegral ν ν (weylSquareRemainderAmplitude (q t)) (U₁ t) x -
      positiveMetricFourierCorrection (b₁ t) (U₁ t) x) +
    (V t : ℂ) • ((H t ^ 2)⁻¹ •
      weylPairIntegral ν ν (weylPairRemainderAmplitude (p t) (q t)) (U₁ t) x) +
    F t x - G t x + positiveCutoffDrift ν (H t) δ χ (d t) (v t) x +
    ∑ i, ∑ j, lowCarrierCommutator volume (H t) χ
      (lowCarrierMetricAmplitude (b₁ t i j) i j) (w t) x
  have hx (t : ℝ) : ∀ᵐ x ∂(volume : Measure Space), deriv (fun s ↦ X s x) t =
      weylFourierOp ν (q t) (Y t) x - Complex.I * weylFourierOp ν (d t) (X t) x +
        weylFourierOp ν (r t) (X t) x + F₁ t x := by
    have h := ae_graph_join_material_first_row b B hK hb hB hsym hbE hBE
      (fun p ξ ↦ (mul_nonneg hκ (sq_nonneg ‖ξ‖)).trans (hell p ξ)) hu huc t k δ
      (hd t) (hq t) (hr t) (hX t) (hqt t).measurable ⟨C, fun z ξ ↦ (hCj t z ξ).2⟩
    filter_upwards [h] with x hx
    change deriv (fun s ↦ X s x) t + Complex.I * weylFourierOp ν (d t) (X t) x =
      weylFourierOp ν (q t) (Y t) x + weylFourierOp ν (r t) (X t) x + F₁ t x at hx
    linear_combination hx
  have hy (t : ℝ) := exists_ae_graph_join_velocity_evaluated_row B₁ hB₁ hB₁K β hK hb
    (fun t i j y ↦ hbE i j (t, y)) (fun t i j y ↦ hsym (t, y) j i) hκ (fun t y ξ ↦ hell (t, y) ξ)
    hp hq hu huc V W hV hW hk δ c t (hd t)
  choose b₁ hb₁ hy using hy
  refine ⟨b₁, hb₁, ?_, ?_⟩
  · intro plus t x
    cases plus <;>
      simp only [Z, Bool.false_eq_true, ite_false, ite_true, highSignPlus, highSignMinus, smul_eq_mul]
    · exact (((hX t x).differentiableAt).add ((hY t x).const_mul Complex.I)).const_mul _
    · exact (((hX t x).differentiableAt).sub ((hY t x).const_mul Complex.I)).const_mul _
  · intro plus t
    have hF (i : Fin 2) : ∀ᵐ x ∂(volume : Measure Space),
        Integrable (fun z ↦ q t z (x - (1 / 2 : ℝ) • z) * (if i = 0 then X else Y) t (x - z)) ν := by
      fin_cases i
      · exact graph_join_slice_order_one (hq t) (hX₂ t)
      · exact graph_join_slice_order_one (hq t) (hY₂ t)
    have hD (i : Fin 2) : ∀ᵐ x ∂(volume : Measure Space),
        Integrable (fun z ↦ d t z (x - (1 / 2 : ℝ) • z) * (if i = 0 then X else Y) t (x - z)) ν := by
      fin_cases i
      · exact graph_join_slice_order_one (hd t) (hX₂ t)
      · exact graph_join_slice_order_one (hd t) (hY₂ t)
    have hy' : ∀ᵐ x ∂(volume : Measure Space), deriv (fun a ↦ Y a x) t =
        -weylFourierOp ν (q t) (X t) x -
          ((V t / H t ^ 2 : ℝ) : ℂ) * weylFourierOp ν (p t) (X t) x -
          Complex.I * weylFourierOp ν (d t) (Y t) x - (2 * (c : ℂ)) * Y t x + F₂ b₁ t x := by
      filter_upwards [hy t] with x hx
      rw [hx.deriv, ← weylFourierOp_graph_join_rapid_reciprocal (β t) (H t) (V t) (X t) x]
      unfold F₂
      ring
    have he := ae_hasDerivAt_graph_join_rapid_signed_slice (c := c) (b := β t)
      (fun x ↦ (hX t x).differentiableAt) (hY t) (hx t) hy' hF hD plus
    have hL : L b₁ plus t = fun x ↦ (1 / 2 : ℂ) * weylFourierOp ν (r t) (X t) x -
        (c : ℂ) * (Z plus t x - Z (!plus) t x) +
        (if plus then highSignPlus else highSignMinus) (F₁ t x) (F₂ b₁ t x) := by
      funext x
      rfl
    change ∀ᵐ x ∂(volume : Measure Space), HasDerivAt (fun a ↦ Z plus a x)
      (highCrossRadianRate ν (q t) (d t) (graphJoinRapidReciprocalAmplitude (β t) (H t) (V t))
        plus (Z plus t) (Z (!plus) t) (L b₁ plus t) x) t
    rw [hL]
    cases plus <;> simpa only [Z, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true] using he

/-- Differentiate a physical symbol with the radian covector fixed. -/
@[expose] def graphJoinFixedCovectorTimeDerivative (f : ℝ × Space × Space → ℂ)
    (p : ℝ × Space × Space) : ℂ := fderiv ℝ f p (1, 0, 0)

/-- Compact spatial and temporal supports, together with standard fixed
covector jets, give the actual signed shift test and its differentiable
quantization. This applies to the metric quotient of a logarithmic probe. -/
theorem exists_graph_join_compact_symbol_test_quantization
    {f : ℝ × Space × Space → ℂ} (hf : ContDiff ℝ ∞ f)
    {K : Set Space} (hK : IsCompact K) (hKs : ∀ t y ξ, y ∉ K → f (t, y, ξ) = 0)
    {s : Set ℝ} (hs : IsClosed s) (hs₀ : ∀ t y ξ, t ∉ s → f (t, y, ξ) = 0) :
    let f₁ := graphJoinFixedCovectorTimeDerivative f
    let f₂ := graphJoinFixedCovectorTimeDerivative f₁
    let f₃ := graphJoinFixedCovectorTimeDerivative f₂
    let a (F : ℝ × Space × Space → ℂ) (t : ℝ) := highSignedShiftAmplitude 0 (fun y ξ ↦ F (t, y, ξ))
    let q := a f
    let qt := a f₁
    (∃ C ≥ (0 : ℝ), ∀ F ∈ ({f, f₁, f₂, f₃} : Set (ℝ × Space × Space → ℂ)),
      ∀ t ξ n, n ≤ 12 → ∀ y, ‖iteratedFDeriv ℝ n (fun x ↦ F (t, x, ξ)) y‖ ≤ C * (J ξ)⁻¹) →
    ∃ A : ℝ → Op, ContDiff ℝ 1 A ∧ tsupport A ⊆ s ∧
      (∀ t w, A t w =ᵐ[volume] weylFourierOp highSignedShiftMeasure (q t) w) ∧
      (∀ t w, deriv A t w =ᵐ[volume] weylFourierOp highSignedShiftMeasure (qt t) w) ∧
      (∀ t ∉ s, q t = 0 ∧ qt t = 0) ∧
      ∃ C ≥ (0 : ℝ), ∀ t z ξ, ‖q t z ξ‖ ≤ C * (J ξ)⁻¹ ∧ ‖qt t z ξ‖ ≤ C * (J ξ)⁻¹ := by
  intro f₁ f₂ f₃ a q qt ⟨C, hC, hJ⟩
  let d := graphJoinFixedCovectorTimeDerivative
  have hdiff {F : ℝ × Space × Space → ℂ} (hF : ContDiff ℝ ∞ F) (t : ℝ) (y ξ : Space) :
      HasDerivAt (fun s ↦ F (s, y, ξ)) (d F (t, y, ξ)) t :=
    (hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (y, ξ)))
  have hdt {F : ℝ × Space × Space → ℂ} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (d F) :=
    (hF.fderiv_right (by simp)).clm_apply contDiff_const
  have h1 : ContDiff ℝ ∞ f₁ := hdt hf
  have h2 : ContDiff ℝ ∞ f₂ := hdt h1
  have h3 : ContDiff ℝ ∞ f₃ := hdt h2
  have hZ {F : ℝ × Space × Space → ℂ} (hF : ContDiff ℝ ∞ F)
      (hZ : ∀ t y ξ, y ∉ K → F (t, y, ξ) = 0) (t : ℝ) (y ξ : Space) (hy : y ∉ K) :
      d F (t, y, ξ) = 0 :=
    (hdiff hF t y ξ).unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
      (.of_forall fun s ↦ hZ s y ξ hy))
  have hk1 : ∀ t y ξ, y ∉ K → f₁ (t, y, ξ) = 0 := hZ hf hKs
  have hk2 : ∀ t y ξ, y ∉ K → f₂ (t, y, ξ) = 0 := hZ h1 hk1
  have hk3 : ∀ t y ξ, y ∉ K → f₃ (t, y, ξ) = 0 := hZ h2 hk2
  have ha {F : ℝ × Space × Space → ℂ} (hF : ContDiff ℝ ∞ F)
      (hF₀ : ∀ t y ξ, y ∉ K → F (t, y, ξ) = 0) (z : Space) (t : ℝ) (ξ : Space) :
      HasDerivAt (fun s ↦ a F s z ξ) (a (d F) t z ξ) t := by
    apply hasDerivAt_highSignedShiftAmplitude_time (e := fun _ _ ↦ 0) (et := fun _ _ ↦ 0)
      (a := t) hK _ hF₀ (fun y ξ ↦ hdiff hF t y ξ)
      (fun _ ↦ hasDerivAt_const t (0 : ℂ)) z ξ
    intro x
    exact (hF.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  have hm {F : ℝ × Space × Space → ℂ} (hF : ContDiff ℝ ∞ F) (t : ℝ) :
      Measurable (Function.uncurry (a F t)) :=
    measurable_highSignedShiftAmplitude (hF.continuous.measurable.comp
      (measurable_const.prodMk measurable_id)) measurable_const
  obtain ⟨D, hD, hDq⟩ := exists_norm_highSignedShiftAmplitude_le_of_spatial_jets hK
  have hB {F : ℝ × Space × Space → ℂ} (hF : ContDiff ℝ ∞ F)
      (hF₀ : ∀ t y ξ, y ∉ K → F (t, y, ξ) = 0)
      (hFJ : F ∈ ({f, f₁, f₂, f₃} : Set (ℝ × Space × Space → ℂ))) (t : ℝ) (z ξ : Space) :
      ‖a F t z ξ‖ ≤ (D * C) * (J ξ)⁻¹ := by
    have h := hDq (C := C * (J ξ)⁻¹) (f := fun y (_ : Space) ↦ F (t, y, ξ)) (e := 0)
      0 (mul_nonneg hC (inv_nonneg.mpr (japaneseBracket_pos ξ).le)) (fun _ ↦ ⟨
        (hF.of_le (by simp : (12 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp
          (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)),
        closure_minimal (fun y hy ↦ by by_contra hn; exact hy (hF₀ t y ξ hn)) hK.isClosed,
        fun n hn y ↦ by simpa only [pow_zero, mul_one] using hJ F hFJ t ξ n hn y⟩)
      (fun x ↦ by simp only [Pi.zero_apply, norm_zero, pow_zero, mul_one]; positivity [japaneseBracket_pos ξ]) z ξ
    change ‖a F t z ξ‖ ≤ _
    simpa only [pow_zero, mul_one, ← mul_assoc, a, highSignedShiftAmplitude, signedAtomShiftAmplitude, windowSpatialFourier] using h
  have hpos : 0 ≤ D * C := mul_nonneg hD hC
  have hmono (x : Space) : (D * C) * (J x)⁻¹ ≤ D * C := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (one_le_japaneseBracket x)) hpos
  have hqt₀ (t : ℝ) (ht : t ∉ s) (y ξ : Space) : f₁ (t, y, ξ) = 0 := by
    refine (hdiff hf t y ξ).unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [hs.isOpen_compl.mem_nhds ht] with a ha
    exact hs₀ a y ξ ha
  have hzero (F : ℝ × Space × Space → ℂ) (t : ℝ)
      (hF : ∀ y ξ, F (t, y, ξ) = 0) : a F t = 0 := by
    have h : (fun y ξ ↦ F (t, y, ξ)) = 0 := funext fun y ↦ funext fun ξ ↦ hF y ξ
    funext z ξ
    change highSignedShiftAmplitude 0 (fun y ξ ↦ F (t, y, ξ)) z ξ = 0
    rw [h]
    simp [highSignedShiftAmplitude, signedAtomShiftAmplitude, windowSpatialFourier, Real.fourier_eq']
  have hq₀ (t : ℝ) (ht : t ∉ s) : q t = 0 := hzero f t (fun y ξ ↦ hs₀ t y ξ ht)
  have hqb (t : ℝ) (z ξ : Space) : ‖q t z ξ‖ ≤ (D * C) * (J ξ)⁻¹ :=
    hB hf hKs (by simp) t z ξ
  have hqtb (t : ℝ) (z ξ : Space) : ‖qt t z ξ‖ ≤ (D * C) * (J ξ)⁻¹ :=
    hB h1 hk1 (by simp) t z ξ
  obtain ⟨A, hA, hAs, hAq, hAqt⟩ := exists_graph_join_mixed_test_quantization
    (q₂ := a f₂) (q₃ := a f₃) (C := D * C)
    (fun t ↦ ⟨hm hf t, hm h1 t, hm h2 t⟩)
    (fun t z x ↦ ⟨(hqb t z x).trans (hmono x), (hqtb t z x).trans (hmono x)⟩)
    (fun a₀ ↦ ⟨1, by norm_num, D * C, hpos, fun z t _ x ↦
      ⟨ha hf hKs z t x, ha h1 hk1 z t x, ha h2 hk2 z t x,
        (hB h2 hk2 (by simp) t z x).trans (hmono x),
        (hB h3 hk3 (by simp) t z x).trans (hmono x)⟩⟩) hs hq₀
  exact ⟨A, hA, hAs, hAq, hAqt, fun t ht ↦ ⟨hq₀ t ht, hzero f₁ t (hqt₀ t ht)⟩,
    D * C, hpos, fun t z x ↦ ⟨hqb t z x, hqtb t z x⟩⟩

/-- The two signed fields built from the uncut physical test and its
projected transport velocity. -/
@[expose] def graphJoinPhysicalMixedMode
    (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space) (u : CT → ℂ)
    (k δ : ℝ) (plus : Bool) (p : FT) : ℂ :=
  let Z := positiveFrequencyState highSignedShiftMeasure
    (graphJoinMetricSignedAmplitude (fun i j x ↦ b i j (p.1, x)) false)
    (fun r ↦ Real.smoothTransition (r - 1)) (carrierScale k δ p.1)
    (fun x ↦ physicalCarrierAngularProfile u (p.1, x))
    (fun x ↦ physicalCarrierAngularProfile
      (scalarTransport (fun i w ↦ B (levelPhysicalCoordinates w) i) u) (p.1, x))
  (if plus then highSignPlus else highSignMinus) (Z.1 p.2) (Z.2 p.2)

/-- Exact identification of the current fields with those of the metric
extraction when the drift is written in rebased physical coordinates. -/
theorem graph_join_physical_mixed_mode_eq_radian_state
    (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space) (u : CT → ℂ)
    (F : AdjointProfiles 3 (2 * Real.pi)) (k δ : ℝ)
    (hB : ∀ i p, B (levelPhysicalCoordinates p) i = F.B δ 0 1 k 0 i p)
    (plus : Bool) (p : FT) :
    let Z := graphJoinRadianState (fun t i j x ↦ b i j (t, x)) F δ k u
    graphJoinPhysicalMixedMode b B u k δ plus p =
      (if plus then highSignPlus else highSignMinus) (Z.1 p) (Z.2 p) := by
  intro Z
  have he := graph_join_radian_state_eq_positive_frequency (fun t i j x ↦ b i j (t, x)) F δ k u p.1 p.2
  unfold graphJoinPhysicalMixedMode
  rw [show (fun i w ↦ B (levelPhysicalCoordinates w) i) = F.B δ 0 1 k 0 from funext fun i ↦ funext (hB i)]
  change _ = (if plus then highSignPlus else highSignMinus) (Z.1 p) (Z.2 p)
  exact (congrArg (fun z : ℂ × ℂ ↦ (if plus then highSignPlus else highSignMinus) z.1 z.2) he).symm

/-- The rapid envelope required by the physical mixed limit follows on any
fixed positive logarithmic band, with the same threshold for all
sufficiently late members of the sequence. -/
theorem exists_graph_join_mixed_rapid_envelope_on_band
    {K : Set Space} (hK : IsCompact K) {δ η : ℝ} (hδ : 0 ≤ δ) (hη : η ∈ Ioo (0 : ℝ) 1)
    {k : ℕ → ℝ} (hk : ∀ n, 0 < k n) (hk₀ : Tendsto k atTop (𝓝 0))
    {lam : ℕ → ℝ → Space → Space → ℝ} {Q : ℕ → ℝ → Space → Space → ℂ}
    {V : ℕ → ℝ → ℝ} {B D M : ℝ} (hB : 0 ≤ B) (hD : 1 ≤ D) (hM : 0 ≤ M)
    (hV : ∀ n t, |V n t| ≤ M)
    (hl : ∀ n t ξ, ContDiff ℝ ∞ (fun y ↦ lam n t y ξ))
    (hl₀ : ∀ n t y ξ, 0 < lam n t y ξ)
    (hQ : ∀ n t ξ, ContDiff ℝ ∞ (fun y ↦ Q n t y ξ))
    (hs : ∀ n t ξ, tsupport (fun y ↦ Q n t y ξ) ⊆ K)
    (hQ₀ : ∀ n t, t ≤ 0 → Q n t = 0)
    (hj : ∀ n t ξ i, 1 ≤ i → i ≤ 8 → ∀ y ∈ tsupport (fun x ↦ Q n t x ξ),
      ‖iteratedFDeriv ℝ i (fun x ↦ carrierScale (k n) δ t * lam n t x ξ) y‖ ≤
        D * (carrierScale (k n) δ t * lam n t y ξ))
    (hQj : ∀ n t ξ i, i ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ i (fun x ↦ Q n t x ξ) y‖ ≤ B) :
    let H := fun n ↦ carrierScale (k n) δ
    let N := fun n t ↦ max 1 (Real.log (1 / H n t))
    let A := fun n t ↦ highCrossPotentialAmplitude (fun y ξ ↦ H n t * lam n t y ξ) (Q n t) (V n t)
    (∀ᶠ n in atTop, ∀ t > 0, ∀ ξ, ∀ y ∈ tsupport (fun x ↦ Q n t x ξ),
      η < (twoScaleCoordinates (H n t * lam n t y ξ) (N n t)).2) →
    ∃ W : Space → ℝ, Integrable W radianShiftMeasure ∧ (∀ z, 0 ≤ W z) ∧
      ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∀ t z x, ‖A n t z x‖ ≤ ε n * W z := by
  intro H N A hsep
  let α := η / (1 - η)
  let a := 10 / α
  have hα : 0 < α := div_pos hη.1 (sub_pos.mpr hη.2)
  have ha : 0 < a := div_pos (by norm_num) hα
  have he : α / (1 + α) = η := by
    have hd := (sub_pos.mpr hη.2).ne'
    have hden := (add_pos_of_pos_of_nonneg zero_lt_one hα.le).ne'
    apply (div_eq_iff hden).mpr
    dsimp only [α]
    field_simp [hd]
    ring
  have hscale (L : ℝ) : 10 * (L / a) = α * L := by
    dsimp only [a]
    field_simp [hα.ne']
  have hpos (n : ℕ) (t : ℝ) : 0 < H n t := mul_pos (hk n) (Real.exp_pos _)
  obtain ⟨W, hW, hW₀, hA⟩ := exists_high_physical_log_potential_envelope hK
    (k := fun n t y ξ ↦ H n t * lam n t y ξ) ha hδ (.of_forall hk) hk₀ hB hD hM hV
    (fun n t ξ ↦ contDiff_const.mul (hl n t ξ)) (fun n t y ξ ↦ mul_pos (hpos n t) (hl₀ n t y ξ))
    hQ hs hQ₀ hj hQj (by
      filter_upwards [hsep] with n hn
      intro t ht ξ y hy
      have hcut := hn t ht ξ y hy
      rw [← he] at hcut
      have hN : 0 < N n t := zero_lt_one.trans_le (le_max_left _ _)
      have h := (graph_join_chart_log_support_iff (hpos n t) hN (hl₀ n t y ξ).le hα.le).mp hcut
      change 10 * (Real.log (1 / H n t) / a) < H n t * lam n t y ξ
      rw [hscale]
      exact (mul_le_mul_of_nonneg_left (le_max_right 1 _) hα.le).trans_lt h)
  exact ⟨W, hW, hW₀, _, (fun _ ↦ sq_nonneg _),
    (eventually_uniform_high_separated_log_inverse_square ha hδ (.of_forall hk) hk₀).1, hA⟩

/-- The mixed current of compact physical carriers, with the actual time
quantization and the actual signed derivatives. The remaining conditions
are quantitative spatial symbol and lower forcing bounds. -/
theorem tendsto_graph_join_physical_mixed_of_probe_bounds
    (b : ℕ → Fin 3 → Fin 3 → FT → ℝ) (B : ℕ → FT → Space) (w : ℕ → CT → ℂ)
    {K : Set Space} (hK : IsCompact K)
    (hb : ∀ n i j, ContDiff ℝ ∞ (b n i j)) (hB : ∀ n, ContDiff ℝ ∞ (B n))
    (hsym : ∀ n p i j, b n i j p = b n j i p)
    (hbE : ∀ n i j p, p.2 ∉ K → b n i j p = if i = j then 1 else 0)
    (hBE : ∀ n p, p.2 ∉ K → B n p = 0)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hell : ∀ n p (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b n i j p * (ξ i * ξ j))
    (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hwc : ∀ n, HasCompactSupport (w n))
    (V : ℕ → ℝ → ℝ) (W : ℕ → CT → ℝ)
    (hV : ∀ n, Continuous (V n)) (hW : ∀ n, Continuous (W n))
    (k c : ℕ → ℝ) (hk : ∀ n, 0 < k n) (hk₀ : Tendsto k atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 ≤ δ) {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1)
    (b₁ : ℕ → ℝ → Fin 3 → Fin 3 → S)
    (hb₁ : ∀ n t i j y, ↑(if i = j then (1 : ℝ) else 0) + b₁ n t i j y = (b n i j (t, y) : ℂ))
    {Q : ℕ → ℝ × Space × Space → ℂ} (hQ : ∀ n, ContDiff ℝ ∞ (Q n))
    {KQ : Set Space} (hKQ : IsCompact KQ) (hQk : ∀ n t y ξ, y ∉ KQ → Q n (t, y, ξ) = 0)
    (a₀ a₁ a₂ a₃ : ℕ → ℝ) (ha₁ : ∀ n, a₁ n ≤ a₂ n) (ha₀ : ∀ n, a₀ n < a₁ n)
    (ha₃ : ∀ n, a₂ n < a₃ n) (s : ℕ → Set ℝ) (hs : ∀ n, IsClosed (s n))
    (hsa : ∀ n, s n ⊆ Ioo (a₁ n) (a₂ n)) (hspos : ∀ n, s n ⊆ Ioi (0 : ℝ))
    (hQs : ∀ n t y ξ, t ∉ s n → Q n (t, y, ξ) = 0) :
    let ν := highSignedShiftMeasure
    let H n := carrierScale (k n) δ
    let β (n : ℕ) (t : ℝ) (i j : Fin 3) (y : Space) := b n i j (t, y)
    let d (n : ℕ) := graphJoinCommonDriftAmplitude (fun i p ↦ B n (levelPhysicalCoordinates p) i)
    let G₀ (n : ℕ) (t : ℝ) := graphJoinMetricSignedAmplitude (β n t) false
    let P₀ (n : ℕ) (t : ℝ) := graphJoinMetricSignedAmplitude (β n t) true
    let M (n : ℕ) := graphJoinMaterialRateAmplitude (b n) (B n)
    let lam (n : ℕ) (p : ℝ × Space × Space) :=
      graphMetricRoot (β n p.1) p.2.1 ((2 * Real.pi : ℝ)⁻¹ • p.2.2)
    let φ (n : ℕ) (p : ℝ × Space × Space) := Q n p / (2 * (lam n p : ℂ))
    let q n t := highSignedShiftAmplitude 0 (fun y ξ ↦ φ n (t, y, ξ))
    let qt n t := highSignedShiftAmplitude 0 (fun y ξ ↦ graphJoinFixedCovectorTimeDerivative (φ n) (t, y, ξ))
    let A₀ n t := highSignedShiftAmplitude 0 (fun y ξ ↦ Q n (t, y, ξ))
    let A₁ n t := highCrossPotentialAmplitude (fun y ξ ↦ H n t * lam n (t, y, ξ))
      (fun y ξ ↦ Q n (t, y, ξ) / 2) (V n t)
    let U₁ (n : ℕ) (p : FT) := carrierP (fun m ↦ Real.smoothTransition (m - 1)) (H n p.1) p.2 •
      physicalCarrierAngularProfile (w n) p
    let Z (plus : Bool) (n : ℕ) := graphJoinPhysicalMixedMode (b n) (B n) (w n) (k n) δ plus
    let L (plus : Bool) (n : ℕ) (p : FT) :=
      graphJoinPhysicalMixedLower (b n) (B n) (w n) (V n) (W n) (k n) δ (c n) (b₁ n) plus p.1 p.2
    (∀ n t, WeylAmplitudeBounds (M n t) 0) →
    (∀ n t, WeylAmplitudeBounds (graphJoinMetricTimeAmplitude (b n) t) 1) →
    (∀ n, ∃ C ≥ (0 : ℝ), ∀ t z ξ,
      ‖G₀ n t z ξ‖ ≤ C * J ξ ∧ ‖graphJoinMetricTimeAmplitude (b n) t z ξ‖ ≤ C * J ξ) →
    (∃ C ≥ (0 : ℝ), ∀ n, ∀ l ≤ 3, ∀ t ξ m, m ≤ 12 → ∀ y,
      ‖iteratedFDeriv ℝ m (fun x ↦
        (graphJoinFixedCovectorTimeDerivative^[l] (φ n)) (t, x, ξ)) y‖ ≤
          C * (J ξ)⁻¹) →
    (hq : ∀ n t, WeylAmplitudeBounds (q n t) (-1)) →
    (hg : ∀ n t, WeylAmplitudeBounds (G₀ n t) 1) →
    (hd : ∀ n t, WeylAmplitudeBounds (d n t) 1) →
    (hp : ∀ n t, WeylAmplitudeBounds (P₀ n t) (-1)) →
    (∃ D E : ℝ, 0 ≤ D ∧ 0 ≤ E ∧
      (∀ n t, (hq n t).C₀ ≤ D ∧ (hq n t).C₁ ≤ D ∧ (hq n t).C₂ ≤ D) ∧
      (∀ n t z ξ, ‖qt n t z ξ‖ ≤ D * J ξ ^ (-1 : ℝ)) ∧
      (∀ n t, (hg n t).C₀ ≤ E ∧ (hg n t).C₁ ≤ E ∧ (hg n t).C₂ ≤ E) ∧
      (∀ n t, (hd n t).C₀ ≤ E ∧ (hd n t).C₁ ≤ E ∧ (hd n t).C₂ ≤ E) ∧
      (∀ n t, (hp n t).C₀ ≤ E ∧ (hp n t).C₁ ≤ E)) →
    (∀ n, Measurable (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2) ∧
      Measurable (fun p : ℝ × Space × Space ↦ qt n p.1 p.2.1 p.2.2) ∧
      Measurable (fun p : ℝ × Space × Space ↦ d n p.1 p.2.1 p.2.2) ∧
      Measurable (fun p : ℝ × Space × Space ↦ A₀ n p.1 p.2.1 p.2.2) ∧
      Measurable (fun p : ℝ × Space × Space ↦ A₁ n p.1 p.2.1 p.2.2)) →
    (∃ C ≥ (0 : ℝ), ∀ n t, |V n t| ≤ C) →
    (∃ C ≥ (0 : ℝ), ∀ n t ξ m, m ≤ 12 → ∀ y, ‖iteratedFDeriv ℝ m (fun x ↦ Q n (t, x, ξ)) y‖ ≤ C) →
    (∃ D ≥ (1 : ℝ), ∀ n t ξ i, 1 ≤ i → i ≤ 8 → ∀ y ∈ tsupport (fun x ↦ Q n (t, x, ξ) / 2),
      ‖iteratedFDeriv ℝ i (fun x ↦ H n t * lam n (t, x, ξ)) y‖ ≤ D * (H n t * lam n (t, y, ξ))) →
    (∀ᶠ n in atTop, ∀ t > 0, ∀ ξ, ∀ y ∈ tsupport (fun x ↦ Q n (t, x, ξ) / 2),
      η < (twoScaleCoordinates (H n t * lam n (t, y, ξ)) (max 1 (Real.log (1 / H n t)))).2) →
    (∀ n, Measurable (U₁ n) ∧ MemLp (U₁ n) 2 MFT) →
    Tendsto (fun n ↦ lpNorm (U₁ n) 2 MFT) atTop (𝓝 0) →
    (∀ plus, free_of_bounded_frequencies MFT (Z plus) ∧ ∀ n, Measurable (Z plus n)) →
    (∃ C : ℝ, ∀ plus n, Measurable (L plus n) ∧ MemLp (L plus n) 2 MFT ∧ lpNorm (L plus n) 2 MFT ≤ C) →
    Tendsto (fun n ↦ ∫ p, highPhysicalMidpointKernel id (A₀ n) (Z true n) (Z false n) p ∂(ν.prod MFT))
      atTop (𝓝 0) := by
  intro ν H β d G₀ P₀ M lam φ q qt A₀ A₁ U₁ Z L hM hbt hroot hJ hq hg hd hp hCoe hm
    hVC hQbound hrel hband hU₁ hU₀ hz hL
  have hH (n : ℕ) : Continuous (H n) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hHp (n : ℕ) (t : ℝ) : 0 < H n t := mul_pos (hk n) (Real.exp_pos _)
  have hbₘ (n : ℕ) (i j : Fin 3) : Measurable (fun p : FT ↦ β n p.1 i j p.2) := (hb n i j).continuous.measurable
  have hQslice (n : ℕ) (t : ℝ) (ξ : Space) : ContDiff ℝ 8 (fun y ↦ Q n (t, y, ξ)) :=
    ((hQ n).comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).of_le (by simp)
  have hQcomp (n : ℕ) (t : ℝ) (ξ : Space) : HasCompactSupport (fun y ↦ Q n (t, y, ξ)) :=
    hKQ.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun y hy ↦ by
      by_contra hn
      exact hy (hQk n t y ξ hn)) hKQ.isClosed)
  have hSynth (n : ℕ) (t : ℝ) := graph_join_metric_gap_pair_synthesis (β n t) hK
    (fun i j ↦ (hb n i j).comp (contDiff_const.prodMk contDiff_id))
    (fun i j y ↦ hbE n i j (t, y)) hκ (fun y ξ ↦ hell n (t, y) ξ) (hHp n t) (V n t)
    (hQslice n t) (hQcomp n t)
  have hQrt (n : ℕ) : ContDiff ℝ ∞ (lam n) :=
    (graph_join_radian_root_joint_contDiff (b n) (hb n)
      (fun p ξ ↦ (mul_nonneg hκ (sq_nonneg ‖ξ‖)).trans (hell n p ξ))).comp
      ((contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd)
  have hLam_pos (n : ℕ) (p : ℝ × Space × Space) : 0 < lam n p :=
    Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg zero_lt_one
      (graph_join_metric_quadratic_nonneg (β n p.1) hκ (fun y ξ ↦ hell n (p.1, y) ξ) p.2.1
        ((2 * Real.pi : ℝ)⁻¹ • p.2.2)))
  have hφ (n : ℕ) : ContDiff ℝ ∞ (φ n) := by
    have hi : ContDiff ℝ ∞ (fun p ↦ ((2 * lam n p)⁻¹ : ℝ)) :=
      (contDiff_const.mul (hQrt n)).inv (fun p ↦ mul_ne_zero (by norm_num) (hLam_pos n p).ne')
    simpa only [φ, Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_inv, Complex.ofReal_mul,
      Complex.ofReal_ofNat, div_eq_mul_inv] using (hQ n).mul (Complex.ofRealCLM.contDiff.comp hi)
  have ht (n : ℕ) := exists_graph_join_compact_symbol_test_quantization (hφ n) hKQ
    (fun t y ξ h ↦ by simp only [φ, hQk n t y ξ h, zero_div]) (hs n)
    (fun t y ξ h ↦ by simp only [φ, hQs n t y ξ h, zero_div])
  have hjet (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ F ∈ ({φ n, graphJoinFixedCovectorTimeDerivative (φ n),
      graphJoinFixedCovectorTimeDerivative (graphJoinFixedCovectorTimeDerivative (φ n)),
      graphJoinFixedCovectorTimeDerivative (graphJoinFixedCovectorTimeDerivative
        (graphJoinFixedCovectorTimeDerivative (φ n)))} : Set (ℝ × Space × Space → ℂ)),
      ∀ t ξ m, m ≤ 12 → ∀ y, ‖iteratedFDeriv ℝ m (fun x ↦ F (t, x, ξ)) y‖ ≤ C * (J ξ)⁻¹ := by
    obtain ⟨C, hC, hJ⟩ := hJ
    refine ⟨C, hC, fun F hF t ξ m hm y ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF
    rcases hF with rfl | rfl | rfl | rfl
    · simpa [Function.iterate_zero] using hJ n 0 (by decide) t ξ m hm y
    · simpa [Function.iterate_succ_apply'] using hJ n 1 (by decide) t ξ m hm y
    · simpa [Function.iterate_succ_apply'] using hJ n 2 (by decide) t ξ m hm y
    · simpa [Function.iterate_succ_apply'] using hJ n 3 (by decide) t ξ m hm y
  choose A hA hAs hAq hAqt hAₛ C hC hCq using fun n ↦ ht n (hjet n)
  have hZ n := exists_graph_join_physical_signed_rows (b n) (B n) hK (hb n) (hB n) (hsym n)
    (hbE n) (hBE n) hκ (hell n) (hw n) (hwc n) (V n) (W n) (hV n) (hW n) (hk n) δ (c n)
    (hd n) (hM n) (hg n) (hp n) (hbt n) (hroot n)
  choose b₂ hb₂ hdZ hDZ using hZ
  have he (n : ℕ) : b₂ n = b₁ n := by
    funext t i j
    ext y
    exact add_left_cancel ((hb₂ n t i j y).trans (hb₁ n t i j y).symm)
  simp only [he] at hDZ
  let G : Fin 3 → ℕ → ℝ → Space → Space → ℂ := ![G₀, d,
    fun n t ↦ graphJoinRapidReciprocalAmplitude (β n t) (H n t) (V n t)]
  have hGm (i : Fin 3) (n : ℕ) : Measurable (fun p : ℝ × Space × Space ↦ G i n p.1 p.2.1 p.2.2) := by
    fin_cases i
    · exact measurable_graph_join_metric_signed_amplitude_family (β n) (hbₘ n) false
    · exact (hm n).2.2.1
    · have hR : Measurable (fun p : ℝ × Space × Space ↦
          ((V n p.1 / (2 * H n p.1 ^ 2) : ℝ) : ℂ)) :=
        (((hV n).measurable.div (((hH n).measurable.pow_const 2).const_mul 2)).comp measurable_fst).complex_ofReal
      exact hR.mul (measurable_graph_join_metric_signed_amplitude_family (β n) (hbₘ n) true)
  have hGre (i : Fin 3) (n : ℕ) (t : ℝ) (z ξ : Space) : conj (G i n t (-z) ξ) = G i n t z ξ := by
    have hroot' (r : Bool) : conj (graphJoinMetricSignedAmplitude (β n t) r (-z) ξ) =
        graphJoinMetricSignedAmplitude (β n t) r z ξ := by
      cases r
      · simpa only [graphJoinMetricSignedAmplitude, Bool.false_eq_true, ite_false, Complex.ofReal_sub] using
          graph_join_real_symbol_hermitian
            (fun ξ ↦ graphMetricExteriorRoot ((2 * Real.pi : ℝ)⁻¹ • ξ))
            (fun y ξ ↦ graphMetricRoot (β n t) y ((2 * Real.pi : ℝ)⁻¹ • ξ) -
              graphMetricExteriorRoot ((2 * Real.pi : ℝ)⁻¹ • ξ)) z ξ
      · simpa only [graphJoinMetricSignedAmplitude, ite_true, Complex.ofReal_sub, Complex.ofReal_inv] using
          graph_join_real_symbol_hermitian
            (fun ξ ↦ (graphMetricExteriorRoot ((2 * Real.pi : ℝ)⁻¹ • ξ))⁻¹)
            (fun y ξ ↦ (graphMetricRoot (β n t) y ((2 * Real.pi : ℝ)⁻¹ • ξ))⁻¹ -
              (graphMetricExteriorRoot ((2 * Real.pi : ℝ)⁻¹ • ξ))⁻¹) z ξ
    fin_cases i
    · exact hroot' false
    · exact graph_join_common_drift_hermitian (fun i p ↦ B n (levelPhysicalCoordinates p) i) t z ξ
    · change conj (graphJoinRapidReciprocalAmplitude (β n t) (H n t) (V n t) (-z) ξ) =
        graphJoinRapidReciprocalAmplitude (β n t) (H n t) (V n t) z ξ
      simp only [graphJoinRapidReciprocalAmplitude, map_mul, Complex.conj_ofReal, hroot' true]
  obtain ⟨Cᵥ, hCᵥ, hVb⟩ := hVC
  obtain ⟨Cq, hCq₀, hQj⟩ := hQbound
  obtain ⟨Crel, hCrel, hrel⟩ := hrel
  have hQK (n : ℕ) (t : ℝ) (ξ : Space) : tsupport (fun y ↦ Q n (t, y, ξ)) ⊆ KQ :=
    closure_minimal (fun y hy ↦ by by_contra hn; exact hy (hQk n t y ξ hn)) hKQ.isClosed
  have hQhalf (n : ℕ) (t : ℝ) (ξ : Space) : tsupport (fun y ↦ Q n (t, y, ξ) / 2) ⊆ KQ :=
    closure_minimal (fun y hy ↦ by
      by_contra hn
      apply hy
      change Q n (t, y, ξ) / 2 = 0
      rw [hQk n t y ξ hn, zero_div]) hKQ.isClosed
  obtain ⟨C₀, _, hWQ₀⟩ := exists_norm_highSignedShiftAmplitude_le_of_spatial_jets hKQ
  let WQ : Space → ℝ := fun _ ↦ C₀ * Cq
  have hWQ : Integrable WQ ν := integrable_const _
  have hQB (n : ℕ) (t : ℝ) (z ξ : Space) : ‖A₀ n t z ξ‖ ≤ WQ z := by
    simpa only [A₀, WQ, pow_zero, mul_one] using hWQ₀ (f := fun y x ↦ Q n (t, y, x)) (e := 0) 0
      hCq₀ (fun x ↦ ⟨((hQ n).comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).of_le
        (by simp), hQK n t x, fun m hm y ↦ by simpa only [pow_zero, mul_one] using hQj n t x m hm y⟩)
      (fun x ↦ by simpa only [Pi.zero_apply, norm_zero, pow_zero, mul_one] using hCq₀) z ξ
  obtain ⟨WB, hWB, hWB₀, ε, hε₀, hε, hPB⟩ := exists_graph_join_mixed_rapid_envelope_on_band
    hKQ hδ hη hk hk₀ hCq₀ hCrel hCᵥ hVb
    (lam := fun n t y ξ ↦ lam n (t, y, ξ)) (Q := fun n t y ξ ↦ Q n (t, y, ξ) / 2)
    (fun n t ξ ↦ (hQrt n).comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)))
    (fun n t y ξ ↦ hLam_pos n (t, y, ξ))
    (fun n t ξ ↦ by
      have h : ContDiff ℝ ∞ (fun y ↦ ((2 : ℝ)⁻¹) • Q n (t, y, ξ)) :=
        ((hQ n).comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).const_smul _
      simpa only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat, div_eq_mul_inv,
        mul_comm ((2 : ℂ)⁻¹)] using h)
    hQhalf
    (fun n t ht ↦ funext fun y ↦ funext fun ξ ↦ by
      change Q n (t, y, ξ) / 2 = 0
      rw [hQs n t y ξ (fun hn ↦ (not_lt.mpr ht) (hspos n hn)), zero_div])
    hrel
    (fun n t ξ i hi y ↦ by
      have he : (fun x ↦ Q n (t, x, ξ) / 2) = (2 : ℂ)⁻¹ • (fun x ↦ Q n (t, x, ξ)) := by
        funext x
        simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
      have hd : ContDiffAt ℝ i (fun x ↦ Q n (t, x, ξ)) y :=
        (((hQ n).comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).of_le (by simp)).contDiffAt
      rw [he, iteratedFDeriv_const_smul_apply hd]
      exact (norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (by
        rw [norm_inv, Complex.norm_ofNat]
        norm_num)).trans (hQj n t ξ i (hi.trans (by decide)) y)))
    hband
  obtain ⟨Cₗ, hL₀⟩ := hL
  have hu₀ (n : ℕ) (p : FT) (hp : H n p.1 * J p.2 ≤ 1) : U₁ n p = 0 := by
    change Real.smoothTransition (H n p.1 * J p.2 - 1) • physicalCarrierAngularProfile (w n) p = 0
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hp), zero_smul]
  have hsum (n : ℕ) (p : FT) : Z true n p + Z false n p =
      weylFourierOp ν (G₀ n p.1) (fun x ↦ U₁ n (p.1, x)) p.2 := by
    simp only [Z, graphJoinPhysicalMixedMode, ite_true, Bool.false_eq_true, ite_false, highSignPlus,
      highSignMinus, smul_eq_mul, positiveFrequencyState, ν, G₀, H, β, U₁]
    ring
  obtain ⟨D, E, hD, hE, hqb, hqtb, hgb, hdb, hpb⟩ := hCoe
  have hGexists (i : Fin 2) (n : ℕ) (t : ℝ) :
      ∃ h : WeylAmplitudeBounds (G (Fin.castLE (by decide) i) n t) 1,
        h.C₀ ≤ E ∧ h.C₁ ≤ E ∧ h.C₂ ≤ E := by
    fin_cases i
    · change ∃ h : WeylAmplitudeBounds (G₀ n t) 1, h.C₀ ≤ E ∧ h.C₁ ≤ E ∧ h.C₂ ≤ E
      exact ⟨hg n t, hgb n t⟩
    · change ∃ h : WeylAmplitudeBounds (d n t) 1, h.C₀ ≤ E ∧ h.C₁ ≤ E ∧ h.C₂ ≤ E
      exact ⟨hd n t, hdb n t⟩
  choose hG hGbound using hGexists
  have hAin (n : ℕ) : tsupport (A n) ⊆ Ioo (a₁ n) (a₂ n) := (hAs n).trans (hsa n)
  have hq₀ (n : ℕ) (t : ℝ) (h : t ∉ Ioo (a₁ n) (a₂ n)) : q n t = 0 :=
    (hAₛ n t (fun h' ↦ h (hsa n h'))).1
  have hqt₀ (n : ℕ) (t : ℝ) (h : t ∉ Ioo (a₁ n) (a₂ n)) : qt n t = 0 :=
    (hAₛ n t (fun h' ↦ h (hsa n h'))).2
  exact tendsto_graph_join_mixed_of_evaluated_signed_rows (q := q) (qt := qt) (Q := A₀) (B := A₁) (G := G)
    β hbₘ hH hHp (fun n ↦ (hV n).measurable) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hGre hCᵥ hD hE hVb
    hq hG hp hqb hqtb hGbound hpb (fun n ↦ (hm n).1) (fun n ↦ (hm n).2.1) hGm
    (fun n ↦ (hm n).2.2.2.1) (fun n ↦ (hm n).2.2.2.2) hWQ hWB hWB₀ hQB hε₀ hε hPB
    (.of_forall fun n t y x ↦ (hSynth n t y x).1) (fun n t y x ↦ (hSynth n t y x).2)
    U₁ (fun n ↦ (hU₁ n).1) (fun n ↦ (hU₁ n).2) hu₀ hU₀ (hz false).1 (hz true).1
    (hz false).2 (hz true).2 (fun n ↦ (hL₀ false n).1) (fun n ↦ (hL₀ true n).1)
    (fun n ↦ (hL₀ false n).2.1) (fun n ↦ (hL₀ true n).2.1)
    (fun n ↦ (hL₀ false n).2.2) (fun n ↦ (hL₀ true n).2.2) hsum
    a₀ a₁ a₂ a₃ ha₁ ha₀ ha₃ A hA hAin hAq hAqt hq₀ hqt₀
    (fun n x t _ ↦ hdZ n false t x) (fun n x t _ ↦ hdZ n true t x)
    (fun n t _ ↦ (hDZ n false t).mono fun _ h ↦ h.deriv)
    (fun n t _ ↦ (hDZ n true t).mono fun _ h ↦ h.deriv)

end NLW
