module

public import NLW.Scalar.LiftedStationary
public import NLW.Oscillator.RegularBand
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Measure conversion on the low-frequency band

The diagonal squared measures are reweighted by the Bloch phase derivative.
Their signed reciprocals convert both the diagonal weak equation and the current
pairing, with the same density at zero as at positive frequencies.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

/-- The squared measure in the original scalar coordinates, with weight `b = β′ ∘ k`. -/
@[expose] noncomputable def lowTransportMeasure {X : Type*} [MeasurableSpace X]
    (μY : Measure X) (b : X → ℝ) : Measure X :=
  μY.withDensity (fun x ↦ ENNReal.ofReal (b x))

/-- The transport control on the copy with sign `σ`. -/
@[expose] noncomputable def lowTransportVelocity {X : Type*}
    (σ : ℝ) (b : X → ℝ) (x : X) : ℝ :=
  σ / b x

section Density

variable {X : Type*} [MeasurableSpace X] {μY : Measure X} {b : X → ℝ}

/-- A lower and an upper bound on the density give measure inequalities on all sets. -/
theorem lowTransportMeasure_bounds {m M : ℝ}
    (hm : ∀ᵐ x ∂μY, m ≤ b x) (hM : ∀ᵐ x ∂μY, b x ≤ M) :
    ENNReal.ofReal m • μY ≤ lowTransportMeasure μY b ∧
      lowTransportMeasure μY b ≤ ENNReal.ofReal M • μY := by
  rw [lowTransportMeasure, ← withDensity_const, ← withDensity_const]
  exact ⟨withDensity_mono (hm.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx),
    withDensity_mono (hM.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)⟩

/-- A bounded density preserves finiteness of the squared measure. -/
theorem isFiniteMeasure_lowTransportMeasure [IsFiniteMeasure μY] {M : ℝ}
    (hM : ∀ᵐ x ∂μY, b x ≤ M) : IsFiniteMeasure (lowTransportMeasure μY b) := by
  apply isFiniteMeasure_withDensity
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae
    (hM.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx))
  rw [lintegral_const]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μY univ)

/-- A positive density preserves all almost-everywhere statements, including
concentration on a band containing zero and concentration on its zero slice. -/
theorem ae_lowTransportMeasure_iff (hb : Measurable b) (hpos : ∀ᵐ x ∂μY, 0 < b x)
    {p : X → Prop} :
    (∀ᵐ x ∂lowTransportMeasure μY b, p x) ↔ ∀ᵐ x ∂μY, p x := by
  rw [lowTransportMeasure]
  exact ⟨fun h ↦ (withDensity_absolutelyContinuous' hb.ennreal_ofReal.aemeasurable
    (hpos.mono fun _ hx ↦ (ENNReal.ofReal_pos.mpr hx).ne')).ae_le h,
    fun h ↦ (withDensity_absolutelyContinuous _ _).ae_le h⟩

private theorem weighted_low_current (σ B q : ℝ) (hB : 0 < B) :
    (ENNReal.ofReal B).toReal • (lowTransportVelocity σ id B * q) = σ * q := by
  rw [ENNReal.toReal_ofReal hB.le, smul_eq_mul, lowTransportVelocity, id_eq]
  field_simp

/-- The reciprocal-weighted current test is integrable on the reweighted copy. -/
theorem integrable_lowTransportVelocity_mul {Q : X → ℝ} (hb : Measurable b)
    (hpos : ∀ᵐ x ∂μY, 0 < b x) (hQ : Integrable Q μY) (σ : ℝ) :
    Integrable (fun x ↦ lowTransportVelocity σ b x * Q x) (lowTransportMeasure μY b) := by
  apply (integrable_withDensity_iff_integrable_smul' hb.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).2
  refine (hQ.const_mul σ).congr (hpos.mono fun x hx ↦ ?_)
  exact (weighted_low_current σ (b x) (Q x) hx).symm

/-- On either copy the current integral is the sign times the diagonal squared pairing. -/
theorem integral_lowTransportVelocity_mul {Q : X → ℝ} (hb : Measurable b)
    (hpos : ∀ᵐ x ∂μY, 0 < b x) (σ : ℝ) :
    (∫ x, lowTransportVelocity σ b x * Q x ∂lowTransportMeasure μY b) =
      σ * ∫ x, Q x ∂μY := by
  rw [lowTransportMeasure, integral_withDensity_eq_integral_toReal_smul hb.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
  exact integral_congr_ae (hpos.mono fun x hx ↦ weighted_low_current σ (b x) (Q x) hx)

/-- The total current pairing equals the difference of the two diagonal squared pairings.
The same formula applies to tests localized to a positive subinterval. -/
theorem integral_lowTransport_current {μPlus μMinus : Measure X} {Q : X → ℝ}
    (hb : Measurable b) (hposPlus : ∀ᵐ x ∂μPlus, 0 < b x) (hposMinus : ∀ᵐ x ∂μMinus, 0 < b x) :
    (∫ x, lowTransportVelocity 1 b x * Q x ∂lowTransportMeasure μPlus b) +
      (∫ x, lowTransportVelocity (-1) b x * Q x ∂lowTransportMeasure μMinus b) =
      (∫ x, Q x ∂μPlus) - ∫ x, Q x ∂μMinus := by
  rw [integral_lowTransportVelocity_mul hb hposPlus, integral_lowTransportVelocity_mul hb hposMinus,
    one_mul, neg_one_mul, sub_eq_add_neg]

end Density

section Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem weighted_low_stationaryIntegrand {b e Q : E → ℝ} {Hk T : E → E}
    {σ c : ℝ} {x : E} (hσ : σ = 1 ∨ σ = -1) (hx : 0 < b x) :
    (ENNReal.ofReal (b x)).toReal •
      stationaryIntegrand (fun y ↦ Hk y - lowTransportVelocity σ b y • T y)
        (fun y ↦ (2 * c + e y) * lowTransportVelocity σ b y) Q x =
    -σ * (fderiv ℝ Q x (T x - (σ * b x) • Hk x) + (-e x - 2 * c) * Q x) := by
  rw [ENNReal.toReal_ofReal hx.le]
  simp only [stationaryIntegrand, map_sub, map_smul, smul_eq_mul, lowTransportVelocity]
  rcases hσ with rfl | rfl <;> field_simp <;> ring

omit [BorelSpace E] in
/-- The weak transport equation of Lemma 8.11 implies stationarity for the reweighted measure with
direction `Hk - v • T` and rate `(2c + e) v`, separately for either sign. The weak integrand and the
stationary integrand agree after density weighting and multiplication by the constant sign `-σ`. -/
theorem stationaryIntegrand_lowTransport_eq_zero {μY : Measure E} {b e Q : E → ℝ}
    {Hk T : E → E} {σ c : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hb : Measurable b) (hpos : ∀ᵐ x ∂μY, 0 < b x)
    (hint : Integrable (fun x ↦ fderiv ℝ Q x (T x - (σ * b x) • Hk x) +
      (-e x - 2 * c) * Q x) μY)
    (hweak : (∫ x, (fderiv ℝ Q x (T x - (σ * b x) • Hk x) +
      (-e x - 2 * c) * Q x) ∂μY) = 0) :
    Integrable (stationaryIntegrand (fun x ↦ Hk x - lowTransportVelocity σ b x • T x)
      (fun x ↦ (2 * c + e x) * lowTransportVelocity σ b x) Q) (lowTransportMeasure μY b) ∧
    (∫ x, stationaryIntegrand (fun x ↦ Hk x - lowTransportVelocity σ b x • T x)
      (fun x ↦ (2 * c + e x) * lowTransportVelocity σ b x) Q x
        ∂lowTransportMeasure μY b) = 0 := by
  have h := hpos.mono fun _ hx ↦ weighted_low_stationaryIntegrand
    (e := e) (Q := Q) (Hk := Hk) (T := T) (c := c) hσ hx
  have htop : ∀ᵐ x ∂μY, ENNReal.ofReal (b x) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  constructor
  · exact (integrable_withDensity_iff_integrable_smul' hb.ennreal_ofReal htop).2
      ((hint.const_mul (-σ)).congr (Filter.EventuallyEq.symm h))
  · rw [lowTransportMeasure, integral_withDensity_eq_integral_toReal_smul hb.ennreal_ofReal htop,
      integral_congr_ae h, integral_const_mul, hweak, mul_zero]

/-- The low-ray integrand is integrable for compactly supported `C¹` tests when
the coefficients are continuous on a closed set carrying the finite input measure. -/
theorem integrable_low_ray {μY : Measure E} [IsFiniteMeasure μY] [SecondCountableTopology E]
    {S : Set E} {b e Q : E → ℝ} {Hk T : E → E} {σ c : ℝ}
    (hS : IsClosed S) (hμ : ∀ᵐ x ∂μY, x ∈ S)
    (hb : Measurable b) (hbS : ContinuousOn b S) (he : Continuous e)
    (hHk : Continuous Hk) (hT : Continuous T) (hQ : ContDiff ℝ 1 Q)
    (hQc : HasCompactSupport Q) :
    Integrable (fun x ↦ fderiv ℝ Q x (T x - (σ * b x) • Hk x) + (-e x - 2 * c) * Q x) μY := by
  let W : E → E := fun x ↦ T x - (σ * b x) • Hk x
  let F : E → ℝ := stationaryIntegrand W (fun x ↦ -e x - 2 * c) Q
  have hW : ContinuousOn W S := hT.continuousOn.sub
    ((continuousOn_const.mul hbS).smul hHk.continuousOn)
  have hFc : ContinuousOn F S :=
    ((hQ.continuous_fderiv one_ne_zero).continuousOn.clm_apply hW).add
      ((he.neg.sub continuous_const).continuousOn.mul hQ.continuous.continuousOn)
  have hWm : Measurable W := hT.measurable.sub
    ((measurable_const.mul hb).smul hHk.measurable)
  have hEval : Continuous (fun p : E × E ↦ fderiv ℝ Q p.1 p.2) :=
    ((hQ.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd
  have hFm : Measurable F := (hEval.measurable.comp (measurable_id.prodMk hWm)).add
    ((he.neg.sub continuous_const).measurable.mul hQ.continuous.measurable)
  obtain ⟨C, hC⟩ := (hQc.inter_right hS).exists_bound_of_continuousOn
    (hFc.mono inter_subset_right)
  change Integrable F μY
  refine (integrable_const (max C 0)).mono' hFm.aestronglyMeasurable ?_
  filter_upwards [hμ] with x hx
  by_cases hxt : x ∈ tsupport Q
  · exact (hC x ⟨hxt, hx⟩).trans (le_max_left C 0)
  · simp [F, stationaryIntegrand, fderiv_of_notMem_tsupport ℝ hxt,
      image_eq_zero_of_notMem_tsupport hxt]

end Transport


section Band

private theorem low_band_subset {a u : ℝ} (ha : a < 0) (hu : 1 / 8 < u) :
    Icc (0 : ℝ) (1 / 8) ⊆ Ioo a u :=
  fun _ hx ↦ ⟨ha.trans_le hx.1, hx.2.trans_lt hu⟩

/-- The regular-band derivative bounds control both reweighted mass and
concentration, including any input mass at frequency zero. -/
theorem lowTransportMeasure_on_band {X : Type*} [MeasurableSpace X]
    {μY : Measure X} [IsFiniteMeasure μY] {k : X → ℝ} {β : ℝ → ℝ} {a u : ℝ}
    (ha : a < 0) (hu : 1 / 8 < u) (hk : Measurable k)
    (hb : ∀ r ∈ Ioo a u, 3 / 4 < deriv β r ∧ deriv β r < 5 / 4)
    (hμ : ∀ᵐ x ∂μY, k x ∈ Icc (0 : ℝ) (1 / 8)) :
    let μ := lowTransportMeasure μY (deriv β ∘ k)
    IsFiniteMeasure μ ∧ (∀ᵐ x ∂μ, k x ∈ Icc (0 : ℝ) (1 / 8)) ∧
      ENNReal.ofReal (3 / 4) • μY ≤ μ ∧ μ ≤ ENNReal.ofReal (5 / 4) • μY := by
  intro μ
  have hd := hμ.mono fun x hx ↦ hb (k x) (low_band_subset ha hu hx)
  have hupper : ∀ᵐ x ∂μY, (deriv β ∘ k) x ≤ 5 / 4 := hd.mono fun _ hx ↦ hx.2.le
  have hpos : ∀ᵐ x ∂μY, 0 < (deriv β ∘ k) x :=
    hd.mono fun _ hx ↦ (by norm_num : (0 : ℝ) < 3 / 4).trans hx.1
  exact ⟨isFiniteMeasure_lowTransportMeasure hupper,
    (ae_lowTransportMeasure_iff ((measurable_deriv β).comp hk) hpos).2 hμ,
    lowTransportMeasure_bounds (hd.mono fun _ hx ↦ hx.1.le) hupper⟩

/-- On the zero slice, reweighting multiplies the full mass by the exact
derivative at zero. -/
theorem lowTransportMeasure_zero_slice {X : Type*} [MeasurableSpace X]
    {μY : Measure X} {k : X → ℝ} {β : ℝ → ℝ} {α : ℝ}
    (hk : Measurable k) (hzero : HasDerivAt β (1 / Real.sqrt (1 + 2 * α)) 0) :
    lowTransportMeasure μY (deriv β ∘ k) (k ⁻¹' {0}) =
      ENNReal.ofReal (1 / Real.sqrt (1 + 2 * α)) * μY (k ⁻¹' {0}) := by
  have hs : MeasurableSet (k ⁻¹' {0}) := hk (measurableSet_singleton 0)
  rw [lowTransportMeasure, withDensity_apply _ hs, ← setLIntegral_const]
  apply setLIntegral_congr_fun hs
  intro x hx
  have h : k x = 0 := hx
  simp only [Function.comp_apply, h, hzero.deriv]

/-- For the low band, the pairing of Lemma 8.11 with any compactly supported `C¹` test is integrable
and transfers to the scalar squared measure. The frequency assumption allows the entire zero slice.
-/
theorem stationaryIntegrand_lowTransport_of_low_ray {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μY : Measure E} [IsFiniteMeasure μY] {k e Q : E → ℝ} {Hk T : E → E}
    {β : ℝ → ℝ} {σ c a u : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (ha : a < 0) (hu : 1 / 8 < u) (hβ : ContDiffOn ℝ ∞ β (Ioo a u))
    (hb : ∀ r ∈ Ioo a u, 3 / 4 < deriv β r ∧ deriv β r < 5 / 4)
    (hk : Continuous k) (hμ : ∀ᵐ x ∂μY, k x ∈ Icc (0 : ℝ) (1 / 8))
    (he : Continuous e) (hHk : Continuous Hk) (hT : Continuous T)
    (hQ : ContDiff ℝ 1 Q) (hQc : HasCompactSupport Q)
    (hweak : (∫ x, (fderiv ℝ Q x (T x - (σ * deriv β (k x)) • Hk x) +
      (-e x - 2 * c) * Q x) ∂μY) = 0) :
    let b := deriv β ∘ k
    let Z : E → E := fun x ↦ Hk x - lowTransportVelocity σ b x • T x
    let q : E → ℝ := fun x ↦ (2 * c + e x) * lowTransportVelocity σ b x
    Integrable (stationaryIntegrand Z q Q) (lowTransportMeasure μY b) ∧
      (∫ x, stationaryIntegrand Z q Q x ∂lowTransportMeasure μY b) = 0 := by
  dsimp only
  have hder := hβ.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)
  have hsub : MapsTo k (k ⁻¹' Icc 0 (1 / 8)) (Ioo a u) :=
    fun _ hx ↦ low_band_subset ha hu hx
  have hm := (measurable_deriv β).comp hk.measurable
  have hpos : ∀ᵐ x ∂μY, 0 < deriv β (k x) :=
    hμ.mono fun x hx ↦ (by norm_num : (0 : ℝ) < 3 / 4).trans
      (hb (k x) (low_band_subset ha hu hx)).1
  have hi := integrable_low_ray (σ := σ) (c := c) (Q := Q)
    (isClosed_Icc.preimage hk) hμ hm (hder.comp hk.continuousOn hsub) he hHk hT hQ hQc
  exact stationaryIntegrand_lowTransport_eq_zero hσ hm hpos hi hweak

private theorem abs_signed_mul {σ x : ℝ} (hσ : σ = 1 ∨ σ = -1) : |σ * x| = |x| := by
  rcases hσ with rfl | rfl
  · rw [one_mul]
  · rw [neg_one_mul, abs_neg]

/-- The reciprocal control has the exact signed value at zero and deviates from
it by at most four times the derivative's uniform deviation from one. -/
theorem lowTransportVelocity_band_bounds {β : ℝ → ℝ} {α A σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (hzero : HasDerivAt β (1 / Real.sqrt (1 + 2 * α)) 0)
    (hpos : ∀ r ∈ Icc (0 : ℝ) (1 / 8), 3 / 4 < deriv β r)
    (herr : ∀ r ∈ Icc (0 : ℝ) (1 / 8), |deriv β r - 1| ≤ A) :
    lowTransportVelocity σ (deriv β) 0 = σ * Real.sqrt (1 + 2 * α) ∧
    ∀ r ∈ Icc (0 : ℝ) (1 / 8),
      |lowTransportVelocity σ (deriv β) r - σ * Real.sqrt (1 + 2 * α)| ≤ 4 * A := by
  have hz : (0 : ℝ) ∈ Icc 0 (1 / 8) := ⟨le_rfl, by norm_num⟩
  have hzeroV : lowTransportVelocity σ (deriv β) 0 = σ * Real.sqrt (1 + 2 * α) := by
    rw [lowTransportVelocity, hzero.deriv, div_div_eq_mul_div, div_one]
  refine ⟨hzeroV, fun r hr ↦ ?_⟩
  have hp := hpos r hr
  have hp₀ := hpos 0 hz
  have hden : (1 / 2 : ℝ) ≤ deriv β r * deriv β 0 := by
    calc
      (1 / 2 : ℝ) ≤ (3 / 4) * (3 / 4) := by norm_num
      _ ≤ deriv β r * deriv β 0 :=
        mul_le_mul hp.le hp₀.le (by norm_num) ((by norm_num : (0 : ℝ) ≤ 3 / 4).trans hp.le)
  have hdenpos : 0 < deriv β r * deriv β 0 := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hden
  have hdiff : |deriv β 0 - deriv β r| ≤ 2 * A := by
    calc
      |deriv β 0 - deriv β r| ≤ |deriv β 0 - 1| + |deriv β r - 1| := by
        simpa only [abs_sub_comm (1 : ℝ) (deriv β r)] using abs_sub_le (deriv β 0) 1 (deriv β r)
      _ ≤ 2 * A := by linarith only [herr 0 hz, herr r hr]
  have hA := (abs_nonneg _).trans (herr 0 hz)
  have hrw : σ / deriv β r - σ / deriv β 0 =
      σ * ((deriv β 0 - deriv β r) / (deriv β r * deriv β 0)) := by
    field_simp
  rw [← hzeroV, lowTransportVelocity, lowTransportVelocity, hrw, abs_signed_mul hσ,
    abs_div, abs_of_pos hdenpos, div_le_iff₀ hdenpos]
  exact hdiff.trans (by nlinarith only [hden, hA])

/-- Bounds for the actual regular-band phase, with constants uniform over
sufficiently large odd powers. The control is continuous on the closed band,
equals its signed center at zero, and is within `4 * C * α` of that center
throughout the band. -/
theorem exists_small_oscillator_lowTransportVelocity_bounds :
    ∃ p₀ : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ t, HasDerivAt P (g t) t) →
      (hg : ∀ t, HasDerivAt g (-(P t ^ p)) t) →
      P 0 ≠ 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t ↦ (hP t).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hg t).continuousAt
      let β := smallBlochPhase (smallHillPeriodMatrix p hPc hgc)
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
        ContinuousAt (lowTransportVelocity σ (deriv β)) 0 ∧
        ContinuousOn (lowTransportVelocity σ (deriv β)) (Icc 0 (1 / 8)) ∧
        lowTransportVelocity σ (deriv β) 0 = σ * Real.sqrt (1 + 2 * oscillatorAlpha p) ∧
        ∀ r ∈ Icc (0 : ℝ) (1 / 8),
          |lowTransportVelocity σ (deriv β) r - σ * Real.sqrt (1 + 2 * oscillatorAlpha p)| ≤
            4 * (C * oscillatorAlpha p) := by
  obtain ⟨p₀, C, hC, hband⟩ := exists_small_oscillator_regular_band
  refine ⟨p₀, C, hC, ?_⟩
  intro p P g hp hodd hP hg hP₀ heven hanti hPc hgc β σ hσ
  obtain ⟨_, hzero, _, _, ⟨a, u, ha, hu, hβ, _, hb⟩, herr⟩ :=
    hband hp hodd hP hg hP₀ heven hanti
  have hpos (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (1 / 8)) : 3 / 4 < deriv β r :=
    (hb r (low_band_subset ha hu hr)).2.1.1
  have hc := hβ.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)
  have hz : (0 : ℝ) ∈ Icc 0 (1 / 8) := ⟨le_rfl, by norm_num⟩
  have hne (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (1 / 8)) : deriv β r ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 3 / 4).trans (hpos r hr)).ne'
  have hc₀ := hc.continuousAt (isOpen_Ioo.mem_nhds (low_band_subset ha hu hz))
  refine ⟨continuousAt_const.div hc₀ (hne 0 hz),
    continuousOn_const.div (hc.mono (low_band_subset ha hu)) hne, ?_⟩
  exact lowTransportVelocity_band_bounds hσ hzero hpos (fun r hr ↦ (herr r hr).2.2.2.2.1)

end Band

end NLW
