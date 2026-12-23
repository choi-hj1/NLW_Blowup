module

public import NLW.Scalar.LiftedStationary
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Removing the magnitude contribution from a stationary rate

On the region where the magnitude is at least one, multiplication of a test by
a smooth extension of its reciprocal removes the logarithmic magnitude derivative
from the rate. The resulting measure has the same almost-everywhere predicates.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology ENNReal

namespace NLW

private noncomputable def reciprocalDenominator (t : ℝ) : ℝ :=
  t + Real.smoothTransition (3 - 4 * t) * (1 - t)

private theorem reciprocalDenominator_pos (t : ℝ) : 0 < reciprocalDenominator t := by
  rcases le_or_gt t (1 / 2) with ht | ht
  · have h : Real.smoothTransition (3 - 4 * t) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    dsimp [reciprocalDenominator]
    rw [h]
    linarith
  rcases le_or_gt t 1 with ht' | ht'
  · exact add_pos_of_pos_of_nonneg (by linarith)
      (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr ht'))
  · have h : Real.smoothTransition (3 - 4 * t) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    dsimp [reciprocalDenominator]
    rw [h, zero_mul, add_zero]
    exact zero_lt_one.trans ht'

/-- A globally smooth test multiplier equal to the reciprocal above three quarters. -/
noncomputable def magnitudeReciprocal (t : ℝ) : ℝ :=
  (reciprocalDenominator t)⁻¹

/-- The multiplier has every order of smoothness. -/
theorem contDiff_magnitudeReciprocal {n : ℕ∞} : ContDiff ℝ n magnitudeReciprocal := by
  have h : ContDiff ℝ n reciprocalDenominator :=
    contDiff_id.add ((Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul
      (contDiff_const.sub contDiff_id))
  exact h.inv (fun t ↦ (reciprocalDenominator_pos t).ne')

/-- The multiplier agrees with the reciprocal on an open neighborhood of the magnitude range. -/
theorem magnitudeReciprocal_eq_inv {t : ℝ} (ht : 3 / 4 ≤ t) :
    magnitudeReciprocal t = t⁻¹ := by
  have h : Real.smoothTransition (3 - 4 * t) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  simp only [magnitudeReciprocal, reciprocalDenominator, h, zero_mul, add_zero]

/-- The derivative of the extension on the magnitude range is the reciprocal derivative. -/
theorem hasDerivAt_magnitudeReciprocal {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt magnitudeReciprocal (- (t ^ 2)⁻¹) t := by
  have h : (3 / 4 : ℝ) < t := by linarith
  exact (hasDerivAt_inv (zero_lt_one.trans_le ht).ne').congr_of_eventuallyEq
    ((lt_mem_nhds h).mono fun _ hs ↦ magnitudeReciprocal_eq_inv hs.le)

variable {E : Type*}

/-- The measure obtained by multiplying by the reciprocal of the magnitude. -/
@[expose] noncomputable def magnitudeReweightedMeasure [MeasurableSpace E]
    (μ : Measure E) (k : E → ℝ) : Measure E :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (k x)⁻¹)

/-- On the class (i) magnitude range the reweighting only decreases mass. -/
theorem magnitudeReweightedMeasure_le [MeasurableSpace E] {μ : Measure E} {k : E → ℝ}
    (hk : ∀ᵐ x ∂μ, 1 ≤ k x) : magnitudeReweightedMeasure μ k ≤ μ := by
  refine (withDensity_mono (g := 1) ?_).trans_eq withDensity_one
  filter_upwards [hk] with x hx
  change ENNReal.ofReal (k x)⁻¹ ≤ 1
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by simpa only [one_div, inv_one] using
    (one_div_le_one_div_of_le zero_lt_one hx : 1 / k x ≤ 1 / 1))

/-- A finite input measure remains finite after reciprocal reweighting. -/
theorem isFiniteMeasure_magnitudeReweightedMeasure [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {k : E → ℝ}
    (hk : ∀ᵐ x ∂μ, 1 ≤ k x) : IsFiniteMeasure (magnitudeReweightedMeasure μ k) :=
  isFiniteMeasure_of_le μ (magnitudeReweightedMeasure_le hk)

/-- Reciprocal reweighting on the class (i) range preserves all almost-everywhere
predicates, in particular compact concentration and admissibility. -/
theorem ae_magnitudeReweightedMeasure_iff [MeasurableSpace E]
    {μ : Measure E} {k : E → ℝ} (hk : AEMeasurable k μ)
    (hk₁ : ∀ᵐ x ∂μ, 1 ≤ k x) {p : E → Prop} :
    (∀ᵐ x ∂magnitudeReweightedMeasure μ k, p x) ↔ ∀ᵐ x ∂μ, p x := by
  have hd : AEMeasurable (fun x ↦ ENNReal.ofReal (k x)⁻¹) μ :=
    hk.inv.ennreal_ofReal
  rw [magnitudeReweightedMeasure, ae_withDensity_iff' hd]
  constructor
  · intro hp
    filter_upwards [hp, hk₁] with x hx h₁
    exact hx (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (zero_lt_one.trans_le h₁)))
  · exact fun hp ↦ hp.mono fun _ hx _ ↦ hx

/-- Reciprocal reweighting preserves nonzero mass on the class (i) range. -/
theorem magnitudeReweightedMeasure_ne_zero [MeasurableSpace E]
    {μ : Measure E} {k : E → ℝ} (hk : AEMeasurable k μ)
    (hk₁ : ∀ᵐ x ∂μ, 1 ≤ k x) (hμ : μ ≠ 0) : magnitudeReweightedMeasure μ k ≠ 0 := by
  intro hzero
  have hfalse : ∀ᵐ x ∂magnitudeReweightedMeasure μ k, False := by simp [hzero]
  exact hμ (by simpa using (ae_magnitudeReweightedMeasure_iff hk hk₁).mp hfalse)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At positive magnitude, the logarithmic rate law is equivalent to the
multiplicative magnitude velocity used in the stationary product rule. -/
theorem fderiv_log_magnitude_eq_iff {k : E → ℝ} {x z : E} {a : ℝ}
    (hk : DifferentiableAt ℝ k x) (hpos : 0 < k x) :
    fderiv ℝ (fun y ↦ Real.log (k y)) x z = a ↔ fderiv ℝ k x z = a * k x := by
  rw [fderiv.log hk hpos.ne']
  change (k x)⁻¹ * fderiv ℝ k x z = a ↔ _
  rw [mul_comm, ← div_eq_mul_inv, div_eq_iff hpos.ne']

/-- The product rule removes the magnitude derivative from the pointwise
stationary integrand when the direction has the indicated magnitude velocity. -/
theorem stationaryIntegrand_mul_magnitudeReciprocal
    {Z : E → E} {q r k f : E → ℝ} {x : E}
    (hk : DifferentiableAt ℝ k x) (hf : DifferentiableAt ℝ f x)
    (hk₁ : 1 ≤ k x) (hvelocity : fderiv ℝ k x (Z x) = (q x - r x) * k x) :
    stationaryIntegrand Z q (fun y ↦ magnitudeReciprocal (k y) * f y) x =
      (k x)⁻¹ * stationaryIntegrand Z r f x := by
  have hpos : 0 < k x := zero_lt_one.trans_le hk₁
  have hw := (hasDerivAt_magnitudeReciprocal hk₁).comp_hasFDerivAt x hk.hasFDerivAt
  have hprod := hw.mul hf.hasFDerivAt
  have hvalue : magnitudeReciprocal (k x) = (k x)⁻¹ :=
    magnitudeReciprocal_eq_inv (by linarith)
  change stationaryIntegrand Z q (magnitudeReciprocal ∘ k * f) x = _
  rw [stationaryIntegrand, stationaryIntegrand, hprod.fderiv]
  change magnitudeReciprocal (k x) * fderiv ℝ f x (Z x) +
      f x * (-(k x ^ 2)⁻¹ * fderiv ℝ k x (Z x)) +
      q x * (magnitudeReciprocal (k x) * f x) =
    (k x)⁻¹ * (fderiv ℝ f x (Z x) + r x * f x)
  rw [hvalue, hvelocity]
  field_simp [hpos.ne']
  ring

variable [MeasurableSpace E] [BorelSpace E]

/-- The weak pairing with the reweighted measure is the original pairing with
the test multiplied by the smooth reciprocal. Integrability transfers as well. -/
theorem stationaryIntegrand_magnitudeReweightedMeasure
    {μ : Measure E} {Z : E → E} {q r k f : E → ℝ}
    (hk : ContDiff ℝ 1 k) (hf : ContDiff ℝ 1 f)
    (hk₁ : ∀ᵐ x ∂μ, 1 ≤ k x)
    (hvelocity : ∀ᵐ x ∂μ, fderiv ℝ k x (Z x) = (q x - r x) * k x) :
    let g : E → ℝ := fun x ↦ magnitudeReciprocal (k x) * f x
    (Integrable (stationaryIntegrand Z r f) (magnitudeReweightedMeasure μ k) ↔
      Integrable (stationaryIntegrand Z q g) μ) ∧
    (∫ x, stationaryIntegrand Z r f x ∂magnitudeReweightedMeasure μ k) =
      ∫ x, stationaryIntegrand Z q g x ∂μ := by
  let d : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (k x)⁻¹
  have hd : AEMeasurable d μ := hk.continuous.measurable.aemeasurable.inv.ennreal_ofReal
  have hdtop : ∀ᵐ x ∂μ, d x < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hpair : (fun x ↦ (d x).toReal • stationaryIntegrand Z r f x) =ᵐ[μ]
      stationaryIntegrand Z q (fun x ↦ magnitudeReciprocal (k x) * f x) := by
    filter_upwards [hk₁, hvelocity] with x hx hvel
    have hnonneg : 0 ≤ (k x)⁻¹ := inv_nonneg.mpr (zero_lt_one.trans_le hx).le
    change (ENNReal.ofReal (k x)⁻¹).toReal * stationaryIntegrand Z r f x = _
    rw [ENNReal.toReal_ofReal hnonneg]
    exact (stationaryIntegrand_mul_magnitudeReciprocal (hk.differentiable one_ne_zero x)
      (hf.differentiable one_ne_zero x) hx hvel).symm
  exact ⟨(integrable_withDensity_iff_integrable_smul₀' hd hdtop).trans
    (integrable_congr hpair), (integral_withDensity_eq_integral_toReal_smul₀ hd hdtop _).trans
    (integral_congr_ae hpair)⟩

/-- The class (i) stationary equation with rate (2c + e)v becomes the
stationary equation with rate (2c - δ)v when the measure is divided by
the magnitude. Multiplication by the extended reciprocal preserves compact
support and keeps the test inside any prescribed region. -/
theorem stationaryIntegrand_magnitudeReweightedMeasure_eq_zero
    {μ : Measure E} {U : Set E} {Z : E → E} {k e v : E → ℝ} {c δ : ℝ}
    (hk : ContDiff ℝ 1 k) (hk₁ : ∀ᵐ x ∂μ, 1 ≤ k x)
    (hvelocity : ∀ᵐ x ∂μ, fderiv ℝ k x (Z x) = (δ + e x) * v x * k x)
    (hstationary : ∀ g : E → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → tsupport g ⊆ U →
      Integrable (stationaryIntegrand Z (fun x ↦ (2 * c + e x) * v x) g) μ ∧
      (∫ x, stationaryIntegrand Z (fun y ↦ (2 * c + e y) * v y) g x ∂μ) = 0)
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hfcompact : HasCompactSupport f)
    (hfU : tsupport f ⊆ U) :
    Integrable (stationaryIntegrand Z (fun x ↦ (2 * c - δ) * v x) f)
      (magnitudeReweightedMeasure μ k) ∧
    (∫ x, stationaryIntegrand Z (fun y ↦ (2 * c - δ) * v y) f x
      ∂magnitudeReweightedMeasure μ k) = 0 := by
  let w : E → ℝ := fun x ↦ magnitudeReciprocal (k x)
  have hw : ContDiff ℝ 1 w := contDiff_magnitudeReciprocal.comp hk
  have hvel : ∀ᵐ x ∂μ, fderiv ℝ k x (Z x) =
      ((2 * c + e x) * v x - (2 * c - δ) * v x) * k x := by
    filter_upwards [hvelocity] with x hx
    rw [hx]
    ring
  obtain ⟨hint, hzero⟩ :=
    hstationary (w * f) (hw.mul hf) (hfcompact.mul_left (f := w))
      (tsupport_mul_subset_right.trans hfU)
  obtain ⟨htransfer, hpair⟩ := stationaryIntegrand_magnitudeReweightedMeasure hk hf hk₁ hvel
  exact ⟨htransfer.mpr hint, hpair.trans hzero⟩

/-- On a compact concentration set, essentially bounded measurable direction
and rate give an integrable pairing for every C¹ test. -/
theorem integrable_stationaryIntegrand_of_compact_concentration
    [FiniteDimensional ℝ E] {μ : Measure E} [IsFiniteMeasure μ] {K : Set E} {R : ℝ}
    {Z : E → E} {q f : E → ℝ} (hK : IsCompact K) (hμK : ∀ᵐ x ∂μ, x ∈ K)
    (hZ : Measurable Z) (hq : Measurable q) (hR : ∀ᵐ x ∂μ, ‖(Z x, q x)‖ ≤ R)
    (hf : ContDiff ℝ 1 f) : Integrable (stationaryIntegrand Z q f) μ := by
  let Φ (p : E × (E × ℝ)) := fderiv ℝ f p.1 p.2.1 + p.2.2 * f p.1
  have hΦ : Continuous Φ :=
    (((hf.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply
      (continuous_fst.comp continuous_snd)).add
      ((continuous_snd.comp continuous_snd).mul (hf.continuous.comp continuous_fst))
  have hcompact := hK.prod (isCompact_closedBall (0 : E × ℝ) R)
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hΦ.continuousOn
  have hm : Measurable (stationaryIntegrand Z q f) :=
    hΦ.measurable.comp (measurable_id.prodMk (hZ.prodMk hq))
  refine (integrable_const C).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hμK, hR] with x hx hxR
  exact hC (x, Z x, q x) ⟨hx, mem_closedBall_zero_iff.mpr hxR⟩

/-- For a compactly concentrated finite measure, the class (i) reweighting
follows directly from the original weak identity and bounds on its coefficients. -/
theorem stationaryIntegrand_magnitudeReweightedMeasure_eq_zero_of_compact_concentration
    [FiniteDimensional ℝ E] {μ : Measure E} [IsFiniteMeasure μ]
    {K U : Set E} {R : ℝ} {Z : E → E} {k e v : E → ℝ} {c δ : ℝ}
    (hK : IsCompact K) (hμK : ∀ᵐ x ∂μ, x ∈ K)
    (hZ : Measurable Z) (hq : Measurable (fun x ↦ (2 * c + e x) * v x))
    (hR : ∀ᵐ x ∂μ, ‖(Z x, (2 * c + e x) * v x)‖ ≤ R)
    (hk : ContDiff ℝ 1 k) (hk₁ : ∀ᵐ x ∂μ, 1 ≤ k x)
    (hvelocity : ∀ᵐ x ∂μ, fderiv ℝ k x (Z x) = (δ + e x) * v x * k x)
    (hstationary : ∀ g : E → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → tsupport g ⊆ U →
      (∫ x, stationaryIntegrand Z (fun y ↦ (2 * c + e y) * v y) g x ∂μ) = 0)
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hfcompact : HasCompactSupport f)
    (hfU : tsupport f ⊆ U) :
    Integrable (stationaryIntegrand Z (fun x ↦ (2 * c - δ) * v x) f)
      (magnitudeReweightedMeasure μ k) ∧
    (∫ x, stationaryIntegrand Z (fun y ↦ (2 * c - δ) * v y) f x
      ∂magnitudeReweightedMeasure μ k) = 0 :=
  stationaryIntegrand_magnitudeReweightedMeasure_eq_zero hk hk₁ hvelocity
    (fun g hg hgcompact hgU ↦
      ⟨integrable_stationaryIntegrand_of_compact_concentration hK hμK hZ hq hR hg,
        hstationary g hg hgcompact hgU⟩) hf hfcompact hfU

end NLW
