module

public import NLW.Scalar.LiftedStationary
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import NLW.Scalar.StationaryCutoff
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! # Restriction of weak stationarity across null bands

A scalar cutoff is locally constant almost everywhere when its transition
lies in a null band. Multiplying the test by this cutoff preserves its first
jet on the retained side and gives the zero first jet on the other side.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

/-- A smooth cutoff for the lower side of the band centered at `n` with half-width `w`.
For positive `w` it is one at and below `n - w / 2` and zero at and above `n + w / 2`. -/
@[expose] noncomputable def lowerBandCutoff (n w t : ℝ) : ℝ :=
  Real.smoothTransition ((n + w / 2 - t) / w)

/-- The lower-side cutoff is smooth on the real line. -/
theorem contDiff_lowerBandCutoff (n w : ℝ) : ContDiff ℝ ∞ (lowerBandCutoff n w) := by
  change ContDiff ℝ ∞ (Real.smoothTransition ∘ fun t : ℝ ↦ (n + w / 2 - t) / w)
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const w)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
private theorem stationaryIntegrand_mul_lowerBandCutoff_ae_eq_indicator
    {μ : Measure E} {Z : E → E} {q f k : E → ℝ} {n w : ℝ}
    (hk : Continuous k) (hw : 0 < w) (hnull : μ {x | |k x - n| < w} = 0) :
    stationaryIntegrand Z q ((lowerBandCutoff n w ∘ k) * f) =ᵐ[μ]
      {x | k x ≤ n}.indicator (stationaryIntegrand Z q f) := by
  have hout : ∀ᵐ x ∂μ, ¬ |k x - n| < w := by
    rw [ae_iff]
    simpa only [not_not] using hnull
  filter_upwards [hout] with x hx
  rcases (le_abs.mp (le_of_not_gt hx)).symm with hleft | hright
  · have hxmem : x ∈ {y | k y ≤ n} := by
      change k x ≤ n
      linarith only [hleft, hw]
    have hnear : (lowerBandCutoff n w ∘ k) * f =ᶠ[𝓝 x] f := by
      have hlt : k x < n - w / 2 := by linarith only [hleft, hw]
      filter_upwards [hk.continuousAt.eventually_lt continuousAt_const hlt] with y hy
      have harg : 1 ≤ (n + w / 2 - k y) / w := by
        apply (le_div_iff₀ hw).2
        simp only [one_mul]
        linarith only [hy]
      change lowerBandCutoff n w (k y) * f y = f y
      rw [lowerBandCutoff, Real.smoothTransition.one_of_one_le harg, one_mul]
    rw [indicator_of_mem hxmem, stationaryIntegrand, stationaryIntegrand,
      hnear.fderiv_eq, hnear.eq_of_nhds]
  · have hxmem : x ∉ {y | k y ≤ n} := by
      change ¬ k x ≤ n
      exact not_le_of_gt (by linarith only [hright, hw])
    have hnear : (lowerBandCutoff n w ∘ k) * f =ᶠ[𝓝 x] (0 : E → ℝ) := by
      have hlt : n + w / 2 < k x := by linarith only [hright, hw]
      filter_upwards [continuousAt_const.eventually_lt hk.continuousAt hlt] with y hy
      have harg : (n + w / 2 - k y) / w ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.le) hw.le
      change lowerBandCutoff n w (k y) * f y = 0
      rw [lowerBandCutoff, Real.smoothTransition.zero_of_nonpos harg, zero_mul]
    rw [indicator_of_notMem hxmem, stationaryIntegrand, hnear.fderiv_eq, hnear.eq_of_nhds]
    rw [fderiv_zero]
    change 0 + q x * 0 = 0
    rw [mul_zero, add_zero]

/-- Testing against the cutoff times `f` gives exactly the pairing on the lower restriction. -/
theorem integral_stationaryIntegrand_mul_lowerBandCutoff
    {μ : Measure E} {Z : E → E} {q f k : E → ℝ} {n w : ℝ}
    (hk : Continuous k) (hw : 0 < w) (hnull : μ {x | |k x - n| < w} = 0) :
    (∫ x, stationaryIntegrand Z q ((lowerBandCutoff n w ∘ k) * f) x ∂μ) =
      ∫ x in {x | k x ≤ n}, stationaryIntegrand Z q f x ∂μ := by
  rw [← integral_indicator (measurableSet_le hk.measurable measurable_const)]
  exact integral_congr_ae (stationaryIntegrand_mul_lowerBandCutoff_ae_eq_indicator hk hw hnull)

/-- A null open band allows smooth stationarity to be restricted to its lower side. -/
theorem integral_stationaryIntegrand_restrict_le_eq_zero
    {μ : Measure E} {Z : E → E} {q f k : E → ℝ} {n w : ℝ}
    (hk : ContDiff ℝ ∞ k) (hw : 0 < w) (hnull : μ {x | |k x - n| < w} = 0)
    (hstationary : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, stationaryIntegrand Z q g x ∂μ) = 0)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    (∫ x in {x | k x ≤ n}, stationaryIntegrand Z q f x ∂μ) = 0 := by
  rw [← integral_stationaryIntegrand_mul_lowerBandCutoff hk.continuous hw hnull]
  exact hstationary _ (((contDiff_lowerBandCutoff n w).comp hk).mul hf) hfc.mul_left

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] in
private theorem measure_neg_band_eq_zero
    {μ : Measure E} {k : E → ℝ} {n w : ℝ} (hnull : μ {x | |k x - n| < w} = 0) :
    μ {x | |(-k) x - -n| < w} = 0 := by
  simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hnull

/-- A null open band allows smooth stationarity to be restricted to its upper side. -/
theorem integral_stationaryIntegrand_restrict_ge_eq_zero
    {μ : Measure E} {Z : E → E} {q f k : E → ℝ} {n w : ℝ}
    (hk : ContDiff ℝ ∞ k) (hw : 0 < w) (hnull : μ {x | |k x - n| < w} = 0)
    (hstationary : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, stationaryIntegrand Z q g x ∂μ) = 0)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    (∫ x in {x | n ≤ k x}, stationaryIntegrand Z q f x ∂μ) = 0 := by
  simpa only [Pi.neg_apply, neg_le_neg_iff] using
    integral_stationaryIntegrand_restrict_le_eq_zero hk.neg hw
      (measure_neg_band_eq_zero hnull) hstationary hf hfc

omit [NormedSpace ℝ E] in
private theorem restrict_band_eq_restrict_between
    {μ : Measure E} {k : E → ℝ} {a b : ℝ} (hk : Continuous k) :
    (μ.restrict {x | k x ≤ b}).restrict {x | a ≤ k x} =
      μ.restrict {x | a ≤ k x ∧ k x ≤ b} :=
  Measure.restrict_restrict (measurableSet_le measurable_const hk.measurable)

/-- Smooth stationarity survives restriction to the closed region between two null bands. -/
theorem integral_stationaryIntegrand_restrict_between_eq_zero
    {μ : Measure E} {Z : E → E} {q f k : E → ℝ} {a b wa wb : ℝ}
    (hk : ContDiff ℝ ∞ k) (hwa : 0 < wa) (hwb : 0 < wb)
    (hnulla : μ {x | |k x - a| < wa} = 0) (hnullb : μ {x | |k x - b| < wb} = 0)
    (hstationary : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, stationaryIntegrand Z q g x ∂μ) = 0)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    (∫ x in {x | a ≤ k x ∧ k x ≤ b}, stationaryIntegrand Z q f x ∂μ) = 0 := by
  rw [← restrict_band_eq_restrict_between hk.continuous]
  exact integral_stationaryIntegrand_restrict_ge_eq_zero hk hwa
    (le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hnulla) bot_le)
    (fun _ hg hgc ↦ integral_stationaryIntegrand_restrict_le_eq_zero hk hwb hnullb
      hstationary hg hgc) hf hfc

/-- The common lower cutoff preserves cancellation in the sum of the two restricted pairings. -/
theorem integral_stationaryIntegrand_restrict_le_add_eq_zero
    {μ : Bool → Measure E} {Z : Bool → E → E} {q : Bool → E → ℝ}
    {f k : E → ℝ} {n w : ℝ} (hk : ContDiff ℝ ∞ k) (hw : 0 < w)
    (hnull : ∀ s, μ s {x | |k x - n| < w} = 0)
    (hstationary : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, stationaryIntegrand (Z true) (q true) g x ∂μ true) +
      (∫ x, stationaryIntegrand (Z false) (q false) g x ∂μ false) = 0)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    (∫ x in {x | k x ≤ n}, stationaryIntegrand (Z true) (q true) f x ∂μ true) +
    (∫ x in {x | k x ≤ n}, stationaryIntegrand (Z false) (q false) f x ∂μ false) = 0 := by
  rw [← integral_stationaryIntegrand_mul_lowerBandCutoff hk.continuous hw (hnull true),
    ← integral_stationaryIntegrand_mul_lowerBandCutoff hk.continuous hw (hnull false)]
  exact hstationary _ (((contDiff_lowerBandCutoff n w).comp hk).mul hf) hfc.mul_left

/-- The common upper cutoff preserves cancellation in the sum of the two restricted pairings. -/
theorem integral_stationaryIntegrand_restrict_ge_add_eq_zero
    {μ : Bool → Measure E} {Z : Bool → E → E} {q : Bool → E → ℝ}
    {f k : E → ℝ} {n w : ℝ} (hk : ContDiff ℝ ∞ k) (hw : 0 < w)
    (hnull : ∀ s, μ s {x | |k x - n| < w} = 0)
    (hstationary : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, stationaryIntegrand (Z true) (q true) g x ∂μ true) +
      (∫ x, stationaryIntegrand (Z false) (q false) g x ∂μ false) = 0)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    (∫ x in {x | n ≤ k x}, stationaryIntegrand (Z true) (q true) f x ∂μ true) +
    (∫ x in {x | n ≤ k x}, stationaryIntegrand (Z false) (q false) f x ∂μ false) = 0 := by
  simpa only [Pi.neg_apply, neg_le_neg_iff] using
    integral_stationaryIntegrand_restrict_le_add_eq_zero hk.neg hw
      (fun s ↦ measure_neg_band_eq_zero (hnull s)) hstationary hf hfc

/-- The summed two-copy identity survives restriction to the region between two null bands. -/
theorem integral_stationaryIntegrand_restrict_between_add_eq_zero
    {μ : Bool → Measure E} {Z : Bool → E → E} {q : Bool → E → ℝ}
    {f k : E → ℝ} {a b wa wb : ℝ} (hk : ContDiff ℝ ∞ k) (hwa : 0 < wa) (hwb : 0 < wb)
    (hnulla : ∀ s, μ s {x | |k x - a| < wa} = 0)
    (hnullb : ∀ s, μ s {x | |k x - b| < wb} = 0)
    (hstationary : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, stationaryIntegrand (Z true) (q true) g x ∂μ true) +
      (∫ x, stationaryIntegrand (Z false) (q false) g x ∂μ false) = 0)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    (∫ x in {x | a ≤ k x ∧ k x ≤ b}, stationaryIntegrand (Z true) (q true) f x ∂μ true) +
    (∫ x in {x | a ≤ k x ∧ k x ≤ b}, stationaryIntegrand (Z false) (q false) f x ∂μ false) = 0 := by
  rw [← restrict_band_eq_restrict_between (μ := μ true) hk.continuous,
    ← restrict_band_eq_restrict_between (μ := μ false) hk.continuous]
  exact integral_stationaryIntegrand_restrict_ge_add_eq_zero hk hwa
    (fun s ↦ le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (hnulla s)) bot_le)
    (fun _ hg hgc ↦ integral_stationaryIntegrand_restrict_le_add_eq_zero hk hwb hnullb
      hstationary hg hgc) hf hfc

/-- For compactly concentrated copies with bounded coefficients, the summed identity
between two null bands holds for every ambient `C¹` test. -/
theorem stationaryIntegrand_restrict_between_add_eq_zero_of_contDiff_one
    [FiniteDimensional ℝ E] {μ : Bool → Measure E} [∀ s, IsFiniteMeasure (μ s)]
    {Z : Bool → E → E} {q : Bool → E → ℝ} {K : Set E} {R : ℝ}
    {f k : E → ℝ} {a b wa wb : ℝ} (hk : ContDiff ℝ ∞ k) (hwa : 0 < wa) (hwb : 0 < wb)
    (hnulla : ∀ s, μ s {x | |k x - a| < wa} = 0)
    (hnullb : ∀ s, μ s {x | |k x - b| < wb} = 0)
    (hK : IsCompact K) (hμK : ∀ s, ∀ᵐ x ∂μ s, x ∈ K)
    (hZ : ∀ s, Measurable (Z s)) (hq : ∀ s, Measurable (q s))
    (hR : ∀ s, ∀ᵐ x ∂μ s, ‖(Z s x, q s x)‖ ≤ R)
    (hstationary : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, stationaryIntegrand (Z true) (q true) g x ∂μ true) +
      (∫ x, stationaryIntegrand (Z false) (q false) g x ∂μ false) = 0)
    (hf : ContDiff ℝ 1 f) :
    (∀ s, Integrable (stationaryIntegrand (Z s) (q s) f)
      ((μ s).restrict {x | a ≤ k x ∧ k x ≤ b})) ∧
    (∫ x in {x | a ≤ k x ∧ k x ≤ b}, stationaryIntegrand (Z true) (q true) f x ∂μ true) +
    (∫ x in {x | a ≤ k x ∧ k x ≤ b}, stationaryIntegrand (Z false) (q false) f x ∂μ false) = 0 := by
  exact stationaryIntegrand_add_eq_zero_of_smooth_of_compact_concentration
    (μ := fun s ↦ (μ s).restrict {x | a ≤ k x ∧ k x ≤ b})
    hK (fun s ↦ ae_restrict_of_ae (hμK s)) hZ hq (fun s ↦ ae_restrict_of_ae (hR s))
    (fun _ hg hgc ↦ integral_stationaryIntegrand_restrict_between_add_eq_zero hk hwa hwb
      hnulla hnullb hstationary hg hgc) hf

end NLW
