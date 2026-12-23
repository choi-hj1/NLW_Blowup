module

public import NLW.Scalar.FiniteBandStationarity
public import NLW.Scalar.CurrentStationarity
public import NLW.Scalar.TorusRay

import NLW.Scalar.ContinuousBandCutoff
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Localizing the finite-frequency mass and current

Two smooth transitions inside null gaps recover the weak transport identity
on the intervening closed band. The open interior carries the same
restrictions. Setwise domination then gives the control for stationary rays.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

section Band
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The product of the upper-side cutoff at the left gap and the lower-side
cutoff at the right gap. Both transitions lie in the respective half-widths. -/
@[expose] noncomputable def gapBandCutoff (a b wa wb t : ℝ) : ℝ :=
  lowerBandCutoff (-a) wa (-t) * lowerBandCutoff b wb t

/-- The cutoff is smooth as a function of the frequency selector. -/
theorem contDiff_gapBandCutoff (a b wa wb : ℝ) :
    ContDiff ℝ ∞ (gapBandCutoff a b wa wb) :=
  ((contDiff_lowerBandCutoff (-a) wa).comp contDiff_id.neg).mul
    (contDiff_lowerBandCutoff b wb)

private theorem lowerBandCutoff_eq_one_of_lt {a w t : ℝ} (hw : 0 < w)
    (ht : t < a - w / 2) : lowerBandCutoff a w t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ hw).2
  linarith only [ht]

private theorem lowerBandCutoff_eq_zero_of_lt {a w t : ℝ} (hw : 0 < w)
    (ht : a + w / 2 < t) : lowerBandCutoff a w t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ht.le) hw.le)

omit [NormedSpace ℝ E] in
private theorem lower_cutoff_eventuallyEq_indicator {k : E → ℝ} {a w : ℝ} {x : E}
    (hk : Continuous k) (hw : 0 < w) (hx : w ≤ |k x - a|) :
    lowerBandCutoff a w ∘ k =ᶠ[𝓝 x] fun _ ↦ {y | k y ≤ a}.indicator (fun _ ↦ (1 : ℝ)) x := by
  rcases le_abs.mp hx with h | h
  · have hgt : a + w / 2 < k x := by linarith only [h, hw]
    have hnot : x ∉ {y | k y ≤ a} := not_le_of_gt (show a < k x by linarith only [h, hw])
    filter_upwards [continuousAt_const.eventually_lt hk.continuousAt hgt] with y hy
    rw [Function.comp_apply, lowerBandCutoff_eq_zero_of_lt hw hy, indicator_of_notMem hnot]
  · have hlt : k x < a - w / 2 := by linarith only [h, hw]
    have hmem : x ∈ {y | k y ≤ a} := by
      change k x ≤ a
      linarith only [h, hw]
    filter_upwards [hk.continuousAt.eventually_lt continuousAt_const hlt] with y hy
    rw [Function.comp_apply, lowerBandCutoff_eq_one_of_lt hw hy, indicator_of_mem hmem]

omit [NormedSpace ℝ E] in
private theorem cutoff_eventuallyEq_indicator {k : E → ℝ} {a b wa wb : ℝ} {x : E}
    (hk : Continuous k) (hwa : 0 < wa) (hwb : 0 < wb)
    (ha : wa ≤ |k x - a|) (hb : wb ≤ |k x - b|) :
    gapBandCutoff a b wa wb ∘ k =ᶠ[𝓝 x]
      fun _ ↦ {y | a ≤ k y ∧ k y ≤ b}.indicator (fun _ ↦ (1 : ℝ)) x := by
  have ha' : wa ≤ |(-k) x - -a| := by simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using ha
  filter_upwards [lower_cutoff_eventuallyEq_indicator hk.neg hwa ha',
    lower_cutoff_eventuallyEq_indicator hk hwb hb] with y hy₁ hy₂
  change lowerBandCutoff (-a) wa ((-k) y) * lowerBandCutoff b wb (k y) = _
  rw [show lowerBandCutoff (-a) wa ((-k) y) = _ from hy₁,
    show lowerBandCutoff b wb (k y) = _ from hy₂]
  by_cases h₁ : a ≤ k x <;> by_cases h₂ : k x ≤ b <;>
    simp [Set.indicator, h₁, h₂]

omit [NormedSpace ℝ E] in
/-- The cutoff test is supported inside the expanded band, with its closed
support separated from the outer edges by half of each gap width. -/
theorem tsupport_gapBandCutoff_mul_subset {k f : E → ℝ} {a b wa wb : ℝ}
    (hk : Continuous k) (hwa : 0 < wa) (hwb : 0 < wb) :
    tsupport ((gapBandCutoff a b wa wb ∘ k) * f) ⊆
      {x | a - wa < k x ∧ k x < b + wb} := by
  have hclosed : IsClosed {x | a - wa / 2 ≤ k x ∧ k x ≤ b + wb / 2} :=
    (isClosed_le continuous_const hk).inter (isClosed_le hk continuous_const)
  refine (closure_minimal ?_ hclosed).trans ?_
  · intro x hx
    change a - wa / 2 ≤ k x ∧ k x ≤ b + wb / 2
    constructor
    · by_contra! h
      have hz := lowerBandCutoff_eq_zero_of_lt hwa (by linarith only [h] :
        -a + wa / 2 < -k x)
      exact hx (by simp only [Pi.mul_apply, Function.comp_apply, gapBandCutoff, hz, zero_mul])
    · by_contra! h
      have hz := lowerBandCutoff_eq_zero_of_lt hwb h
      exact hx (by simp only [Pi.mul_apply, Function.comp_apply, gapBandCutoff, hz, mul_zero, zero_mul])
  · rintro x ⟨hx₁, hx₂⟩
    exact ⟨by linarith only [hx₁, hwa], by linarith only [hx₂, hwb]⟩

/-- The frequency selector needs to be smooth only on the expanded band.
Outside it the test cutoff vanishes on a neighborhood. -/
theorem contDiff_gapBandCutoff_comp {k : E → ℝ} {a b wa wb : ℝ}
    (hk : Continuous k) (hwa : 0 < wa) (hwb : 0 < wb)
    (hks : ContDiffOn ℝ ∞ k {x | a - wa < k x ∧ k x < b + wb}) :
    ContDiff ℝ ∞ (gapBandCutoff a b wa wb ∘ k) := by
  let U : Set E := {x | a - wa < k x ∧ k x < b + wb}
  let χ := gapBandCutoff a b wa wb ∘ k
  have hU : IsOpen U :=
    (isOpen_lt continuous_const hk).inter (isOpen_lt hk continuous_const)
  have hχU : tsupport χ ⊆ U := by
    simpa only [mul_one] using tsupport_gapBandCutoff_mul_subset (f := 1) hk hwa hwb
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact (contDiff_gapBandCutoff a b wa wb).contDiffAt.comp x
      (hks.contDiffAt (hU.mem_nhds hx))
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have hx' : x ∈ (tsupport χ)ᶜ := fun ht ↦ hx (hχU ht)
    filter_upwards [(isClosed_tsupport (f := χ)).isOpen_compl.mem_nhds hx'] with y hy
    exact Function.notMem_support.mp fun hs ↦ hy (subset_tsupport χ hs)

variable [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] in
private theorem ae_outside_gap {ξ : Measure E} {k : E → ℝ} {a w : ℝ}
    (h : ξ {x | |k x - a| < w} = 0) : ∀ᵐ x ∂ξ, w ≤ |k x - a| := by
  rw [ae_iff]
  simpa only [not_le] using h

/-- The first-order pairing with the cutoff test equals the pairing over the
closed band. The product-rule term containing the derivative of the cutoff
vanishes almost everywhere, since the cutoff is locally constant off the gaps. -/
theorem integral_stationaryIntegrand_mul_gapBandCutoff {ξ : Measure E}
    {Z : E → E} {q f k : E → ℝ} {a b wa wb : ℝ}
    (hk : Continuous k) (hwa : 0 < wa) (hwb : 0 < wb)
    (ha : ξ {x | |k x - a| < wa} = 0) (hb : ξ {x | |k x - b| < wb} = 0)
    (hf : ContDiff ℝ 1 f) :
    (∫ x, stationaryIntegrand Z q ((gapBandCutoff a b wa wb ∘ k) * f) x ∂ξ) =
      ∫ x in {x | a ≤ k x ∧ k x ≤ b}, stationaryIntegrand Z q f x ∂ξ := by
  let χ := gapBandCutoff a b wa wb ∘ k
  let B : Set E := {x | a ≤ k x ∧ k x ≤ b}
  have hB : MeasurableSet B :=
    (measurableSet_le measurable_const hk.measurable).inter
      (measurableSet_le hk.measurable measurable_const)
  rw [← integral_indicator hB]
  apply integral_congr_ae
  filter_upwards [ae_outside_gap ha, ae_outside_gap hb] with x hxa hxb
  have hnear := cutoff_eventuallyEq_indicator hk hwa hwb hxa hxb
  have hd : fderiv ℝ χ x = 0 := hnear.fderiv_eq.trans (fderiv_const_apply _)
  have hv : χ x = B.indicator (fun _ ↦ (1 : ℝ)) x := hnear.eq_of_nhds
  change stationaryIntegrand Z q (χ * f) x = B.indicator (stationaryIntegrand Z q f) x
  have hχdiff : DifferentiableAt ℝ χ x :=
    (differentiableAt_const _).congr_of_eventuallyEq hnear
  rw [stationaryIntegrand, fderiv_mul hχdiff (hf.differentiable one_ne_zero x),
    hd, smul_zero, add_zero]
  simp only [Pi.mul_apply, hv]
  by_cases hx : x ∈ B
  · simp only [indicator_of_mem hx, one_mul, one_smul, stationaryIntegrand]
  · simp only [indicator_of_notMem hx, zero_mul, mul_zero, add_zero, zero_smul]; rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] in
/-- Positive-width null gaps make the closed band and the open interior carry
the same measure. In particular each of the two endpoint slices is null. -/
theorem restrict_closed_band_eq_restrict_interior {ξ : Measure E} {k : E → ℝ}
    {a b wa wb : ℝ} (hwa : 0 < wa) (hwb : 0 < wb)
    (ha : ξ {x | |k x - a| < wa} = 0) (hb : ξ {x | |k x - b| < wb} = 0) :
    ξ.restrict {x | a ≤ k x ∧ k x ≤ b} = ξ.restrict {x | a < k x ∧ k x < b} := by
  apply Measure.restrict_congr_set
  filter_upwards [ae_outside_gap ha, ae_outside_gap hb] with x hxa hxb
  have hne₁ : k x ≠ a := by
    intro heq
    rw [heq, sub_self, abs_zero] at hxa
    exact hwa.not_ge hxa
  have hne₂ : k x ≠ b := by
    intro heq
    rw [heq, sub_self, abs_zero] at hxb
    exact hwb.not_ge hxb
  change (a ≤ k x ∧ k x ≤ b) ↔ (a < k x ∧ k x < b)
  exact ⟨fun h ↦ ⟨h.1.lt_of_ne hne₁.symm, h.2.lt_of_ne hne₂⟩,
    fun h ↦ ⟨h.1.le, h.2.le⟩⟩

/-- The two-measures identity on smooth tests in the expanded band gives
the identity on the closed band for every smooth compactly supported test.
The operators are evaluations against the fields H and T with rate r for T. -/
theorem two_measures_identity_restrict_band {μ νPlus νMinus : Measure E}
    {H T : E → E} {r k : E → ℝ} {a b wa wb : ℝ}
    (hk : Continuous k) (hwa : 0 < wa) (hwb : 0 < wb)
    (hks : ContDiffOn ℝ ∞ k {x | a - wa < k x ∧ k x < b + wb})
    (ha : μ {x | |k x - a| < wa} = 0 ∧ νPlus {x | |k x - a| < wa} = 0 ∧
      νMinus {x | |k x - a| < wa} = 0)
    (hb : μ {x | |k x - b| < wb} = 0 ∧ νPlus {x | |k x - b| < wb} = 0 ∧
      νMinus {x | |k x - b| < wb} = 0)
    (hIdentity : ∀ Q : E → ℝ, ContDiff ℝ ∞ Q → HasCompactSupport Q →
      tsupport Q ⊆ {x | a - wa < k x ∧ k x < b + wb} →
      (∫ x, stationaryIntegrand H 0 Q x ∂μ) =
        (∫ x, stationaryIntegrand T r Q x ∂νPlus) -
        (∫ x, stationaryIntegrand T r Q x ∂νMinus))
    {Q : E → ℝ} (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q) :
    let B : Set E := {x | a ≤ k x ∧ k x ≤ b}
    (∫ x in B, stationaryIntegrand H 0 Q x ∂μ) =
      (∫ x in B, stationaryIntegrand T r Q x ∂νPlus) -
      (∫ x in B, stationaryIntegrand T r Q x ∂νMinus) := by
  dsimp only
  have hQ₁ : ContDiff ℝ 1 Q := hQ.of_le (by simp)
  rw [← integral_stationaryIntegrand_mul_gapBandCutoff hk hwa hwb ha.1 hb.1 hQ₁,
    ← integral_stationaryIntegrand_mul_gapBandCutoff hk hwa hwb ha.2.1 hb.2.1 hQ₁,
    ← integral_stationaryIntegrand_mul_gapBandCutoff hk hwa hwb ha.2.2 hb.2.2 hQ₁]
  exact hIdentity _ ((contDiff_gapBandCutoff_comp hk hwa hwb hks).mul hQ) hQc.mul_left
    (tsupport_gapBandCutoff_mul_subset hk hwa hwb)

/-- In finite dimensions, continuity of the selector suffices to restrict the
two-measures identity to the closed band. A smooth ambient cutoff localizes the
test across the two null gaps. -/
theorem two_measures_identity_restrict_band_of_continuous [FiniteDimensional ℝ E]
    {μ νPlus νMinus : Measure E}
    {H T : E → E} {r k : E → ℝ} {a b wa wb : ℝ}
    (hk : Continuous k) (hwa : 0 < wa) (hwb : 0 < wb)
    (ha : μ {x | |k x - a| < wa} = 0 ∧ νPlus {x | |k x - a| < wa} = 0 ∧
      νMinus {x | |k x - a| < wa} = 0)
    (hb : μ {x | |k x - b| < wb} = 0 ∧ νPlus {x | |k x - b| < wb} = 0 ∧
      νMinus {x | |k x - b| < wb} = 0)
    (hIdentity : ∀ Q : E → ℝ, ContDiff ℝ ∞ Q → HasCompactSupport Q →
      tsupport Q ⊆ {x | a - wa < k x ∧ k x < b + wb} →
      (∫ x, stationaryIntegrand H 0 Q x ∂μ) =
        (∫ x, stationaryIntegrand T r Q x ∂νPlus) -
        (∫ x, stationaryIntegrand T r Q x ∂νMinus))
    {Q : E → ℝ} (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q) :
    let B : Set E := {x | a ≤ k x ∧ k x ≤ b}
    (∫ x in B, stationaryIntegrand H 0 Q x ∂μ) =
      (∫ x in B, stationaryIntegrand T r Q x ∂νPlus) -
      (∫ x in B, stationaryIntegrand T r Q x ∂νMinus) := by
  dsimp only
  obtain ⟨χ, hχ, _, hχsupp, hχnear⟩ := exists_smooth_continuous_band_cutoff hk hwa hwb
  rw [← integral_stationaryIntegrand_mul_eq_restrict_band hk ha.1 hb.1 hχnear,
    ← integral_stationaryIntegrand_mul_eq_restrict_band hk ha.2.1 hb.2.1 hχnear,
    ← integral_stationaryIntegrand_mul_eq_restrict_band hk ha.2.2 hb.2.2 hχnear]
  exact hIdentity (χ * Q) (hχ.mul hQ) hQc.mul_left
    (tsupport_mul_subset_left.trans hχsupp)

/-- The restricted mass is stationary with the bounded density of the
restricted signed current as control. One control represents the current
on all integrable tests and gives stationarity for every ambient C¹ test
on both the closed band and its open interior. The concentration assumptions
involve only the restricted measures. -/
theorem exists_bounded_current_density_stationary_on_band [FiniteDimensional ℝ E]
    {μ νPlus νMinus : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure νPlus] [IsFiniteMeasure νMinus]
    {K : Set E} {H T : E → E} {e k : E → ℝ} {a b wa wb c C : ℝ}
    (hk : Continuous k) (hwa : 0 < wa) (hwb : 0 < wb)
    (ha : μ {x | |k x - a| < wa} = 0 ∧ νPlus {x | |k x - a| < wa} = 0 ∧
      νMinus {x | |k x - a| < wa} = 0)
    (hb : μ {x | |k x - b| < wb} = 0 ∧ νPlus {x | |k x - b| < wb} = 0 ∧
      νMinus {x | |k x - b| < wb} = 0)
    (hK : IsCompact K)
    (hμK : ∀ᵐ x ∂μ.restrict {x | a ≤ k x ∧ k x ≤ b}, x ∈ K)
    (hPlusK : ∀ᵐ x ∂νPlus.restrict {x | a ≤ k x ∧ k x ≤ b}, x ∈ K)
    (hMinusK : ∀ᵐ x ∂νMinus.restrict {x | a ≤ k x ∧ k x ≤ b}, x ∈ K)
    (hHm : Measurable H) (hTm : Measurable T) (hem : Measurable e)
    (hH : ContinuousOn H K) (hT : ContinuousOn T K) (he : ContinuousOn e K) (hC : 0 ≤ C)
    (hdom : ∀ A, MeasurableSet A → A ⊆ {x | a ≤ k x ∧ k x ≤ b} →
      |νPlus.real A - νMinus.real A| ≤ C * μ.real A)
    (hIdentity : ∀ Q : E → ℝ, ContDiff ℝ ∞ Q → HasCompactSupport Q →
      tsupport Q ⊆ {x | a - wa < k x ∧ k x < b + wb} →
      (∫ x, stationaryIntegrand H 0 Q x ∂μ) =
        (∫ x, stationaryIntegrand T (fun y ↦ -(2 * c + e y)) Q x ∂νPlus) -
        (∫ x, stationaryIntegrand T (fun y ↦ -(2 * c + e y)) Q x ∂νMinus)) :
    let B : Set E := {x | a ≤ k x ∧ k x ≤ b}
    let I : Set E := {x | a < k x ∧ k x < b}
    ∃ v : E → ℝ, Measurable v ∧ (∀ x, |v x| ≤ C) ∧
      (∀ f : E → ℝ, Integrable f (μ.restrict B) → Integrable f (νPlus.restrict B) →
        Integrable f (νMinus.restrict B) →
        Integrable (fun x ↦ v x * f x) (μ.restrict B) ∧
        (∫ x in B, f x ∂νPlus) - (∫ x in B, f x ∂νMinus) =
          ∫ x in B, v x * f x ∂μ) ∧
      ∀ Q : E → ℝ, ContDiff ℝ 1 Q →
        let F := stationaryIntegrand (fun x ↦ H x - v x • T x)
          (fun x ↦ (2 * c + e x) * v x) Q
        Integrable F (μ.restrict B) ∧ (∫ x in B, F x ∂μ) = 0 ∧
        Integrable F (μ.restrict I) ∧ (∫ x in I, F x ∂μ) = 0 := by
  intro B I
  have hB : MeasurableSet B :=
    (measurableSet_le measurable_const hk.measurable).inter
      (measurableSet_le hk.measurable measurable_const)
  have hdomB (A : Set E) (hA : MeasurableSet A) :
      |(νPlus.restrict B).real A - (νMinus.restrict B).real A| ≤ C * (μ.restrict B).real A := by
    simp only [measureReal_restrict_apply hA]
    exact hdom (A ∩ B) (hA.inter hB) inter_subset_right
  obtain ⟨v, hv, hvC, hproject⟩ :=
    exists_bounded_current_density (μ.restrict B) (νPlus.restrict B) (νMinus.restrict B) hC hdomB
  have hvNorm : ∀ᵐ x ∂μ.restrict B, ‖v x‖ ≤ C :=
    ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hvC x
  refine ⟨v, hv, hvC, fun f hf hfp hfm ↦
    ⟨hf.bdd_mul hv.aestronglyMeasurable hvNorm, hproject f hf hfp hfm⟩, ?_⟩
  let Z : E → E := fun x ↦ H x - v x • T x
  let r : E → ℝ := fun x ↦ (2 * c + e x) * v x
  have hZ : Measurable Z := hHm.sub (hv.smul hTm)
  have hr : Measurable r := (measurable_const.add hem).mul hv
  let A : E × ℝ → E × ℝ := fun p ↦ (H p.1 - p.2 • T p.1, (2 * c + e p.1) * p.2)
  have hA : ContinuousOn A (K ×ˢ Icc (-C) C) := by
    have hfst : MapsTo Prod.fst (K ×ˢ Icc (-C) C) K := fun _ hx ↦ hx.1
    exact ((hH.comp continuous_fst.continuousOn hfst).sub
      (continuous_snd.continuousOn.smul (hT.comp continuous_fst.continuousOn hfst))).prodMk
      ((continuousOn_const.add (he.comp continuous_fst.continuousOn hfst)).mul
        continuous_snd.continuousOn)
  obtain ⟨R, hR⟩ :=
    (hK.prod (isCompact_Icc (a := -C) (b := C))).exists_bound_of_continuousOn hA
  have hcoeff : ∀ᵐ x ∂μ.restrict B, ‖(Z x, r x)‖ ≤ R :=
    hμK.mono fun x hx ↦ hR (x, v x) ⟨hx, abs_le.mp (hvC x)⟩
  have hInt {ξ : Measure E} [IsFiniteMeasure ξ] (hξ : ∀ᵐ x ∂ξ, x ∈ K)
      {f : E → ℝ} (hfm : Measurable f) (hf : ContinuousOn f K) : Integrable f ξ := by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf
    exact (integrable_const M).mono' hfm.aestronglyMeasurable (hξ.mono fun x hx ↦ hM x hx)
  have hsplit (Q : E → ℝ) (x : E) :
      stationaryIntegrand Z r Q x =
        fderiv ℝ Q x (H x) - v x * (fderiv ℝ Q x (T x) - (2 * c + e x) * Q x) := by
    simp only [stationaryIntegrand, Z, r, map_sub, map_smul, smul_eq_mul]
    ring
  have hSmooth (Q : E → ℝ) (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q) :
      (∫ x in B, stationaryIntegrand Z r Q x ∂μ) = 0 := by
    have hQ₁ : ContDiff ℝ 1 Q := hQ.of_le (by simp)
    have hQD := hQ₁.continuous_fderiv one_ne_zero
    have hEval : Continuous (fun p : E × E ↦ fderiv ℝ Q p.1 p.2) :=
      (hQD.comp continuous_fst).clm_apply continuous_snd
    have hHQ : Integrable (fun x ↦ fderiv ℝ Q x (H x)) (μ.restrict B) :=
      hInt hμK (hEval.measurable.comp (measurable_id.prodMk hHm)) (hQD.continuousOn.clm_apply hH)
    let F := fun x ↦ fderiv ℝ Q x (T x) - (2 * c + e x) * Q x
    have hFm : Measurable F :=
      (hEval.measurable.comp (measurable_id.prodMk hTm)).sub
        ((measurable_const.add hem).mul hQ.continuous.measurable)
    have hFc : ContinuousOn F K :=
      (hQD.continuousOn.clm_apply hT).sub ((continuousOn_const.add he).mul hQ.continuous.continuousOn)
    have hμF := hInt hμK hFm hFc
    have hPlusF := hInt hPlusK hFm hFc
    have hMinusF := hInt hMinusK hFm hFc
    have hweak :=
      two_measures_identity_restrict_band_of_continuous hk hwa hwb ha hb hIdentity hQ hQc
    dsimp only at hweak
    have hband :
        (∫ x in B, fderiv ℝ Q x (H x) ∂μ) =
          (∫ x in B, (fderiv ℝ Q x (T x) - (2 * c + e x) * Q x) ∂νPlus) -
          (∫ x in B, (fderiv ℝ Q x (T x) - (2 * c + e x) * Q x) ∂νMinus) := by
      simpa only [stationaryIntegrand, Pi.zero_apply, zero_mul, add_zero, neg_mul, ← sub_eq_add_neg]
        using hweak
    simp_rw [hsplit]
    change (∫ x in B, fderiv ℝ Q x (H x) - v x * F x ∂μ) = 0
    rw [integral_sub hHQ (hμF.bdd_mul hv.aestronglyMeasurable hvNorm), hband,
      hproject _ hμF hPlusF hMinusF, sub_self]
  intro Q hQ F
  obtain ⟨hFi, hFzero⟩ := stationaryIntegrand_eq_zero_of_smooth_of_compact_concentration
    hK hμK isOpen_univ hZ hr hcoeff (fun g hg hgc _ ↦ hSmooth g hg hgc) hQ (subset_univ _)
  have hsame : μ.restrict B = μ.restrict I :=
    restrict_closed_band_eq_restrict_interior hwa hwb ha.1 hb.1
  exact ⟨hFi, hFzero, hsame ▸ hFi, hsame ▸ hFzero⟩

/-- A density representing the signed current on a measurable band still
represents the projected current after a linear change of coordinates.
Each measure is restricted before it is pushed forward. -/
theorem integral_map_restrict_signed_current
    {μ νPlus νMinus : Measure E} {B : Set E} {v f : E → ℝ}
    (D : E ≃L[ℝ] E)
    (hproject : ∀ g : E → ℝ, Integrable g (μ.restrict B) →
      Integrable g (νPlus.restrict B) → Integrable g (νMinus.restrict B) →
      (∫ x in B, g x ∂νPlus) - (∫ x in B, g x ∂νMinus) = ∫ x in B, v x * g x ∂μ)
    (hf : Integrable f ((μ.restrict B).map D))
    (hfp : Integrable f ((νPlus.restrict B).map D))
    (hfm : Integrable f ((νMinus.restrict B).map D)) :
    (∫ y, f y ∂(νPlus.restrict B).map D) - (∫ y, f y ∂(νMinus.restrict B).map D) =
      ∫ y, v (D.symm y) * f y ∂(μ.restrict B).map D := by
  have hD : MeasurableEmbedding (D : E → E) := D.toHomeomorph.measurableEmbedding
  rw [hD.integral_map, hD.integral_map, hD.integral_map]
  simpa only [Function.comp_apply, D.symm_apply_apply] using
    hproject (f ∘ D) (hD.integrable_map_iff.mp hf) (hD.integrable_map_iff.mp hfp)
      (hD.integrable_map_iff.mp hfm)

end Band


section Torus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The two directional fields in the mass and current equation combine
to give the controlled torus-ray velocity. -/
theorem torusRayVelocity_eq_hamiltonian_sub_smul
    (k m : TorusRayPhase E → ℝ) (omega : ℝ × ℝ) (δ v : ℝ) (x : TorusRayPhase E) :
    torusRayVelocity k m omega δ x v =
      (0, torusRayFiberGrad k x, -torusRayBaseGrad k x) -
        v • (torusAngularVelocity omega x.1, torusRayFiberGrad m x,
          -torusRayBaseGrad m x - δ • x.2.2) := by
  rw [torusRayVelocity_apply]
  change (-v • torusAngularVelocity omega x.1,
      torusRayFiberGrad k x - v • torusRayFiberGrad m x,
      -torusRayBaseGrad k x + v • torusRayBaseGrad m x + (δ * v) • x.2.2) =
    (0 - v • torusAngularVelocity omega x.1,
      torusRayFiberGrad k x - v • torusRayFiberGrad m x,
      -torusRayBaseGrad k x - v • (-torusRayBaseGrad m x - δ • x.2.2))
  simp only [zero_sub, smul_sub, smul_neg, smul_smul, mul_comm v δ, neg_smul]
  simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]

/-- The pullback of a stationary pairing under positive covector dilation
uses the original torus Hamiltonian field and rate. The same control is
composed with the inverse dilation. Differentiability of the Hamiltonians
is required almost everywhere for the source measure. -/
theorem stationaryIntegrand_torusRay_map_fiberScale
    {μ : Measure (TorusRayPhase E)} {k m v : TorusRayPhase E → ℝ}
    (omega : ℝ × ℝ) (δ c : ℝ) {r : ℝ} (hr : 0 < r)
    (hk : torus_ray_pos_homogeneous k) (hm : torus_ray_pos_homogeneous m)
    (hdiff : ∀ᵐ x ∂μ, DifferentiableAt ℝ k x ∧ DifferentiableAt ℝ m x)
    {Q : TorusRayPhase E → ℝ} (hQ : ContDiff ℝ 1 Q) :
    let D := torusRayFiberScaleEquiv (E := E) r hr.ne'
    let F := stationaryIntegrand (fun x ↦ torusRayVelocity k m omega δ x (v x))
      (fun x ↦ (2 * c + torusRayError k m omega x) * v x) (Q ∘ D)
    let G := stationaryIntegrand (fun y ↦ torusRayVelocity k m omega δ y (v (D.symm y)))
      (fun y ↦ (2 * c + torusRayError k m omega y) * v (D.symm y)) Q
    (Integrable G (μ.map D) ↔ Integrable F μ) ∧
      (∫ y, G y ∂μ.map D) = ∫ x, F x ∂μ := by
  intro D F G
  have hD : MeasurableEmbedding (D : TorusRayPhase E → TorusRayPhase E) :=
    D.toHomeomorph.measurableEmbedding
  let Z (x : TorusRayPhase E) := torusRayVelocity k m omega δ x (v x)
  let q (x : TorusRayPhase E) := (2 * c + torusRayError k m omega x) * v x
  have hcongr : G =ᵐ[μ.map D]
      stationaryIntegrand (D ∘ Z ∘ D.symm) (q ∘ D.symm) Q := by
    apply hD.ae_map_iff.mpr
    filter_upwards [hdiff] with x hx
    obtain ⟨hvelocity, hrate⟩ :=
      torus_ray_velocity_error_fiberScale omega δ (v x) x hr hk hm hx.1 hx.2
    simp only [G, stationaryIntegrand, Function.comp_apply, D.symm_apply_apply, Z, q]
    rw [hvelocity, hrate]
  have hDiff := hQ.differentiable one_ne_zero
  have hsource : (G ∘ D) =ᵐ[μ] F := by
    filter_upwards [hD.ae_map_iff.mp hcongr] with x hx
    exact hx.trans (stationaryIntegrand_comp_continuousLinearEquiv D Z q (hDiff (D x)))
  exact ⟨hD.integrable_map_iff.trans (integrable_congr hsource),
    (integral_congr_ae hcongr).trans
      (integral_stationaryIntegrand_map_continuousLinearEquiv D Z q hDiff)⟩

end Torus

end NLW
