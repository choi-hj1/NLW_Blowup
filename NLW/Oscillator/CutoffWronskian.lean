module

public import NLW.Oscillator.ShiftWronskian

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Ring

/-!
# Wronskians for the shifted cutoff potential

The phase states match continuously at the cutoff endpoints. Integrating the
Wronskian derivative separately on the three pieces therefore gives the
forward reflection identity even when the cutoff introduces jumps.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

variable {u R a b : ℝ} {V W g dg f df : ℝ → ℂ}

/-- Across a compact interval containing the cutoff, the three Wronskian increments
sum to its boundary difference. The wave equations are used on the open pieces. -/
theorem intervalIntegral_cutoff_sub_potential_mul_eq_shiftWronskian_sub
    (hR : 0 ≤ R) (ha : a ≤ -R) (hb : R ≤ b)
    (hV : IntegrableOn V (Icc (-R) R)) (hW : IntegrableOn W (Icc a b))
    (hgc : Continuous g) (hdgc : Continuous dg)
    (hg : ∀ t, t ≠ -R → t ≠ R → HasDerivAt g (dg t) t)
    (hdg : ∀ t, t ≠ -R → t ≠ R →
      HasDerivAt dg (-(((u : ℂ) ^ 2 + (Icc (-R) R).indicator V t) * g t)) t)
    (hf : ∀ t, HasDerivAt f (df t) t)
    (hdf : ∀ t, HasDerivAt df (-(((u : ℂ) ^ 2 + W t) * f t)) t) :
    (∫ t in a..b, ((Icc (-R) R).indicator V t - W t) * g t * f t) =
      shiftWronskian g dg f df b - shiftWronskian g dg f df a := by
  have hmid : -R ≤ R := neg_le_self hR
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hdfc : Continuous df := continuous_iff_continuousAt.mpr fun t => (hdf t).continuousAt
  have hcont : Continuous (shiftWronskian g dg f df) :=
    (hgc.mul hdfc).sub (hdgc.mul hfc)
  let F : ℝ → ℂ := fun t => ((Icc (-R) R).indicator V t - W t) * g t * f t
  have hcut := (integrable_indicator_iff measurableSet_Icc).2 hV
  have hdiff : IntegrableOn (fun t => (Icc (-R) R).indicator V t - W t) (Icc a b) :=
    hcut.integrableOn.sub hW
  have hint : IntegrableOn F (Icc a b) :=
    (hdiff.mul_continuousOn hgc.continuousOn isCompact_Icc)
      |>.mul_continuousOn hfc.continuousOn isCompact_Icc
  have hInt {c d : ℝ} (hcd : c ≤ d) (hc : a ≤ c) (hd : d ≤ b) :
      IntervalIntegrable F volume c d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).2
      (hint.mono_set (Icc_subset_Icc hc hd))
  have hpiece {c d : ℝ} (hcd : c ≤ d) (hc : a ≤ c) (hd : d ≤ b)
      (hbreak : ∀ t ∈ Ioo c d, t ≠ -R ∧ t ≠ R) :
      (∫ t in c..d, F t) = shiftWronskian g dg f df d - shiftWronskian g dg f df c := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd hcont.continuousOn ?_
      (hInt hcd hc hd)
    intro t ht
    obtain ⟨hl, hr⟩ := hbreak t ht
    exact hasDerivAt_shiftWronskian (hg t hl hr) (hf t) (hdg t hl hr) (hdf t)
  have hleft := hpiece ha le_rfl (hmid.trans hb)
    (fun _ ht => ⟨ht.2.ne, (ht.2.trans_le hmid).ne⟩)
  have hcenter := hpiece hmid ha hb (fun _ ht => ⟨ht.1.ne', ht.2.ne⟩)
  have hright := hpiece hb (ha.trans hmid) le_rfl
    (fun _ ht => ⟨(hmid.trans_lt ht.1).ne', ht.1.ne'⟩)
  change (∫ t in a..b, F t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hInt (ha.trans hmid) le_rfl hb) (hInt hb (ha.trans hmid) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hInt ha le_rfl (hmid.trans hb)) (hInt hmid ha hb),
    hleft, hcenter, hright]
  ring

private theorem exists_norm_le_of_cutoff_free_limits {y dy : ℝ → ℂ} (hu : u ≠ 0)
    (hy : Continuous y) (hdy : Continuous dy) {L Q : ℂ × ℂ}
    (hl : Tendsto (freeCoeffPair u y dy) atBot (𝓝 L))
    (hr : Tendsto (freeCoeffPair u y dy) atTop (𝓝 Q)) :
    ∃ C : ℝ, ∀ t, ‖y t‖ ≤ C := by
  have hc : Continuous (freeCoeffPair u y dy) :=
    continuousOn_univ.mp (continuousOn_freeCoeffPair hy.continuousOn hdy.continuousOn u)
  have hbounded := hc.isBounded_range_iff_isBigO_atTop_atBot.mpr
    ⟨Asymptotics.isBigO_const_of_tendsto hr (one_ne_zero : (1 : ℝ) ≠ 0),
      Asymptotics.isBigO_const_of_tendsto hl (one_ne_zero : (1 : ℝ) ≠ 0)⟩
  obtain ⟨C, hC⟩ := hbounded.exists_norm_le
  refine ⟨C + C, fun t => ?_⟩
  have hp : ‖Complex.exp ((u : ℂ) * Complex.I * t)‖ = 1 := by
    rw [show (u : ℂ) * Complex.I * t = ((u * t : ℝ) : ℂ) * Complex.I by
      rw [Complex.ofReal_mul, mul_right_comm]]
    exact Complex.norm_exp_ofReal_mul_I _
  have hm : ‖Complex.exp (-((u : ℂ) * Complex.I * t))‖ = 1 := by
    rw [Complex.exp_neg, norm_inv, hp, inv_one]
  have ht := hC _ (mem_range_self t)
  rw [← (freeCoeff_reconstruct hu y dy t).1]
  refine (norm_add_le _ _).trans ?_
  simpa only [norm_mul, hp, hm, mul_one, freeCoeffPair] using
    add_le_add ((norm_fst_le (freeCoeffPair u y dy t)).trans ht)
      ((norm_snd_le (freeCoeffPair u y dy t)).trans ht)

/-- Exact full-line forward reflection identity for a potential cut off on a
closed interval. The values at the two endpoints enter neither wave equation
hypothesis and can be arbitrary under the integrability hypothesis. -/
theorem integral_cutoff_sub_potential_mul_eq_forward_reflection
    (hu : u ≠ 0) (hR : 0 ≤ R)
    (hV : IntegrableOn V (Icc (-R) R)) (hW : Integrable W)
    (hgc : Continuous g) (hdgc : Continuous dg)
    (hg : ∀ t, t ≠ -R → t ≠ R → HasDerivAt g (dg t) t)
    (hdg : ∀ t, t ≠ -R → t ≠ R →
      HasDerivAt dg (-(((u : ℂ) ^ 2 + (Icc (-R) R).indicator V t) * g t)) t)
    (hf : ∀ t, HasDerivAt f (df t) t)
    (hdf : ∀ t, HasDerivAt df (-(((u : ℂ) ^ 2 + W t) * f t)) t)
    {A B τ : ℂ}
    (hgl : Tendsto (freeCoeffPair u g dg) atBot (𝓝 (1, 0)))
    (hfl : Tendsto (freeCoeffPair u f df) atBot (𝓝 (1, 0)))
    (hgr : Tendsto (freeCoeffPair u g dg) atTop (𝓝 (A, B)))
    (hfr : Tendsto (freeCoeffPair u f df) atTop (𝓝 (τ, 0))) :
    (∫ t, ((Icc (-R) R).indicator V t - W t) * g t * f t) =
      2 * (u : ℂ) * Complex.I * B * τ := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hdfc : Continuous df := continuous_iff_continuousAt.mpr fun t => (hdf t).continuousAt
  obtain ⟨_, hgC⟩ := exists_norm_le_of_cutoff_free_limits hu hgc hdgc hgl hgr
  obtain ⟨_, hfC⟩ := exists_norm_le_of_cutoff_free_limits hu hfc hdfc hfl hfr
  have hcut := (integrable_indicator_iff measurableSet_Icc).2 hV
  have hint := ((hcut.sub hW).mul_bdd hgc.aestronglyMeasurable (Eventually.of_forall hgC))
    |>.mul_bdd hfc.aestronglyMeasurable (Eventually.of_forall hfC)
  have hleft : Tendsto (shiftWronskian g dg f df) atBot (𝓝 0) := by
    simpa only [zero_mul, mul_zero, sub_zero] using
      tendsto_shiftWronskian_of_freeCoeffPair hu hgl hfl
  have hright : Tendsto (shiftWronskian g dg f df) atTop
      (𝓝 (2 * (u : ℂ) * Complex.I * B * τ)) := by
    simpa only [mul_zero, sub_zero, mul_assoc] using
      tendsto_shiftWronskian_of_freeCoeffPair hu hgr hfr
  have hlim := hright.sub (hleft.comp tendsto_neg_atTop_atBot)
  have hinterval := intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  apply tendsto_nhds_unique hinterval
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop R] with s hs
  exact (intervalIntegral_cutoff_sub_potential_mul_eq_shiftWronskian_sub
    hR (neg_le_neg hs) hs hV hW.integrableOn hgc hdgc hg hdg hf hdf).symm

/-- In the rescaled shifted-line coordinate the free frequency is one. A shifted
potential continuous on the cutoff interval gives the exact forward reflection
identity with the factor `2 * I * B * τ`. -/
theorem integral_shifted_cutoff_sub_potential_mul_eq_forward_reflection
    (hR : 0 ≤ R) (hV : ContinuousOn V (Icc (-R) R)) (hW : Integrable W)
    (hgc : Continuous g) (hdgc : Continuous dg)
    (hg : ∀ t, t ≠ -R → t ≠ R → HasDerivAt g (dg t) t)
    (hdg : ∀ t, t ≠ -R → t ≠ R →
      HasDerivAt dg (-((1 + (Icc (-R) R).indicator V t) * g t)) t)
    (hf : ∀ t, HasDerivAt f (df t) t)
    (hdf : ∀ t, HasDerivAt df (-((1 + W t) * f t)) t)
    {A B τ : ℂ}
    (hgl : Tendsto (freeCoeffPair 1 g dg) atBot (𝓝 (1, 0)))
    (hfl : Tendsto (freeCoeffPair 1 f df) atBot (𝓝 (1, 0)))
    (hgr : Tendsto (freeCoeffPair 1 g dg) atTop (𝓝 (A, B)))
    (hfr : Tendsto (freeCoeffPair 1 f df) atTop (𝓝 (τ, 0))) :
    (∫ t, ((Icc (-R) R).indicator V t - W t) * g t * f t) = 2 * Complex.I * B * τ := by
  simpa only [Complex.ofReal_one, mul_one] using
    integral_cutoff_sub_potential_mul_eq_forward_reflection
      (u := 1) one_ne_zero hR (hV.integrableOn_compact isCompact_Icc) hW hgc hdgc hg
      (by simpa only [Complex.ofReal_one, one_pow] using hdg) hf
      (by simpa only [Complex.ofReal_one, one_pow] using hdf) hgl hfl hgr hfr

end NLW
