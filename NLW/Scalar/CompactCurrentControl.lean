module

public import NLW.Scalar.CovarianceMeasure
public import NLW.Scalar.BoundedCurrent

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.UrysohnsLemma

/-! # Control of a slow current on a closed frequency band

Regularity and Urysohn's lemma transfer continuous-test bounds to measurable
sets. The restricted current then has a single bounded measurable density.
-/

public section

namespace NLW

open MeasureTheory Set

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S]

omit [CompactSpace S] [T2Space S] [BorelSpace S] in
private theorem exists_compact_measureReal_approx (ξ : Measure S) [IsFiniteMeasure ξ]
    [ξ.Regular] {B : Set S} (hB : MeasurableSet B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K, K ⊆ B ∧ IsCompact K ∧ ξ.real B < ξ.real K + δ := by
  obtain ⟨K, hKB, hK, hmass⟩ := hB.exists_isCompact_lt_add (μ := ξ) (measure_ne_top ξ B)
    (ENNReal.ofReal_pos.mpr hδ).ne'
  refine ⟨K, hKB, hK, ?_⟩
  have h := ENNReal.toReal_strict_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top ξ K, ENNReal.ofReal_ne_top⟩) hmass
  rwa [ENNReal.toReal_add (measure_ne_top ξ K) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hδ.le] at h

omit [CompactSpace S] [BorelSpace S] in
private theorem exists_open_measureReal_approx (ξ : Measure S) [IsFiniteMeasure ξ]
    [ξ.Regular] (B : Set S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ V, B ⊆ V ∧ IsOpen V ∧ ξ.real V < ξ.real B + δ := by
  obtain ⟨V, hBV, hV, hmass⟩ := B.exists_isOpen_lt_add (μ := ξ) (measure_ne_top ξ B)
    (ENNReal.ofReal_pos.mpr hδ).ne'
  refine ⟨V, hBV, hV, ?_⟩
  have h := ENNReal.toReal_strict_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top ξ B, ENNReal.ofReal_ne_top⟩) hmass
  rwa [ENNReal.toReal_add (measure_ne_top ξ B) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hδ.le] at h

omit [T2Space S] in
private theorem measureReal_le_integral_cutoff (ξ : Measure S) [IsFiniteMeasure ξ]
    {K : Set S} (hK : MeasurableSet K) (w : C(S, ℝ)) (hwK : EqOn w 1 K)
    (hw : ∀ x, 0 ≤ w x) : ξ.real K ≤ ∫ x, w x ∂ξ := by
  rw [← integral_indicator_one hK]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator hK)
    (w.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace w)) ?_
  intro x
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx, hwK hx]
  · rw [indicator_of_notMem hx]
    exact hw x

omit [T2Space S] in
private theorem integral_cutoff_le_measureReal (ξ : Measure S) [IsFiniteMeasure ξ]
    {V : Set S} (hV : MeasurableSet V) (w : C(S, ℝ)) (hwV : tsupport w ⊆ V)
    (hw : ∀ x, w x ≤ 1) : (∫ x, w x ∂ξ) ≤ ξ.real V := by
  rw [← integral_indicator_one hV]
  refine integral_mono
    (w.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace w))
    ((integrable_const (1 : ℝ)).indicator hV) ?_
  intro x
  by_cases hx : x ∈ V
  · rw [indicator_of_mem hx]
    exact hw x
  · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hwV h))]

private theorem measureReal_sub_le_of_continuous_tests
    (μ νpos νneg : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure νpos]
    [IsFiniteMeasure νneg] [μ.Regular] [νpos.Regular] [νneg.Regular]
    {U B : Set S} (hU : IsOpen U) (hB : MeasurableSet B) (hBU : B ⊆ U) {C : ℝ}
    (htest : ∀ w : C(S, ℝ), (∀ x, 0 ≤ w x) → (∀ x ∉ U, w x = 0) →
      (∫ x, w x ∂νpos) - (∫ x, w x ∂νneg) ≤ C * ∫ x, w x ∂μ) :
    νpos.real B - νneg.real B ≤ C * μ.real B := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hden : 0 < 2 + |C| := by linarith only [abs_nonneg C]
  let δ := ε / (2 + |C|)
  have hδ : 0 < δ := div_pos hε hden
  have herror : δ * (2 + |C|) = ε := div_mul_cancel₀ ε hden.ne'
  obtain ⟨Kp, hKpB, hKp, hp⟩ := exists_compact_measureReal_approx νpos hB hδ
  obtain ⟨Km, hKmB, hKm, hm⟩ := exists_compact_measureReal_approx μ hB hδ
  obtain ⟨Vn, hBVn, hVn, hn⟩ := exists_open_measureReal_approx νneg B hδ
  obtain ⟨Vm, hBVm, hVm, hμ⟩ := exists_open_measureReal_approx μ B hδ
  obtain ⟨w, hwK, _, hwV, hw⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen (hKp.union hKm)
      ((hVn.inter hVm).inter hU)
      (subset_inter (subset_inter ((union_subset hKpB hKmB).trans hBVn)
        ((union_subset hKpB hKmB).trans hBVm)) ((union_subset hKpB hKmB).trans hBU))
  have hw0 (x : S) : 0 ≤ w x := (hw x).1
  have hw1 (x : S) : w x ≤ 1 := (hw x).2
  have hp' := measureReal_le_integral_cutoff νpos hKp.measurableSet w
    (hwK.mono subset_union_left) hw0
  have hn' := integral_cutoff_le_measureReal νneg hVn.measurableSet w
    (hwV.trans (inter_subset_left.trans inter_subset_left)) hw1
  have hbound := htest w hw0 fun x hx ↦
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hwV h).2)
  have hmul : C * (∫ x, w x ∂μ) ≤ C * μ.real B + |C| * δ := by
    rcases le_or_gt 0 C with hC | hC
    · have hu := integral_cutoff_le_measureReal μ hVm.measurableSet w
        (hwV.trans (inter_subset_left.trans inter_subset_right)) hw1
      rw [abs_of_nonneg hC, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hu.trans hμ.le) hC
    · have hl := measureReal_le_integral_cutoff μ hKm.measurableSet w
        (hwK.mono subset_union_right) hw0
      have hlow : μ.real B - δ ≤ ∫ x, w x ∂μ := by linarith only [hm, hl]
      rw [abs_of_neg hC, neg_mul, ← sub_eq_add_neg, ← mul_sub]
      exact mul_le_mul_of_nonpos_left hlow hC.le
  linarith only [hp, hp', hn, hn', hbound, hmul, mul_add δ 2 |C|, mul_comm δ |C|, herror]

/-- Continuous nonnegative tests vanishing outside an open set control the signed
difference on every measurable subset of that open set. -/
theorem abs_measureReal_sub_le_of_continuous_tests
    (μ νpos νneg : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure νpos]
    [IsFiniteMeasure νneg] [μ.Regular] [νpos.Regular] [νneg.Regular]
    {U : Set S} (hU : IsOpen U) {C : ℝ}
    (htest : ∀ w : C(S, ℝ), (∀ x, 0 ≤ w x) → (∀ x ∉ U, w x = 0) →
      |(∫ x, w x ∂νpos) - (∫ x, w x ∂νneg)| ≤ C * ∫ x, w x ∂μ)
    (B : Set S) (hB : MeasurableSet B) (hBU : B ⊆ U) :
    |νpos.real B - νneg.real B| ≤ C * μ.real B := by
  apply abs_le.mpr
  constructor
  · have h := measureReal_sub_le_of_continuous_tests μ νneg νpos hU hB hBU (C := C)
      (fun w hw hwU ↦ by
        apply (le_abs_self _).trans
        rw [abs_sub_comm (∫ x, w x ∂νneg) (∫ x, w x ∂νpos)]
        exact htest w hw hwU)
    linarith only [h]
  · exact measureReal_sub_le_of_continuous_tests μ νpos νneg hU hB hBU
      (fun w hw hwU ↦ (le_abs_self _).trans (htest w hw hwU))

/-- The current bound for continuous tests vanishing below `1 / 16` transfers to
measurable sets in the closed band `1 / 8 ≤ k`, including its lower endpoint. -/
theorem abs_measureReal_sub_le_on_current_band
    (μ νpos νneg : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure νpos]
    [IsFiniteMeasure νneg] [μ.Regular] [νpos.Regular] [νneg.Regular]
    (k : C(S, ℝ)) {C : ℝ}
    (htest : ∀ w : C(S, ℝ), (∀ x, 0 ≤ w x) → (∀ x, k x < 1 / 16 → w x = 0) →
      |(∫ x, w x ∂νpos) - (∫ x, w x ∂νneg)| ≤ C * ∫ x, w x ∂μ)
    (B : Set S) (hB : MeasurableSet B) (hBand : B ⊆ {x | 1 / 8 ≤ k x}) :
    |νpos.real B - νneg.real B| ≤ C * μ.real B := by
  refine abs_measureReal_sub_le_of_continuous_tests μ νpos νneg
    (U := {x | 1 / 16 < k x}) (isOpen_lt continuous_const k.continuous)
    (fun w hw hwU ↦ htest w hw fun x hx ↦ hwU x (not_lt.mpr hx.le)) B hB ?_
  intro x hx
  exact (by norm_num : (1 / 16 : ℝ) < 1 / 8).trans_le (hBand hx)

/-- On the closed band, one everywhere bounded measurable control represents the
signed current on every test integrable against the three restricted measures. -/
theorem exists_bounded_current_density_on_current_band
    (μ νpos νneg : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure νpos]
    [IsFiniteMeasure νneg] [μ.Regular] [νpos.Regular] [νneg.Regular]
    (k : C(S, ℝ)) {C : ℝ} (hC : 0 ≤ C)
    (htest : ∀ w : C(S, ℝ), (∀ x, 0 ≤ w x) → (∀ x, k x < 1 / 16 → w x = 0) →
      |(∫ x, w x ∂νpos) - (∫ x, w x ∂νneg)| ≤ C * ∫ x, w x ∂μ) :
    ∃ v : S → ℝ, Measurable v ∧ (∀ x, |v x| ≤ C) ∧
      ∀ f : S → ℝ, Integrable f (μ.restrict {x | 1 / 8 ≤ k x}) →
        Integrable f (νpos.restrict {x | 1 / 8 ≤ k x}) →
        Integrable f (νneg.restrict {x | 1 / 8 ≤ k x}) →
        (∫ x in {x | 1 / 8 ≤ k x}, f x ∂νpos) -
          (∫ x in {x | 1 / 8 ≤ k x}, f x ∂νneg) =
          ∫ x in {x | 1 / 8 ≤ k x}, v x * f x ∂μ := by
  let A : Set S := {x | 1 / 8 ≤ k x}
  have hA : MeasurableSet A := (isClosed_le continuous_const k.continuous).measurableSet
  refine exists_bounded_current_density (μ.restrict A) (νpos.restrict A) (νneg.restrict A)
    hC (fun B hB ↦ ?_)
  simp only [measureReal_restrict_apply hB]
  exact abs_measureReal_sub_le_on_current_band μ νpos νneg k htest (B ∩ A)
    (hB.inter hA) inter_subset_right

end NLW
