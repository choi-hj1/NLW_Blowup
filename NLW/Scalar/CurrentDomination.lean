module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.NormNum

/-! # Current domination from smooth tests

Smooth cutoffs between compact sets and open neighborhoods transfer integral
inequalities to measurable sets. The resulting bounds apply at the full
threshold level as well as above it.
-/

public section

open Set Function MeasureTheory
open scoped ContDiff NNReal

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {U : Set E}

/-- A compact subset of an open set has a smooth cutoff valued in `[0, 1]`,
equal to one on the compact set and with compact support inside the open set. -/
theorem exists_contDiff_cutoff_of_isCompact_subset {K : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      (∀ x, f x ∈ Icc 0 1) ∧ EqOn f 1 K := by
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨f, hf, hf_range, hf_support, hf_one⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV hK.isClosed hKV
  have hf_tsupport : tsupport f = closure V := by rw [tsupport, hf_support]
  have hf_compact : HasCompactSupport f := by
    rw [hasCompactSupport_def, ← tsupport, hf_tsupport]
    exact hVc
  exact ⟨f, hf, hf_compact, hf_tsupport ▸ hVU,
    fun x ↦ hf_range (mem_range_self x), fun x hx ↦ (hf_one x).mp hx⟩

variable [MeasurableSpace E] [BorelSpace E]
variable {μ ν₁ ν₂ : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
variable {C : ℝ}

/-- Comparison against nonnegative smooth tests supported in an open set
implies comparison of the two finite Borel measures on its measurable subsets. -/
theorem measure_le_of_integral_le_contDiff {α β : Measure E}
    [IsFiniteMeasure α] [IsFiniteMeasure β] (hU : IsOpen U)
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      (∀ x, 0 ≤ f x) → (∫ x, f x ∂α) ≤ ∫ x, f x ∂β)
    {A : Set E} (hA : MeasurableSet A) (hAU : A ⊆ U) : α A ≤ β A := by
  by_contra! hlt
  obtain ⟨K, hKA, hK, hβK⟩ := hA.exists_lt_isCompact_of_ne_top (measure_ne_top α A) hlt
  have hβK' : β K < α K := (measure_mono hKA : β K ≤ β A).trans_lt hβK
  obtain ⟨V, hKV, hV, hVα⟩ := K.exists_isOpen_lt_of_lt (α K) hβK'
  obtain ⟨f, hf, hf_compact, hf_support, hf_range, hf_one⟩ :=
    exists_contDiff_cutoff_of_isCompact_subset hK (hV.inter hU)
      (subset_inter hKV (hKA.trans hAU))
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦ (hf_range x).1
  have hf_outside : ∀ x ∉ V, f x ≤ 0 := by
    intro x hx
    apply le_of_eq
    by_contra hne
    exact hx (hf_support (subset_closure (show x ∈ support f from hne))).1
  have hleft : α K ≤ ENNReal.ofReal (∫ x, f x ∂α) :=
    (hf.continuous.integrable_of_hasCompactSupport hf_compact).measure_le_integral
      (Filter.Eventually.of_forall hf_nonneg) (fun x hx ↦ le_of_eq (hf_one hx).symm)
  have hright : ENNReal.ofReal (∫ x, f x ∂β) ≤ β V :=
    integral_le_measure (fun x _ ↦ (hf_range x).2) hf_outside
  exact (not_le_of_gt hVα)
    (hleft.trans ((ENNReal.ofReal_le_ofReal (h f hf hf_compact
      (hf_support.trans inter_subset_right) hf_nonneg)).trans hright))

private theorem measureReal_sub_le_of_integral_sub_le_contDiff (hU : IsOpen U) (hC : 0 ≤ C)
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      (∀ x, 0 ≤ f x) → (∫ x, f x ∂ν₁) - (∫ x, f x ∂ν₂) ≤ C * (∫ x, f x ∂μ))
    {A : Set E} (hA : MeasurableSet A) (hAU : A ⊆ U) :
    ν₁.real A - ν₂.real A ≤ C * μ.real A := by
  let c : ℝ≥0 := ⟨C, hC⟩
  have hmeasure : ν₁ A ≤ (ν₂ + c • μ) A := by
    apply measure_le_of_integral_le_contDiff hU _ hA hAU
    intro f hf hcompact hsupp hnonneg
    rw [integral_add_measure (hf.continuous.integrable_of_hasCompactSupport hcompact)
      (hf.continuous.integrable_of_hasCompactSupport hcompact), integral_smul_nnreal_measure]
    exact sub_le_iff_le_add'.mp (h f hf hcompact hsupp hnonneg)
  have hreal : ν₁.real A ≤ (ν₂ + c • μ).real A :=
    ENNReal.toReal_mono (measure_ne_top _ _) hmeasure
  rw [measureReal_add_apply, measureReal_nnreal_smul_apply] at hreal
  exact sub_le_iff_le_add'.mpr hreal

/-- An absolute current bound on nonnegative smooth tests extends to every
measurable subset of the open test region. -/
theorem abs_measureReal_sub_le_of_abs_integral_sub_le_contDiff
    (hU : IsOpen U) (hC : 0 ≤ C)
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      (∀ x, 0 ≤ f x) → |(∫ x, f x ∂ν₁) - (∫ x, f x ∂ν₂)| ≤ C * (∫ x, f x ∂μ))
    {A : Set E} (hA : MeasurableSet A) (hAU : A ⊆ U) :
    |ν₁.real A - ν₂.real A| ≤ C * μ.real A := by
  have hforward : ν₁.real A - ν₂.real A ≤ C * μ.real A :=
    measureReal_sub_le_of_integral_sub_le_contDiff hU hC
      (fun f hf hc hs hn ↦ (le_abs_self _).trans (h f hf hc hs hn)) hA hAU
  have hreverse : ν₂.real A - ν₁.real A ≤ C * μ.real A :=
    measureReal_sub_le_of_integral_sub_le_contDiff hU hC
      (fun f hf hc hs hn ↦
        (le_abs_self _).trans (by rw [abs_sub_comm]; exact h f hf hc hs hn)) hA hAU
  exact abs_le.mpr ⟨by simpa only [neg_sub] using neg_le_neg hreverse, hforward⟩

/-- The current is dominated in total variation, expressed by the bound on
the sum of absolute current values over every finite measurable partition. -/
theorem sum_abs_measureReal_sub_le_of_abs_integral_sub_le_contDiff
    (hU : IsOpen U) (hC : 0 ≤ C)
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      (∀ x, 0 ≤ f x) → |(∫ x, f x ∂ν₁) - (∫ x, f x ∂ν₂)| ≤ C * (∫ x, f x ∂μ))
    {ι : Type*} (s : Finset ι) {A : ι → Set E} (hm : ∀ i ∈ s, MeasurableSet (A i))
    (hd : Set.PairwiseDisjoint (↑s) A) (hAU : ⋃ i ∈ s, A i ⊆ U) :
    (∑ i ∈ s, |ν₁.real (A i) - ν₂.real (A i)|) ≤ C * μ.real (⋃ i ∈ s, A i) := by
  rw [measureReal_biUnion_finset hd hm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi ↦
    abs_measureReal_sub_le_of_abs_integral_sub_le_contDiff hU hC h (hm i hi)
      ((subset_iUnion₂ i hi).trans hAU)

/-- Smooth-test domination above `1/16) holds on every measurable subset of
the closed threshold region `k ≥ 1/8`, in particular on the level `k = 1/8`. -/
theorem current_domination_at_and_above_threshold {k : E → ℝ} (hk : Continuous k)
    (hC : 0 ≤ C)
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ {x | (1 : ℝ) / 16 < k x} →
      (∀ x, 0 ≤ f x) → |(∫ x, f x ∂ν₁) - (∫ x, f x ∂ν₂)| ≤ C * (∫ x, f x ∂μ)) :
    (∀ A : Set E, MeasurableSet A → A ⊆ {x | (1 : ℝ) / 8 ≤ k x} →
      |ν₁.real A - ν₂.real A| ≤ C * μ.real A) ∧
    |ν₁.real {x | k x = (1 : ℝ) / 8} - ν₂.real {x | k x = (1 : ℝ) / 8}| ≤
      C * μ.real {x | k x = (1 : ℝ) / 8} := by
  have hclosed : ∀ A : Set E, MeasurableSet A → A ⊆ {x | (1 : ℝ) / 8 ≤ k x} →
      |ν₁.real A - ν₂.real A| ≤ C * μ.real A := by
    intro A hA hAk
    refine abs_measureReal_sub_le_of_abs_integral_sub_le_contDiff
      (isOpen_lt continuous_const hk) hC h hA ?_
    intro x hx
    exact lt_of_lt_of_le (by norm_num : (1 : ℝ) / 16 < 1 / 8) (hAk hx)
  exact ⟨hclosed, hclosed _ (isClosed_eq hk continuous_const).measurableSet
    (fun _ hx ↦ le_of_eq hx.symm)⟩

end NLW
