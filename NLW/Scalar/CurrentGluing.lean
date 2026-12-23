module

public import NLW.Scalar.BoundedCurrent

import Mathlib.MeasureTheory.Measure.Continuity

/-! # Bounded current on an increasing exhaustion

Continuity from below transfers the setwise current estimate to the whole
exhausted region. A single application of the bounded density theorem then gives
the control, including on the closed lower edge of the frequency bands.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {α : Type*} [MeasurableSpace α]
variable (μ νpos νneg : Measure α)
variable [IsFiniteMeasure μ] [IsFiniteMeasure νpos] [IsFiniteMeasure νneg]

/-- A uniform setwise bound for the signed current on increasing measurable sets
holds on every measurable subset of their union. -/
theorem abs_measureReal_sub_le_on_iUnion
    {S : ℕ → Set α} (hS : ∀ n, MeasurableSet (S n)) (hmono : Monotone S) {C : ℝ}
    (hdom : ∀ n B, MeasurableSet B → B ⊆ S n →
      |νpos.real B - νneg.real B| ≤ C * μ.real B)
    (B : Set α) (hB : MeasurableSet B) (hBU : B ⊆ ⋃ n, S n) :
    |νpos.real B - νneg.real B| ≤ C * μ.real B := by
  have hUnion : (⋃ n, B ∩ S n) = B := by
    rw [← inter_iUnion, inter_eq_left.mpr hBU]
  have hMonoInter : Monotone (fun n ↦ B ∩ S n) :=
    fun _ _ hij ↦ inter_subset_inter_right B (hmono hij)
  have hLim (ξ : Measure α) [IsFiniteMeasure ξ] :
      Tendsto (fun n ↦ ξ.real (B ∩ S n)) atTop (𝓝 (ξ.real B)) := by
    have h := tendsto_measure_iUnion_atTop (μ := ξ) hMonoInter
    rw [hUnion] at h
    exact (ENNReal.tendsto_toReal (measure_ne_top ξ B)).comp h
  exact le_of_tendsto_of_tendsto' ((hLim νpos).sub (hLim νneg)).abs
    (tendsto_const_nhds.mul (hLim μ)) fun n ↦
      hdom n (B ∩ S n) (hB.inter (hS n)) inter_subset_right

/-- Uniform domination on an increasing measurable exhaustion gives a single
measurable density on the union for every test integrable against the three
restricted measures. The density is bounded everywhere and zero off the union. -/
theorem exists_bounded_current_density_on_iUnion
    {S : ℕ → Set α} (hS : ∀ n, MeasurableSet (S n)) (hmono : Monotone S) {C : ℝ}
    (hC : 0 ≤ C)
    (hdom : ∀ n B, MeasurableSet B → B ⊆ S n →
      |νpos.real B - νneg.real B| ≤ C * μ.real B) :
    let A := ⋃ n, S n
    ∃ v : α → ℝ, Measurable v ∧ (∀ x, |v x| ≤ C) ∧ (∀ x ∉ A, v x = 0) ∧
      ∀ f : α → ℝ, Integrable f (μ.restrict A) →
        Integrable f (νpos.restrict A) → Integrable f (νneg.restrict A) →
        (∫ x in A, f x ∂νpos) - (∫ x in A, f x ∂νneg) = ∫ x in A, v x * f x ∂μ := by
  let A := ⋃ n, S n
  have hA : MeasurableSet A := MeasurableSet.iUnion hS
  have hRestricted (B : Set α) (hB : MeasurableSet B) :
      |(νpos.restrict A).real B - (νneg.restrict A).real B| ≤ C * (μ.restrict A).real B := by
    simp only [measureReal_restrict_apply hB]
    exact abs_measureReal_sub_le_on_iUnion μ νpos νneg hS hmono hdom
      (B ∩ A) (hB.inter hA) inter_subset_right
  obtain ⟨v, hv, hBound, hIntegral⟩ :=
    exists_bounded_current_density (μ.restrict A) (νpos.restrict A) (νneg.restrict A)
      hC hRestricted
  refine ⟨A.indicator v, hv.indicator hA, ?_, fun x hx ↦ indicator_of_notMem hx _, ?_⟩
  · intro x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      exact hBound x
    · rw [indicator_of_notMem hx, abs_zero]
      exact hC
  · intro f hfμ hfpos hfneg
    refine (hIntegral f hfμ hfpos hfneg).trans (integral_congr_ae ?_)
    filter_upwards [ae_restrict_mem (μ := μ) hA] with x hx
    rw [indicator_of_mem hx]

/-- For a real-valued frequency, the same control represents the current on the entire region above
the closed lower cutoff. In Lemma 8.10 the cutoff is `k_- = 1 / 8`. Measurability of the frequency
suffices for this conclusion. -/
theorem exists_bounded_current_density_on_frequency_ge
    (k : α → ℝ) (hk : Measurable k) (a : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ (n : ℕ) B, MeasurableSet B → B ⊆ {x | a ≤ k x ∧ k x ≤ (n : ℝ)} →
      |νpos.real B - νneg.real B| ≤ C * μ.real B) :
    let A := {x | a ≤ k x}
    ∃ v : α → ℝ, Measurable v ∧ (∀ x, |v x| ≤ C) ∧ (∀ x ∉ A, v x = 0) ∧
      ∀ f : α → ℝ, Integrable f (μ.restrict A) →
        Integrable f (νpos.restrict A) → Integrable f (νneg.restrict A) →
        (∫ x in A, f x ∂νpos) - (∫ x in A, f x ∂νneg) = ∫ x in A, v x * f x ∂μ := by
  let S (n : ℕ) := {x | a ≤ k x ∧ k x ≤ (n : ℝ)}
  have hS (n : ℕ) : MeasurableSet (S n) :=
    (measurableSet_le measurable_const hk).inter (measurableSet_le hk measurable_const)
  have hmono : Monotone S :=
    fun _ _ hij _ hx ↦ ⟨hx.1, hx.2.trans (Nat.cast_le.mpr hij)⟩
  have hUnion : (⋃ n, S n) = {x | a ≤ k x} := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact hn.1
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_ge (k x)
      exact mem_iUnion.mpr ⟨n, hx, hn⟩
  have h := exists_bounded_current_density_on_iUnion μ νpos νneg hS hmono hC hdom
  dsimp only at h ⊢
  rwa [hUnion] at h

/-- Closed bands with natural-number upper endpoints exhaust exactly the finite
part of an extended nonnegative frequency above the lower cutoff. -/
theorem iUnion_ennreal_frequency_bands {β : Type*} (k : β → ℝ≥0∞) (a : ℝ≥0∞) :
    (⋃ n : ℕ, {x | a ≤ k x ∧ k x ≤ (n : ℝ≥0∞)}) = {x | a ≤ k x ∧ k x < ∞} := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact ⟨hn.1, hn.2.trans_lt (by simp)⟩
  · rintro ⟨ha, hfin⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (k x).toNNReal
    refine mem_iUnion.mpr ⟨n, ha, ?_⟩
    calc
      k x = ((k x).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin.ne).symm
      _ ≤ (n : ℝ≥0∞) := by
        rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe]
        exact hn

/-- On the compactified frequency space, the current has a single bounded
measurable control on the finite region above the closed cutoff. All three
measures are restricted to this region, and the control vanishes at infinity. -/
theorem exists_bounded_current_density_on_finite_frequency
    (k : α → ℝ≥0∞) (hk : Measurable k) (a : ℝ≥0∞) {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ (n : ℕ) B, MeasurableSet B → B ⊆ {x | a ≤ k x ∧ k x ≤ (n : ℝ≥0∞)} →
      |νpos.real B - νneg.real B| ≤ C * μ.real B) :
    let A := {x | a ≤ k x ∧ k x < ∞}
    ∃ v : α → ℝ, Measurable v ∧ (∀ x, |v x| ≤ C) ∧ (∀ x ∉ A, v x = 0) ∧
      ∀ f : α → ℝ, Integrable f (μ.restrict A) →
        Integrable f (νpos.restrict A) → Integrable f (νneg.restrict A) →
        (∫ x in A, f x ∂νpos) - (∫ x in A, f x ∂νneg) = ∫ x in A, v x * f x ∂μ := by
  let S (n : ℕ) := {x | a ≤ k x ∧ k x ≤ (n : ℝ≥0∞)}
  have hS (n : ℕ) : MeasurableSet (S n) :=
    (measurableSet_le measurable_const hk).inter (measurableSet_le hk measurable_const)
  have hmono : Monotone S :=
    fun _ _ hij _ hx ↦ ⟨hx.1, hx.2.trans (Nat.cast_le.mpr hij)⟩
  have h := exists_bounded_current_density_on_iUnion μ νpos νneg hS hmono hC hdom
  dsimp only at h ⊢
  rwa [iUnion_ennreal_frequency_bands k a] at h

end NLW
