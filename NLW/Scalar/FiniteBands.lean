module

public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Find

/-! # Exhaustion by finite magnitude bands

The first threshold that bounds a magnitude locates it in the initial region
or in a consecutive closed band. Nullity on these regions implies nullity at
every finite magnitude, with the infinite endpoint retained separately.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NLW

/-- The first threshold at or above `a` places `a` in the initial region or in a
consecutive closed band. The thresholds may be nonmonotone. -/
theorem le_initial_or_mem_consecutive_band {α : Type*} [LinearOrder α] {a : α}
    {n : ℕ → α} (hex : ∃ i, a ≤ n i) :
    a ≤ n 0 ∨ ∃ j, a ∈ Icc (n j) (n (j + 1)) := by
  classical
  have hfirst := Nat.find_spec hex
  cases h : Nat.find hex with
  | zero => exact Or.inl (h ▸ hfirst)
  | succ j =>
    have hj : j < Nat.find hex := h.symm ▸ Nat.lt_succ_self j
    exact Or.inr ⟨j, (lt_of_not_ge (Nat.find_min hex hj)).le, h ▸ hfirst⟩

private theorem restrict_eq_zero_of_consecutive_bands {X α : Type*} [MeasurableSpace X]
    [LinearOrder α] {μ : Measure X} {k : X → α} {n : ℕ → α} {s : Set X}
    (hex : ∀ x ∈ s, ∃ i, k x ≤ n i)
    (hzero : μ.restrict {x | k x ≤ n 0} = 0)
    (hband : ∀ j, μ.restrict {x | k x ∈ Icc (n j) (n (j + 1))} = 0) :
    μ.restrict s = 0 := by
  apply Measure.restrict_eq_zero.mpr
  have hcover : s ⊆ {x | k x ≤ n 0} ∪ ⋃ j, {x | k x ∈ Icc (n j) (n (j + 1))} := by
    intro x hx
    rcases le_initial_or_mem_consecutive_band (hex x hx) with h | ⟨j, hj⟩
    · exact Or.inl h
    · exact Or.inr (mem_iUnion.mpr ⟨j, hj⟩)
  exact measure_mono_null hcover (measure_union_null (Measure.restrict_eq_zero.mp hzero)
    (measure_iUnion_null fun j ↦ Measure.restrict_eq_zero.mp (hband j)))

/-- Null restrictions on the initial region and consecutive bands force a measure
with real-valued magnitude to vanish. Real magnitudes may have either sign. -/
theorem measure_eq_zero_of_null_real_bands {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {k : X → ℝ} {n : ℕ → ℝ} (hn : Tendsto n atTop atTop)
    (hzero : μ.restrict {x | k x ≤ n 0} = 0)
    (hband : ∀ j, μ.restrict {x | k x ∈ Icc (n j) (n (j + 1))} = 0) : μ = 0 := by
  simpa only [Measure.restrict_univ] using
    restrict_eq_zero_of_consecutive_bands (s := univ)
      (fun x _ ↦ ((tendsto_atTop.mp hn) (k x)).exists) hzero hband

/-- For an extended nonnegative magnitude the null bands exhaust the finite part.
Real thresholds are embedded using `ENNReal.ofReal`. -/
theorem restrict_lt_top_eq_zero_of_null_ennreal_bands {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {k : X → ℝ≥0∞} {n : ℕ → ℝ} (hn : Tendsto n atTop atTop)
    (hzero : μ.restrict {x | k x ≤ ENNReal.ofReal (n 0)} = 0)
    (hband : ∀ j, μ.restrict
      {x | k x ∈ Icc (ENNReal.ofReal (n j)) (ENNReal.ofReal (n (j + 1)))} = 0) :
    μ.restrict {x | k x < ∞} = 0 := by
  refine restrict_eq_zero_of_consecutive_bands (n := fun i ↦ ENNReal.ofReal (n i))
    (fun x hx ↦ ?_) hzero hband
  have hfinite : k x < ∞ := hx
  obtain ⟨i, hi⟩ := ((tendsto_atTop.mp hn) (k x).toReal).exists
  exact ⟨i, (ENNReal.ofReal_toReal hfinite.ne).symm.le.trans (ENNReal.ofReal_le_ofReal hi)⟩

/-- Once the finite part vanishes, the entire extended-magnitude measure is its
restriction to the infinite endpoint. -/
theorem restrict_top_eq_self_of_restrict_lt_top_eq_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {k : X → ℝ≥0∞} (h : μ.restrict {x | k x < ∞} = 0) :
    μ.restrict {x | k x = ∞} = μ := by
  apply Measure.restrict_eq_self_of_ae_mem
  exact ae_iff.mpr (by simpa only [mem_ofPred_eq, ← lt_top_iff_ne_top] using
    Measure.restrict_eq_zero.mp h)

/-- For the compact coordinate, thresholds `n i / (1 + n i)` exhaust `r < 1`.
The inverse coordinate `r / (1 - r)` provides a finite bound to locate the band. -/
theorem restrict_lt_one_eq_zero_of_null_compact_bands {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {r : X → ℝ} {n : ℕ → ℝ} (hn : Tendsto n atTop atTop)
    (hnonneg : ∀ i, 0 ≤ n i)
    (hzero : μ.restrict {x | r x ≤ n 0 / (1 + n 0)} = 0)
    (hband : ∀ j, μ.restrict
      {x | r x ∈ Icc (n j / (1 + n j)) (n (j + 1) / (1 + n (j + 1)))} = 0) :
    μ.restrict {x | r x < 1} = 0 := by
  refine restrict_eq_zero_of_consecutive_bands (n := fun i ↦ n i / (1 + n i))
    (fun x hx ↦ ?_) hzero hband
  have hx' : r x < 1 := hx
  obtain ⟨i, hi⟩ := ((tendsto_atTop.mp hn) (r x / (1 - r x))).exists
  have hle := (div_le_iff₀ (sub_pos.mpr hx')).mp hi
  refine ⟨i, (le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (hnonneg i))).mpr ?_⟩
  rw [mul_add, mul_one, mul_comm (r x) (n i), ← le_sub_iff_add_le]
  simpa only [mul_sub, mul_one] using hle

/-- For a compact magnitude bounded above by one, vanishing below one leaves
exactly the restriction to `r = 1`. -/
theorem restrict_one_eq_self_of_restrict_lt_one_eq_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {r : X → ℝ} (hr : ∀ x, r x ≤ 1)
    (h : μ.restrict {x | r x < 1} = 0) : μ.restrict {x | r x = 1} = μ := by
  apply Measure.restrict_eq_self_of_ae_mem
  apply ae_iff.mpr
  exact measure_mono_null (fun x hx ↦ lt_of_le_of_ne (hr x) hx) (Measure.restrict_eq_zero.mp h)

/-- Dividing a closed band by its positive lower threshold gives exactly the
band with lower endpoint one and upper endpoint equal to the threshold ratio. -/
theorem div_mem_Icc_one_iff {a b k : ℝ} (ha : 0 < a) :
    k / a ∈ Icc 1 (b / a) ↔ k ∈ Icc a b := by
  rw [mem_Icc, mem_Icc, one_le_div ha, div_le_div_iff_of_pos_right ha]

/-- A common upper bound on consecutive threshold ratios places each rescaled
band inside `[1, M]`. -/
theorem div_mem_Icc_one_of_mem_consecutive_band {n : ℕ → ℝ} {j : ℕ} {k M : ℝ}
    (hn : 0 < n j) (hM : n (j + 1) / n j ≤ M) (hk : k ∈ Icc (n j) (n (j + 1))) :
    k / n j ∈ Icc 1 M := by
  obtain ⟨hlower, hupper⟩ := (div_mem_Icc_one_iff hn).mpr hk
  exact ⟨hlower, hupper.trans hM⟩

end NLW
