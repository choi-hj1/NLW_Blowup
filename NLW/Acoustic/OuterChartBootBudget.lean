module

public import NLW.Acoustic.OuterChartBootSource

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The budget of the outgoing sources

Proposition 4.6, Steps 4 and 5 of the proof. For one time and one center the budget lists what the
sources of (4.29) with `m` radial and `l` spatial derivatives may contain: fields with the same
radial and a smaller spatial count, fields with a smaller radial count and a factor `ε`, the
velocity with `m + 1` radial and a smaller spatial count multiplied by the size `Ξ` of the
undifferentiated velocity, and small quadratic terms.
-/

public section

namespace NLW

open Set Multiset

/-- The bounds (4.26) for the velocity by radial count. -/
@[expose] noncomputable def chartBound (ε μ t : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then ε ^ 2 * μ else ε ^ 3 * μ / √t

/-- The size of the known source. -/
@[expose] noncomputable def chartKnownSize (ε : ℝ) (m : ℕ) : ℝ := if m = 0 then ε ^ 2 else ε ^ 3

namespace ChartSystem

/-- The words with the same radial and a smaller spatial count. -/
@[expose] def lowerWords (j m l : ℕ) : Finset (Multiset ChartMixed) :=
  (chartWords j).filter fun s ↦ chartRadial s = m ∧ chartSpatial s < l

/-- The words with a smaller radial count. -/
@[expose] def innerWords (j m : ℕ) : Finset (Multiset ChartMixed) :=
  (chartWords j).filter fun s ↦ chartRadial s < m

/-- The words with a positive radial count at most `m`. -/
@[expose] def radialWords (j m : ℕ) : Finset (Multiset ChartMixed) :=
  (chartWords j).filter fun s ↦ 1 ≤ chartRadial s ∧ chartRadial s ≤ m

/-- The norms of both unknowns for one word. -/
@[expose] noncomputable def bothSize (S : ChartSystem) (o : ℝ × ℝ) (ρ t : ℝ) (y : ℝ × ℝ)
    (s : Multiset ChartMixed) : ℝ :=
  chartSize o ρ t S.w y s + ∑ v, chartSize o ρ t (S.p v) y s

/-- The budget of the sources at one time and one center. -/
@[expose] noncomputable def budget (S : ChartSystem) (ε Ξ μ : ℝ) (o : ℝ × ℝ) (ρ t : ℝ)
    (j m l : ℕ) (y : ℝ × ℝ) : ℝ :=
  chartKnownSize ε m + ∑ s ∈ lowerWords j m l, S.bothSize o ρ t y s +
    ε * ∑ s ∈ innerWords j m, S.bothSize o ρ t y s +
    Ξ * ∑ s ∈ lowerWords j (m + 1) l, chartSize o ρ t S.w y s +
    ε * ∑ s ∈ radialWords j m, chartSize o ρ t S.w y s + μ ^ 2 * ε ^ 4 / t

variable {S : ChartSystem} {ε Ξ μ ρ t : ℝ} {o y : ℝ × ℝ} {j m l : ℕ} {s : Multiset ChartMixed}

theorem bothSize_nonneg (S : ChartSystem) (o : ℝ × ℝ) (ρ t : ℝ) (y : ℝ × ℝ)
    (s : Multiset ChartMixed) : 0 ≤ S.bothSize o ρ t y s :=
  add_nonneg (chartSize_nonneg _ _ _ _ _ _) (Finset.sum_nonneg fun _ _ ↦ chartSize_nonneg _ _ _ _ _ _)

theorem size_w_le_both : chartSize o ρ t S.w y s ≤ S.bothSize o ρ t y s :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ chartSize_nonneg _ _ _ _ _ _)

theorem size_p_le_both (v : Fin 2) : chartSize o ρ t (S.p v) y s ≤ S.bothSize o ρ t y s :=
  (Finset.single_le_sum (f := fun v ↦ chartSize o ρ t (S.p v) y s)
    (fun _ _ ↦ chartSize_nonneg _ _ _ _ _ _) (Finset.mem_univ v)).trans
      (le_add_of_nonneg_left (chartSize_nonneg _ _ _ _ _ _))

section Members

variable (hε : 0 ≤ ε) (hΞ : 0 ≤ Ξ) (ht : 0 ≤ t)
include hε hΞ ht

private theorem parts_nonneg (S : ChartSystem) (o : ℝ × ℝ) (ρ μ : ℝ) (j m l : ℕ) (y : ℝ × ℝ) :
    0 ≤ chartKnownSize ε m ∧ 0 ≤ ∑ s ∈ lowerWords j m l, S.bothSize o ρ t y s ∧
      0 ≤ ε * ∑ s ∈ innerWords j m, S.bothSize o ρ t y s ∧
      0 ≤ Ξ * ∑ s ∈ lowerWords j (m + 1) l, chartSize o ρ t S.w y s ∧
      0 ≤ ε * ∑ s ∈ radialWords j m, chartSize o ρ t S.w y s ∧ 0 ≤ μ ^ 2 * ε ^ 4 / t := by
  refine ⟨?_, Finset.sum_nonneg fun _ _ ↦ bothSize_nonneg _ _ _ _ _ _,
    mul_nonneg hε (Finset.sum_nonneg fun _ _ ↦ bothSize_nonneg _ _ _ _ _ _),
    mul_nonneg hΞ (Finset.sum_nonneg fun _ _ ↦ chartSize_nonneg _ _ _ _ _ _),
    mul_nonneg hε (Finset.sum_nonneg fun _ _ ↦ chartSize_nonneg _ _ _ _ _ _), by positivity⟩
  unfold chartKnownSize
  split_ifs <;> positivity

theorem budget_nonneg (S : ChartSystem) (o : ℝ × ℝ) (ρ μ : ℝ) (j m l : ℕ) (y : ℝ × ℝ) :
    0 ≤ S.budget ε Ξ μ o ρ t j m l y := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := parts_nonneg hε hΞ ht S o ρ μ j m l y
  unfold budget
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆]

theorem known_le_budget : chartKnownSize ε m ≤ S.budget ε Ξ μ o ρ t j m l y := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := parts_nonneg hε hΞ ht S o ρ μ j m l y
  unfold budget
  linarith only [h₂, h₃, h₄, h₅, h₆]

theorem quadratic_le_budget : μ ^ 2 * ε ^ 4 / t ≤ S.budget ε Ξ μ o ρ t j m l y := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := parts_nonneg hε hΞ ht S o ρ μ j m l y
  unfold budget
  linarith only [h₁, h₂, h₃, h₄, h₅]

theorem lower_le_budget (hs : card s ≤ j) (h : chartRadial s = m ∧ chartSpatial s < l) :
    S.bothSize o ρ t y s ≤ S.budget ε Ξ μ o ρ t j m l y := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := parts_nonneg hε hΞ ht S o ρ μ j m l y
  have hm : s ∈ lowerWords j m l := Finset.mem_filter.mpr ⟨mem_chartWords.mpr hs, h⟩
  have := Finset.single_le_sum (f := S.bothSize o ρ t y) (fun _ _ ↦ bothSize_nonneg _ _ _ _ _ _) hm
  unfold budget
  linarith only [h₁, h₃, h₄, h₅, h₆, this]

theorem inner_le_budget (hs : card s ≤ j) (h : chartRadial s < m) :
    ε * S.bothSize o ρ t y s ≤ S.budget ε Ξ μ o ρ t j m l y := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := parts_nonneg hε hΞ ht S o ρ μ j m l y
  have hm : s ∈ innerWords j m := Finset.mem_filter.mpr ⟨mem_chartWords.mpr hs, h⟩
  have := mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := S.bothSize o ρ t y)
    (fun _ _ ↦ bothSize_nonneg _ _ _ _ _ _) hm) hε
  unfold budget
  linarith only [h₁, h₂, h₄, h₅, h₆, this]

theorem extreme_le_budget (hs : card s ≤ j) (h : chartRadial s = m + 1 ∧ chartSpatial s < l) :
    Ξ * chartSize o ρ t S.w y s ≤ S.budget ε Ξ μ o ρ t j m l y := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := parts_nonneg hε hΞ ht S o ρ μ j m l y
  have hm : s ∈ lowerWords j (m + 1) l := Finset.mem_filter.mpr ⟨mem_chartWords.mpr hs, h⟩
  have := mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := chartSize o ρ t S.w y)
    (fun _ _ ↦ chartSize_nonneg _ _ _ _ _ _) hm) hΞ
  unfold budget
  linarith only [h₁, h₂, h₃, h₅, h₆, this]

theorem radial_le_budget (hs : card s ≤ j) (h : 1 ≤ chartRadial s ∧ chartRadial s ≤ m) :
    ε * chartSize o ρ t S.w y s ≤ S.budget ε Ξ μ o ρ t j m l y := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := parts_nonneg hε hΞ ht S o ρ μ j m l y
  have hm : s ∈ radialWords j m := Finset.mem_filter.mpr ⟨mem_chartWords.mpr hs, h⟩
  have := mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := chartSize o ρ t S.w y)
    (fun _ _ ↦ chartSize_nonneg _ _ _ _ _ _) hm) hε
  unfold budget
  linarith only [h₁, h₂, h₃, h₄, h₆, this]

end Members

end ChartSystem

end NLW
