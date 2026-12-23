module

public import NLW.Scalar.ShiftWeight
public import NLW.Scalar.Thresholds
public import NLW.Statement
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! # Joint measurability of threshold schedules

The Fourier weights in Section 9.4 are measurable in time and frequency. A finite cutoff gives a sum
of measurable increments on measurable threshold sets. For schedules with finitely many levels at
each time, these cutoffs stabilize pointwise.
-/

public section

namespace NLW

/-- With fixed levels, evaluating the threshold weight at measurable inputs gives
a measurable function. The threshold test includes equality. -/
theorem measurable_thresholdWeight_of_measurable
    {X : Type*} [MeasurableSpace X] (levels : Finset ℕ) (K : ℕ → ℝ) (s : ℝ)
    {Δ : ℕ → X → ℝ} {F₀ H freq : X → ℝ}
    (hΔ : ∀ i ∈ levels, Measurable (Δ i)) (hF₀ : Measurable F₀)
    (hH : Measurable H) (hfreq : Measurable freq) :
    Measurable (fun z ↦ thresholdWeight levels K (fun i ↦ Δ i z) (F₀ z) s (H z) (freq z)) := by
  unfold thresholdWeight thresholdLevels
  simp_rw [Finset.sum_filter]
  apply Real.continuous_exp.measurable.comp
  apply hF₀.add
  apply Finset.measurable_fun_sum
  intro i hi
  exact Measurable.ite (measurableSet_le measurable_const (hH.mul hfreq))
    (hΔ i hi) measurable_const

/-- With varying finite levels, measurability of each increment extended by zero
off its active set suffices. The weights cut off at indices below `n` eventually
agree with the given weight at each point. -/
theorem measurable_thresholdWeight_of_finite_levels
    {X : Type*} [MeasurableSpace X] (levels : X → Finset ℕ) (K : ℕ → ℝ) (s : ℝ)
    {Δ : ℕ → X → ℝ} {F₀ H freq : X → ℝ}
    (hΔ : ∀ i, Measurable (fun z ↦ if i ∈ levels z then Δ i z else 0))
    (hF₀ : Measurable F₀) (hH : Measurable H) (hfreq : Measurable freq) :
    Measurable (fun z ↦ thresholdWeight (levels z) K (fun i ↦ Δ i z) (F₀ z) s (H z) (freq z)) := by
  let active (i : ℕ) (z : X) : ℝ := if i ∈ levels z then Δ i z else 0
  let cutoff (n : ℕ) (z : X) : ℝ :=
    thresholdWeight (Finset.range n) K (fun i ↦ active i z) (F₀ z) s (H z) (freq z)
  have hcutoff (n : ℕ) : Measurable (cutoff n) :=
    measurable_thresholdWeight_of_measurable _ K s (fun i _ ↦ hΔ i) hF₀ hH hfreq
  apply measurable_of_tendsto_metrizable hcutoff
  rw [tendsto_pi_nhds]
  intro z
  obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range (levels z)
  apply tendsto_atTop_of_eventually_const (i₀ := n)
  intro m hm
  have hsubset :
      thresholdLevels (levels z) K s (H z * freq z) ⊆
        thresholdLevels (Finset.range m) K s (H z * freq z) := by
    intro i hi
    obtain ⟨hi, htest⟩ := mem_thresholdLevels.mp hi
    exact mem_thresholdLevels.mpr ⟨Finset.range_mono hm (hn hi), htest⟩
  change thresholdWeight (Finset.range m) K (fun i ↦ active i z) (F₀ z) s (H z) (freq z) = _
  unfold thresholdWeight
  apply congrArg (fun total : ℝ ↦ Real.exp (F₀ z + total))
  calc
    _ = ∑ i ∈ thresholdLevels (levels z) K s (H z * freq z), active i z := by
      symm
      apply Finset.sum_subset hsubset
      intro i hi hnot
      exact ite_eq_right (fun hmem ↦ hnot (mem_thresholdLevels.mpr ⟨hmem,
        (mem_thresholdLevels.mp hi).2⟩))
    _ = _ := Finset.sum_congr rfl (fun _ hi ↦ ite_eq_left (mem_thresholdLevels.mp hi).1)

private theorem measurable_japaneseBracket_snd :
    Measurable (fun z : ℝ × Space ↦ japaneseBracket z.2) :=
  (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd

/-- The plus weight with fixed levels is jointly measurable in time and frequency. -/
theorem measurable_thresholdWeightPlus_schedule
    (levels : Finset ℕ) (K : ℕ → ℝ) (C : ℝ)
    {Δ : ℕ → ℝ → ℝ} {F₀ H : ℝ → ℝ}
    (hΔ : ∀ i ∈ levels, Measurable (Δ i)) (hF₀ : Measurable F₀) (hH : Measurable H) :
    Measurable (fun z : ℝ × Space ↦
      thresholdWeightPlus levels K (fun i ↦ Δ i z.1) (F₀ z.1) C (H z.1)
        (japaneseBracket z.2)) :=
  measurable_thresholdWeight_of_measurable levels K C⁻¹
    (fun i hi ↦ (hΔ i hi).comp measurable_fst) (hF₀.comp measurable_fst)
    (hH.comp measurable_fst) measurable_japaneseBracket_snd

/-- The output weight with fixed levels is jointly measurable in time and frequency. -/
theorem measurable_thresholdWeightOut_schedule
    (levels : Finset ℕ) (K : ℕ → ℝ) (C : ℝ)
    {Δ : ℕ → ℝ → ℝ} {F₀ H : ℝ → ℝ}
    (hΔ : ∀ i ∈ levels, Measurable (Δ i)) (hF₀ : Measurable F₀) (hH : Measurable H) :
    Measurable (fun z : ℝ × Space ↦
      thresholdWeightOut levels K (fun i ↦ Δ i z.1) (F₀ z.1) C (H z.1)
        (japaneseBracket z.2)) :=
  measurable_thresholdWeight_of_measurable levels K (4 * C)
    (fun i hi ↦ (hΔ i hi).comp measurable_fst) (hF₀.comp measurable_fst)
    (hH.comp measurable_fst) measurable_japaneseBracket_snd

/-- The plus weight with time-dependent finite levels is jointly measurable when
the increments extended by zero off the active sets are measurable in time. -/
theorem measurable_thresholdWeightPlus_schedule_of_finite_levels
    (levels : ℝ → Finset ℕ) (K : ℕ → ℝ) (C : ℝ)
    {Δ : ℕ → ℝ → ℝ} {F₀ H : ℝ → ℝ}
    (hΔ : ∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0))
    (hF₀ : Measurable F₀) (hH : Measurable H) :
    Measurable (fun z : ℝ × Space ↦
      thresholdWeightPlus (levels z.1) K (fun i ↦ Δ i z.1) (F₀ z.1) C (H z.1)
        (japaneseBracket z.2)) :=
  measurable_thresholdWeight_of_finite_levels (fun z : ℝ × Space ↦ levels z.1) K C⁻¹
    (Δ := fun i z ↦ Δ i z.1)
    (fun i ↦ (hΔ i).comp measurable_fst) (hF₀.comp measurable_fst)
    (hH.comp measurable_fst) measurable_japaneseBracket_snd

/-- The output weight with time-dependent finite levels is jointly measurable when
the increments extended by zero off the active sets are measurable in time. -/
theorem measurable_thresholdWeightOut_schedule_of_finite_levels
    (levels : ℝ → Finset ℕ) (K : ℕ → ℝ) (C : ℝ)
    {Δ : ℕ → ℝ → ℝ} {F₀ H : ℝ → ℝ}
    (hΔ : ∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0))
    (hF₀ : Measurable F₀) (hH : Measurable H) :
    Measurable (fun z : ℝ × Space ↦
      thresholdWeightOut (levels z.1) K (fun i ↦ Δ i z.1) (F₀ z.1) C (H z.1)
        (japaneseBracket z.2)) :=
  measurable_thresholdWeight_of_finite_levels (fun z : ℝ × Space ↦ levels z.1) K (4 * C)
    (Δ := fun i z ↦ Δ i z.1)
    (fun i ↦ (hΔ i).comp measurable_fst) (hF₀.comp measurable_fst)
    (hH.comp measurable_fst) measurable_japaneseBracket_snd

/-- If the measurable increments vanish outside the finite levels at each time,
both scheduled weights are jointly measurable. The chosen finite sets may vary
without a uniform bound. -/
theorem measurable_thresholdWeightPlus_and_Out_schedule_of_finite_support
    (levels : ℝ → Finset ℕ) (K : ℕ → ℝ) (C : ℝ)
    {Δ : ℕ → ℝ → ℝ} {F₀ H : ℝ → ℝ}
    (hΔ : ∀ i, Measurable (Δ i)) (hzero : ∀ a i, i ∉ levels a → Δ i a = 0)
    (hF₀ : Measurable F₀) (hH : Measurable H) :
    Measurable (fun z : ℝ × Space ↦
      thresholdWeightPlus (levels z.1) K (fun i ↦ Δ i z.1) (F₀ z.1) C (H z.1)
        (japaneseBracket z.2)) ∧
    Measurable (fun z : ℝ × Space ↦
      thresholdWeightOut (levels z.1) K (fun i ↦ Δ i z.1) (F₀ z.1) C (H z.1)
        (japaneseBracket z.2)) := by
  have hactive (i : ℕ) : Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0) := by
    have hEq : (fun a ↦ if i ∈ levels a then Δ i a else 0) = Δ i := by
      funext a
      by_cases hi : i ∈ levels a
      · exact ite_eq_left hi
      · rw [ite_eq_right hi, hzero a i hi]
    rw [hEq]
    exact hΔ i
  exact ⟨measurable_thresholdWeightPlus_schedule_of_finite_levels levels K C hactive hF₀ hH,
    measurable_thresholdWeightOut_schedule_of_finite_levels levels K C hactive hF₀ hH⟩

end NLW
