module

public import NLW.Acoustic.VanishCloseTransportBounded

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Cutoffs at frequencies which depend on the member of the sequence

Section 8.7, for (8.13) on the face `k = ∞`: tests which are smooth up to `k̂ = ∞` do not have
compact support in the covector. For each member of the sequence the state is a fixed function in
`L²`, so its pairings with symbols of order zero supported at frequencies above a large number `R n`
are as small as desired, and `R n` can be chosen before the symbols.

* `exists_frequency_tail`: such numbers exist for finitely many sequences of states, and the pairings
  with any uniformly bounded amplitudes supported above `R n` tend to zero.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ComplexConjugate Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "νs" => highSignedShiftMeasure
local notation "Slice" => ℝ → Space → Space → ℂ

/-- The part of the shift kernel of one state above a frequency tends to zero. -/
private theorem tendsto_tail_integral {u : FT → ℂ} (hum : Measurable u) (hu : MemLp u 2 MFT) :
    Tendsto (fun r : ℕ ↦ ∫ p : Space × FT, {p : Space × FT | (r : ℝ) ≤
      J (p.2.2 - (1 / 2 : ℝ) • p.1)}.indicator
        (fun p ↦ ‖u (p.2.1, p.2.2 - p.1)‖ * ‖u p.2‖) p ∂(Measure.prod νs MFT)) atTop (𝓝 0) := by
  have hi : Integrable (fun p : Space × FT ↦ ‖u (p.2.1, p.2.2 - p.1)‖ * ‖u p.2‖)
      (Measure.prod νs MFT) := by
    have h := (integrable_high_separated_shift_kernel (q := fun _ _ _ ↦ (1 : ℂ)) (A := fun _ ↦ 1)
      (s := id) (σ := νs) (τ := (volume : Measure ℝ)) measurable_id measurable_const
      (integrable_const 1) (fun _ _ _ ↦ by simp) hum hum hu hu).norm
    refine h.congr (.of_forall fun p ↦ ?_)
    simp only [id_eq, one_mul, norm_mul, RCLike.norm_conj]
  have hJ : Continuous fun p : Space × FT ↦ J (p.2.2 - (1 / 2 : ℝ) • p.1) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.comp
      (continuous_snd.snd.sub (continuous_fst.const_smul (1 / 2 : ℝ)))
  have hS (r : ℕ) : MeasurableSet {p : Space × FT | (r : ℝ) ≤ J (p.2.2 - (1 / 2 : ℝ) • p.1)} :=
    measurableSet_le measurable_const hJ.measurable
  have h := tendsto_integral_of_dominated_convergence (μ := Measure.prod νs MFT)
    (F := fun r : ℕ ↦ {p : Space × FT | (r : ℝ) ≤ J (p.2.2 - (1 / 2 : ℝ) • p.1)}.indicator
      (fun p ↦ ‖u (p.2.1, p.2.2 - p.1)‖ * ‖u p.2‖)) (f := fun _ ↦ (0 : ℝ))
    (fun p ↦ ‖u (p.2.1, p.2.2 - p.1)‖ * ‖u p.2‖)
    (fun r ↦ (hi.indicator (hS r)).aestronglyMeasurable) hi
    (fun r ↦ .of_forall fun p ↦ by
      refine (norm_indicator_le_norm_self _ _).trans_eq ?_
      rw [Real.norm_of_nonneg (by positivity)])
    (.of_forall fun p ↦ by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop ⌈J (p.2.2 - (1 / 2 : ℝ) • p.1)⌉₊] with r hr
      refine (indicator_of_notMem ?_ _).symm
      exact not_le.mpr ((Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hr)))
  simpa only [integral_zero] using h

/-- Section 8.7, for (8.13) on the face `k = ∞`: for finitely many sequences of states in `L²` there
are frequencies `R n`, tending to infinity, such that the pairings with every uniformly bounded
family of amplitudes which vanish at the frequencies below `R n` tend to zero. -/
theorem exists_frequency_tail {ι : Type*} [Finite ι] {u : ι → ℕ → FT → ℂ}
    (hum : ∀ i n, Measurable (u i n)) (hu : ∀ i n, MemLp (u i n) 2 MFT) :
    ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧ (∀ n, 1 ≤ R n) ∧ ∀ (i : ι) (q : ℕ → Slice) (A : ℝ),
      (∀ n t z ξ, ‖q n t z ξ‖ ≤ A) → (∀ n t z ξ, J ξ < R n → q n t z ξ = 0) →
        Tendsto (fun n ↦ graphJoinMidpointPairing νs (q n) (u i n) (u i n)) atTop (𝓝 0) := by
  classical
  let := Fintype.ofFinite ι
  let T (i : ι) (n r : ℕ) : ℝ := ∫ p : Space × FT, {p : Space × FT | (r : ℝ) ≤
      J (p.2.2 - (1 / 2 : ℝ) • p.1)}.indicator
        (fun p ↦ ‖u i n (p.2.1, p.2.2 - p.1)‖ * ‖u i n p.2‖) p ∂(Measure.prod νs MFT)
  have hex (n : ℕ) : ∃ r : ℕ, n + 1 ≤ r ∧ ∀ i, T i n r < 1 / ((n : ℝ) + 1) := by
    have h (i : ι) := (tendsto_tail_integral (hum i n) (hu i n)).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    exact ((eventually_ge_atTop (n + 1)).and (eventually_all.mpr h)).exists
  choose r hr hT using hex
  refine ⟨fun n ↦ (r n : ℝ), ?_, fun n ↦ ?_, fun i q A hA hq ↦ ?_⟩
  · exact tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n ↦ (Nat.le_succ n).trans (hr n)) tendsto_id)
  · exact Nat.one_le_cast.mpr ((Nat.succ_le_succ (Nat.zero_le n)).trans (hr n))
  · have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0 0 0 0)
    have hz : Tendsto (fun n : ℕ ↦ A * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul A
    refine squeeze_zero_norm (fun n ↦ ?_) hz
    have hi : Integrable (fun p : Space × FT ↦ ‖u i n (p.2.1, p.2.2 - p.1)‖ * ‖u i n p.2‖)
        (Measure.prod νs MFT) := by
      have h := (integrable_high_separated_shift_kernel (q := fun _ _ _ ↦ (1 : ℂ)) (A := fun _ ↦ 1)
        (s := id) (σ := νs) (τ := (volume : Measure ℝ)) measurable_id measurable_const
        (integrable_const 1) (fun _ _ _ ↦ by simp) (hum i n) (hum i n) (hu i n) (hu i n)).norm
      refine h.congr (.of_forall fun p ↦ ?_)
      simp only [id_eq, one_mul, norm_mul, RCLike.norm_conj]
    have hJ : Continuous fun p : Space × FT ↦ J (p.2.2 - (1 / 2 : ℝ) • p.1) :=
      (lipschitzWith_japaneseBracket (E := Space)).continuous.comp
        (continuous_snd.snd.sub (continuous_fst.const_smul (1 / 2 : ℝ)))
    have hS : MeasurableSet
        {p : Space × FT | (r n : ℝ) ≤ J (p.2.2 - (1 / 2 : ℝ) • p.1)} :=
      measurableSet_le measurable_const hJ.measurable
    refine (norm_integral_le_of_norm_le ((hi.indicator hS).const_mul A)
      (.of_forall fun p ↦ ?_)).trans ?_
    · by_cases hp : (r n : ℝ) ≤ J (p.2.2 - (1 / 2 : ℝ) • p.1)
      · rw [indicator_of_mem (s := {p : Space × FT | (r n : ℝ) ≤ J (p.2.2 - (1 / 2 : ℝ) • p.1)}) hp]
        simp only [highPhysicalMidpointKernel, id_eq, norm_mul, RCLike.norm_conj, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hA _ _ _ _) (by positivity)
      · rw [indicator_of_notMem
          (s := {p : Space × FT | (r n : ℝ) ≤ J (p.2.2 - (1 / 2 : ℝ) • p.1)}) hp]
        have h := hq n p.2.1 p.1 (p.2.2 - (1 / 2 : ℝ) • p.1) (not_le.mp hp)
        simp only [highPhysicalMidpointKernel, id_eq, h, zero_mul, norm_zero, mul_zero, le_refl]
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hT n i).le hA₀

end NLW
