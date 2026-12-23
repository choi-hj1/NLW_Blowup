module

public import NLW.Scalar.Decay
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Uniform bounds for the nonproduct weight on late half-lines -/

public section

open Filter Set
open scoped BigOperators Topology

namespace NLW

/-- On sufficiently late half-lines the nonproduct weight is positive and is bounded
pointwise by its tail supremum. -/
theorem eventually_nonproductWeight_le_iSup {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    {l : ℕ} (hl : 2 ≤ l) :
    ∀ᶠ t : ℝ in atTop, ∀ a > t,
      0 < nonproductWeight h δ l a ∧
      nonproductWeight h δ l a ≤ ⨆ b : Ioi t, nonproductWeight h δ l b := by
  have hscale : Tendsto (fun a : ℝ ↦ h * Real.exp (-δ * a)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, id_eq, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)).const_mul h
  obtain ⟨s, hs⟩ := eventually_atTop.mp
    ((hscale.eventually_lt_const zero_lt_one).and
      ((tendsto_nonproductWeight hh hδ hl).eventually_lt_const zero_lt_one))
  refine eventually_atTop.mpr ⟨s, fun t ht a ha ↦ ?_⟩
  have hbounded : BddAbove (range (fun b : Ioi t ↦ nonproductWeight h δ l b)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨b, rfl⟩
    exact (hs b (ht.trans b.property.le)).2.le
  have hH := mul_pos hh (Real.exp_pos (-δ * a))
  have hL := Real.log_pos ((one_lt_div hH).2 (hs a (ht.trans ha.le)).1)
  refine ⟨?_, le_ciSup hbounded ⟨a, ha⟩⟩
  unfold nonproductWeight
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hL _) (Real.rpow_pos_of_pos hH _))
    (Real.exp_pos _)

/-- A single strictly positive function tending to zero bounds all tail suprema
and all late weights for degrees in `Finset.Icc 2 p`. -/
theorem exists_nonproduct_tail_majorant {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (p : ℕ) :
    ∃ M : ℝ → ℝ, (∀ t, 0 < M t) ∧ Tendsto M atTop (𝓝 0) ∧
      ∀ᶠ t : ℝ in atTop, ∀ l ∈ Finset.Icc 2 p,
        (⨆ a : Ioi t, nonproductWeight h δ l a) ≤ M t ∧
        ∀ a > t, nonproductWeight h δ l a ≤ M t := by
  let tail (t : ℝ) (l : ℕ) : ℝ := ⨆ a : Ioi t, nonproductWeight h δ l a
  refine ⟨fun t ↦ Real.exp (-t) + ∑ l ∈ Finset.Icc 2 p, |tail t l|, ?_, ?_, ?_⟩
  · intro t
    exact add_pos_of_pos_of_nonneg (Real.exp_pos _) (Finset.sum_nonneg fun l _ ↦ abs_nonneg _)
  · have htail (l : ℕ) (hl : l ∈ Finset.Icc 2 p) :
        Tendsto (fun t ↦ |tail t l|) atTop (𝓝 0) := by
      simpa only [abs_zero] using (tendsto_nonproduct_tail hh hδ (Finset.mem_Icc.mp hl).1).abs
    have hsum : Tendsto (fun t ↦ ∑ l ∈ Finset.Icc 2 p, |tail t l|) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.Icc 2 p) htail
    simpa only [zero_add] using Real.tendsto_exp_neg_atTop_nhds_zero.add hsum
  · have hpointwise : ∀ᶠ t : ℝ in atTop, ∀ l ∈ Finset.Icc 2 p, ∀ a > t,
        0 < nonproductWeight h δ l a ∧ nonproductWeight h δ l a ≤ tail t l :=
      (eventually_all_finset (Finset.Icc 2 p)).2 fun l hl ↦
        eventually_nonproductWeight_le_iSup hh hδ (Finset.mem_Icc.mp hl).1
    filter_upwards [hpointwise] with t ht l hl
    have hle : tail t l ≤ Real.exp (-t) + ∑ k ∈ Finset.Icc 2 p, |tail t k| :=
      calc
        tail t l ≤ |tail t l| := le_abs_self _
        _ ≤ ∑ k ∈ Finset.Icc 2 p, |tail t k| :=
          Finset.single_le_sum (fun k _ ↦ abs_nonneg (tail t k)) hl
        _ ≤ _ := le_add_of_nonneg_left (Real.exp_pos _).le
    exact ⟨hle, fun a ha ↦ (ht l hl a ha).2.trans hle⟩

end NLW
