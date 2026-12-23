module

public import NLW.Angular.Occupancy

import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Capacity from a uniform occupancy estimate -/

public section

open MeasureTheory Set
open scoped BigOperators

namespace NLW

/-- A small background contribution and a sufficiently large multiplicity
bound fit within half the available mass in every covered cell. -/
theorem exists_sphereProb_cell_capacity (C : ℝ) (hC : 0 ≤ C) :
    ∃ (a : ℝ) (M : ℕ), 0 < a ∧ a ≤ 1 ∧ 0 < M ∧
      ∀ (x : UnitSphere) (r D : ℝ), 0 < r → r ≤ D →
        ∀ (V : Set UnitSphere) (S : Finset UnitSphere),
          V ⊆ Metric.ball x (20 * D) →
          Metric.ball x D ⊆ ⋃ q ∈ S, Metric.ball q r →
          ∀ T H : ℝ,
            (M : ℝ) * T ≤ (∑ q ∈ S, sphereProb.real (Metric.ball q r)) →
            (∑ q ∈ S, sphereProb.real (Metric.ball q (r / 60))) ≤ H →
            2 * a * sphereProb.real V + 2 * (C + 1) * T ≤ (1 / 2) * H := by
  obtain ⟨K, hK, hOccupancy⟩ := exists_sphereProb_cell_occupancy_bound
  let a := 1 / (8 * (K + 1))
  have hden : 0 < 8 * (K + 1) := by linarith only [hK]
  have ha : 0 < a := one_div_pos.mpr hden
  have haOne : a ≤ 1 := by
    apply (div_le_iff₀ hden).mpr
    linarith only [hK]
  have haK : 2 * a * K ≤ 1 / 4 := by
    have hs : 2 * a * K = (2 * K) / (8 * (K + 1)) := by
      dsimp only [a]
      field_simp
    rw [hs]
    apply (div_le_iff₀ hden).mpr
    linarith
  obtain ⟨m, hm⟩ := exists_nat_ge (8 * (C + 1) * K)
  let M := m + 1
  have hM : 0 < M := Nat.succ_pos _
  have hMpos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMlarge : 8 * (C + 1) * K ≤ (M : ℝ) :=
    hm.trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hMK : 2 * (C + 1) * K ≤ (1 / 4) * (M : ℝ) := by
    calc
      _ = (1 / 4 : ℝ) * (8 * (C + 1) * K) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hMlarge (by norm_num)
  refine ⟨a, M, ha, haOne, hM, ?_⟩
  intro x r D hr hrD V S hV hcover T H hT hH
  let B := ∑ q ∈ S, sphereProb.real (Metric.ball q (r / 60))
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hH₀ : 0 ≤ H := hB.trans hH
  have hKH : K * B ≤ K * H := mul_le_mul_of_nonneg_left hH hK.le
  obtain ⟨hCell, hSum⟩ := hOccupancy x r D hr hrD V S hV hcover
  have hbackground : 2 * a * sphereProb.real V ≤ (1 / 4) * H := by
    calc
      _ ≤ 2 * a * (K * H) :=
        mul_le_mul_of_nonneg_left (hCell.trans hKH) (mul_nonneg zero_le_two ha.le)
      _ = (2 * a * K) * H := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right haK hH₀
  have htransition : 2 * (C + 1) * T ≤ (1 / 4) * H := by
    apply le_of_mul_le_mul_left (a := (M : ℝ)) _ hMpos
    calc
      _ = (2 * (C + 1)) * ((M : ℝ) * T) := by ring
      _ ≤ (2 * (C + 1)) * (K * H) :=
        mul_le_mul_of_nonneg_left (hT.trans (hSum.trans hKH))
          (mul_nonneg zero_le_two (add_nonneg hC zero_le_one))
      _ = (2 * (C + 1) * K) * H := (mul_assoc _ _ _).symm
      _ ≤ ((1 / 4) * (M : ℝ)) * H := mul_le_mul_of_nonneg_right hMK hH₀
      _ = _ := by ring
  linarith only [hbackground, htransition]

end NLW
