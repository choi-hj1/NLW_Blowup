module

public import NLW.Radial.SmallProductBoundCut
public import NLW.Radial.SmallProductTransferWindow
public import NLW.Radial.JoinedLinearOrderLarge

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outer half of the averaged small operator on a joined field

Section 5.4, (5.37). The outer half `Π_τ χ E Π_τ` of the small operator uses the outer field for `κ
< 1.3 K` and a little beyond. This file records the assumptions on the two calculi
(`SmallJoinedCalculus`), writes the outer half in terms of the calculus, and shows where it
vanishes. Its estimate is in `SmallProductBoundOuterEstimate`.
-/

public section

open Finset MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3
local notation "Frame" => Option (Option (Fin 3))

/-- The calculus `d` with the letters given by the torus directions `t` and the rotations, together
with the calculus `d'` with five letters which contains its letters. The outer frame of `d'` is
the frame of the definitions, so that the operator `E` is the same for all sets of letters. -/
structure SmallJoinedCalculus {T : Type*} [Fintype T] (q : JoinedParams) (Ω₀ : ℝ) (t : T → ℝ × ℝ)
    (d : JoinedOuterCalculus (T ⊕ Fin 3) Smooth) (d' : JoinedOuterCalculus Letters Smooth)
    (ι : T ⊕ Fin 3 → Letters) : Prop where
  letters : SmallJoinedLetters q t d
  directions : SmallDirections t q.Ω Ω₀
  widening : d.Widening d' ι
  outer : SmallOuterCalculus q.S q.ε Ω₀ d'
  frame : ∀ k, d'.frame k = (q.outerField k).toLinearMap

/-- A bound for a seminorm on a union of two intervals. -/
theorem smallSeminorm_le_add {S a b c : ℝ} {ρ : Cell → ℝ} (hρ : Continuous ρ) (f : Smooth) :
    smallSeminorm S a c hρ f ≤ smallSeminorm S a b hρ f + smallSeminorm S b c hρ f := by
  have h₁ : 0 ≤ smallSeminorm S a b hρ f := apply_nonneg _ _
  have h₂ : 0 ≤ smallSeminorm S b c hρ f := apply_nonneg _ _
  refine (smallSeminorm_le_iff hρ (add_nonneg h₁ h₂) f).2 ?_
  have h₃ := (smallSeminorm_le_iff hρ h₁ f).1 le_rfl
  have h₄ := (smallSeminorm_le_iff hρ h₂ f).1 le_rfl
  have hsub : (Icc a c ×ˢ univ : Set Outer) ⊆ Icc a b ×ˢ univ ∪ Icc b c ×ˢ univ := fun z hz => by
    rcases le_total z.1 b with h | h
    · exact Or.inl ⟨⟨hz.1.1, h⟩, hz.2⟩
    · exact Or.inr ⟨⟨h, hz.1.2⟩, hz.2⟩
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans
    ((add_le_add h₃ h₄).trans ?_))
  rw [ENNReal.ofReal_rpow_of_nonneg h₁ zero_le_two, ENNReal.ofReal_rpow_of_nonneg h₂ zero_le_two,
    ENNReal.ofReal_rpow_of_nonneg (add_nonneg h₁ h₂) zero_le_two, Real.rpow_two, Real.rpow_two,
    Real.rpow_two, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₅ := mul_nonneg h₁ h₂
  linarith only [h₅, show (smallSeminorm S a b hρ f + smallSeminorm S b c hρ f) ^ 2 =
    smallSeminorm S a b hρ f ^ 2 + smallSeminorm S b c hρ f ^ 2 +
      2 * (smallSeminorm S a b hρ f * smallSeminorm S b c hρ f) by ring]

namespace JoinedParams

variable (q : JoinedParams)

/-- The point `κ = 1.4 K` of the outer line, beyond the support of the outer half of the small
operator. -/
@[expose] noncomputable def smallEnd : ℝ := (7 / 5 * q.K - 1) / q.ε

variable {q}

theorem right_le_smallEnd : q.right ≤ q.smallEnd :=
  div_le_div_of_nonneg_right (by linarith only [q.K_pos]) q.eps_pos.le

theorem eps_mul_smallEnd : q.ε * q.smallEnd = 7 / 5 * q.K - 1 := mul_div_cancel₀ _ q.eps_pos.ne'

theorem Icc_smallEnd_subset (hq : JoinedLinearOrderRange q) :
    Icc q.right (q.smallEnd + 2 * (1 / 100)) ⊆ q.overlap := fun x hx => by
  have hε := q.eps_pos
  have h₁ : q.ε * q.right ≤ q.ε * x := mul_le_mul_of_nonneg_left hx.1 hε.le
  have h₂ : q.ε * x ≤ q.ε * (q.smallEnd + 2 * (1 / 100)) := mul_le_mul_of_nonneg_left hx.2 hε.le
  rw [show q.ε * q.right = q.K - 1 from mul_div_cancel₀ _ hε.ne'] at h₁
  rw [mul_add, q.eps_mul_smallEnd] at h₂
  have h₃ := hq.four_le_K
  have h₄ := hq.eps_le
  rw [q.mem_overlap]
  constructor <;> linarith only [h₁, h₂, h₃, h₄]

theorem smallEnd_mem (hq : JoinedLinearOrderRange q) : q.smallEnd ∈ q.clampInterval :=
  q.overlap_subset_clampInterval (Icc_smallEnd_subset hq ⟨q.right_le_smallEnd, by norm_num⟩)

/-- The outer half of the averaged small operator in terms of the calculus. -/
theorem averagedOuter_eq {d : JoinedOuterCalculus Letters Smooth}
    (hd : ∀ k, d.frame k = (q.outerField k).toLinearMap) (E : JoinedSmallOperator) (τ : ℝ) (F : Smooth) :
    q.averagedOuter E τ F = smallOuterAverage (joinedLinearTangentialAverage q.S τ) τ
      (d.smallOperator (fun k n => q.innerCutoff * E.outer₂ k n) (fun k => q.innerCutoff * E.outer₁ k)
        (q.innerCutoff * E.outer₀)
          (smallOuterAverage (joinedLinearTangentialAverage q.S τ) τ F)) := by
  have h : q.smallOuter E = d.smallOperator E.outer₂ E.outer₁ E.outer₀ := by
    simp only [smallOuter, JoinedOuterCalculus.smallOperator, hd]
  rw [← JoinedOuterCalculus.mul_smallOperator, ← h]
  rfl

/-- The outer half vanishes for `κ ≥ 1.4 K`. -/
theorem averagedOuter_eq_zero (hq : JoinedLinearOrderRange q) (E : JoinedSmallOperator) {τ : ℝ}
    (hτ : |τ| ≤ 1) (F : Smooth) {z : Outer} (hz : q.smallEnd ≤ z.1) :
    (q.averagedOuter E τ F : Outer → ℝ) z = 0 := by
  have hT := hq.tangentialAverage none τ
  refine (smallOuterAverage_congr hT hτ (x₁ := z.1) (x₂ := z.1) (u := q.innerCutoff *
    q.smallOuter E (joinedLinearOuterAverage q.S τ F)) (u' := 0) (fun w hw => ?_)
      ⟨le_rfl, le_rfl⟩).trans (by rw [map_zero]; rfl)
  have h₁ : q.ε * (q.smallEnd - 1) ≤ q.ε * w.1 :=
    mul_le_mul_of_nonneg_left (by linarith only [hz, hw.1]) q.eps_pos.le
  rw [mul_sub, q.eps_mul_smallEnd] at h₁
  have h₂ : (q.innerCutoff : Outer → ℝ) w = 0 :=
    joinedShellErrorCutoff_eq_zero q.K_pos (by linarith only [h₁, hq.four_le_K, hq.eps_le])
  change (q.innerCutoff : Outer → ℝ) w * _ = 0
  rw [h₂, zero_mul]

/-- The outer half of the small operator on a field supported in `κ ≤ 0.8 K` vanishes for
`κ ≥ K`. -/
theorem averagedOuter_theta_eq_zero (hq : JoinedLinearOrderRange q) (E : JoinedSmallOperator) {τ : ℝ}
    (hτ : |τ| ≤ 1 / 100) {F : Smooth}
    (hF : ∀ z : Outer, 4 / 5 * q.K ≤ 1 + q.ε * z.1 → (F : Outer → ℝ) z = 0) {z : Outer}
    (hz : q.right ≤ z.1) : (q.averagedOuter E τ F : Outer → ℝ) z = 0 := by
  have hT := hq.tangentialAverage none τ
  have hτ₁ : |τ| ≤ 1 := hτ.trans (by norm_num)
  have hK := hq.four_le_K
  have hε := hq.eps_le
  have hε₀ := q.eps_pos
  -- the average of the field vanishes for `x ≥ x_c - 2`
  have h₁ : JoinedRadialSupport (Iic (q.right - 2)) (joinedLinearOuterAverage q.S τ F) := by
    intro w hw
    have hw' : q.right - 2 < w.1 := not_le.1 hw
    refine (smallOuterAverage_congr hT hτ₁ (x₁ := w.1) (x₂ := w.1) (u := F) (u' := 0)
      (fun v hv => ?_) ⟨le_rfl, le_rfl⟩).trans (by rw [map_zero]; rfl)
    have h₂ : q.ε * (q.right - 3) ≤ q.ε * v.1 :=
      mul_le_mul_of_nonneg_left (by linarith only [hw', hv.1]) hε₀.le
    rw [mul_sub, show q.ε * q.right = q.K - 1 from mul_div_cancel₀ _ hε₀.ne'] at h₂
    exact hF v (by linarith only [h₂, hK, hε])
  have hfield (k : Frame) {u : Smooth} (hu : JoinedRadialSupport (Iic (q.right - 2)) u) :
      JoinedRadialSupport (Iic (q.right - 2)) (q.outerField k u) := by
    rcases k with - | - | r
    · exact hu.radial isClosed_Iic
    · intro w hw
      change q.Ω.1 * (joinedSmoothLetter q.S (Sum.inl 0) u : Outer → ℝ) w +
        q.Ω.2 * (joinedSmoothLetter q.S (Sum.inl 1) u : Outer → ℝ) w = 0
      rw [hu.letter isClosed_Iic q.S _ w hw, hu.letter isClosed_Iic q.S _ w hw, mul_zero, mul_zero,
        add_zero]
    · exact hu.letter isClosed_Iic q.S _
  have h₂ : JoinedRadialSupport (Iic (q.right - 2))
      (q.smallOuter E (joinedLinearOuterAverage q.S τ F)) := by
    have hmem (u : Smooth) (e : Smooth) (hu : JoinedRadialSupport (Iic (q.right - 2)) u) :
        JoinedRadialSupport (Iic (q.right - 2)) (e * u) := fun w hw => by
      change (e : Outer → ℝ) w * (u : Outer → ℝ) w = 0
      rw [hu w hw, mul_zero]
    intro w hw
    have h : q.smallOuter E (joinedLinearOuterAverage q.S τ F) =
        ∑ k, ∑ n, E.outer₂ k n * q.outerField k (q.outerField n (joinedLinearOuterAverage q.S τ F)) +
          ∑ k, E.outer₁ k * q.outerField k (joinedLinearOuterAverage q.S τ F) +
            E.outer₀ * joinedLinearOuterAverage q.S τ F := by
      simp [smallOuter]
    rw [h]
    change ((∑ k, ∑ n, E.outer₂ k n * q.outerField k (q.outerField n
      (joinedLinearOuterAverage q.S τ F)) : Smooth) : Outer → ℝ) w + ((∑ k, E.outer₁ k *
        q.outerField k (joinedLinearOuterAverage q.S τ F) : Smooth) : Outer → ℝ) w + _ = 0
    rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
      Finset.sum_apply, Finset.sum_eq_zero fun k _ => ?_, Finset.sum_eq_zero fun k _ => ?_,
      hmem _ _ h₁ w hw, add_zero, add_zero]
    · exact hmem _ _ (hfield k h₁) w hw
    · rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun n _ => hmem _ _ (hfield k (hfield n h₁)) w hw
  refine (smallOuterAverage_congr hT hτ₁ (x₁ := z.1) (x₂ := z.1) (u := q.innerCutoff *
    q.smallOuter E (joinedLinearOuterAverage q.S τ F)) (u' := 0) (fun w hw => ?_)
      ⟨le_rfl, le_rfl⟩).trans (by rw [map_zero]; rfl)
  change _ * (q.smallOuter E (joinedLinearOuterAverage q.S τ F) : Outer → ℝ) w = 0
  rw [h₂ w fun h => ?_, mul_zero]
  have h₃ : w.1 ≤ q.right - 2 := h
  linarith only [h₃, hw.1, hz]

end JoinedParams

end NLW
