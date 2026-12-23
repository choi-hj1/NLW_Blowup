module

public import NLW.Acoustic.VanishCloseFixedRowsCommutator
public import NLW.Acoustic.VanishCloseFixedRowsLowLimit
public import NLW.Acoustic.GraphJoinRealizedSigned

import NLW.Acoustic.VanishCloseFixedRowsLinear
import NLW.Scalar.LevelAdjointNormComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A localized symbol and the two frequency cutoffs

Lemma 8.8 and the failure sequence of Section 8.11. The velocity of the failure sequence is cut off
by `χ = σ₁ (H Λ)`, whose transition is at `H Λ ∼ 1`, and the velocity of the positive system by
`Π₁`, whose transition is at a small level `η`. A symbol localized above a slot distinguishes them
only through the velocity at frequencies between the slot and `H Λ = 2`, up to an error of order
`H`.

* `FixedRowsAmp.op_cutoff_sub`: the comparison on one slice.
-/

public section

noncomputable section

open Function MeasureTheory Set

namespace NLW

local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)
local notation "σ₁" => (fun t : ℝ ↦ Real.smoothTransition (t - 1))

theorem measurable_graphJoinSignedCutoff (H : ℝ) : Measurable (graphJoinSignedCutoff H) :=
  Real.smoothTransition.continuous.measurable.comp
    ((measurable_fixedRows_bracket.const_mul H).sub_const 1)

theorem graphJoinSignedCutoff_mem_Icc (H : ℝ) (ξ : Space) :
    graphJoinSignedCutoff H ξ ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem abs_fixedRows_cutoff_sub_le (H η : ℝ) (x : Space) :
    |graphJoinSignedCutoff H x - carrierP σ₁ (H / η) x| ≤ 1 := by
  have h₁ := graphJoinSignedCutoff_mem_Icc H x
  have h₂ := fixedRows_cutoff_mem H η x
  rw [abs_le]
  exact ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩

/-- Above the slots the two cutoffs differ by the weight at intermediate frequencies. -/
theorem abs_fixedRows_cutoff_sub_eq {H η c₁ : ℝ} (hH : 0 ≤ H) (hη : 0 < η) (hc : 4 * η ≤ c₁) {x : Space}
    (hx : c₁ / 2 < H * J x) :
    |graphJoinSignedCutoff H x - carrierP σ₁ (H / η) x| = fixedRowsGate (c₁ / 4) (H * Λ x) := by
  have h₁ : carrierP σ₁ (H / η) x = 1 := by
    by_contra h
    linarith [fixedRows_cutoff_ne_one hη h]
  have h₂ : c₁ / 2 ≤ H * Λ x := hx.le.trans
    (mul_le_mul_of_nonneg_left (japaneseBracket_le_scalarBracketFrequency x) hH)
  rw [h₁, fixedRowsGate_eq (by linarith) (by linarith), abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (graphJoinSignedCutoff_mem_Icc H x).2)]
  rfl

namespace FixedRowsAmp

variable {q : Space → Space → ℂ} {C H c₁ η : ℝ}

/-- Section 8.5: a localized symbol does not distinguish the two cutoffs of the velocity, up to the
velocity at intermediate frequencies and an error of the size of the scale. -/
theorem op_cutoff_sub (hq : FixedRowsAmp C q) (hs' : ∀ z ξ, q z ξ ≠ 0 → c₁ ≤ H * J ξ) (hH : 0 ≤ H)
    (hη : 0 < η) (hc : 4 * η ≤ c₁)
    {T : Space → ℂ} (hT : Measurable T) {a e : ℝ} (hTa : FixedRowsLe T a)
    (hTe : FixedRowsLe (fun x ↦ fixedRowsGate (c₁ / 4) (H * Λ x) • T x) e) :
    FixedRowsLe (fun x ↦ weylFourierOp volume q (fun x ↦ graphJoinSignedCutoff H x • T x) x -
      weylFourierOp volume q (fun x ↦ carrierP σ₁ (H / η) x • T x) x)
      (fixedRowsMass * C * e + fixedRowsMass * (C * (1 / c₁) * H) * a) := by
  have hc₁ : 0 < c₁ := by linarith
  have hC := hq.nonneg
  let m (x : Space) : ℝ := graphJoinSignedCutoff H x - carrierP σ₁ (H / η) x
  have hmm : Measurable m := (measurable_graphJoinSignedCutoff H).sub (measurable_fixedRows_cutoff H η)
  let s : Set Space := {x | c₁ / 2 < H * J x}
  have hs : MeasurableSet s := measurableSet_lt measurable_const
    (measurable_fixedRows_japaneseBracket.const_mul H)
  let g₁ : Space → ℂ := s.indicator fun x ↦ m x • T x
  let g₂ : Space → ℂ := sᶜ.indicator fun x ↦ m x • T x
  have hg₁m : Measurable g₁ := (hmm.smul hT).indicator hs
  have hg₂m : Measurable g₂ := (hmm.smul hT).indicator hs.compl
  have hg₁ : FixedRowsLe g₁ (1 * e) := by
    refine hTe.of_norm_le hg₁m.aestronglyMeasurable zero_le_one fun x ↦ ?_
    rw [one_mul]
    by_cases hx : x ∈ s
    · rw [show g₁ x = m x • T x from indicator_of_mem hx _, norm_smul, norm_smul, Real.norm_eq_abs,
        abs_fixedRows_cutoff_sub_eq hH hη hc hx, Real.norm_of_nonneg (fixedRowsGate_mem _ _).1]
    · rw [show g₁ x = 0 from indicator_of_notMem hx _, norm_zero]
      exact norm_nonneg _
  have hm₁ (x : Space) : ‖m x • T x‖ ≤ 1 * ‖T x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_fixedRows_cutoff_sub_le H η x) (norm_nonneg _)
  have hg₂ : FixedRowsLe g₂ (1 * a) := hTa.of_norm_le hg₂m.aestronglyMeasurable zero_le_one fun x ↦
    (norm_indicator_le_norm_self _ x).trans (hm₁ x)
  have hsmul {n : Space → ℝ} (hn : Measurable n) (hn₁ : ∀ x, |n x| ≤ 1) :
      Measurable (fun x ↦ n x • T x) ∧ FixedRowsLe (fun x ↦ n x • T x) (1 * a) := by
    have h : Measurable fun x ↦ n x • T x := hn.smul hT
    exact ⟨h, hTa.of_norm_le h.aestronglyMeasurable zero_le_one fun x ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hn₁ x) (norm_nonneg _)⟩
  obtain ⟨hχm, hχ⟩ := hsmul (measurable_graphJoinSignedCutoff H) fun x ↦
    abs_le.mpr ⟨by linarith [(graphJoinSignedCutoff_mem_Icc H x).1], (graphJoinSignedCutoff_mem_Icc H x).2⟩
  obtain ⟨hPm, hP⟩ := hsmul (measurable_fixedRows_cutoff H η) fun x ↦
    abs_le.mpr ⟨by linarith [(fixedRows_cutoff_mem H η x).1], (fixedRows_cutoff_mem H η x).2⟩
  have h₁ := hq.op_sub hχm hPm hχ hP
  have h₂ := hq.op_add hg₁m hg₂m hg₁ hg₂
  have e₁ : (fun x ↦ graphJoinSignedCutoff H x • T x - carrierP σ₁ (H / η) x • T x) =
      fun x ↦ g₁ x + g₂ x := by
    funext x
    rw [← sub_smul]
    exact (indicator_self_add_compl_apply s (fun x ↦ m x • T x) x).symm
  -- the second part is separated from the support of the symbol
  have h₃ : FixedRowsLe (weylFourierOp volume q g₂) (fixedRowsMass * (C * (1 / c₁) * H) * a) := by
    refine (fixedRows_kernel (hq.measurable_kernel hg₂m) hTa (by positivity) fun x z ↦ ?_).2
    have hz := japaneseBracket_pos z
    have hw := fixedRows_inv_nonneg z 4
    rw [norm_mul]
    by_cases hx : x - z ∈ s
    · rw [show g₂ (x - z) = 0 from indicator_of_notMem (notMem_compl_iff.mpr hx) _, norm_zero, mul_zero]
      positivity
    by_cases h0 : q z (x - (1 / 2 : ℝ) • z) = 0
    · rw [h0, norm_zero, zero_mul]
      positivity
    have h₄ := hs' _ _ h0
    have h₅ : H * J (x - z) ≤ c₁ / 2 := not_lt.mp hx
    have h₆ : J (x - (1 / 2 : ℝ) • z) ≤ J (x - z) + 1 / 2 * J z := by
      have h := japaneseBracket_add_le (x - z) ((1 / 2 : ℝ) • z)
      rw [show x - z + (1 / 2 : ℝ) • z = x - (1 / 2 : ℝ) • z by module, norm_smul,
        Real.norm_of_nonneg (by norm_num)] at h
      linarith [norm_le_japaneseBracket z]
    have h₇ : 1 ≤ 1 / c₁ * (H * J z) := by
      have := mul_le_mul_of_nonneg_left h₆ hH
      rw [one_div, inv_mul_eq_div, one_le_div hc₁]
      linarith
    refine mul_le_mul ?_ ((norm_indicator_le_norm_self _ _).trans
      ((hm₁ (x - z)).trans_eq (one_mul _))) (norm_nonneg _) (by positivity)
    calc
      _ ≤ C * (J z ^ (8 : ℕ))⁻¹ * (1 / c₁ * (H * J z)) := (hq.norm_le _ _).trans
        (le_mul_of_one_le_right (mul_nonneg hC (fixedRows_inv_nonneg z 8)) h₇)
      _ = C * (1 / c₁) * H * (J z ^ 1 * (J z ^ (8 : ℕ))⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (fixedRows_weight_le (by norm_num)) (by positivity)
  have h₈ := (hq.op_le hg₁m hg₁).2.add h₃
  rw [one_mul] at h₈
  refine h₈.congr ?_
  rw [e₁] at h₁
  filter_upwards [h₁, h₂] with x hx₁ hx₂
  rw [← hx₁, hx₂]

end FixedRowsAmp

end NLW
