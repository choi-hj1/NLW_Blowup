module

public import NLW.Acoustic.JoinedLinearLineCoefficient
public import NLW.Radial.DirectionalLinearPart
public import NLW.Radial.JoinedLinearBaseInverse

import all NLW.Radial.JoinedLinearBaseInverse
import NLW.Radial.JoinedLinearDefsNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The unperturbed operator in the directional spaces

Section 5.6. At fixed parameters the unperturbed joined operator is bounded in `L²` by the
directional derivatives of order at most two of the field, since it contains only `D_a` (the
derivative in the slow time) and the frame on the ball and `∂_x`, `∂_Ω` and the rotations on the
outer interval. Its values on the smooth joined fields are dense in the space of the sources with
`m` directional derivatives, if it is injective on the smooth joined fields. This injectivity
follows from the basic estimate `DirectionalLinearBasic` with both coefficients zero.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

section Coefficients

variable {A I J : Type*} [CommRing A] [Algebra ℝ A] [Fintype I] [Fintype J]

/-- An operator given by coefficients in a family of fields is of order two. -/
theorem LineMultiplier.exists_apply_le {p : Seminorm ℝ A} (hp : LineMultiplier p)
    (e : LineCoefficients I A) (D : I → Derivation ℝ A A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u,
      p (e.apply D u) ≤ C * smallJet p D 2 u := by
  obtain ⟨C, hC, h⟩ := hp.second_order (D := D) e.two e.one e.zero 0
  refine ⟨C, hC, fun u => ?_⟩
  have h₁ := h u
  simp only [LinearMap.add_apply, LinearMap.sum_apply] at h₁
  exact h₁

/-- The derivatives along combinations with constant coefficients of a family of fields are bounded by
the derivatives along the family. -/
theorem exists_smallJet_combination_le (p : Seminorm ℝ A) {D : J → Derivation ℝ A A}
    {X : I → Derivation ℝ A A} (a : J → I → ℝ) (h : ∀ j u, D j u = ∑ i, a j i • X i u) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, smallJet p D k u ≤ C * smallJet p X k u := by
  induction k with
  | zero => exact ⟨1, zero_le_one, fun u => (one_mul _).ge⟩
  | succ k ih =>
    obtain ⟨C, hC, ih⟩ := ih
    refine ⟨1 + ∑ j, ∑ i, |a j i| * C, add_nonneg zero_le_one (sum_nonneg fun j _ =>
      sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) hC), fun u => ?_⟩
    rw [add_mul, one_mul, sum_mul]
    refine add_le_add (le_smallJet p X (k + 1) u) (sum_le_sum fun j _ => ?_)
    rw [h, sum_mul]
    refine (smallJet_sum_le _ _ _ _ _).trans (sum_le_sum fun i _ => ?_)
    rw [smallJet_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((ih (X i u)).trans (mul_le_mul_of_nonneg_left
      (smallJet_field_le p X k i u) hC)) (abs_nonneg _)

end Coefficients

namespace JoinedParams

variable (q : JoinedParams)

/-- The sum over the words is at most a multiple of the norm of the directional jet. -/
theorem exists_lineNorm_le (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Ball × Smooth,
    q.lineNorm k z ≤ C * ‖q.lineJet k z‖ := ⟨_, by positivity, fun z => q.lineNorm_le k z⟩

/-- At fixed parameters the unperturbed operator is bounded in `L²` by the directional derivatives of
order at most two. -/
theorem exists_baseOperator_line_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Ball × Smooth,
    q.lineNorm 0 (q.baseOperator z) ≤ C * q.lineNorm 2 z := by
  have hball : LineMultiplier (q.orderBall none) := by
    rw [q.orderBall_eq_radiusNorm]
    exact lineBall_multiplier _
  obtain ⟨C₁, hC₁, h₁⟩ := hball.exists_apply_le q.lineBallBase q.ballField
  obtain ⟨C₂, hC₂, h₂⟩ := (q.lineWindow_multiplier q.left q.right).exists_apply_le (q.lineOuterBase 0)
    q.outerField
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun z => ?_⟩
  have hB := q.lineBallNorm_nonneg 2 z.1
  have hO := q.lineOuterNorm_nonneg 2 z.2
  have e₁ : (q.baseOperator z).1 = q.lineBallBase.apply q.ballField z.1 := by
    rw [q.baseOperator_apply, q.lineBallBase_apply]
  have e₂ : (q.baseOperator z).2 = (q.lineOuterBase 0).apply q.outerField z.2 := by
    rw [q.baseOperator_apply, q.lineOuterBase_apply, zero_mul, map_zero, add_zero]
  change q.orderBall none (q.baseOperator z).1 + q.orderOuter none (q.baseOperator z).2 ≤
    (C₁ + C₂) * (q.lineBallNorm 2 z.1 + q.lineOuterNorm 2 z.2)
  rw [e₁, e₂]
  have k₁ : q.orderBall none (q.lineBallBase.apply q.ballField z.1) ≤ C₁ * q.lineBallNorm 2 z.1 := h₁ z.1
  have k₂ : q.orderOuter none ((q.lineOuterBase 0).apply q.outerField z.2) ≤
      C₂ * q.lineOuterNorm 2 z.2 := h₂ z.2
  linarith only [k₁, k₂, mul_nonneg hC₁ hO, mul_nonneg hC₂ hB, show
    (C₁ + C₂) * (q.lineBallNorm 2 z.1 + q.lineOuterNorm 2 z.2) = C₁ * q.lineBallNorm 2 z.1 +
      C₂ * q.lineOuterNorm 2 z.2 + C₁ * q.lineOuterNorm 2 z.2 + C₂ * q.lineBallNorm 2 z.1 by ring]

section Dense

/-- A smooth joined field as an element of the space of fields with `k` directional derivatives. -/
@[expose] noncomputable def lineBaseField (k : ℕ) : q.fieldSpace →ₗ[ℝ] q.LineField k :=
  joinedHigherSourceOf (V := q.fieldSpace) (q.lineFieldJet k)

/-- A smooth joined source as an element of the space of sources with `k` directional derivatives. -/
@[expose] noncomputable def lineSourceOf (k : ℕ) : q.sourceSpace →ₗ[ℝ] q.LineSource k :=
  joinedHigherSourceOf (V := q.sourceSpace) (q.lineSourceJet k)

/-- The value of the unperturbed operator on a smooth joined field, as an element of the space of
sources with `k` directional derivatives. -/
@[expose] noncomputable def lineBaseSource (k : ℕ) : q.fieldSpace →ₗ[ℝ] q.LineSource k :=
  q.lineSourceOf k ∘ₗ (q.baseOperator ∘ₗ q.fieldSpace.subtype).codRestrict q.sourceSpace
    fun z => q.baseOperator_mem_sourceSpace z.2

theorem coe_lineBaseSource (k : ℕ) (z : q.fieldSpace) :
    (q.lineBaseSource k z : q.LineSlots k) = q.lineJet k (q.baseOperator z) := rfl

theorem denseRange_lineBaseField (k : ℕ) : DenseRange (q.lineBaseField k) :=
  denseRange_joinedHigherSourceOf (V := q.fieldSpace) (q.lineFieldJet k)

instance _root_.NLW.DirectionalLinearSpace.completeSpace_source (k : ℕ) :
    CompleteSpace (q.LineSource k) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

instance _root_.NLW.DirectionalLinearSpace.completeSpace_field (k : ℕ) :
    CompleteSpace (q.LineField k) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private noncomputable def outerCombination : Option (Option (Fin 3)) → Option (Fin 2 ⊕ Fin 3) → ℝ
  | none, none => 1
  | some none, some (Sum.inl i) => if i = 0 then q.Ω.1 else q.Ω.2
  | some (some r), some (Sum.inr r') => if r = r' then 1 else 0
  | _, _ => 0

private theorem outerField_combination (j) (u : Smooth) :
    q.outerField j u = ∑ i, q.outerCombination j i • q.outerLetter i u := by
  rw [Fintype.sum_option, Fintype.sum_sum_type, Fin.sum_univ_two]
  rcases j with - | - | r
  · simp only [outerCombination, one_smul, zero_smul, sum_const_zero, add_zero]
    rfl
  · simp only [outerCombination, zero_smul, sum_const_zero, add_zero, zero_add, ite_true,
      one_ne_zero, ite_false]
    rfl
  · simp only [outerCombination, zero_smul, add_zero, zero_add, ite_smul, one_smul, sum_ite_eq,
      Finset.mem_univ, ite_true]
    rfl

private noncomputable def ballCombination : Option (Fin 3) → Fin 2 ⊕ Fin 3 → ℝ
  | none, Sum.inl i => if i = 0 then q.ε⁻¹ * q.Ω.1 else q.ε⁻¹ * q.Ω.2
  | some r, Sum.inr r' => if r = r' then 1 else 0
  | _, _ => 0

private theorem ballField_combination (j) (u : Ball) :
    q.ballField j u = ∑ i, q.ballCombination j i • joinedLinearBallLetter i u := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  rcases j with - | r
  · simp only [ballCombination, zero_smul, sum_const_zero, add_zero, ite_true, one_ne_zero, ite_false]
    exact ballTimeField_eq_letters q.ε q.Ω u
  · simp only [ballCombination, zero_smul, add_zero, zero_add, ite_smul, one_smul, sum_ite_eq,
      Finset.mem_univ, ite_true]
    rfl

/-- At fixed parameters the directional norm of a pair of functions is bounded by its norm with all
derivatives of the same order. -/
theorem exists_lineJet_le_sourceJet (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Ball × Smooth,
    ‖q.lineJet k z‖ ≤ C * ‖q.sourceJet k none z‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_smallJet_combination_le (q.orderBall none) q.ballCombination
    q.ballField_combination k
  obtain ⟨C₂, hC₂, h₂⟩ := exists_smallJet_combination_le (q.orderOuter none) q.outerCombination
    q.outerField_combination k
  refine ⟨C₁ * Fintype.card (JoinedLinearWord (Fin 2 ⊕ Fin 3) k) +
    C₂ * Fintype.card (JoinedLinearWord (Option (Fin 2 ⊕ Fin 3)) k), by positivity, fun z => ?_⟩
  have k₁ : smallJet (q.orderBall none) joinedLinearBallLetter k z.1 ≤
      Fintype.card (JoinedLinearWord (Fin 2 ⊕ Fin 3) k) * ‖q.sourceJet k none z‖ := by
    rw [smallJet_eq_sum_words]
    refine (Finset.sum_le_card_nsmul _ _ ‖q.sourceJet k none z‖ fun w _ => ?_).trans_eq ?_
    · exact (le_of_eq (congrArg norm (joinedLinearJet_inl _ _ _ _ z w)).symm).trans
        (norm_slot_le (q.sourceJet k none z) (Sum.inl w))
    · rw [Finset.card_univ, nsmul_eq_mul]
  have k₂ : smallJet (q.orderOuter none) q.outerLetter k z.2 ≤
      Fintype.card (JoinedLinearWord (Option (Fin 2 ⊕ Fin 3)) k) * ‖q.sourceJet k none z‖ := by
    rw [smallJet_eq_sum_words]
    refine (Finset.sum_le_card_nsmul _ _ ‖q.sourceJet k none z‖ fun w _ => ?_).trans_eq ?_
    · exact (le_of_eq (congrArg norm (joinedLinearJet_inr _ _ _ _ z w)).symm).trans
        (norm_slot_le (q.sourceJet k none z) (Sum.inr w))
    · rw [Finset.card_univ, nsmul_eq_mul]
  rw [add_mul, mul_assoc, mul_assoc]
  exact (q.norm_lineJet_le k z).trans (add_le_add ((h₁ z.1).trans (mul_le_mul_of_nonneg_left k₁ hC₁))
    ((h₂ z.2).trans (mul_le_mul_of_nonneg_left k₂ hC₂)))

/-- Section 5.6, in the directional norms: the values of the unperturbed operator on the smooth
joined fields are dense in the space of sources with `k` directional derivatives. The assumption is
the injectivity of this operator on smooth joined fields. -/
theorem denseRange_lineBaseSource (hinj : q.BaseInjective) (k : ℕ) : DenseRange (q.lineBaseSource k) := by
  obtain ⟨C, -, h⟩ := q.exists_lineJet_le_sourceJet k
  let Λ : q.Source k none →L[ℝ] q.LineSource k :=
    joinedLinearExtend (V := q.sourceSpace) (q.smoothSourceJet k none) (q.lineSourceOf k)
  have hΛ (g : q.sourceSpace) :
      Λ (joinedHigherSourceOf (V := q.sourceSpace) (q.smoothSourceJet k none) g) = q.lineSourceOf k g :=
    joinedLinearExtend_jet (V := q.sourceSpace) (C := C) (fun g => h g) g
  have hd : DenseRange Λ := by
    refine (denseRange_joinedHigherSourceOf (V := q.sourceSpace) (q.lineSourceJet k)).mono ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨_, hΛ g⟩
  refine (hd.comp (denseRange_baseSource k none hinj) Λ.continuous).mono ?_
  rintro _ ⟨z, rfl⟩
  exact ⟨z, (hΛ _).symm⟩

end Dense

/-- The basic estimate `DirectionalLinearBasic` with both coefficients multiplied by zero, that is, for the
unperturbed operator, gives the injectivity of this operator on the smooth joined fields. -/
theorem _root_.NLW.DirectionalLinearBasic.baseInjective {q : JoinedParams} {P₁ : Smooth}
    {E : JoinedSmallOperator} {τ C₀ Cb : ℝ} {m : ℕ}
    (h : DirectionalLinearBasic q ((0 : ℝ) • P₁) ((0 : ℝ) • E) τ m C₀ Cb) : q.BaseInjective := by
  intro z hz hb ho
  have h₁ := h 0 (Nat.zero_le m) z hz
  rw [q.directionalOperator_smul, zero_smul, add_zero] at h₁
  have e₁ : q.orderBall none (q.baseOperator z).1 = 0 :=
    (seminorm_eq_zero_iff (q.ballMeasure_memLp none) _).2 hb
  have e₂ : q.orderOuter none (q.baseOperator z).2 = 0 :=
    (seminorm_eq_zero_iff (q.outerMeasure_memLp none) _).2 ho
  rw [e₁, e₂, mul_zero, mul_zero, add_zero] at h₁
  have h₂ : q.orderEnergy 49 none z = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h₁ q.eps_pos) (q.orderEnergy_nonneg 49 none z)
  have h₃ := orderBall_component_le q 49 none z none
  rw [h₂, mul_zero] at h₃
  have h₄ : q.orderBall none z.1 = 0 := le_antisymm h₃ (apply_nonneg _ _)
  exact (seminorm_eq_zero_iff (q.ballMeasure_memLp none) z.1).1 h₄

end JoinedParams

end NLW
