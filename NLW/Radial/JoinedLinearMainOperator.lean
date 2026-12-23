module

public import NLW.Radial.JoinedLinearBaseInverse
public import NLW.Radial.JoinedLinearMainEstimate
import NLW.Radial.JoinedLinearDefsBound

/-! # The operator on the fields of order `j` with values in the slots of order zero

Section 5.6. The regularized operator is the unperturbed one plus a part which is linear in the
coefficients `(P₁, E)`. An operator on smooth joined fields which is bounded from the jets of order
`j` to the slots of order zero has a bounded extension to the fields of order `j`. The file collects
the properties of this extension: it is determined by the smooth fields, additive, compatible for
different orders, and for the operator without averages it is the partitioned operator `q.operator`,
lowered to order zero. For `κ ≥ K` it is given by the first formula in (5.8) if the two formulas of
`E` agree on the overlap (`JoinedSmallOperator.LineTransition q`; theorem `lineOperator_ball` in
`NLW.Acoustic.JoinedLinearLineOperator`). -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

variable (q : JoinedParams)

/-- The unperturbed operator with the part of the coefficients is the regularized operator. -/
theorem baseOperator_add_coefficientPart (P₁ : Smooth) (E : JoinedSmallOperator) (τ : ℝ) :
    q.baseOperator + q.coefficientPart P₁ E τ 0 = q.smoothOperator P₁ E τ 0 :=
  LinearMap.ext fun z => by
    rw [q.smoothOperator_eq_add P₁ E τ 0 z, q.smoothOperator_zero, ← q.baseOperator_apply]
    rfl

/-- The regularized operator is affine in the coefficients. -/
theorem smoothOperator_eq_base_add_smul (P₁ : Smooth) (E : JoinedSmallOperator) (s τ : ℝ)
    (z : Ball × Smooth) : q.smoothOperator (s • P₁) (s • E) τ 0 z =
      q.baseOperator z + s • q.coefficientPart P₁ E τ 0 z := by
  rw [q.smoothOperator_smul, q.smoothOperator_zero, ← q.baseOperator_apply]

section Extension

variable {q} {j : ℕ} {i₀ : Option UnitSphere}

/-- The bounded extension to the fields of order `j` of an operator on smooth joined fields, with
values in the slots of order zero of the sources. It is determined by the operator when this is
bounded in the norm of the jets. -/
@[expose] noncomputable def closedOperator (q : JoinedParams)
    (M : Ball × Smooth →ₗ[ℝ] Ball × Smooth) (j : ℕ) (i₀ : Option UnitSphere) :
    q.Field j i₀ →L[ℝ] q.SourceSlots 0 i₀ :=
  joinedLinearExtend (V := q.fieldSpace) (q.fieldJet j i₀)
    (q.sourceJet 0 i₀ ∘ₗ M ∘ₗ q.fieldSpace.subtype)

/-- The operator is bounded from the jets of order `j` to the slots of order zero. -/
@[expose] def IsJetBounded (q : JoinedParams) (M : Ball × Smooth →ₗ[ℝ] Ball × Smooth) (j : ℕ)
    (i₀ : Option UnitSphere) : Prop :=
  ∃ C : ℝ, ∀ z : q.fieldSpace, ‖q.sourceJet 0 i₀ (M z)‖ ≤ C * ‖q.fieldJet j i₀ z‖

theorem closedOperator_baseField {M : Ball × Smooth →ₗ[ℝ] Ball × Smooth} (h : q.IsJetBounded M j i₀)
    (z : q.fieldSpace) : q.closedOperator M j i₀ (q.baseField j i₀ z) = q.sourceJet 0 i₀ (M z) := by
  obtain ⟨C, h⟩ := h
  exact joinedLinearExtend_jet (V := q.fieldSpace) h z

theorem norm_closedOperator_le {M : Ball × Smooth →ₗ[ℝ] Ball × Smooth} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z : q.fieldSpace, ‖q.sourceJet 0 i₀ (M z)‖ ≤ C * ‖q.fieldJet j i₀ z‖) :
    ‖q.closedOperator M j i₀‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun u =>
    norm_joinedLinearExtend_le (V := q.fieldSpace) h u

theorem denseRange_baseField (q : JoinedParams) (j : ℕ) (i₀ : Option UnitSphere) :
    DenseRange (q.baseField j i₀) :=
  denseRange_joinedHigherSourceOf (V := q.fieldSpace) (q.fieldJet j i₀)

/-- Two bounded maps on the fields of order `j` which agree on the smooth joined fields are
equal. -/
theorem field_clm_ext {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A B : q.Field j i₀ →L[ℝ] W} (h : ∀ z, A (q.baseField j i₀ z) = B (q.baseField j i₀ z)) :
    A = B :=
  ContinuousLinearMap.coeFn_injective ((q.denseRange_baseField j i₀).equalizer A.continuous
    B.continuous (funext h))

theorem IsJetBounded.add {M M' : Ball × Smooth →ₗ[ℝ] Ball × Smooth} (h : q.IsJetBounded M j i₀)
    (h' : q.IsJetBounded M' j i₀) : q.IsJetBounded (M + M') j i₀ := by
  obtain ⟨C, h⟩ := h
  obtain ⟨C', h'⟩ := h'
  refine ⟨C + C', fun z => ?_⟩
  rw [add_mul]
  change ‖q.sourceJet 0 i₀ (M z + M' z)‖ ≤ _
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (h z) (h' z))

theorem IsJetBounded.sub {M M' : Ball × Smooth →ₗ[ℝ] Ball × Smooth} (h : q.IsJetBounded M j i₀)
    (h' : q.IsJetBounded M' j i₀) : q.IsJetBounded (M - M') j i₀ := by
  obtain ⟨C, h⟩ := h
  obtain ⟨C', h'⟩ := h'
  refine ⟨C + C', fun z => ?_⟩
  rw [add_mul]
  change ‖q.sourceJet 0 i₀ (M z - M' z)‖ ≤ _
  rw [map_sub]
  exact (norm_sub_le _ _).trans (add_le_add (h z) (h' z))

theorem closedOperator_sub {M M' : Ball × Smooth →ₗ[ℝ] Ball × Smooth} (h : q.IsJetBounded M j i₀)
    (h' : q.IsJetBounded M' j i₀) :
    q.closedOperator (M - M') j i₀ = q.closedOperator M j i₀ - q.closedOperator M' j i₀ :=
  field_clm_ext fun z => by
    rw [closedOperator_baseField (h.sub h')]
    change q.sourceJet 0 i₀ (M z - M' z) = q.closedOperator M j i₀ _ - q.closedOperator M' j i₀ _
    rw [closedOperator_baseField h, closedOperator_baseField h', map_sub]

/-- The bounded extensions for different orders are compatible. -/
theorem closedOperator_lowerField {M : Ball × Smooth →ₗ[ℝ] Ball × Smooth} {j' : ℕ} (hjj' : j' ≤ j)
    (h : q.IsJetBounded M j i₀) (h' : q.IsJetBounded M j' i₀) (u : q.Field j i₀) :
    q.closedOperator M j' i₀ (q.lowerField hjj' i₀ u) = q.closedOperator M j i₀ u := by
  have h₁ : (q.closedOperator M j' i₀).comp (q.lowerField hjj' i₀) = q.closedOperator M j i₀ :=
    field_clm_ext fun z => by
      have h₂ : q.lowerField hjj' i₀ (q.baseField j i₀ z) = q.baseField j' i₀ z :=
        Subtype.ext (q.lowerFieldSlots_jet hjj' i₀ z)
      change q.closedOperator M j' i₀ (q.lowerField hjj' i₀ (q.baseField j i₀ z)) = _
      rw [h₂, closedOperator_baseField h', closedOperator_baseField h]
  exact congrArg (fun A : q.Field j i₀ →L[ℝ] q.SourceSlots 0 i₀ => A u) h₁

/-- For `1 ≤ j` the operator without averages is bounded on the jets of order `j`. -/
theorem isJetBounded_smoothOperator (q : JoinedParams) (P₁ : Smooth) (E : JoinedSmallOperator)
    (hj : 1 ≤ j) (i₀ : Option UnitSphere) : q.IsJetBounded (q.smoothOperator P₁ E 0 0) j i₀ := by
  obtain ⟨C, hC, h⟩ := q.exists_norm_operatorJet_le P₁ E hj i₀
  obtain ⟨D, hD, hDu⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ u, ‖q.lowerSourceSlots (Nat.zero_le (j - 1)) i₀ u‖ ≤
      D * ‖u‖ := ⟨_, norm_nonneg _, fun u => ContinuousLinearMap.le_opNorm _ u⟩
  refine ⟨D * C, fun z => ?_⟩
  rw [← q.lowerSourceSlots_jet (Nat.zero_le (j - 1)) i₀, mul_assoc]
  exact (hDu _).trans (mul_le_mul_of_nonneg_left (h z) hD)

/-- For `1 ≤ j` the bounded extension is the partitioned operator `q.operator P₁ E`, lowered to the
slots of order zero. The first formula in (5.8), for `κ ≥ K`, needs in addition `E.LineTransition q`
(`lineOperator_ball`). -/
theorem closedOperator_smoothOperator (q : JoinedParams) (P₁ : Smooth) (E : JoinedSmallOperator)
    (hj : 1 ≤ j) (i₀ : Option UnitSphere) (u : q.Field j i₀) :
    q.closedOperator (q.smoothOperator P₁ E 0 0) j i₀ u =
      q.lowerSourceSlots (Nat.zero_le (j - 1)) i₀ (q.operator P₁ E j i₀ u) := by
  have h : q.closedOperator (q.smoothOperator P₁ E 0 0) j i₀ =
      (q.lowerSourceSlots (Nat.zero_le (j - 1)) i₀).comp (q.operator P₁ E j i₀) :=
    field_clm_ext fun z => by
      change _ = q.lowerSourceSlots (Nat.zero_le (j - 1)) i₀ (q.operator P₁ E j i₀ _)
      rw [closedOperator_baseField (q.isJetBounded_smoothOperator P₁ E hj i₀)]
      refine Eq.trans ?_ (congrArg _ (q.operator_fieldJet P₁ E hj i₀ z)).symm
      exact (q.lowerSourceSlots_jet (Nat.zero_le (j - 1)) i₀ _).symm
  exact congrArg (fun A : q.Field j i₀ →L[ℝ] q.SourceSlots 0 i₀ => A u) h

end Extension

end JoinedParams

end NLW
