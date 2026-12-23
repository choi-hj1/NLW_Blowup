module

public import NLW.Radial.JoinedLinearBaseDense
import NLW.Radial.JoinedLinearBridgeNorm
import NLW.Radial.JoinedLinearDefsBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The inverse of the unperturbed joined operator at every order

Section 5.6 (the base case `P₁ = 0`, `E = 0`). The a priori estimate of order `j` on smooth joined
fields is a hypothesis of this file, `BaseEstimate`. With the injectivity on smooth joined fields,
which the estimate of order zero gives, and the resulting density of their sources, it gives the
inverse as a bounded map from the joined sources of order `j` to the joined fields of order `j`,
with the same estimate for every weight. It maps the source of a smooth joined field to this field,
the inverses of different orders are compatible, and for `1 ≤ j` the equation holds.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

variable (q : JoinedParams)

section Norms

variable {A B : Type*} [Fintype A] [Fintype B] {i₀ : Option UnitSphere}

theorem continuous_slotNorm (i : Option UnitSphere) : Continuous
    (q.slotNorm i : JoinedLinearSlots A B (q.ballMeasure i₀) (q.outerMeasure i₀) → ℝ) := by
  unfold slotNorm seedJoinedCenterNorm
  exact continuous_finsetSum _ fun s _ => ((q.reweight i₀ i s).continuous.comp
    (PiLp.continuous_apply 2 _ s)).norm

theorem slotNorm_nonneg (i : Option UnitSphere)
    (u : JoinedLinearSlots A B (q.ballMeasure i₀) (q.outerMeasure i₀)) : 0 ≤ q.slotNorm i u :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem slotNorm_zero (i : Option UnitSphere) :
    q.slotNorm i (0 : JoinedLinearSlots A B (q.ballMeasure i₀) (q.outerMeasure i₀)) = 0 :=
  Finset.sum_eq_zero fun s _ => by
    change ‖q.reweight i₀ i s 0‖ = 0
    rw [map_zero, norm_zero]

private theorem norm_lpToLp_self {X : Type*} [MeasurableSpace X] {μ : Measure X} {c : ENNReal}
    (hc : c ≠ ⊤) (h : μ ≤ c • μ) (u : Lp ℝ 2 μ) :
    ‖(Lp.LpToLpOfMeasureLeSMul hc h : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) u‖ = ‖u‖ :=
  congrArg norm (Lp.ext (Lp.coeFn_LpToLpOfMeasureLeSMul hc h u))

/-- The Hilbert norm of the slots is bounded by the norm with the weight of their measure. -/
theorem norm_le_slotNorm (u : JoinedLinearSlots A B (q.ballMeasure i₀) (q.outerMeasure i₀)) :
    ‖u‖ ≤ q.slotNorm i₀ u := by
  have h : q.slotNorm i₀ u = ∑ s, ‖u s‖ := Finset.sum_congr rfl fun s _ => by
    match s with
    | Sum.inl a => exact norm_lpToLp_self ENNReal.ofReal_ne_top (q.ballMeasure_le i₀ i₀) _
    | Sum.inr b => exact norm_lpToLp_self ENNReal.ofReal_ne_top (q.outerMeasure_le i₀ i₀) _
  rw [h, PiLp.norm_eq_of_L2]
  exact Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _,
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩

/-- The norm with any weight is bounded by the Hilbert norm of the slots. -/
theorem exists_slotNorm_le (i : Option UnitSphere) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ u : JoinedLinearSlots A B (q.ballMeasure i₀) (q.outerMeasure i₀), q.slotNorm i u ≤ C * ‖u‖ :=
        by
  refine ⟨∑ s : A ⊕ B, ‖q.reweight i₀ i s‖, Finset.sum_nonneg fun _ _ => norm_nonneg _,
    fun u => ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => ((q.reweight i₀ i s).le_opNorm _).trans ?_
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u s) (norm_nonneg _)

end Norms

/-- The a priori estimate of order `j` with the constant `C` for the unperturbed operator on smooth
joined fields, for every weight: `𝒳_j(z) ≤ C 𝒴_j(L_b f, L_x F)`. The slots are stored in the measure
of the center `i₀`. -/
@[expose] def BaseEstimate (j : ℕ) (i₀ : Option UnitSphere) (C : ℝ) : Prop :=
  ∀ (i : Option UnitSphere) (z : q.fieldSpace), q.fieldNorm i (q.fieldJet j i₀ z) ≤
    C * q.sourceNorm i (q.sourceJet j i₀ (q.smoothOperator 0 joinedLinearBaseSmall 0 0 z))

instance _root_.NLW.JoinedLinearBaseInverse.completeSpace_field (j : ℕ) (i₀ : Option UnitSphere) :
    CompleteSpace (q.Field j i₀) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The smooth joined fields as elements of the space of fields of order `j`. -/
@[expose] noncomputable def baseField (j : ℕ) (i₀ : Option UnitSphere) :
    q.fieldSpace →ₗ[ℝ] q.Field j i₀ := joinedHigherSourceOf (V := q.fieldSpace) (q.fieldJet j i₀)

/-- The inverse of the unperturbed operator on the sources of order `j`: the bounded extension of
the map which sends the source of a smooth joined field to this field. -/
@[expose] noncomputable def baseInverse (j : ℕ) (i₀ : Option UnitSphere) :
    q.Source j i₀ →L[ℝ] q.Field j i₀ := (q.baseField j i₀).extendOfNorm (q.baseSource j i₀)

variable {q}

private theorem seminorm_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} (hμ : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 μ)
    (f : joinedSmoothAlgebra E) : joinedWeightedSeminorm hμ f = 0 ↔ ∀ᵐ z ∂μ, (f : E → ℝ) z = 0 := by
  rw [joinedWeightedSeminorm_apply, norm_eq_zero, Lp.eq_zero_iff_ae_eq_zero]
  constructor
  · intro h
    filter_upwards [h, (hμ f).coeFn_toLp] with z h₁ h₂
    rw [← h₂, h₁]
    rfl
  · intro h
    filter_upwards [h, (hμ f).coeFn_toLp] with z h₁ h₂
    rw [h₂, h₁]
    rfl

/-- The estimate of order zero for one weight gives the injectivity on smooth joined fields. -/
theorem BaseEstimate.injective {i₀ : Option UnitSphere} {C : ℝ} (h : q.BaseEstimate 0 i₀ C) :
    q.BaseInjective := by
  intro z hz hb ho
  have h₁ := h none ⟨z, hz⟩
  have h₂ : q.sourceNorm none (q.sourceJet 0 i₀ (q.baseOperator z)) = 0 := by
    rw [q.sourceNorm_sourceJet_zero, (seminorm_eq_zero_iff _ _).2 hb,
      (seminorm_eq_zero_iff _ _).2 ho, add_zero]
  change _ ≤ C * q.sourceNorm none (q.sourceJet 0 i₀ (q.baseOperator z)) at h₁
  rw [h₂, mul_zero, q.fieldNorm_fieldJet_zero] at h₁
  let N : Option (Option (Fin 3)) → ℝ := fun a =>
    joinedWeightedSeminorm (q.ballMeasure_memLp none) (q.ballComponent a z.1)
  let N' : Option (Option (Option (Fin 3))) → ℝ := fun b =>
    joinedWeightedSeminorm (q.outerMeasure_memLp none) (q.outerComponent b z.2)
  have hN (a) : 0 ≤ N a := apply_nonneg _ _
  have hN' (b) : 0 ≤ N' b := apply_nonneg _ _
  have h₃ : ∑ a, N a + ∑ b, N' b ≤ 0 := h₁
  have h₄ : N none ≤ ∑ a, N a := Finset.single_le_sum (fun a _ => hN a) (Finset.mem_univ none)
  have h₅ : 0 ≤ ∑ b, N' b := Finset.sum_nonneg fun b _ => hN' b
  have h₆ : N none = 0 := le_antisymm (by linarith) (hN none)
  exact (seminorm_eq_zero_iff (q.ballMeasure_memLp none) z.1).1 h₆

section Inverse

variable {j : ℕ} {i₀ : Option UnitSphere} {C : ℝ}

theorem BaseEstimate.exists_norm_le (h : q.BaseEstimate j i₀ C) :
    ∃ D : ℝ, ∀ z : q.fieldSpace, ‖q.baseField j i₀ z‖ ≤ D * ‖q.baseSource j i₀ z‖ := by
  obtain ⟨D, hD, hDu⟩ := q.exists_slotNorm_le (A := JoinedLinearWord (Fin 2 ⊕ Fin 3) j)
    (B := JoinedLinearWord (Option (Fin 2 ⊕ Fin 3)) j) (i₀ := i₀) i₀
  refine ⟨|C| * D, fun z => ?_⟩
  have h₁ : ‖q.baseField j i₀ z‖ ≤ q.fieldNorm i₀ (q.fieldJet j i₀ z) := q.norm_le_slotNorm _
  refine (h₁.trans (h i₀ z)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self C) (hDu _) (q.slotNorm_nonneg _ _) (abs_nonneg C)

/-- The inverse sends the source of a smooth joined field to this field. -/
theorem baseInverse_baseSource (hinj : q.BaseInjective) (h : q.BaseEstimate j i₀ C)
    (z : q.fieldSpace) : q.baseInverse j i₀ (q.baseSource j i₀ z) = q.baseField j i₀ z :=
  LinearMap.extendOfNorm_eq (denseRange_baseSource j i₀ hinj) h.exists_norm_le z

/-- The inverse satisfies the estimate of order `j` for every weight. -/
theorem fieldNorm_baseInverse_le (hinj : q.BaseInjective) (h : q.BaseEstimate j i₀ C)
    (i : Option UnitSphere) (g : q.Source j i₀) :
    q.fieldNorm i (q.baseInverse j i₀ g : q.FieldSlots j i₀) ≤
      C * q.sourceNorm i (g : q.SourceSlots j i₀) := by
  refine (denseRange_baseSource j i₀ hinj).induction_on
    (p := fun g => q.fieldNorm i (q.baseInverse j i₀ g : q.FieldSlots j i₀) ≤
      C * q.sourceNorm i (g : q.SourceSlots j i₀)) g (isClosed_le ?_ ?_) fun z => ?_
  · exact (q.continuous_slotNorm i).comp (continuous_subtypeVal.comp (q.baseInverse j
      i₀).continuous)
  · exact continuous_const.mul ((q.continuous_slotNorm i).comp continuous_subtypeVal)
  · rw [baseInverse_baseSource hinj h]
    exact h i z

/-- The inverse is the only bounded map which sends the sources of smooth joined fields to these
fields. -/
theorem eq_baseInverse (hinj : q.BaseInjective) (h : q.BaseEstimate j i₀ C)
    {G : q.Source j i₀ →L[ℝ] q.Field j i₀}
    (hG : ∀ z, G (q.baseSource j i₀ z) = q.baseField j i₀ z) : G = q.baseInverse j i₀ :=
  ContinuousLinearMap.coeFn_injective ((denseRange_baseSource j i₀ hinj).equalizer G.continuous
    (q.baseInverse j i₀).continuous (funext fun z => (hG z).trans
      (baseInverse_baseSource hinj h z).symm))

/-- The inverses of different orders are compatible. -/
theorem lowerField_baseInverse {j' : ℕ} {C' : ℝ} (hjj' : j' ≤ j) (hinj : q.BaseInjective)
    (h : q.BaseEstimate j i₀ C) (h' : q.BaseEstimate j' i₀ C') (g : q.Source j i₀) :
    q.lowerField hjj' i₀ (q.baseInverse j i₀ g) = q.baseInverse j' i₀ (q.lowerSource hjj' i₀ g) :=
        by
  refine (denseRange_baseSource j i₀ hinj).induction_on
    (p := fun g => q.lowerField hjj' i₀ (q.baseInverse j i₀ g) =
      q.baseInverse j' i₀ (q.lowerSource hjj' i₀ g)) g (isClosed_eq ?_ ?_) fun z => ?_
  · exact (q.lowerField hjj' i₀).continuous.comp (q.baseInverse j i₀).continuous
  · exact (q.baseInverse j' i₀).continuous.comp (q.lowerSource hjj' i₀).continuous
  · have h₁ : q.lowerSource hjj' i₀ (q.baseSource j i₀ z) = q.baseSource j' i₀ z :=
      Subtype.ext (q.lowerSourceSlots_jet hjj' i₀ (q.baseOperator z))
    rw [baseInverse_baseSource hinj h, h₁, baseInverse_baseSource hinj h']
    exact Subtype.ext (q.lowerFieldSlots_jet hjj' i₀ z)

/-- Section 5.1, (5.8) for `P₁ = 0` and `E = 0`: for `1 ≤ j` the inverse of order `j` solves the
equation among the slots of order `j - 1`. -/
theorem operator_baseInverse (hj : 1 ≤ j) (hinj : q.BaseInjective) (h : q.BaseEstimate j i₀ C)
    (g : q.Source j i₀) : q.operator 0 joinedLinearBaseSmall j i₀ (q.baseInverse j i₀ g) =
      (q.lowerSource (Nat.sub_le j 1) i₀ g : q.SourceSlots (j - 1) i₀) := by
  refine (denseRange_baseSource j i₀ hinj).induction_on
    (p := fun g => q.operator 0 joinedLinearBaseSmall j i₀ (q.baseInverse j i₀ g) =
      (q.lowerSource (Nat.sub_le j 1) i₀ g : q.SourceSlots (j - 1) i₀)) g
        (isClosed_eq ?_ ?_) fun z => ?_
  · exact (q.operator 0 joinedLinearBaseSmall j i₀).continuous.comp (q.baseInverse j i₀).continuous
  · exact continuous_subtypeVal.comp (q.lowerSource (Nat.sub_le j 1) i₀).continuous
  · rw [baseInverse_baseSource hinj h]
    exact (q.operator_fieldJet 0 joinedLinearBaseSmall hj i₀ z).trans
      (q.lowerSourceSlots_jet (Nat.sub_le j 1) i₀ (q.baseOperator z)).symm

/-- If the estimate of order zero holds on smooth joined fields, then for `1 ≤ j` it holds for all
the fields of order `j`. It gives the uniqueness of the solution. -/
theorem fieldNorm_lowerField_le (hj : 1 ≤ j) (h : q.BaseEstimate 0 i₀ C) (u : q.Field j i₀)
    (i : Option UnitSphere) :
    q.fieldNorm i (q.lowerField (Nat.zero_le j) i₀ u : q.FieldSlots 0 i₀) ≤ C * q.sourceNorm i
      (q.lowerSourceSlots (Nat.zero_le (j - 1)) i₀ (q.operator 0 joinedLinearBaseSmall j i₀ u)) :=
          by
  refine (denseRange_joinedHigherSourceOf (V := q.fieldSpace) (q.fieldJet j i₀)).induction_on
    (p := fun u => q.fieldNorm i (q.lowerField (Nat.zero_le j) i₀ u : q.FieldSlots 0 i₀) ≤
      C * q.sourceNorm i (q.lowerSourceSlots (Nat.zero_le (j - 1)) i₀
        (q.operator 0 joinedLinearBaseSmall j i₀ u))) u (isClosed_le ?_ ?_) fun z => ?_
  · exact (q.continuous_slotNorm i).comp (continuous_subtypeVal.comp
      (q.lowerField (Nat.zero_le j) i₀).continuous)
  · exact continuous_const.mul ((q.continuous_slotNorm i).comp
      ((q.lowerSourceSlots (Nat.zero_le (j - 1)) i₀).continuous.comp
        (q.operator 0 joinedLinearBaseSmall j i₀).continuous))
  · rw [q.operator_fieldJet 0 joinedLinearBaseSmall hj i₀ z, q.lowerSourceSlots_jet, coe_lowerField]
    change q.fieldNorm i (q.lowerFieldSlots (Nat.zero_le j) i₀ (q.fieldJet j i₀ z)) ≤ _
    rw [q.lowerFieldSlots_jet]
    exact h i z

end Inverse

end JoinedParams

end NLW
