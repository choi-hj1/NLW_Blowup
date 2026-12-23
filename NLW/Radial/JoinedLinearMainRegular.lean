module

public import NLW.Radial.JoinedLinearMainOperator
import NLW.Radial.ApriorSolve

/-! # The solution of the regularized problem

Proposition 5.3, step 2 of the proof (`τ > 0`). Let `V` be a perturbation of the unperturbed
operator which maps smooth joined fields to smooth joined sources and which is bounded in the norms
of order `j`, without loss of derivatives. This is the case of the averaged perturbation of positive
width. If the a priori estimate of order `j` holds for the operators with `s V`, `0 ≤ s ≤ 1`, on
smooth joined fields, then the equation with `V` has a bounded solution operator on the sources of
order `j`, with the same estimate for every weight. No compactness is used. -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

instance _root_.NLW.JoinedLinearMainRegular.completeSpace_source (q : JoinedParams) (j : ℕ)
    (i₀ : Option UnitSphere) : CompleteSpace (q.Source j i₀) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

variable {q : JoinedParams} {j : ℕ} {i₀ : Option UnitSphere}

/-- Proposition 5.3, step 2 of the proof, `τ > 0`: the perturbed equation is solved on the sources
of order `j`, with the a priori estimate of order `j` for every weight. -/
theorem exists_solve_perturbed (hinj : q.BaseInjective) {V : Ball × Smooth →ₗ[ℝ] Ball × Smooth}
    (hV : ∀ z ∈ q.fieldSpace, V z ∈ q.sourceSpace) {C D : ℝ} (hC : 0 ≤ C)
    (hb : ∀ z : q.fieldSpace, ‖q.sourceJet j i₀ (V z)‖ ≤ D * ‖q.fieldJet j i₀ z‖)
    (hest : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (i : Option UnitSphere) (z : q.fieldSpace),
      q.fieldNorm i (q.fieldJet j i₀ z) ≤
        C * q.sourceNorm i (q.sourceJet j i₀ (q.baseOperator z + s • V z)))
    (h₀ : q.IsJetBounded (q.baseOperator + V) j i₀) :
    ∃ S : q.Source j i₀ →L[ℝ] q.Field j i₀,
      (∀ (i : Option UnitSphere) (g : q.Source j i₀), q.fieldNorm i (S g : q.FieldSlots j i₀) ≤
        C * q.sourceNorm i (g : q.SourceSlots j i₀)) ∧
      ∀ g : q.Source j i₀, q.closedOperator (q.baseOperator + V) j i₀ (S g) =
        q.lowerSourceSlots (Nat.zero_le j) i₀ g := by
  have hbase : q.BaseEstimate j i₀ C := fun i z => by
    have h := hest 0 ⟨le_rfl, zero_le_one⟩ i z
    rwa [zero_smul, add_zero] at h
  let G := q.baseInverse j i₀
  have hG (z : q.fieldSpace) : G (q.baseSource j i₀ z) = q.baseField j i₀ z :=
    baseInverse_baseSource hinj hbase z
  let f : q.fieldSpace →ₗ[ℝ] q.Source j i₀ :=
    joinedHigherSourceOf (V := q.sourceSpace) (q.smoothSourceJet j i₀) ∘ₗ
      (V ∘ₗ q.fieldSpace.subtype).codRestrict q.sourceSpace fun z => hV z z.2
  have hf (z : q.fieldSpace) : (f z : q.SourceSlots j i₀) = q.sourceJet j i₀ (V z) := rfl
  let T : q.Field j i₀ →L[ℝ] q.Source j i₀ :=
    joinedLinearExtend (V := q.fieldSpace) (q.fieldJet j i₀) f
  have hT (z : q.fieldSpace) : T (q.baseField j i₀ z) = f z :=
    joinedLinearExtend_jet (V := q.fieldSpace) (C := D) hb z
  -- the source of a smooth field for the coefficient `s`
  have hsource (s : ℝ) (z : q.fieldSpace) :
      ((q.baseSource j i₀ z + s • T (G (q.baseSource j i₀ z)) : q.Source j i₀) :
        q.SourceSlots j i₀) = q.sourceJet j i₀ (q.baseOperator z + s • V z) := by
    rw [hG, hT, map_add, map_smul]
    rfl
  have hdense := denseRange_baseSource j i₀ hinj
  obtain ⟨D', hD', hDu⟩ := q.exists_slotNorm_le (A := JoinedLinearWord (Fin 2 ⊕ Fin 3) j)
    (B := JoinedLinearWord (Option (Fin 2 ⊕ Fin 3)) j) (i₀ := i₀) i₀
  obtain ⟨S, hS, -⟩ := exists_solve_of_apriori G T (K := C * D') (mul_nonneg hC hD') hdense
    fun s hs y hy => by
      obtain ⟨z, rfl⟩ := hy
      have h₁ : ‖G (q.baseSource j i₀ z)‖ ≤ q.fieldNorm i₀ (q.fieldJet j i₀ z) := by
        rw [hG]
        exact q.norm_le_slotNorm _
      refine (h₁.trans (hest s hs i₀ z)).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC
      rw [← hsource s z]
      exact hDu _
  refine ⟨G.comp S, fun i g => ?_, fun g => ?_⟩
  · -- the estimate with the weight `i` for all sources `y` in place of the smooth ones
    have h₁ (y : q.Source j i₀) : q.fieldNorm i (G y : q.FieldSlots j i₀) ≤
        C * q.sourceNorm i ((y + T (G y) : q.Source j i₀) : q.SourceSlots j i₀) := by
      refine hdense.induction_on (p := fun y => q.fieldNorm i (G y : q.FieldSlots j i₀) ≤
        C * q.sourceNorm i ((y + T (G y) : q.Source j i₀) : q.SourceSlots j i₀)) y
          (isClosed_le ?_ ?_) fun z => ?_
      · exact (q.continuous_slotNorm i).comp (continuous_subtypeVal.comp G.continuous)
      · exact continuous_const.mul ((q.continuous_slotNorm i).comp (continuous_subtypeVal.comp
          (continuous_id.add (T.continuous.comp G.continuous))))
      · have h₂ := hsource 1 z
        rw [one_smul, one_smul] at h₂
        rw [h₂, hG]
        have h₃ := hest 1 ⟨zero_le_one, le_rfl⟩ i z
        rwa [one_smul] at h₃
    have h₂ := h₁ (S g)
    rwa [hS g] at h₂
  · have h₁ (y : q.Source j i₀) : q.closedOperator (q.baseOperator + V) j i₀ (G y) =
        q.lowerSourceSlots (Nat.zero_le j) i₀
          ((y + T (G y) : q.Source j i₀) : q.SourceSlots j i₀) := by
      refine hdense.induction_on (p := fun y => q.closedOperator (q.baseOperator + V) j i₀ (G y) =
        q.lowerSourceSlots (Nat.zero_le j) i₀
          ((y + T (G y) : q.Source j i₀) : q.SourceSlots j i₀)) y
          (isClosed_eq ?_ ?_) fun z => ?_
      · exact (q.closedOperator (q.baseOperator + V) j i₀).continuous.comp G.continuous
      · exact (q.lowerSourceSlots (Nat.zero_le j) i₀).continuous.comp (continuous_subtypeVal.comp
          (continuous_id.add (T.continuous.comp G.continuous)))
      · have h₂ := hsource 1 z
        rw [one_smul, one_smul] at h₂
        rw [h₂, hG, closedOperator_baseField h₀, q.lowerSourceSlots_jet]
        rfl
    have h₂ := h₁ (S g)
    rwa [hS g] at h₂

end JoinedParams

end NLW
