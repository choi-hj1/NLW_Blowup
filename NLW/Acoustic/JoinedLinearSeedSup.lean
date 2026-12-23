module

public import NLW.Radial.JoinedLinearBaseInverse
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The slots with the supremum over the localized weights

Section 6.1. The trial ball of the seed uses the localized weights of all centers of the sphere, and
not the weight one. The slots of the joined norms, stored in the measure of one center `y₀`, are
given the norm `sup_y ‖·‖_y`. At fixed parameters each of these norms is bounded by the Hilbert norm
with a constant which does not depend on the center, so this is an equivalent norm. No bound of the
constant by a power of `ε` is claimed.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace NLW

namespace JoinedParams

variable {A B : Type} [Fintype A] [Fintype B] {i₀ : Option UnitSphere}

theorem slotNorm_add_le (q : JoinedParams) (i : Option UnitSphere)
    (u v : JoinedLinearSlots A B (q.ballMeasure i₀) (q.outerMeasure i₀)) :
    q.slotNorm i (u + v) ≤ q.slotNorm i u + q.slotNorm i v := by
  unfold slotNorm seedJoinedCenterNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [PiLp.add_apply, map_add]
  exact norm_add_le _ _

theorem slotNorm_smul (q : JoinedParams) (i : Option UnitSphere) (r : ℝ)
    (u : JoinedLinearSlots A B (q.ballMeasure i₀) (q.outerMeasure i₀)) :
    q.slotNorm i (r • u) = |r| * q.slotNorm i u := by
  unfold slotNorm seedJoinedCenterNorm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [PiLp.smul_apply, map_smul, norm_smul, Real.norm_eq_abs]

/-- The norm with any weight is bounded by the Hilbert norm of the slots, with one constant for all
centers. -/
theorem exists_slotNorm_le_uniform (q : JoinedParams) (A B : Type) [Fintype A] [Fintype B]
    (i₀ : Option UnitSphere) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Option UnitSphere)
      (u : JoinedLinearSlots A B (q.ballMeasure i₀) (q.outerMeasure i₀)), q.slotNorm i u ≤ C * ‖u‖ := by
  let c : ℝ := (ENNReal.ofReal q.weightRatio).toReal ^ (1 / (2 : ℝ≥0∞)).toReal
  have hc : 0 ≤ c := Real.rpow_nonneg ENNReal.toReal_nonneg _
  refine ⟨Fintype.card (A ⊕ B) * c, by positivity, fun i u => ?_⟩
  have h (s : A ⊕ B) : ‖q.reweight i₀ i s (u s)‖ ≤ c * ‖u‖ := by
    have h₁ : ‖q.reweight i₀ i s (u s)‖ ≤ c * ‖u s‖ := by
      match s with
      | Sum.inl a =>
        exact ContinuousLinearMap.le_of_opNorm_le _
          (Lp.norm_LpToLpOfMeasureLeSMul_le ENNReal.ofReal_ne_top (q.ballMeasure_le i i₀)) _
      | Sum.inr b =>
        exact ContinuousLinearMap.le_of_opNorm_le _
          (Lp.norm_LpToLpOfMeasureLeSMul_le ENNReal.ofReal_ne_top (q.outerMeasure_le i i₀)) _
    exact h₁.trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u s) hc)
  refine (Finset.sum_le_sum fun s _ => h s).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- The slots stored in the measure of the center `y₀`, for the supremum of the localized norms. -/
@[expose] def SupSlots (q : JoinedParams) (A B : Type) [Fintype A] [Fintype B] (y₀ : UnitSphere) : Type :=
  JoinedLinearSlots A B (q.ballMeasure (some y₀)) (q.outerMeasure (some y₀))

section Sup

variable {q : JoinedParams} {y₀ : UnitSphere}

noncomputable instance JoinedLinearSeedSup.addCommGroup : AddCommGroup (q.SupSlots A B y₀) :=
  inferInstanceAs (AddCommGroup (JoinedLinearSlots A B (q.ballMeasure (some y₀))
    (q.outerMeasure (some y₀))))

noncomputable instance JoinedLinearSeedSup.module : Module ℝ (q.SupSlots A B y₀) :=
  inferInstanceAs (Module ℝ (JoinedLinearSlots A B (q.ballMeasure (some y₀)) (q.outerMeasure (some y₀))))

/-- The identity from the slots with the Hilbert norm to the slots with the supremum norm. -/
@[expose] noncomputable def toSupₗ (q : JoinedParams) (A B : Type) [Fintype A] [Fintype B]
    (y₀ : UnitSphere) : JoinedLinearSlots A B (q.ballMeasure (some y₀)) (q.outerMeasure (some y₀)) ≃ₗ[ℝ]
      q.SupSlots A B y₀ := LinearEquiv.refl ℝ _

/-- The supremum over all centers of the localized norms. -/
@[expose] noncomputable def supNorm {i₀ : Option UnitSphere}
    (u : JoinedLinearSlots A B (q.ballMeasure i₀) (q.outerMeasure i₀)) : ℝ :=
  ⨆ y : UnitSphere, q.slotNorm (some y) u

theorem bddAbove_slotNorm (u : JoinedLinearSlots A B (q.ballMeasure i₀) (q.outerMeasure i₀)) :
    BddAbove (Set.range fun y : UnitSphere => q.slotNorm (some y) u) := by
  obtain ⟨C, -, h⟩ := q.exists_slotNorm_le_uniform A B i₀
  exact ⟨C * ‖u‖, by
    rintro _ ⟨y, rfl⟩
    exact h (some y) u⟩

theorem slotNorm_le_supNorm (y : UnitSphere)
    (u : JoinedLinearSlots A B (q.ballMeasure i₀) (q.outerMeasure i₀)) :
    q.slotNorm (some y) u ≤ q.supNorm u := le_ciSup (bddAbove_slotNorm u) y

theorem supNorm_nonneg (u : JoinedLinearSlots A B (q.ballMeasure i₀) (q.outerMeasure i₀)) :
    0 ≤ q.supNorm u := Real.iSup_nonneg fun _ => q.slotNorm_nonneg _ _

theorem supNorm_le {u : JoinedLinearSlots A B (q.ballMeasure i₀) (q.outerMeasure i₀)} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ y : UnitSphere, q.slotNorm (some y) u ≤ C) : q.supNorm u ≤ C :=
  Real.iSup_le h hC

/-- The Hilbert norm of the slots is bounded by the supremum norm, if the slots are stored in the
measure of a center. -/
theorem norm_le_supNorm (u : JoinedLinearSlots A B (q.ballMeasure (some y₀)) (q.outerMeasure (some y₀))) :
    ‖u‖ ≤ q.supNorm u := (q.norm_le_slotNorm u).trans (slotNorm_le_supNorm y₀ u)

/-- The supremum norm is an equivalent norm at fixed parameters. -/
theorem exists_supNorm_le (q : JoinedParams) (A B : Type) [Fintype A] [Fintype B]
    (i₀ : Option UnitSphere) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : JoinedLinearSlots A B (q.ballMeasure i₀) (q.outerMeasure i₀), q.supNorm u ≤ C * ‖u‖ := by
  obtain ⟨C, hC, h⟩ := q.exists_slotNorm_le_uniform A B i₀
  exact ⟨C, hC, fun u => supNorm_le (mul_nonneg hC (norm_nonneg u)) fun y => h (some y) u⟩

noncomputable instance JoinedLinearSeedSup.norm : Norm (q.SupSlots A B y₀) :=
  ⟨fun u => q.supNorm (i₀ := some y₀) ((q.toSupₗ A B y₀).symm u)⟩

theorem norm_toSupₗ (u : JoinedLinearSlots A B (q.ballMeasure (some y₀)) (q.outerMeasure (some y₀))) :
    ‖q.toSupₗ A B y₀ u‖ = q.supNorm u := rfl

/-- The supremum norm satisfies the axioms of a norm. -/
theorem supSlots_core : NormedSpace.Core ℝ (q.SupSlots A B y₀) where
  norm_nonneg u := supNorm_nonneg ((q.toSupₗ A B y₀).symm u)
  norm_smul r u := by
    change q.supNorm ((q.toSupₗ A B y₀).symm (r • u)) = ‖r‖ * q.supNorm ((q.toSupₗ A B y₀).symm u)
    rw [map_smul, supNorm, supNorm, Real.mul_iSup_of_nonneg (norm_nonneg r)]
    exact iSup_congr fun y => q.slotNorm_smul (some y) r _
  norm_triangle u v := by
    refine supNorm_le (add_nonneg (supNorm_nonneg ((q.toSupₗ A B y₀).symm u))
      (supNorm_nonneg ((q.toSupₗ A B y₀).symm v))) fun y => ?_
    rw [map_add]
    exact (q.slotNorm_add_le (some y) _ _).trans (add_le_add (slotNorm_le_supNorm y _)
      (slotNorm_le_supNorm y _))
  norm_eq_zero_iff u := by
    constructor
    · intro h
      have h₁ : ‖(q.toSupₗ A B y₀).symm u‖ ≤ 0 := (norm_le_supNorm _).trans_eq h
      exact (q.toSupₗ A B y₀).symm.map_eq_zero_iff.1 (norm_le_zero_iff.1 h₁)
    · rintro rfl
      change q.supNorm ((q.toSupₗ A B y₀).symm 0) = 0
      rw [map_zero]
      exact le_antisymm (supNorm_le le_rfl fun y => (q.slotNorm_zero (some y)).le) (supNorm_nonneg _)

noncomputable instance JoinedLinearSeedSup.normedAddCommGroup :
    NormedAddCommGroup (q.SupSlots A B y₀) := NormedAddCommGroup.ofCore supSlots_core

noncomputable instance JoinedLinearSeedSup.normedSpace : NormedSpace ℝ (q.SupSlots A B y₀) :=
  NormedSpace.ofCore supSlots_core

/-- The identity from the slots to the slots with the supremum norm, at fixed parameters. -/
@[expose] noncomputable def toSup (q : JoinedParams) (A B : Type) [Fintype A] [Fintype B] (y₀ : UnitSphere) :
    JoinedLinearSlots A B (q.ballMeasure (some y₀)) (q.outerMeasure (some y₀)) →L[ℝ] q.SupSlots A B y₀ :=
  LinearMap.mkContinuousOfExistsBound (q.toSupₗ A B y₀).toLinearMap (by
    obtain ⟨C, -, h⟩ := q.exists_supNorm_le A B (some y₀)
    exact ⟨C, h⟩)

/-- The identity from the slots with the supremum norm to the slots. -/
@[expose] noncomputable def ofSup (q : JoinedParams) (A B : Type) [Fintype A] [Fintype B] (y₀ : UnitSphere) :
    q.SupSlots A B y₀ →L[ℝ] JoinedLinearSlots A B (q.ballMeasure (some y₀)) (q.outerMeasure (some y₀)) :=
  LinearMap.mkContinuous (q.toSupₗ A B y₀).symm.toLinearMap 1 fun u => by
    rw [one_mul]
    exact norm_le_supNorm ((q.toSupₗ A B y₀).symm u)

theorem norm_toSup (u : JoinedLinearSlots A B (q.ballMeasure (some y₀)) (q.outerMeasure (some y₀))) :
    ‖q.toSup A B y₀ u‖ = q.supNorm u := rfl

theorem ofSup_toSup (u : JoinedLinearSlots A B (q.ballMeasure (some y₀)) (q.outerMeasure (some y₀))) :
    q.ofSup A B y₀ (q.toSup A B y₀ u) = u := rfl

theorem toSup_ofSup (u : q.SupSlots A B y₀) : q.toSup A B y₀ (q.ofSup A B y₀ u) = u := rfl

theorem toSup_injective : Function.Injective (q.toSup A B y₀) := fun u v h => by
  rw [← ofSup_toSup (q := q) u, h, ofSup_toSup]

theorem slotNorm_ofSup_le (y : UnitSphere) (u : q.SupSlots A B y₀) :
    q.slotNorm (some y) (q.ofSup A B y₀ u) ≤ ‖u‖ := slotNorm_le_supNorm y _

end Sup

end JoinedParams

end NLW
