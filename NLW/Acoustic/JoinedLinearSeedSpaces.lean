module

public import NLW.Acoustic.JoinedLinearSeedSup
public import NLW.Radial.JoinedLinearDefsInjective
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The spaces of the linear theory of the seed

Section 6.1. The high source space consists of the joined sources of order `m`, and the low one of
the slots of order zero, both with the supremum of the localized norms. The core is the closed space
of joined fields of order `m`. An operator on fields of order `32` acts on all slots of order `m`
through the orthogonal projection to the core; its values on the core do not depend on this
extension.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace NLW

local notation "Letters" => Fin 2 ⊕ Fin 3

namespace JoinedParams

section Self

variable {A B : Type} [Fintype A] [Fintype B] {i₀ : Option UnitSphere}

private theorem norm_lpToLp_self {X : Type*} [MeasurableSpace X] {μ : Measure X} {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (h : μ ≤ c • μ) (u : Lp ℝ 2 μ) :
    ‖(Lp.LpToLpOfMeasureLeSMul hc h : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) u‖ = ‖u‖ :=
  congrArg norm (Lp.ext (Lp.coeFn_LpToLpOfMeasureLeSMul hc h u))

omit [Fintype A] [Fintype B] in
/-- Reweighting a slot to the center in whose measure it is stored does not change its norm. -/
theorem norm_reweight_self (q : JoinedParams) (s : A ⊕ B)
    (u : Lp ℝ 2 (joinedLinearMeasure (q.ballMeasure i₀) (q.outerMeasure i₀) s)) :
    ‖q.reweight i₀ i₀ s u‖ = ‖u‖ := by
  match s with
  | Sum.inl a => exact norm_lpToLp_self ENNReal.ofReal_ne_top (q.ballMeasure_le i₀ i₀) u
  | Sum.inr b => exact norm_lpToLp_self ENNReal.ofReal_ne_top (q.outerMeasure_le i₀ i₀) u

/-- The sum of the norms of the slots is at most their number times the Hilbert norm. -/
theorem slotNorm_self_le (q : JoinedParams)
    (u : JoinedLinearSlots A B (q.ballMeasure i₀) (q.outerMeasure i₀)) :
    q.slotNorm i₀ u ≤ Fintype.card (A ⊕ B) * ‖u‖ := by
  refine (Finset.sum_le_sum fun s _ => (q.norm_reweight_self s (u s)).le.trans
    (PiLp.norm_apply_le u s)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Self

section Sources

variable (q : JoinedParams) (j : ℕ) (y₀ : UnitSphere)

/-- The slots of order `j` of the sources with the supremum of the localized norms. -/
abbrev SupSourceSlots : Type := q.SupSlots (JoinedLinearWord Letters j)
  (JoinedLinearWord (Option Letters) j) y₀

/-- The joined sources of order `j`, stored in the measure of the center `y₀`, with the supremum of
the localized norms. -/
@[expose] noncomputable def SupSource : Submodule ℝ (q.SupSourceSlots j y₀) :=
  (q.Source j (some y₀)).comap (q.ofSup _ _ y₀).toLinearMap

/-- A source with the supremum norm as a source with the Hilbert norm. -/
@[expose] noncomputable def ofSupSource : q.SupSource j y₀ →L[ℝ] q.Source j (some y₀) :=
  ((q.ofSup _ _ y₀).comp (q.SupSource j y₀).subtypeL).codRestrict (q.Source j (some y₀)) fun h => h.2

variable {q j y₀}

theorem sourceNorm_ofSupSource_le (y : UnitSphere) (h : q.SupSource j y₀) :
    q.sourceNorm (some y) (q.ofSupSource j y₀ h : q.SourceSlots j (some y₀)) ≤ ‖h‖ :=
  slotNorm_ofSup_le y (h : q.SupSourceSlots j y₀)

variable (q j y₀)

/-- A source as an element of the low source space. -/
@[expose] noncomputable def lowSource : q.Source j (some y₀) →L[ℝ] q.SupSourceSlots 0 y₀ :=
  (q.toSup _ _ y₀).comp ((q.Source 0 (some y₀)).subtypeL.comp (q.lowerSource (Nat.zero_le j) (some y₀)))

theorem lowSource_apply (h : q.Source j (some y₀)) : q.lowSource j y₀ h =
    q.toSup _ _ y₀ (q.lowerSourceSlots (Nat.zero_le j) (some y₀) (h : q.SourceSlots j (some y₀))) := rfl

end Sources

section Core

variable (q : JoinedParams) (j : ℕ) (i₀ : Option UnitSphere)

theorem isClosed_field : IsClosed (q.Field j i₀ : Set (q.FieldSlots j i₀)) :=
  Submodule.isClosed_topologicalClosure _

instance JoinedLinearSeedSpaces.completeSpace_field : CompleteSpace (q.Field j i₀) :=
  (q.isClosed_field j i₀).completeSpace_coe

/-- The orthogonal projection of the slots to the space of joined fields. -/
@[expose] noncomputable def coreProjection : q.FieldSlots j i₀ →L[ℝ] q.Field j i₀ :=
  (q.Field j i₀).orthogonalProjectionOnto

theorem coreProjection_coe (u : q.Field j i₀) :
    q.coreProjection j i₀ (u : q.FieldSlots j i₀) = u :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u

variable (y₀ : UnitSphere)

/-- An operator on fields of order `32`, as an operator on all slots of order `m` with values in the
low source space. -/
@[expose] noncomputable def slotOperator {m : ℕ} (hm : 32 ≤ m)
    (A : q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)) :
    q.FieldSlots m (some y₀) →L[ℝ] q.SupSourceSlots 0 y₀ :=
  (q.toSup _ _ y₀).comp (A.comp ((q.lowerField hm (some y₀)).comp (q.coreProjection m (some y₀))))

theorem slotOperator_coe {m : ℕ} (hm : 32 ≤ m)
    (A : q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)) (u : q.Field m (some y₀)) :
    q.slotOperator y₀ hm A (u : q.FieldSlots m (some y₀)) =
      q.toSup _ _ y₀ (A (q.lowerField hm (some y₀) u)) := by
  change q.toSup _ _ y₀ (A (q.lowerField hm (some y₀) (q.coreProjection m (some y₀) _))) = _
  rw [coreProjection_coe]

end Core

end JoinedParams

end NLW
