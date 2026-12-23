module

public import NLW.Acoustic.GraphJoinFailureSequence

import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.AdjointEnergy
import NLW.Acoustic.GraphJoinEnlargedBall
import NLW.Acoustic.GraphJoinRealizedLarge
import NLW.Acoustic.VanishCloseFixedRowsRealized
import NLW.Acoustic.VanishCloseLowActualRebase
import NLW.Acoustic.VanishCloseLowActualShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The tests of the failure sequence at a common origin of time

Step 2 of the proof of Theorem 5 (the translation of the time) and (8.1). The failure sequence is
given after the translations by `s n`. The coefficients of the trial are those of the graph only
after the time `a`, so the low system is used from the later of the two times. The tests themselves,
before the translations, have the bounds which the low system needs.

* `GraphJoinFailureSequence.lowActualStart`: the later of the two times.
* `GraphJoinFailureSequence.lowActual_tests`: the properties of the tests.
* `GraphJoinFailureSequence.lowActual_residual`: the residual for the frozen profiles.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3

private theorem scalarL2Norm_rebase {X : Type*} [TopologicalSpace X] [MeasureSpace X] [BorelSpace X]
    [SFinite (volume : Measure X)] (s : ℝ) (f : ℝ × X → ℂ) :
    scalarL2Norm (f ∘ adjointTimeRebase s) = scalarL2Norm f := by
  unfold scalarL2Norm
  rw [Measure.volume_eq_prod]
  congr 1
  exact (measurePreserving_adjointTimeRebase volume s).integral_comp
    (adjointTimeRebase s).toMeasurableEquiv.measurableEmbedding (fun z ↦ ‖f z‖ ^ 2)

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}

section General

variable {F : ℝ → AdjointProfiles 3 (2 * Real.pi)} {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F g)

/-- The later of the origin of the member `n` and the start of the graph. -/
@[expose] def lowActualStart (n : ℕ) : ℝ := max (S.s n) a

/-- The tests of the failure sequence before the translations: regularity, supports, the bounds of the norms, and the
scale at the start. -/
theorem lowActual_tests (hδ : 0 ≤ δ) :
    (∀ n, ContDiff ℝ ∞ (levelCoordinateTest (S.u n)) ∧ HasCompactSupport (levelCoordinateTest (S.u n)) ∧
      ∀ x ∈ tsupport (levelCoordinateTest (S.u n)), x.2 ∈ graphJoinTestBall outer) ∧
    (∀ n, ∀ x ∈ tsupport (levelCoordinateTest (S.u n)), S.lowActualStart n < x.1) ∧
    (∀ n, adjointBracketNorm (levelCoordinateTest (S.u n)) ≤ 1) ∧
    Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (S.u n))) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ carrierScale (S.h n) δ (S.lowActualStart n)) atTop (𝓝 0) := by
  have hv (n : ℕ) : IsAdjointTest (graphJoinTestBall outer)
      (levelCoordinateTest (S.u n) ∘ adjointTimeRebase (S.s n)) := (S.mem n).2.2.1
  have hback (n : ℕ) : levelCoordinateTest (S.u n) =
      (levelCoordinateTest (S.u n) ∘ adjointTimeRebase (S.s n)) ∘ (adjointTimeRebase (S.s n)).symm := by
    rw [comp_assoc, Homeomorph.self_comp_symm, comp_id]
  have hsupp (n : ℕ) (x : CT) (hx : x ∈ tsupport (levelCoordinateTest (S.u n))) :
      0 < x.1 - S.s n ∧ x.2 ∈ graphJoinTestBall outer := by
    refine (hv n).2.2 (x.1 - S.s n, x.2) ?_
    rw [tsupport_comp_eq_preimage]
    have he : adjointTimeRebase (S.s n) ((x.1 - S.s n, x.2) : CT) = x := by
      rw [adjointTimeRebase_apply]
      exact Prod.ext (sub_add_cancel _ _) rfl
    exact (congrArg (· ∈ tsupport (levelCoordinateTest (S.u n))) he).mpr hx
  refine ⟨fun n ↦ ⟨?_, ?_, fun x hx ↦ (hsupp n x hx).2⟩, fun n x hx ↦ max_lt ?_ ?_, fun n ↦ ?_, ?_, ?_⟩
  · have he : ((adjointTimeRebase (S.s n)).symm : CT → CT) = fun x ↦ (x.1 - S.s n, x.2) :=
      funext fun x ↦ adjointTimeRebase_symm_apply (S.s n) x
    rw [hback n, he]
    exact (hv n).1.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  · rw [hback n]
    exact (hv n).2.1.comp_homeomorph _
  · linarith only [(hsupp n x hx).1]
  · exact not_not.1 fun hn ↦ levelCoordinateTest_notMem_tsupport (S.u n) hn x.2 hx
  · have h₁ : adjointLargeNorm (carrierScale (carrierScale (S.h n) δ (S.s n)) δ)
      (levelCoordinateTest (S.u n) ∘ adjointTimeRebase (S.s n)) = 1 := (S.mem n).2.2.2
    have h₂ : adjointBracketNorm (levelCoordinateTest (S.u n) ∘ adjointTimeRebase (S.s n)) =
        adjointBracketNorm (levelCoordinateTest (S.u n)) :=
      scalarL2Norm_rebase (S.s n) (rowsBracketField (levelCoordinateTest (S.u n)))
    unfold adjointLargeNorm at h₁
    rw [h₂] at h₁
    linarith only [h₁, scalarL2Norm_nonneg (scalarTimeDeriv (levelCoordinateTest (S.u n) ∘ adjointTimeRebase (S.s n))),
      show 0 ≤ adjointInverseScaleNorm (carrierScale (carrierScale (S.h n) δ (S.s n)) δ)
        (levelCoordinateTest (S.u n) ∘ adjointTimeRebase (S.s n)) from scalarL2Norm_nonneg _]
  · exact S.tendsto_l2.congr fun n ↦ scalarL2Norm_rebase (S.s n) _
  · refine squeeze_zero (fun n ↦ (mul_pos (S.mem n).1.1 (Real.exp_pos _)).le) (fun n ↦ ?_) S.tendsto_freq
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (S.mem n).1.1.le
    exact mul_le_mul_of_nonpos_left (le_max_left _ _) (neg_nonpos.mpr hδ)

end General

/-- The residual of the tests of the failure sequence for the physical coefficients, if the profiles are the frozen
profiles of these coefficients. -/
theorem lowActual_residual {B : ℝ → Fin 3 → ST → ℝ} {d : ℝ → Fin 3 → Fin 3 → ST → ℝ} {W : ℝ → ST → ℝ}
    {V : ℝ → ℝ} {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ} (hδ : δ ≠ 0)
    (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp
      (fun h ↦ graphJoinFrozenProfiles δ h (B h) (d h) (W h) V) g) :
    Tendsto (fun n ↦ scalarL2Norm (scalarShiftedOperator (fun i ↦ B (S.h n) i ∘ levelPhysicalCoordinates)
      (fun i j ↦ d (S.h n) i j ∘ levelPhysicalCoordinates)
      (graphJoinPhysicalPotential (S.h n) δ (W (S.h n)) V ∘ levelPhysicalCoordinates) S.cStar
        (levelCoordinateTest (S.u n)))) atTop (𝓝 0) := by
  refine S.tendsto_residual.congr fun n ↦ ?_
  rw [graph_join_realized_large_operator_time_rebase hδ (S.mem n).1.1 (B (S.h n)) (d (S.h n)) (W (S.h n)) V (S.s n)
    S.cStar (levelCoordinateTest (S.u n))]
  exact scalarL2Norm_rebase (S.s n) _

end GraphJoinFailureSequence

end NLW
