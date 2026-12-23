module

public import NLW.Acoustic.OuterPhaseWave
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The numerical constant of the phase expansions

Theorem 2 (Section 6.4): the constants of the wave sizes are numerical. One constant is used in the
inward region, in the transition and on the outgoing charts, since the errors in `OuterPhaseNear`
are measured against it.
-/

public section

noncomputable section

namespace NLW

variable {ι : Type*} {c c' Λ M δ : ℝ} {s : Finset ι} {w : ι → OuterPhaseWave}

/-- The numerical constant of all regions, `491520³`. -/
@[expose] def outerPhaseExpandConst : ℝ := 491520 ^ 3

theorem le_outerPhaseExpandConst : 655360 ^ 2 ≤ outerPhaseExpandConst := by
  unfold outerPhaseExpandConst
  norm_num

theorem one_le_outerPhaseExpandConst : 1 ≤ outerPhaseExpandConst :=
  (by norm_num : (1 : ℝ) ≤ 655360 ^ 2).trans le_outerPhaseExpandConst

/-- The sizes of the waves with a larger constant. -/
theorem OuterPhaseWaveSize.outerPhaseExpand_mono (h : OuterPhaseWaveSize c Λ M δ s w) (hc : c ≤ c')
    (hΛ : 0 < Λ) (hM : 0 < M) (hδ : 0 ≤ δ) : OuterPhaseWaveSize c' Λ M δ s w :=
  ⟨h.card, fun i hi ↦ (h.slope i hi).trans hc, fun i hi ↦ (h.radial i hi).trans (by gcongr),
    fun i hi ↦ (h.space i hi).trans (by gcongr), fun i hi ↦ (h.amplitude i hi).trans (by gcongr),
    fun i hi ↦ (h.velocity i hi).trans (by gcongr)⟩

end NLW
