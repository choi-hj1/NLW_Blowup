module

public import NLW.Acoustic.FiniteNonlinearTopOrder

public section

namespace NLW

open Filter Topology

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter

theorem exists_finiteAcoustic_limit_words
    {I : Set ℝ} {J R : ℝ} {m : ℕ} {degree : ℕ → ℕ}
    (u : (n : ℕ) → ℝ → shiftedAcousticTrial (degree n))
    (G : ℝ → C(X, Fin 6 → ℝ))
    (hG : TendstoUniformlyOn
      (fun n t => shiftedAcousticTrialArrayLift (degree n) (u n t)) G atTop I)
    (hR : ∀ n t, t ∈ I → shiftedProjectedWordNorm J m (u n t) ≤ R) :
    (∀ t ∈ I, Tendsto (fun n => (u n t : H)) atTop
      (𝓝 (shiftedAcousticArrayToL2 (G t)))) ∧
    (∀ t ∈ I, FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G t)) R) ∧
    ∃ y : ℝ → List Letter → H, ∀ t ∈ I, ∀ w, w.length ≤ m →
      HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G t)) (y t w) := by
  have hlim : ∀ t ∈ I, Tendsto (fun n => (u n t : H)) atTop
      (𝓝 (shiftedAcousticArrayToL2 (G t))) := by
    intro t ht
    simpa only [Function.comp_def, shiftedAcousticArrayToL2_trial] using!
      (shiftedAcousticArrayToL2.continuous.tendsto (G t)).comp (hG.tendsto_at ht)
  have hbound : ∀ t ∈ I,
      FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G t)) R := by
    intro t ht
    apply finiteAcousticWordBound_of_tendsto (hlim t ht)
    refine Eventually.of_forall fun n =>
      ⟨fun w => (graphTangentialWord
        (shiftedAcousticTrialTangentialDeriv (degree n) J) w (u n t) : H), ?_, ?_⟩
    · intro w _
      exact hasShiftedAcousticTangentialWord_trial (degree n) J w (u n t)
    · exact hR n t ht
  classical
  let y : ℝ → List Letter → H := fun t =>
    if ht : t ∈ I then (hbound t ht).choose else 0
  refine ⟨hlim, hbound, y, ?_⟩
  intro t ht w hw
  have hyt : y t = (hbound t ht).choose := dite_eq_left ht
  rw [hyt]
  exact (hbound t ht).choose_spec.1 w hw

end NLW
