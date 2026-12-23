module

public import NLW.Acoustic.OuterDampingSeedBase
public import NLW.Acoustic.BaseFamilySeedCoreFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The equation of the outer seed

Section 6.1. On the shell the outer seed is the tapered approximation plus `ε / 2` times the
correction in the null chart. The trial equation of Section 6.1 for the correction is the scaled
equation of the seed. The conjugation by the clock shift and by the amplitude, which enters the
norms of Section 5.1 through (5.2), cancels in the seed.

The results summarized here hold under the hypotheses of `dampingSeed_equation`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Torus[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂)

/-- The glued seed on the cover is the seed with the correction read directly
from the ball, where the amplitude `d` does not vanish. -/
theorem seedShellProfile_eq_dampingSeed {W : Type*} [AddCommGroup W] [Module ℝ W] {L₁ L₂ : ℝ}
    (α L K ε : ℝ) (Ω : Angles) (H d Gb : ℝ → ℝ) (Q : Cover → ℝ)
    (read : W →ₗ[ℝ] (Torus[L₁,L₂] × Space → ℝ)) (w : W) {q : Cover} (hd : d q.2.1 ≠ 0) :
    seedShellProfile K ε Ω H d Gb Q
        (seedInteriorField α L K ε Ω H d read (seedInputsShell α L ε Ω H d read) w) q =
      dampingSeed α L K ε Gb Q (graphTrialSeedLift (read w)) q := by
  have h := seedInteriorField_seedInputsShell α L K ε Ω H d read w q.1 hd q.2.2
  simp only [seedShellProfile, dampingSeed]
  rw [h]

/-- Section 6.1: a correction which satisfies the trial equation at a point with `κ > 0` at the
damping `δ`, and whose jets there lie in `seedChirpSegmentDomain`, gives a seed which solves the
scaled equation at that point. -/
theorem dampingSeed_equation {α L K ε δ : ℝ} {Ω : Angles} {g : ℝ → ℝ} {Q : Cover → ℝ}
    {R : Slow → ℝ} (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hε : 0 < ε) (hg : ContDiff ℝ ∞ g)
    (hR : ContDiff ℝ 2 R) (θ : Angles) {κ : ℝ} (hκ : 0 < κ) (y : UnitSphere)
    (hQ : ContDiffAt ℝ 2 Q (θ, κ, (y : Space)))
    (hshell : ∃ e : OrthonormalBasis (Fin 3) ℝ Space, e 0 = (y : Space) ∧
      let J := nullSphereRadius (α * L)
      let Ga := seedShellBase K ε Ω (seedRadialPotential α L g) Q θ
      let corr := seedInputsNullField α L ε Ω R θ
      let p := acousticOuterFirst (scaledAcousticGraphJet J Ga 0 κ y e)
      let p₂ := acousticOuterSecond (scaledAcousticGraphJet J Ga 0 κ y e)
      let v := acousticOuterFirst (scaledAcousticGraphJet J corr 0 κ y e)
      let v₂ := acousticOuterSecond (scaledAcousticGraphJet J corr 0 κ y e)
      ((κ, p), (0, v)) ∈ seedChirpSegmentDomain (outerSeedChirpDomain α L) (ε / 2) ∧
      (1 * (ε / 2)) * (outerSeedTrialOperator α L κ (ε / 2) p v v p₂ v₂ +
        δ * seedChirpCoefficient (outerSeedChirp α L) (ε / 2) 1 1 (κ, p) (0, v) (0, v)) =
          -1 * acousticOuterResidual α L κ 0 p p₂ +
            δ * seedChirpSource (outerSeedChirp α L) 1 1 (κ, p)) :
    scaledAcousticGraphRhs α L δ (fun s : Chart ↦
      dampingSeed α L K ε (seedRadialPotential α L g) Q R (s.1 • (ε⁻¹ • Ω) + θ, s.2)) 0 κ y = 0 := by
  obtain ⟨e, he, hseg, htrial⟩ := hshell
  have hbase : ContDiffAt ℝ 2 (seedShellBase K ε Ω (seedRadialPotential α L g) Q θ)
      (0, κ, (y : Space)) := contDiffAt_seedShellBase hα hL hK hg θ hκ fun _ ↦ hQ
  have hcorr : ContDiffAt ℝ 2 (seedInputsNullField α L ε Ω R θ) (0, κ, (y : Space)) :=
    contDiffAt_seedInputsNullField hα hL Ω (by simp) hR θ hκ
  exact scaledAcousticGraphRhs_eq_zero_of_shell_trial (α := α) (L := L) (δ := δ) e he
    (half_pos hε).ne' one_ne_zero hbase hcorr hseg htrial

end NLW
