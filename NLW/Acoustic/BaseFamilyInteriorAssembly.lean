module

public import NLW.Acoustic.BaseFamilyInteriorReadout
public import NLW.Acoustic.BaseFamilyInteriorShell
public import NLW.Acoustic.GraphTrialSeedFamilyAssembly
import Mathlib.Tactic.Ring

/-! # The conjugated outer field of a slot vector

Section 5.1, (5.2). Two linear readouts of a slot vector are given, one on the ball and one on the
shell. The field on the cover is the ball readout, translated by `H / ε` times the clock vector and
multiplied by the amplitude `d`, for `κ ≥ K / 2`, and the shell readout for `κ < K / 2`. This module
contains the definition and its additivity. No equation and no estimate is proved here.
-/

public section

noncomputable section

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Cover" => Angles × ℝ × Space
local notation "Torus[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂)

/-- The conjugated outer field of a slot vector `u`: for `κ ≥ K / 2` it is
`d κ` times the ball readout at the angles translated by `-(H κ / ε) • Ω` and at
the point `sinh ξ(κ) • y`, and for `κ < K / 2` it is the shell readout. -/
@[expose] def seedInteriorField {V : Type*} [AddCommGroup V] [Module ℝ V] {L₁ L₂ : ℝ}
    (α L K ε : ℝ) (Ω : Angles) (H d : ℝ → ℝ)
    (read : V →ₗ[ℝ] (Torus[L₁,L₂] × Space → ℝ))
    (shell : V →ₗ[ℝ] (Torus[L₁,L₂] × ℝ × Space → ℝ)) (u : V) : Cover → ℝ :=
  graphTrialSeedLift (graphTrialSeedPolar α L (K / 2) ε Ω H d (read u) (shell u))

/-- The conjugated outer field of a difference of slot vectors is the difference
of the fields. -/
theorem seedInteriorField_sub {V : Type*} [AddCommGroup V] [Module ℝ V] {L₁ L₂ : ℝ}
    (α L K ε : ℝ) (Ω : Angles) (H d : ℝ → ℝ)
    (read : V →ₗ[ℝ] (Torus[L₁,L₂] × Space → ℝ))
    (shell : V →ₗ[ℝ] (Torus[L₁,L₂] × ℝ × Space → ℝ)) (u v : V) (q : Cover) :
    seedInteriorField α L K ε Ω H d read shell (u - v) q =
      seedInteriorField α L K ε Ω H d read shell u q -
        seedInteriorField α L K ε Ω H d read shell v q := by
  simp only [seedInteriorField, graphTrialSeedLift, graphTrialSeedPolar, map_sub, Pi.sub_apply]
  split_ifs <;> ring

end NLW
