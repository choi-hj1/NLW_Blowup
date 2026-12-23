module

public import NLW.Acoustic.OuterSlowStartRead

/-! # Small dependence on the angles at a direction

Proposition 4.3(iv) and Section 4.5, for the proof of (4.34). This module contains only the
statement that a potential on a graph, and twice its height derivative, are equal to their means
over the angles up to `ε ^ N` at a direction. -/

public section

open scoped ContDiff

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint

/-- At the direction `y`, for all angles, the potential `G` on the graph `s = t` of `height` and twice its height
derivative differ from their means over the angles of period one by at most `ε ^ N`. -/
@[expose] def OuterSlowStartQuietAt (ε t : ℝ) (N : ℕ) (height G : Phys → ℝ) (y : UnitSphere) : Prop :=
  ∀ θ : Angles,
    |G (height (t, (θ, (y : Space))), (θ, (y : Space))) - outerSlowStartPotential t height G y| ≤ ε ^ N ∧
    |2 * fderiv ℝ G (height (t, (θ, (y : Space))), (θ, (y : Space))) (1, (0, 0), 0) - outerSlowStartVelocity t height G y| ≤ ε ^ N

end NLW
