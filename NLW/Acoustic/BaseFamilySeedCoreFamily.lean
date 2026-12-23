module

public import NLW.Acoustic.BaseFamilySeedInputsField
public import NLW.Acoustic.BaseFamilySeedInputsPointwise

/-! # Regularity of the outer graph in the similarity coordinate

Proposition 6.1. A profile `U` on the cover which is of class `C^n` at every point with nonzero
direction variable gives, for each pair of angles, an outer similarity graph. This graph is of class
`C^n` in the angles and the similarity coordinate outside the closed ball of null height `K`. No
equation and no estimate is proved here.
-/

public section

noncomputable section

open scoped ContDiff

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space

/-- Section 6.1: let `0 < α`, `0 < L`, `0 < K`, `α L K ≤ 1 / 2`, `ε ≠ 0` and `n ≤ ∞`. If `U` is of
class `C^n` at every point of the cover whose direction variable is nonzero, the outer similarity
graph of `U` at the angles `θ`, at time zero, is of class `C^n` in `(θ, y)` for `‖y‖` greater than
the similarity radius of null height `K`. -/
theorem seedCore_outerGraph_regular {α L K ε : ℝ} (hα : 0 < α) (hL : 0 < L) (hK : 0 < K)
    (hscale : α * L * K ≤ 1 / 2) (hε : ε ≠ 0) (Ω : Angles) {n : ℕ∞ω} (hn : n ≤ ∞)
    {U : Cover → ℝ} (hU : ∀ q : Cover, q.2.2 ≠ 0 → ContDiffAt ℝ n U q) :
    ∀ z : Slow, interiorSimilarityRadius α L K < ‖z.2‖ →
      ContDiffAt ℝ n (fun z : Slow ↦ outerSimilarityGraph α L
        (fun q : Chart ↦ U (z.1, q.2)) (0, z.2)) z := by
  intro z hz
  have h := seed_outer_chart_regular (Ω := Ω)
    (P := U) (U := U) (H := fun _ ↦ 0) (d := fun _ ↦ 1) (Gb := fun _ ↦ 0)
    hn (mul_pos hα hL) hK hscale hε (fun _ ↦ one_ne_zero) hU z hz
  have he : (fun z : Slow ↦ outerSimilarityGraph α L
      (seedOuterGraph K ε Ω (fun _ ↦ z.1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
        (fun q ↦ U (z.1, q.2))
        (seedOuterLift K ε Ω (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) U U)) (0, z.2)) =
      fun z : Slow ↦ outerSimilarityGraph α L (fun q : Chart ↦ U (z.1, q.2)) (0, z.2) :=
    funext fun z ↦ congrArg (fun G ↦ outerSimilarityGraph α L G (0, z.2))
      (seedOuterGraph_seedOuterLift hε K Ω (fun _ ↦ z.1) _ _ _ U U (fun _ ↦ one_ne_zero))
  rwa [he] at h

end NLW
