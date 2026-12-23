module

public import NLW.Acoustic.OuterPhaseExpandClose
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Tactic.Linarith

/-! # A function is close to itself

The description of the phase of an exact solution is stated for functions close to a reference. For the
reference itself the closeness is trivial.
-/

public section

open scoped ContDiff

namespace NLW

local notation "Phys" => ℝ × (ℝ × ℝ) × Space

private theorem word_zero (J : ℝ) (w : List AcousticMixedLetter) :
    dampingAmbientWord J (fun _ : Phys ↦ (0 : ℝ)) w = fun _ ↦ 0 := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    funext q
    change fderiv ℝ (dampingAmbientWord J (fun _ : Phys ↦ (0 : ℝ)) w) q _ = 0
    rw [ih]
    simp

/-- A function which is twice differentiable at a point is close to itself there. -/
theorem outerChartBudget_close_self {J ε : ℝ} (hε : 0 ≤ ε) {G : Phys → ℝ} {x : Phys}
    (hG : ContDiffAt ℝ 2 G x) : OuterPhaseExpandClose J ε G G x := by
  refine ⟨hG, fun w _ _ ↦ ?_⟩
  simp only [sub_self, word_zero, norm_zero]
  exact pow_nonneg hε 5

end NLW
