module

public import NLW.Acoustic.OuterChartRefFlatHeight
public import NLW.Acoustic.OuterSlowGraphFrame
import NLW.Acoustic.OuterSlowWordLe
import Mathlib.Tactic.Ring

/-! # The difference to the simple graph from `OuterChartRefFlatHeight`

Lemma 4.2(iii): between the packets the graph equals `1 - s + ε² c₀` up to `O(ε^∞)` with fixed
derivatives. The condition `OuterChartRefFlatHeight` bounds the words of the difference `height - (1
- s + ε² c₀)`, which is `-outerSlowDefect`.
-/

public section

open scoped ContDiff

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

/-- For a smooth height the condition `OuterChartRefFlatHeight` gives the bounds of the words of
`outerSlowDefect`. -/
theorem OuterChartRefFlatHeight.abs_outerSlowDefect_le {ε c₀ J t : ℝ} {n N : ℕ} {height : Phys → ℝ}
    {θ : Angles} {y : UnitSphere} (h : OuterChartRefFlatHeight ε c₀ J n N height t θ y)
    (hh : ContDiff ℝ ∞ height) (w : List MixedLetter) (hw : w.length ≤ n) :
    |dampingAmbientWord J (outerSlowDefect ε c₀ height) w (t, (θ, (y : Space)))| ≤ ε ^ N := by
  have hs : ContDiff ℝ ∞ (fun z : Phys ↦ height z - (1 - z.1 + ε ^ 2 * c₀)) :=
    hh.sub ((contDiff_const.sub contDiff_fst).add contDiff_const)
  have h₁ : OuterSlowWordLe J n (t, (θ, (y : Space))) (ε ^ N)
      (fun z : Phys ↦ height z - (1 - z.1 + ε ^ 2 * c₀)) := ⟨hs, h⟩
  refine (h₁.neg.congr (v := outerSlowDefect ε c₀ height) fun z ↦ ?_).word_le w hw
  rw [outerSlowDefect]
  ring

end NLW
