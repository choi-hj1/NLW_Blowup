module

public import NLW.Acoustic.FinitePhysicalFrames
public import NLW.Acoustic.OuterExactWords
import all NLW.Acoustic.OuterDampingAmbient

/-! # Graphs which are simple up to a power of `ε`

Lemma 4.2(iii): away from the packets the graph is `1 - s + ε² c₀` up to `O(ε^∞)` with derivatives.
This is the condition at one point of the section, for a finite order and a finite power. It
concerns the height only and is the input for `OuterExactFlatGraph`.
-/

public section

open scoped ContDiff

namespace NLW

local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ

/-- The graph `κ = height (s, θ, y)` is the simple graph `κ = 1 - s + ε² c₀` up to `ε ^ N` at the
point `(t, θ, y)` with `y` on the unit sphere: the derivatives of the difference through order `n`,
in the evolution parameter, the two angles of period one and the three rotations divided by `J`, are
at most `ε ^ N` there. All letters are tangent to the sphere, so that only the values of the height
on the sphere near the point matter. The derivatives in the evolution parameter have no weight. -/
@[expose] def OuterChartRefFlatHeight (ε c₀ J : ℝ) (n N : ℕ) (height : Phys → ℝ) (t : ℝ) (θ : Angles)
    (y : UnitSphere) : Prop :=
  ∀ w : List AcousticMixedLetter, w.length ≤ n →
    |dampingAmbientWord J (fun z : Phys ↦ height z - (1 - z.1 + ε ^ 2 * c₀)) w
      (t, (θ, (y : Space)))| ≤ ε ^ N

/-- A smaller order and a smaller power suffice. -/
theorem OuterChartRefFlatHeight.mono {ε c₀ J : ℝ} {n n' N N' : ℕ} {height : Phys → ℝ} {t : ℝ} {θ : Angles}
    {y : UnitSphere} (h : OuterChartRefFlatHeight ε c₀ J n N height t θ y) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hn : n' ≤ n) (hN : N' ≤ N) : OuterChartRefFlatHeight ε c₀ J n' N' height t θ y :=
  fun w hw ↦ (h w (hw.trans hn)).trans (pow_le_pow_of_le_one hε hε₁ hN)

end NLW
