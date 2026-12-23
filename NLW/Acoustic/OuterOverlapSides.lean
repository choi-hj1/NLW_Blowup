module

public import NLW.Acoustic.OuterExactModelDisk
import Mathlib.Tactic.Linarith

/-! # The bounds of the comparison of two pieces, one piece at a time

Section 6.3, the comparison of the solutions on the packet charts, of the slow solution and of the
transition approximation with each other. The hypotheses `OuterExactModelTube` of the energy
estimate for two approximate solutions of the leading equation consist of pointwise bounds for each
of them and of bounds of the graphs, which involve only the first one.
-/

public section

open Set

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The bounds of one approximate solution `G` of the leading equation at the point `z` of the slab, read
on the graph of `h`: the velocity `2 G_κ` is between `1 / 2` and `2`, its height derivative is at most
`Λ`, and the residual of the leading equation is at most `δ`. -/
structure OuterOverlapSide (Q L : ℝ) (ν : Angles) (Λ δ : ℝ) (h G : Phys → ℝ) (z : Phys) : Prop where
  rate : outerExactModelRate Q h G z ∈ Icc (1 / 2) 2
  second : |2 * dampingAmbientWord Q G [none, none] (outerExactLift h z)| ≤ Λ
  residual : |outerExactModel Q L ν G (outerExactLift h z)| ≤ δ

/-- The bounds of the graphs of `h` at the point `z` of the slab, with the time coefficient of the approximate solution
`G`: the derivative of `h` in `t` is between `-2` and `-1 / 2`, the time coefficient is between `t / 4` and `4`, and the
square of the slope of the graphs is at most `t / 4`. -/
structure OuterOverlapGraph (Q : ℝ) (ν : Angles) (h G : Phys → ℝ) (z : Phys) : Prop where
  speed : dampingAmbientWord Q h [none] z ∈ Icc (-2) (-(1 / 2 : ℝ))
  mass : outerExactModelMass Q ν h G z ∈ Icc (z.1 / 4) 4
  slope : ∑ i : Fin 3, dampingAmbientWord Q h [some (.inr i)] z ^ 2 ≤ z.1 / 4

theorem OuterOverlapSide.mono {Q L : ℝ} {ν : Angles} {Λ Λ' δ δ' : ℝ} {h G : Phys → ℝ} {z : Phys}
    (H : OuterOverlapSide Q L ν Λ δ h G z) (hΛ : Λ ≤ Λ') (hδ : δ ≤ δ') : OuterOverlapSide Q L ν Λ' δ' h G z :=
  ⟨H.rate, H.second.trans hΛ, H.residual.trans hδ⟩

/-- The hypotheses of the energy estimate from the pointwise bounds of the two functions and of the graphs. -/
theorem OuterExactModelTube.of_sides {Q L : ℝ} {ν : Angles} {a b ρ Λ δ : ℝ} {p : UnitSphere} {h G₁ G₂ : Phys → ℝ}
    (hg : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), Q * ‖(y : Space) - p‖ < ρ →
      OuterOverlapGraph Q ν h G₁ (t, (θ, (y : Space))))
    (h₁ : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), Q * ‖(y : Space) - p‖ < ρ →
      OuterOverlapSide Q L ν Λ δ h G₁ (t, (θ, (y : Space))))
    (h₂ : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), Q * ‖(y : Space) - p‖ < ρ →
      OuterOverlapSide Q L ν Λ δ h G₂ (t, (θ, (y : Space)))) :
    OuterExactModelTube Q L ν a b ρ Λ δ p h G₁ G₂ where
  rate₁ t ht θ y hy := (h₁ t ht θ y hy).rate
  rate₂ t ht θ y hy := (h₂ t ht θ y hy).rate
  second₁ t ht θ y hy := (h₁ t ht θ y hy).second
  second₂ t ht θ y hy := (h₂ t ht θ y hy).second
  speed t ht θ y hy := (hg t ht θ y hy).speed
  mass t ht θ y hy := (hg t ht θ y hy).mass
  slope t ht θ y hy := (hg t ht θ y hy).slope
  equation₁ t ht θ y hy := (h₁ t ht θ y hy).residual
  equation₂ t ht θ y hy := (h₂ t ht θ y hy).residual

end NLW
