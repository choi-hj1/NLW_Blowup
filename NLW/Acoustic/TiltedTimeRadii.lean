module

public import NLW.Acoustic.FinitePhysicalTensorSolution
public import NLW.Acoustic.FinitePhysicalCapNorms
public import NLW.Acoustic.ScaledModelEstimate

/-! # Data of the tilted foliation at the height one

Section 4.1, (4.8), and Section 6.2, (6.6). The linearized equation is exact only above the tilted
graph near `ŝ = ŝ₁`, where the height exceeds one, and round spheres are spacelike only below the
height one. The two regions are joined along the graphs `κ = B(s)`. This module contains the two
structures shared by the modules on this crossing. They are definitions; no existence is asserted
here.

* `SeedTiltedTime` records the section height `B` of (4.8) together with a lower bound `μ` of the
  time coefficient `𝒜(R) = -𝒩_B(R)` on the graphs, for one profile `G`. The sign of `μ` is not part
  of the structure; consumers supply `0 < μ` when needed.
* `TiltedRadii` records the geometry of a time function `τ` on the slow
  variables whose levels are graphs over the spheres.
-/

public section

noncomputable section

open Function Set
open scoped ContDiff

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Phys" => AcousticPhysicalSectionPoint

/-- Section 4.1, (4.8) and (4.9), and Proposition 6.3: a periodic section height which decreases
strictly in the graph parameter from `s₁` to `3 / 2`, ends below `-1 / 4`, and whose time
coefficient, computed from the profile `G` in the outgoing normalization, is at least `μ` on the
graphs. The lower bound is asked only at heights above `-1 / 4`, because the profile solves the
equation only there. The structure contains neither an equation for `G` nor the sign of `μ`. -/
structure SeedTiltedTime (ε α L J s₁ μ : ℝ) (Ω : Angles) (height : Phys → ℝ)
    (G : Cover → ℝ) : Prop where
  height_smooth : ContDiff ℝ ∞ height
  height_periodic : AcousticPhysicalPeriodic height
  speed : ∀ t ∈ Icc s₁ (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
    fderiv ℝ height (t, θ, (y : Space)) (1, (0, 0), 0) < 0
  stop : ∀ (θ : Angles) (y : UnitSphere), height (3 / 2, θ, (y : Space)) < -(1 / 4 : ℝ)
  time_lower : ∀ t ∈ Icc s₁ (3 / 2), ∀ (θ : Angles) (pole y : UnitSphere)
    (hy : (y : Space) ∈ acousticSphericalCap pole (1 / 4)),
    let x : Phys := (t, θ, (y : Space))
    (-(1 / 4) : ℝ) < height x →
    let jet := scaledAcousticGraphJet (nullSphereRadius (α * L))
      (fun q : Chart ↦ G (q.1 • (ε⁻¹ • Ω) + θ, q.2)) 0 (height x) y (acousticCapBasis pole y hy)
    μ ≤ (acousticOuterPhysicalSignedPrincipal .outgoing ε
      (acousticPhysicalHeightSpeed .outgoing ε height x) α L (height x)
      (acousticOuterFirst jet) (acousticPhysicalSectionGradient J Ω height x)
      (acousticCapRotationCoordinates pole y)).1

/-- The geometry of a time function `τ` on the slow variables used in the continuation for Theorem
3: it is smooth, periodic in the two angles, below the initial level `a` on the ball of radius `ρ₀`,
above the level `a'` outside the ball of radius `S'`, strictly increasing along the rays outside the
ball of radius `ρ₀`, and equal to `‖y‖ ^ 2` outside the ball of radius `σ`. The interior solution is
used on the ball of radius `S`. There is no analytic content. -/
structure TiltedRadii (τ : Slow → ℝ) (r₀ ρ₀ S' S σ a a' : ℝ) : Prop where
  radii : 0 < r₀ ∧ r₀ < ρ₀ ∧ ρ₀ < S' ∧ S' < S ∧ S < 1 ∧ 0 < σ ∧ σ < 1
  levels : 0 < a ∧ a < a'
  smooth : ContDiff ℝ ∞ τ
  periodic₁ : Periodic τ ((1, 0), 0)
  periodic₂ : Periodic τ ((0, 1), 0)
  inside : ∀ z : Slow, ‖z.2‖ ≤ ρ₀ → τ z < a
  outside : ∀ z : Slow, S' ≤ ‖z.2‖ → a' < τ z
  radial : ∀ z : Slow, ρ₀ ≤ ‖z.2‖ → 0 < fderiv ℝ τ z (0, z.2)
  sphere : ∀ z : Slow, σ ≤ ‖z.2‖ → τ z = ‖z.2‖ ^ 2

end NLW
