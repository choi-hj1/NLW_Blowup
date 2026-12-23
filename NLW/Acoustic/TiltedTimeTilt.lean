module

public import NLW.Acoustic.TiltedTimeSection
import all NLW.Acoustic.BaseFamilyOuterGraphPointwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The time coefficient and the tilt of the graphs

(3.18), (4.9) and Proposition 6.3. In the outgoing normalization the time coefficient `A'` is
bounded below, one-sidedly, by the scalar tilt `-𝒩_B(R) = 1 / R - B + ∂_Ω B / ε - |∇ B| ² / (4 ε
²)`: `A' ≥ -𝒩_B(R) - 300 α`, when `ε ≠ 0`, the height speed is nonzero, `0 ≤ α ≤ 1 / 1000`, `|L| ≤
1`, and the bounds `TiltedPointBounds` hold at the point: `|B| ≤ 2`, radial velocity in `[1 / 2, 3 /
2]`, and the clock and tangential derivatives of the profile and the scaled derivatives of the graph
at most one in absolute value. The estimate has no lower restriction on the graph parameter. In the
transition `ŝ₁ ≤ ŝ ≤ R₀` the tilt may be only of size `ε ²`, which the error `300 α` does not exceed
when `α` is exponentially small. A lower bound of the tilt thus supplies the time coefficient of
`SeedTiltedTime`; the lower bound itself is a hypothesis.
-/

public section

noncomputable section

open Set
open scoped ContDiff Matrix

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The scalar tilt `-𝒩_B(R) = 1 / R - κ + τ₀ - (τ₁ ² + τ₂ ²) / 4` of (3.18), with the scaled clock
and tangential derivatives of the graph. -/
@[expose] def tiltedGraphTilt (ε κ R : ℝ) (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) : ℝ :=
  1 / R - κ + ε⁻¹ * YB 0 - ((ε⁻¹ * ∑ j : Fin 3, X 0 j * YB j.succ) ^ 2 +
    (ε⁻¹ * ∑ j : Fin 3, X 1 j * YB j.succ) ^ 2) / 4

private theorem abs_mul_le_one {τ x c : ℝ} (hτ : |τ| ≤ 1) (hx : |x| ≤ c) : |τ * x| ≤ c := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg x) hτ).trans hx

/-- Proposition 6.3: one-sided estimate. The time coefficient is at least the tilt of the graph
minus `300 α`, for `ε ≠ 0`, `d ≠ 0`, `0 ≤ α ≤ 1 / 1000`, `|L| ≤ 1`, `|κ| ≤ 2`, `p.1 ∈ [1 / 2, 3 /
2]`, the other entries of the first jet `p` and the three scaled derivatives of the graph at most
one in absolute value. -/
theorem tiltedGraphTilt_le_time {ε d α L κ : ℝ} (hε : ε ≠ 0) (hd : d ≠ 0) (hα : 0 ≤ α)
    (hα₁ : α ≤ 1 / 1000) (hL : |L| ≤ 1) (hκ : |κ| ≤ 2) (p : AcousticOuterFirstJet)
    (hR : p.1 ∈ Icc (1 / 2 : ℝ) (3 / 2)) (hGa : |p.2.1| ≤ 1) (hG₁ : |p.2.2.1| ≤ 1)
    (hG₂ : |p.2.2.2| ≤ 1) (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ)
    (hτ₀ : |ε⁻¹ * YB 0| ≤ 1) (hτ₁ : |ε⁻¹ * ∑ j : Fin 3, X 0 j * YB j.succ| ≤ 1)
    (hτ₂ : |ε⁻¹ * ∑ j : Fin 3, X 1 j * YB j.succ| ≤ 1) :
    tiltedGraphTilt ε κ p.1 YB X - 300 * α ≤
      (acousticOuterPhysicalSignedPrincipal .outgoing ε d α L κ p YB X).1 := by
  rw [acousticOuterPhysicalSignedPrincipal_outgoing_fst hε,
    ← acoustic_outer_principal_eq_contract α L κ p _ (Matrix.IsSymm.ext fun i j ↦ by
      rw [Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, mul_comm])]
  have happ := acousticOuterPrincipal_apply_explicit α L κ p
  have hslot := outgoing_slot_bounds hα hα₁ hL hκ hR hGa hG₁ hG₂
  unfold tiltedGraphTilt tiltedNormalColumn
  set τ₀ := ε⁻¹ * YB 0
  set τ₁ := ε⁻¹ * ∑ j : Fin 3, X 0 j * YB j.succ
  set τ₂ := ε⁻¹ * ∑ j : Fin 3, X 1 j * YB j.succ
  dsimp only at hslot happ
  rw [happ]
  set b := ScaledAcousticJet.angularCoeff α L κ
  set N := 2 * p.1 - α * κ * p.1 ^ 2 - α * b * (p.2.2.1 * p.2.2.1 + p.2.2.2 * p.2.2.2)
  set m := 1 - α * κ * p.1
  set w := 1 + α * p.2.1
  obtain ⟨hb₁, -, -, hs₀, hs₁, hs₂, hs₃, hs₄, hs₅, hs₆, hs₇, hs₉, hs₈⟩ := hslot
  generalize (1 + 2 * α) * m / w = c₁ at hs₁ ⊢
  generalize -((1 + 2 * α) * N * α / (2 * w ^ 2)) = c₂ at hs₂ ⊢
  generalize 4 * α * b * m * p.2.2.1 / N = c₃ at hs₃ ⊢
  generalize 4 * α * b * m * p.2.2.2 / N = c₄ at hs₄ ⊢
  generalize -((1 + 2 * α) * α * b * p.2.2.1 / w) = c₅ at hs₅ ⊢
  generalize -((1 + 2 * α) * α * b * p.2.2.2 / w) = c₆ at hs₆ ⊢
  generalize α ^ 2 * b ^ 2 * p.2.2.1 ^ 2 / N = e₇ at hs₇ ⊢
  generalize -(2 * α ^ 2 * b ^ 2 * p.2.2.1 * p.2.2.2 / N) = c₈ at hs₈ ⊢
  generalize α ^ 2 * b ^ 2 * p.2.2.2 ^ 2 / N = e₉ at hs₉ ⊢
  generalize 2 * m ^ 2 / N = c₀ at hs₀ ⊢
  have he : -(d ^ 2 / 2 * ((κ - c₀) * (2 * (-(1 / d) * -(1 / d))) +
      c₁ * (2 * (τ₀ / d * -(1 / d))) + c₂ * (τ₀ / d * (τ₀ / d)) + c₃ * (-(1 / d) * (τ₁ / d)) +
      c₄ * (-(1 / d) * (τ₂ / d)) + c₅ * (τ₀ / d * (τ₁ / d)) + c₆ * (τ₀ / d * (τ₂ / d)) +
      (b / 2 - e₇) * (τ₁ / d * (τ₁ / d)) + c₈ * (τ₁ / d * (τ₂ / d)) +
      (b / 2 - e₉) * (τ₂ / d * (τ₂ / d)))) =
      (1 / p.1 - κ + τ₀ - (τ₁ ^ 2 + τ₂ ^ 2) / 4) + ((c₀ - 1 / p.1) + τ₀ * (c₁ - 1) +
        (τ₁ * c₃ + τ₂ * c₄) / 2 - τ₀ * (τ₀ * c₂) / 2 - τ₀ * (τ₁ * c₅ + τ₂ * c₆) / 2 +
        (τ₁ * (τ₁ * e₇) + τ₂ * (τ₂ * e₉) - τ₁ * (τ₂ * c₈)) / 2 -
        (τ₁ * (τ₁ * (b - 1)) + τ₂ * (τ₂ * (b - 1))) / 4) := by
    field_simp
    ring
  change _ ≤ -(d ^ 2 / 2 * ((κ - c₀) * (2 * (-(1 / d) * -(1 / d))) +
      c₁ * (2 * (τ₀ / d * -(1 / d))) + c₂ * (τ₀ / d * (τ₀ / d)) + c₃ * (-(1 / d) * (τ₁ / d)) +
      c₄ * (-(1 / d) * (τ₂ / d)) + c₅ * (τ₀ / d * (τ₁ / d)) + c₆ * (τ₀ / d * (τ₂ / d)) +
      (b / 2 - e₇) * (τ₁ / d * (τ₁ / d)) + c₈ * (τ₁ / d * (τ₂ / d)) +
      (b / 2 - e₉) * (τ₂ / d * (τ₂ / d))))
  rw [he]
  have e1 := (abs_le.1 hs₀).1
  have e2 := (abs_le.1 (abs_mul_le_one hτ₀ hs₁)).1
  have e3 := (abs_le.1 (abs_mul_le_one hτ₁ hs₃)).1
  have e4 := (abs_le.1 (abs_mul_le_one hτ₂ hs₄)).1
  have e5 := (abs_le.1 (abs_mul_le_one hτ₀ (abs_mul_le_one hτ₀ hs₂))).2
  have e6 := (abs_le.1 (abs_mul_le_one hτ₀ ((abs_add_le _ _).trans
    (add_le_add (abs_mul_le_one hτ₁ hs₅) (abs_mul_le_one hτ₂ hs₆))))).2
  have e7 := (abs_le.1 (abs_mul_le_one hτ₁ (abs_mul_le_one hτ₁ hs₇))).1
  have e8 := (abs_le.1 (abs_mul_le_one hτ₂ (abs_mul_le_one hτ₂ hs₉))).1
  have e9 := (abs_le.1 (abs_mul_le_one hτ₁ (abs_mul_le_one hτ₂ hs₈))).2
  have e10 := (abs_le.1 (abs_mul_le_one hτ₁ (abs_mul_le_one hτ₁ hb₁))).2
  have e11 := (abs_le.1 (abs_mul_le_one hτ₂ (abs_mul_le_one hτ₂ hb₁))).2
  linarith

/-- The bounds of the profile and of the graph under which the time coefficient
is read from the tilt, at one point of the graph. -/
structure TiltedPointBounds (ε κ : ℝ) (p : AcousticOuterFirstJet) (YB : Fin 4 → ℝ)
    (X : Matrix (Fin 2) (Fin 3) ℝ) : Prop where
  height : |κ| ≤ 2
  velocity : p.1 ∈ Icc (1 / 2 : ℝ) (3 / 2)
  clock : |p.2.1| ≤ 1
  tangent₁ : |p.2.2.1| ≤ 1
  tangent₂ : |p.2.2.2| ≤ 1
  shear₀ : |ε⁻¹ * YB 0| ≤ 1
  shear₁ : |ε⁻¹ * ∑ j : Fin 3, X 0 j * YB j.succ| ≤ 1
  shear₂ : |ε⁻¹ * ∑ j : Fin 3, X 1 j * YB j.succ| ≤ 1

/-- Section 4.1, (4.9), and Section 6.2, (6.9). Assume `ε ≠ 0`, `0 ≤ α ≤ 1 / 1000`, `|L| ≤ 1`, `300
α ≤ μ`, a smooth periodic height which decreases strictly in the parameter on `[s₁, 3 / 2]` and is
less than `-1 / 4` at `3 / 2`, and, at every point of the spherical caps with parameter in `[s₁, 3 /
2]` and height greater than `-1 / 4`, the bounds `TiltedPointBounds` and the lower bound `2 μ` of
the tilt. Then `SeedTiltedTime` holds with the lower bound `μ` of the time coefficient. The size of
the tilt, `ε ² (Γ + R̂₀)` in the transition and about `s` afterwards, is not proved here. -/
theorem SeedTiltedTime.of_tilt {ε α L J s₁ μ : ℝ} {Ω : Angles} {height : Phys → ℝ}
    {G : Cover → ℝ} (hε : ε ≠ 0) (hα : 0 ≤ α) (hα₁ : α ≤ 1 / 1000) (hL : |L| ≤ 1)
    (hαμ : 300 * α ≤ μ) (hsm : ContDiff ℝ ∞ height) (hper : AcousticPhysicalPeriodic height)
    (hsp : ∀ t ∈ Icc s₁ (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
      fderiv ℝ height (t, θ, (y : Space)) (1, (0, 0), 0) < 0)
    (hstop : ∀ (θ : Angles) (y : UnitSphere), height (3 / 2, θ, (y : Space)) < -(1 / 4 : ℝ))
    (htilt : ∀ t ∈ Icc s₁ (3 / 2), ∀ (θ : Angles) (pole y : UnitSphere)
      (hy : (y : Space) ∈ acousticSphericalCap pole (1 / 4)),
      let x : Phys := (t, θ, (y : Space))
      (-(1 / 4) : ℝ) < height x →
      let p := acousticOuterFirst (scaledAcousticGraphJet (nullSphereRadius (α * L))
        (fun q : Chart ↦ G (q.1 • (ε⁻¹ • Ω) + θ, q.2)) 0 (height x) y (acousticCapBasis pole y hy))
      let YB := acousticPhysicalSectionGradient J Ω height x
      let X := acousticCapRotationCoordinates pole y
      TiltedPointBounds ε (height x) p YB X ∧ 2 * μ ≤ tiltedGraphTilt ε (height x) p.1 YB X) :
    SeedTiltedTime ε α L J s₁ μ Ω height G where
  height_smooth := hsm
  height_periodic := hper
  speed := hsp
  stop := hstop
  time_lower t ht θ pole y hy hx := by
    obtain ⟨hb, hlow⟩ := htilt t ht θ pole y hy hx
    have hd : acousticPhysicalHeightSpeed .outgoing ε height (t, θ, (y : Space)) ≠ 0 := by
      intro h₀
      have h := heightRate_acousticPhysicalHeightSpeed .outgoing hε height (t, θ, (y : Space))
      rw [h₀] at h
      have h₁ : (0 : ℝ) = fderiv ℝ height (t, θ, (y : Space)) (1, (0, 0), 0) := by
        rw [← h]
        exact neg_zero.symm
      exact (hsp t ht θ y).ne h₁.symm
    have h := tiltedGraphTilt_le_time (d := acousticPhysicalHeightSpeed .outgoing ε height
      (t, θ, (y : Space))) hε hd hα hα₁ hL hb.height _ hb.velocity hb.clock hb.tangent₁
        hb.tangent₂ _ _ hb.shear₀ hb.shear₁ hb.shear₂
    linarith

end NLW
