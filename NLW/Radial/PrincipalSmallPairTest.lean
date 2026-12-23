module

public import NLW.Radial.PrincipalSmallJoinedLocal
public import NLW.Radial.PrincipalSmallTransport
public import NLW.Radial.JoinedLinearBallVolume

import all NLW.Radial.JoinedLinearBallWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The local multiplier of the joined estimate for every weight of the joined norms

(5.16), (5.17) and (5.29), and step 4 of the proof of Proposition 5.7. For every weight of the
joined norms, the weight one included, the multiplier is `F_x + η ∂_Ω F + ε λ F` up to the
interface, and beyond the interface the ball multiplier in the outer variable divided by the weight
`ρ_c`. The coefficients agree at the interface; on each side they are bounded by a power of `1 / ε`,
and Lipschitz with such a constant in the radial variable and along the rotations. For the weight
one this follows from the localized weights: at every point its coefficients are those of the
localized weight centered at this point.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer

namespace JoinedParams

variable (q : JoinedParams)

/-- The weight of a center on the sphere: one, or the localized weight `ρ_c`. -/
@[expose] noncomputable def smallWeight (i : Option UnitSphere) (y : Space) : ℝ :=
  q.outerWeight i ((0, 0), y)

theorem smallWeight_pos (i : Option UnitSphere) (y : Space) : 0 < q.smallWeight i y :=
  q.outerWeight_pos i _

theorem smallWeight_le_one (i : Option UnitSphere) (y : Space) : q.smallWeight i y ≤ 1 :=
  q.outerWeight_le_one i _

theorem outerWeight_eq_smallWeight (i : Option UnitSphere) (Θ : ℝ × ℝ) (y : Space) :
    q.outerWeight i (Θ, y) = q.smallWeight i y := by
  cases i <;> rfl

theorem contDiff_smallWeight (i : Option UnitSphere) : ContDiff ℝ ∞ (q.smallWeight i) := by
  cases i with
  | none => exact contDiff_const
  | some ystar => exact contDiff_radialOuterRho _ _ _ _ _

/-- The logarithmic gradient of every weight of the joined norms is small if it is small for the
localized ones. -/
theorem norm_smallWeight_gradient_le {Λ : ℝ} (hΛ₀ : 0 ≤ Λ) (hΛ : ∀ ystar y : UnitSphere,
    ‖outerLogWeightGradient q.S (radialOuterRho q.ε q.ℓ q.α q.N₀ ystar) y‖ ≤ Λ)
    (i : Option UnitSphere) (y : UnitSphere) :
    ‖outerLogWeightGradient q.S (q.smallWeight i) y‖ ≤ Λ := by
  cases i with
  | some ystar => exact hΛ ystar y
  | none =>
    have h : outerRotationGradient q.S (q.smallWeight none) y = 0 := by
      apply PiLp.ext
      intro ij
      change outerRotationGradient q.S (fun _ : Space => (1 : ℝ)) y ij = 0
      simp [outerRotationGradient, scaledAngularWord, angularDerivative]
    rw [outerLogWeightGradient, h, smul_zero, norm_zero]
    exact hΛ₀

/-- The coefficient of `F_x` beyond the interface. -/
@[expose] noncomputable def smallPairRadial (rc : ℝ) (ξ : ℝ → ℝ) (i : Option UnitSphere) (x : ℝ)
    (y : UnitSphere) : ℝ :=
  4 * q.coefficients.P x / q.ε ^ 2 *
    ((joinedLinearBallWeights q.ε q.ℓ q.α q.v ξ rc q.N₀ joinedBallCutoff i y).a (q.smallClock x) /
      q.smallWeight i y)

/-- The quotient `t / ρ_c` beyond the interface. -/
@[expose] noncomputable def smallPairWeight (rc : ℝ) (ξ : ℝ → ℝ) (i : Option UnitSphere) (x : ℝ)
    (y : UnitSphere) : ℝ :=
  (joinedLinearBallWeights q.ε q.ℓ q.α q.v ξ rc q.N₀ joinedBallCutoff i y).w (q.smallClock x) /
    q.smallWeight i y

/-- The local multiplier of the joined estimate for the weight of a center, applied to a function
with the derivatives `u`: `F_x + η ∂_Ω F + ε λ F` up to the interface, and the ball multiplier in
the outer variable divided by `ρ_c` beyond the interface. -/
@[expose] noncomputable def smallPairTest (rc : ℝ) (ξ : ℝ → ℝ) (i : Option UnitSphere)
    (f : SmallLine → ℝ) (u : SmallDirection → SmallLine → ℝ) (z : SmallLine) : ℝ :=
  smallSeam q.left q.right (smallCollarEnd q.ε) (fun _ => 1) (q.smallPairRadial rc ξ i) z *
      u none z +
    smallSeam q.left q.right (smallCollarEnd q.ε) q.eta
      (fun x y => -(2 / q.ε ^ 2 * q.smallPairWeight rc ξ i x y)) z * u (some none) z +
    smallSeam q.left q.right (smallCollarEnd q.ε) (fun _ => q.ε * q.lam)
      (fun x y => 2 / q.ε * q.smallPairWeight rc ξ i x y) z * f z

variable {q} {a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ} (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)

include H

/-- The data of the ball test for the actual parameters. -/
theorem smallBallData (ha₀ : 0 < a₀) (hξ : 3 ≤ ξ rc) :
    SmallBallData q.ε q.ℓ q.α a₀ Cρ rc q.v ξ ϱ joinedBallCutoff where
  isClock := H
  isSlope := q.slope
  isCutoff := isControlledBallCutoff_joinedBallCutoff.choose_spec.toIsBallAngularCutoff
  eps_pos := q.eps_pos
  eps_lt := q.eps_lt_one
  one_le_cut := q.one_le_K
  scale_pos := q.ell_pos
  alpha_pos := q.alpha_pos
  lower_pos := ha₀
  three_le_seam := hξ

private theorem interfaceRho_eq (ystar : UnitSphere) (y : Space) :
    ballInterfaceRho (E := Space) q.ε q.N₀ (ξ rc) y ystar = q.smallWeight (some ystar) y := by
  rw [H.seam]
  rfl

private theorem radial_some (ystar : UnitSphere) (x : ℝ) (y : UnitSphere) :
    q.smallPairRadial rc ξ (some ystar) x y = smallBallRadial q.ε q.ℓ q.α rc q.v
      (ballInterfaceRho (E := Space) q.ε q.N₀ (ξ rc) y ystar) x := by
  rw [smallBallRadial, interfaceRho_eq H, smallPairRadial]
  change _ * (ballRadialMultiplier _ _ (ballInterfaceRho (E := Space) _ _ _ y ystar) _ _ / _) = _
  rw [interfaceRho_eq H]
  rfl

private theorem weight_some (ystar : UnitSphere) (x : ℝ) (y : UnitSphere) :
    q.smallPairWeight rc ξ (some ystar) x y =
      smallBallWeight q.ε q.ℓ q.α rc q.v ξ joinedBallCutoff q.N₀ ystar x y := by
  rw [smallBallWeight, interfaceRho_eq H, smallPairWeight]
  rfl

omit H in
private theorem radial_none (x : ℝ) (y : UnitSphere) :
    q.smallPairRadial rc ξ none x y = smallBallRadial q.ε q.ℓ q.α rc q.v 1 x := rfl

omit H in
private theorem weight_none (x : ℝ) (y : UnitSphere) : q.smallPairWeight rc ξ none x y =
    smallBallWeight q.ε q.ℓ q.α rc q.v ξ joinedBallCutoff q.N₀ y x y := by
  have h₁ : q.smallWeight none y = 1 := rfl
  have h₂ : ballInterfaceRho (E := Space) q.ε q.N₀ (ξ rc) y y = 1 := by
    rw [ballInterfaceRho, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, inv_one]
  rw [smallPairWeight, smallBallWeight, h₁, h₂, joinedLinearBallWeights_eq q.eps_pos.le
    (fun s => (joinedBallCutoff_mem_Icc s).1)]
  rfl

variable (ha₀ : 0 < a₀) (hξ : 3 ≤ ξ rc) {D : ℝ} (hD : ∀ s, |deriv (ballRadialCutoff q.ε) s| ≤ D)
  (hΛ : ∀ ystar y : UnitSphere,
    ‖outerLogWeightGradient q.S (radialOuterRho q.ε q.ℓ q.α q.N₀ ystar) y‖ ≤ 1)

include ha₀ hξ hD

/-- The coefficient of `F_x` in the local multiplier. -/
theorem smallPair_seam_radial (i : Option UnitSphere) :
    SmallSeamBound q.S q.left q.right (smallCollarEnd q.ε) (smallTestBound a₀ D q.ε) (fun _ => 1)
      (q.smallPairRadial rc ξ i) := by
  have h := smallBallData H ha₀ hξ
  have hs (ystar : UnitSphere) := h.seam_radial (S := q.S) (N := q.N₀) (ystar := ystar) hD
  cases i with
  | some ystar =>
    have he : q.smallPairRadial rc ξ (some ystar) = fun x (y : UnitSphere) =>
        smallBallRadial q.ε q.ℓ q.α rc q.v (ballInterfaceRho (E := Space) q.ε q.N₀ (ξ rc) y ystar) x :=
      funext fun x => funext fun y => radial_some H ystar x y
    rw [he]
    exact hs ystar
  | none =>
    obtain ⟨ystar⟩ : Nonempty UnitSphere :=
      (NormedSpace.sphere_nonempty (E := Space) (x := 0).2 zero_le_one).to_subtype
    have he : q.smallPairRadial rc ξ none = fun x (y : UnitSphere) =>
        smallBallRadial q.ε q.ℓ q.α rc q.v (ballInterfaceRho (E := Space) q.ε q.N₀ (ξ rc) y ystar) x :=
      funext fun x => funext fun y => by
        rw [radial_none,
          h.radial_eq_one (ρ := ballInterfaceRho (E := Space) q.ε q.N₀ (ξ rc) y ystar)]
        unfold ballInterfaceRho
        positivity
    rw [he]
    exact hs ystar

include hΛ

omit ha₀ hξ hD in
private theorem gradient_le (ystar y : UnitSphere) : ‖outerLogWeightGradient q.S
    (fun z => ballInterfaceRho (E := Space) q.ε q.N₀ (ξ rc) z ystar) y‖ ≤ 1 := by
  simp only [interfaceRho_eq H]
  exact hΛ ystar y

omit ha₀ hξ hD hΛ in
private theorem smooth_interface (ystar : UnitSphere) :
    ContDiff ℝ ∞ fun z : Space => ballInterfaceRho (E := Space) q.ε q.N₀ (ξ rc) z ystar := by
  simp only [interfaceRho_eq H]
  exact q.contDiff_smallWeight (some ystar)

omit hξ hΛ in
/-- A bound for the glued coefficients of all the localized weights gives it for the weight
one, whose coefficient at `y` is that of the weight centered at `y`. -/
private theorem seam_of_some {A : ℝ} {l : ℝ → ℝ}
    (hs : ∀ ystar : UnitSphere, SmallSeamBound q.S q.left q.right (smallCollarEnd q.ε)
      (smallTestBound a₀ D q.ε) l fun x y =>
        A * smallBallWeight q.ε q.ℓ q.α rc q.v ξ joinedBallCutoff q.N₀ ystar x y)
    (i : Option UnitSphere) : SmallSeamBound q.S q.left q.right (smallCollarEnd q.ε)
      (smallTestBound a₀ D q.ε) l fun x y => A * q.smallPairWeight rc ξ i x y := by
  cases i with
  | some ystar =>
    simp only [weight_some H]
    exact hs ystar
  | none =>
    obtain ⟨y₀⟩ : Nonempty UnitSphere :=
      (NormedSpace.sphere_nonempty (E := Space) (x := 0).2 zero_le_one).to_subtype
    have hP := smallTestBound_nonneg (ε := q.ε) (D := D) q.eps_pos ha₀ ((abs_nonneg _).trans (hD 0))
    have hconst (x : ℝ) (y y' : UnitSphere) :
        q.smallPairWeight rc ξ none x y = q.smallPairWeight rc ξ none x y' := rfl
    refine ⟨fun y => ?_, (hs y₀).abs_left, fun x hx y => ?_, (hs y₀).lip_left,
      fun y x hx x' hx' => ?_, fun x _ w t y => ?_, ?_⟩
    · rw [weight_none]
      exact (hs y).seam y
    · rw [weight_none]
      exact (hs y).abs_right x hx y
    · rw [weight_none, weight_none]
      exact (hs y).lip_right y x hx x' hx'
    · rw [hconst x _ y, sub_self, abs_zero]
      positivity
    · have h₁ : ContinuousOn (fun z : ℝ × UnitSphere =>
          A * smallBallWeight q.ε q.ℓ q.α rc q.v ξ joinedBallCutoff q.N₀ y₀ z.1 y₀)
          (Icc q.right (smallCollarEnd q.ε) ×ˢ univ) :=
        (hs y₀).continuousOn_right.comp (f := fun z : ℝ × UnitSphere => (z.1, y₀))
          (continuous_fst.prodMk continuous_const).continuousOn fun z hz => ⟨hz.1, mem_univ _⟩
      refine h₁.congr fun z _ => ?_
      change A * q.smallPairWeight rc ξ none z.1 z.2 = _
      rw [hconst z.1 z.2 y₀, weight_none]

/-- The coefficient of `∂_Ω F` in the local multiplier. -/
theorem smallPair_seam_phase (i : Option UnitSphere) :
    SmallSeamBound q.S q.left q.right (smallCollarEnd q.ε) (smallTestBound a₀ D q.ε) q.eta
      fun x y => -(2 / q.ε ^ 2 * q.smallPairWeight rc ξ i x y) := by
  have h := smallBallData H ha₀ hξ
  simp only [← neg_mul]
  refine seam_of_some H ha₀ hD (fun ystar => ?_) i
  have h₁ := h.seam_phase (S := q.S) (N := q.N₀) (ystar := ystar) hD (gradient_le H hΛ ystar) le_rfl
    (smooth_interface H ystar)
  simp only [← neg_mul] at h₁
  exact h₁

/-- The coefficient of `F` in the local multiplier. -/
theorem smallPair_seam_value (i : Option UnitSphere) :
    SmallSeamBound q.S q.left q.right (smallCollarEnd q.ε) (smallTestBound a₀ D q.ε)
      (fun _ => q.ε * q.lam) fun x y => 2 / q.ε * q.smallPairWeight rc ξ i x y :=
  seam_of_some H ha₀ hD (fun ystar => (smallBallData H ha₀ hξ).seam_value (S := q.S)
    (N := q.N₀) (ystar := ystar) hD (gradient_le H hΛ ystar) le_rfl (smooth_interface H ystar)) i

end JoinedParams

end NLW
