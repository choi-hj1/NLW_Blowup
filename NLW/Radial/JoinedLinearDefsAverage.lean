module

public import NLW.Radial.JoinedLinearDefsKernel
public import NLW.Radial.JoinedLinearDefsMaps
public import NLW.Radial.SmallProductOuter
import all NLW.Radial.JoinedRegularizationCompact
import all NLW.Radial.SmallProductRotation
import Mathlib.Tactic.Linarith

/-! # The averages of the regularized joined equation

Section 5.4 (averages) and Lemma B.1. On the outer interval the average `Π_τ` is the composition of
averages in `x`, in the two torus variables and over small rotations of the sphere. It commutes with
`∂_x`, the torus derivatives and the scaled rotations. On the ball the average is the composition of
the averages in the torus variables with the average over the hyperbolic ball of radius `arsinh |τ|`
with a radial density. Both are the identity for `τ = 0`.
-/

public section

open MeasureTheory Metric Set
open scoped ContDiff

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The width of the rotations: `τ` for `|τ| ≤ 1`. -/
@[expose] noncomputable def joinedLinearWidth (τ : ℝ) : ℝ := max (-1) (min τ 1)

theorem abs_joinedLinearWidth_le (τ : ℝ) : |joinedLinearWidth τ| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

theorem joinedLinearWidth_eq {τ : ℝ} (hτ : |τ| ≤ 1) : joinedLinearWidth τ = τ := by
  rw [joinedLinearWidth, min_eq_left (abs_le.1 hτ).2, max_eq_right (abs_le.1 hτ).1]

section Boost

theorem contDiff_joinedLinearBoost (τ : ℝ) (f : Ball) : ContDiff ℝ ∞ fun y : Cell =>
    ∫ w : closedBall (0 : Space) 1,
      (f : Cell → ℝ) (y.1, joinedHyperboloidBoost (τ • (w : Space)) (-y.2)) ∂joinedLinearKernel := by
  have hF : ContDiff ℝ ∞ (Function.uncurry fun (y : Cell) (w : Space) =>
      (f : Cell → ℝ) (y.1, joinedHyperboloidBoost (τ • w) (-y.2))) :=
    (joinedSmoothAlgebra_contDiff f).comp ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_joinedHyperboloidBoost.comp ((contDiff_snd.const_smul τ).prodMk
        (contDiff_snd.comp contDiff_fst).neg)))
  exact contDiff_compact_integral_image continuous_subtypeVal hF

/-- The average over the hyperbolic ball of radius `arsinh |τ|` centered at each point, with a
radial density. -/
@[expose] noncomputable def joinedLinearBoostAverage (τ : ℝ) : Ball →ₗ[ℝ] Ball where
  toFun f := ⟨fun y => ∫ w : closedBall (0 : Space) 1,
    (f : Cell → ℝ) (y.1, joinedHyperboloidBoost (τ • (w : Space)) (-y.2)) ∂joinedLinearKernel,
      mem_joinedSmoothAlgebra (contDiff_joinedLinearBoost τ f)⟩
  map_add' f g := Subtype.ext <| funext fun y => by
    have hi (f : Ball) : Integrable (fun w : closedBall (0 : Space) 1 =>
        (f : Cell → ℝ) (y.1, joinedHyperboloidBoost (τ • (w : Space)) (-y.2))) joinedLinearKernel :=
      ((joinedSmoothAlgebra_contDiff f).continuous.comp (continuous_const.prodMk
        (contDiff_joinedHyperboloidBoost.continuous.comp ((continuous_subtypeVal.const_smul
          τ).prodMk continuous_const)))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
    exact integral_add (hi f) (hi g)
  map_smul' c _ := Subtype.ext <| funext fun _ => integral_const_mul c _

theorem joinedLinearBoostAverage_apply (τ : ℝ) (f : Ball) (y : Cell) :
    (joinedLinearBoostAverage τ f : Cell → ℝ) y = ∫ w : closedBall (0 : Space) 1,
      (f : Cell → ℝ) (y.1, joinedHyperboloidBoost (τ • (w : Space)) (-y.2)) ∂joinedLinearKernel := rfl

theorem joinedLinearBoostAverage_zero (f : Ball) : joinedLinearBoostAverage 0 f = f :=
  Subtype.ext <| funext fun y => by
    have h : joinedHyperboloidBoost 0 (-y.2) = y.2 := by
      simp [joinedHyperboloidBoost, joinedHyperboloidTime]
    rw [joinedLinearBoostAverage_apply]
    simp [h]

/-- Section 5.4: the average on the ball. -/
@[expose] noncomputable def joinedLinearBallAverage (τ : ℝ) : Ball →ₗ[ℝ] Ball :=
  joinedSmoothAverage (joinedLinearTorusUnit 0) τ ∘ₗ
    joinedSmoothAverage (joinedLinearTorusUnit 1) τ ∘ₗ joinedLinearBoostAverage τ

theorem joinedLinearBallAverage_zero : joinedLinearBallAverage 0 = LinearMap.id :=
  LinearMap.ext fun f => by
    change joinedSmoothAverage _ 0 (joinedSmoothAverage _ 0 (joinedLinearBoostAverage 0 f)) = f
    rw [joinedLinearBoostAverage_zero, joinedSmoothAverage_zero, joinedSmoothAverage_zero]

end Boost

section OuterAverage

/-- The average over small rotations of the sphere of radius `S`. -/
@[expose] noncomputable def joinedLinearRotationAverage (S τ : ℝ) : Smooth →ₗ[ℝ] Smooth :=
  smallRotationAverage joinedLinearKernel
    (R := fun w : closedBall (0 : Space) 1 => joinedLinearCayley (joinedLinearWidth τ / (5 * S)) w)
    ((contDiff_joinedLinearCayley _).continuous.comp continuous_subtypeVal)

/-- The tangential part of the average on the outer interval. -/
@[expose] noncomputable def joinedLinearTangentialAverage (S τ : ℝ) : Smooth →ₗ[ℝ] Smooth :=
  joinedSmoothAverage (smallTorusUnit 0) τ ∘ₗ
    joinedSmoothAverage (smallTorusUnit 1) τ ∘ₗ joinedLinearRotationAverage S τ

/-- Section 5.4: the average `Π_τ` on the outer interval. -/
@[expose] noncomputable def joinedLinearOuterAverage (S τ : ℝ) : Smooth →ₗ[ℝ] Smooth :=
  smallOuterAverage (joinedLinearTangentialAverage S τ) τ

theorem joinedLinearRotationAverage_zero (S : ℝ) (f : Smooth) :
    joinedLinearRotationAverage S 0 f = f :=
  Subtype.ext <| funext fun z => by
    have h : joinedLinearWidth 0 / (5 * S) = 0 := by
      rw [joinedLinearWidth_eq (by simp), zero_div]
    rw [joinedLinearRotationAverage, smallRotationAverage_apply]
    simp only [h, joinedLinearCayley_zero]
    change ∫ _, (f : Outer → ℝ) z ∂joinedLinearKernel = _
    simp

theorem joinedLinearOuterAverage_zero (S : ℝ) : joinedLinearOuterAverage S 0 = LinearMap.id :=
  LinearMap.ext fun f => by
    change joinedSmoothAverage _ 0 (joinedSmoothAverage _ 0 (joinedSmoothAverage _ 0
      (joinedLinearRotationAverage S 0 f))) = f
    rw [joinedLinearRotationAverage_zero, joinedSmoothAverage_zero, joinedSmoothAverage_zero,
      joinedSmoothAverage_zero]

variable {S : ℝ} (hS : 0 < S) (τ : ℝ)

include hS

theorem smallRotationFamily_joinedLinearWidth : SmallRotationFamily S joinedLinearKernel
    fun w : closedBall (0 : Space) 1 => joinedLinearCayley (joinedLinearWidth τ / (5 * S)) w :=
  smallRotationFamily_joinedLinearCayley hS (abs_joinedLinearWidth_le τ)

/-- The average commutes with `∂_x`. -/
theorem joinedLinearOuterAverage_radial (f : Smooth) :
    joinedSmoothRadial (joinedLinearOuterAverage S τ f) =
      joinedLinearOuterAverage S τ (joinedSmoothRadial f) := by
  have h : joinedSmoothRadial (joinedLinearRotationAverage S τ f) =
      joinedLinearRotationAverage S τ (joinedSmoothRadial f) :=
    average_fixed (smallRotationFamily_joinedLinearWidth hS τ).continuous f _
      fun M => outerRotation_fixed M rfl
  change joinedSmoothRadial (joinedSmoothAverage _ τ (joinedSmoothAverage _ τ
    (joinedSmoothAverage _ τ (joinedLinearRotationAverage S τ f)))) = _
  rw [joinedSmoothRadial, joinedAffineDerivation_average _ rfl, joinedAffineDerivation_average _ rfl,
    joinedAffineDerivation_average _ rfl]
  exact congrArg _ (congrArg _ (congrArg _ h))

/-- The average commutes with the torus derivatives and the scaled rotations. -/
theorem joinedLinearOuterAverage_letter (j : Fin 2 ⊕ Fin 3) (f : Smooth) :
    joinedSmoothLetter S j (joinedLinearOuterAverage S τ f) =
      joinedLinearOuterAverage S τ (joinedSmoothLetter S j f) := by
  have hR := smallRotationFamily_joinedLinearWidth hS τ
  change joinedSmoothLetter S j (joinedSmoothAverage _ τ (joinedSmoothAverage _ τ
    (joinedSmoothAverage _ τ (joinedLinearRotationAverage S τ f)))) = _
  cases j with
  | inl i =>
    have h : joinedSmoothLetter S (Sum.inl i) (joinedLinearRotationAverage S τ f) =
        joinedLinearRotationAverage S τ (joinedSmoothLetter S (Sum.inl i) f) :=
      average_fixed hR.continuous f _ fun M => outerRotation_fixed M rfl
    rw [joinedSmoothLetter, joinedAffineDerivation_average _ rfl,
      joinedAffineDerivation_average _ rfl, joinedAffineDerivation_average _ rfl]
    exact congrArg _ (congrArg _ (congrArg _ h))
  | inr k =>
    have h : joinedSmoothLetter S (Sum.inr k) (joinedLinearRotationAverage S τ f) =
        joinedLinearRotationAverage S τ (joinedSmoothLetter S (Sum.inr k) f) :=
      average_rotation hR f k
    rw [joinedSmoothLetter, joinedAffineDerivation_average _ (joinedOuterRotation_eq_zero S k rfl),
      joinedAffineDerivation_average _ (joinedOuterRotation_torusUnit S k 0),
      joinedAffineDerivation_average _ (joinedOuterRotation_torusUnit S k 1)]
    exact congrArg _ (congrArg _ (congrArg _ h))

end OuterAverage

end NLW
