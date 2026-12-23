module

public import NLW.Radial.PrincipalSmallBallTrade
public import NLW.Radial.JoinedLinearDefsSpace

import NLW.Radial.SmallProductBallActual
import NLW.Radial.SmallProductBallWeight
import NLW.Radial.BallEllipticMixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weighted pairing on the ball and the fields of the small operator

Proposition 5.7, step 4 of the proof, in the ball. The pairing is the integral of the product of two
smooth functions and of a weight, which depends only on the point of the hyperbolic space, over a
period cell of the torus and the hyperbolic space. For the fields `D_a = ε⁻¹ Ω · ∂_Θ` and `E_i` of
the small operator, a derivative in the average of one function is moved to the average of the other
one, with a loss `1 + ε⁻¹ (|Ω₁| + |Ω₂|)`. -/

public section

open Finset MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

/-- A finite sum of functions supported in a ball is supported in this ball. -/
theorem SmallBallSupport.sum {ι : Type*} (s : Finset ι) {R : ℝ} {h : ι → Ball}
    (hs : ∀ i, SmallBallSupport R (h i : Cell → ℝ)) :
    SmallBallSupport R ((∑ i ∈ s, h i : Ball) : Cell → ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro z _
    rw [sum_empty]
    rfl
  | insert i s hi ih =>
    intro z hz
    rw [sum_insert hi]
    change (h i : Cell → ℝ) z + ((∑ i ∈ s, h i : Ball) : Cell → ℝ) z = 0
    rw [hs i z hz, ih z hz, add_zero]

/-- The weighted pairing of two smooth functions on the ball. -/
@[expose] noncomputable def smallBallPair (W : Space → ℝ) (g h : Ball) : ℝ :=
  ∫ z, W z.2 * (g : Cell → ℝ) z * (h : Cell → ℝ) z ∂smallBallCell

section Linear

variable {W : Space → ℝ} (hW : Continuous W) {R : ℝ}

theorem smallBallPair_smul_right (g h : Ball) (c : ℝ) :
    smallBallPair W g (c • h) = c * smallBallPair W g h := by
  rw [smallBallPair, smallBallPair, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change W z.2 * (g : Cell → ℝ) z * (c * (h : Cell → ℝ) z) = _
  ring

theorem smallBallPair_smul_left (g h : Ball) (c : ℝ) :
    smallBallPair W (c • g) h = c * smallBallPair W g h := by
  rw [smallBallPair, smallBallPair, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change W z.2 * (c * (g : Cell → ℝ) z) * (h : Cell → ℝ) z = _
  ring

theorem smallBallPair_mul_comm (g h a : Ball) :
    smallBallPair W g (a * h) = smallBallPair W h (a * g) := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change W z.2 * (g : Cell → ℝ) z * ((a : Cell → ℝ) z * (h : Cell → ℝ) z) =
    W z.2 * (h : Cell → ℝ) z * ((a : Cell → ℝ) z * (g : Cell → ℝ) z)
  ring

include hW

theorem smallBallPair_add_right (g : Ball) {h h' : Ball} (hs : SmallBallSupport R (h : Cell → ℝ))
    (hs' : SmallBallSupport R (h' : Cell → ℝ)) :
    smallBallPair W g (h + h') = smallBallPair W g h + smallBallPair W g h' := by
  rw [smallBallPair, smallBallPair, smallBallPair, ← integral_add (integrable_smallBall_mul hW g hs)
    (integrable_smallBall_mul hW g hs')]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => mul_add _ _ _)

theorem smallBallPair_add_left (g g' : Ball) {h : Ball} (hs : SmallBallSupport R (h : Cell → ℝ)) :
    smallBallPair W (g + g') h = smallBallPair W g h + smallBallPair W g' h := by
  rw [smallBallPair, smallBallPair, smallBallPair, ← integral_add (integrable_smallBall_mul hW g hs)
    (integrable_smallBall_mul hW g' hs)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change W z.2 * ((g : Cell → ℝ) z + (g' : Cell → ℝ) z) * (h : Cell → ℝ) z = _
  ring

theorem smallBallPair_sub_left (g g' : Ball) {h : Ball} (hs : SmallBallSupport R (h : Cell → ℝ)) :
    smallBallPair W (g - g') h = smallBallPair W g h - smallBallPair W g' h := by
  have h₁ := smallBallPair_add_left hW (g - g') g' hs
  rw [sub_add_cancel] at h₁
  linarith

theorem smallBallPair_sum_right {ι : Type*} (s : Finset ι) (g : Ball) {h : ι → Ball}
    (hs : ∀ i, SmallBallSupport R (h i : Cell → ℝ)) :
    smallBallPair W g (∑ i ∈ s, h i) = ∑ i ∈ s, smallBallPair W g (h i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    have h₁ := smallBallPair_smul_right (W := W) g 0 0
    rwa [zero_smul, zero_mul] at h₁
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, smallBallPair_add_right hW g (hs i)
      (SmallBallSupport.sum s hs), ih]

/-- The derivative along a direction of the torus is antisymmetric for the pairing of periodic
functions, the second one supported in a ball. -/
theorem smallBallPair_torusField (t : ℝ × ℝ) {g h : Ball} (hg : g ∈ smallBallPeriodic)
    (hh : h ∈ smallBallPeriodic) (hs : SmallBallSupport R (h : Cell → ℝ)) :
    smallBallPair W g (smallTorusField t h) = -smallBallPair W (smallTorusField t g) h :=
  integral_smallBall_torusField hW t hg hh hs (hs.torusField t)

end Linear

/-- A product with a function supported in a ball is supported in this ball. -/
theorem SmallBallSupport.mul_right {R : ℝ} {a : Ball} (h : SmallBallSupport R (a : Cell → ℝ))
    (g : Ball) : SmallBallSupport R ((a * g : Ball) : Cell → ℝ) := fun z hz => by
  change (a : Cell → ℝ) z * (g : Cell → ℝ) z = 0
  rw [h z hz, zero_mul]

/-- The pairing of `g` with `a h`, where the coefficient `a` is supported in the ball of radius `R`
and at most `β`, and the weighted square integrals of `g` and `h` over this ball are at most `X`. -/
theorem abs_smallBallPair_mul_le {ρ W : Space → ℝ} {M V R β X : ℝ} (hW : SmallBallTest ρ W M)
    (hM : 0 ≤ M) (hρ : SmallBallWeight ρ V) {a g h : Ball} (ha : SmallBallSupport R (a : Cell → ℝ))
    (hβ : 0 ≤ β) (hb : ∀ z, |(a : Cell → ℝ) z| ≤ β) (hX : 0 ≤ X)
    (hg : smallCellSq ρ R (g : Cell → ℝ) ≤ ENNReal.ofReal X)
    (hh : smallCellSq ρ R (h : Cell → ℝ) ≤ ENNReal.ofReal X) :
    |smallBallPair W g (a * h)| ≤ M * (β * X) := by
  have hs := ha.mul_right h
  have hc (f : Ball) : Continuous (f : Cell → ℝ) := (joinedSmoothAlgebra_contDiff f).continuous
  have h₁ := integral_abs_mul_le hρ.continuous hρ.nonneg (hc (a * h)) (hc h) (hc g) hs hβ
    (fun z => (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hb z) (abs_nonneg _))) hX hh hg
  have hi : Integrable (fun z : Cell => |((a * h : Ball) : Cell → ℝ) z| *
      (ρ z.2 * |(g : Cell → ℝ) z|)) smallBallCell := by
    refine integrable_smallBallCell (R := R) ((hc _).abs.mul
      ((hρ.continuous.comp continuous_snd).mul (hc g).abs)) fun z hz => ?_
    rw [hs z hz, abs_zero, zero_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ hM)
  rw [← integral_const_mul]
  change ‖(∫ z, W z.2 * (g : Cell → ℝ) z * ((a * h : Ball) : Cell → ℝ) z ∂smallBallCell : ℝ)‖ ≤ _
  refine norm_integral_le_of_norm_le (hi.const_mul M) (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc
    _ ≤ M * ρ z.2 * |(g : Cell → ℝ) z| * |((a * h : Ball) : Cell → ℝ) z| := by
      gcongr
      exact hW.bound _
    _ = _ := by ring

namespace JoinedParams

variable (q : JoinedParams)

/-- The size `1 + ε⁻¹ (|Ω₁| + |Ω₂|)` of the field `D_a` in the coordinates of the torus. -/
@[expose] noncomputable def smallTimeFactor : ℝ := 1 + q.ε⁻¹ * (|q.Ω.1| + |q.Ω.2|)

theorem one_le_smallTimeFactor : 1 ≤ q.smallTimeFactor :=
  le_add_of_nonneg_right (mul_nonneg (inv_nonneg.2 q.eps_pos.le) (by positivity))

theorem ballField_none (g : Ball) : q.ballField none g =
    (q.ε⁻¹ * q.Ω.1) • smallTorusField (smallCoordinates 0) g +
      (q.ε⁻¹ * q.Ω.2) • smallTorusField (smallCoordinates 1) g := by
  refine Subtype.ext <| funext fun z => ?_
  change (smallTorusField (q.ε⁻¹ • q.Ω) g : Cell → ℝ) z =
    q.ε⁻¹ * q.Ω.1 * (smallTorusField (smallCoordinates 0) g : Cell → ℝ) z +
      q.ε⁻¹ * q.Ω.2 * (smallTorusField (smallCoordinates 1) g : Cell → ℝ) z
  rw [smallTorusField_apply, smallTorusField_apply, smallTorusField_apply]
  have h : ((q.ε⁻¹ • q.Ω, 0) : Cell) = (q.ε⁻¹ * q.Ω.1) • (smallCoordinates 0, (0 : Space)) +
      (q.ε⁻¹ * q.Ω.2) • (smallCoordinates 1, (0 : Space)) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp [smallCoordinates]
    · simp [smallCoordinates]
    · simp
  rw [h, map_add, map_smul, map_smul]
  rfl

theorem ballField_periodic (k : Option (Fin 3)) {g : Ball} (hg : g ∈ smallBallPeriodic) :
    q.ballField k g ∈ smallBallPeriodic := by
  have h := smallFieldFrame_mem_smallBallPeriodic q.ε q.Ω (some k) hg
  cases k <;> exact h

theorem ballField_support (k : Option (Fin 3)) {R : ℝ} {g : Ball}
    (h : SmallBallSupport R (g : Cell → ℝ)) : SmallBallSupport R (q.ballField k g : Cell → ℝ) := by
  cases k with
  | none => exact h.torusField (q.ε⁻¹ • q.Ω)
  | some i => exact h.frame i

theorem ballField_time_comm (k : Option (Fin 3)) (g : Ball) :
    q.ballField k (q.ballField none g) = q.ballField none (q.ballField k g) := by
  cases k with
  | none => rfl
  | some i => exact (smallTorusField_frame (q.ε⁻¹ • q.Ω) i g).symm

theorem ballField_time_average (τ : ℝ) (g : Ball) : q.ballField none (joinedLinearBallAverage τ g) =
    joinedLinearBallAverage τ (q.ballField none g) :=
  smallTorusField_ballAverage (q.ε⁻¹ • q.Ω) τ g

/-- Proposition 5.7, step 4 of the proof, in the ball: a derivative `D_a` or `E_i` in the average of
a function supported in a ball is moved to the average of the other function in the weighted
pairing. The error contains no derivative. The constant is numerical, and the width satisfies `0 <
|τ| ≤ 1/100`. -/
theorem exists_abs_field_trade_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : JoinedParams) {ρ W : Space → ℝ}
    {M V R β X : ℝ} {p ψ : Ball} {G : Cell → ℝ}, SmallBallTest ρ W M → 0 ≤ M → SmallBallWeight ρ V →
      SmallBallTrade ρ R β X p ψ G → ∀ {τ : ℝ}, τ ≠ 0 → |τ| ≤ 1 / 100 → ∀ k : Option (Fin 3),
      |smallBallPair W p (joinedLinearBallAverage τ (q.ballField k ψ)) +
          smallBallPair W (q.ballField k (joinedLinearBallAverage τ p)) ψ| ≤
        C * M * V ^ 3 * q.smallTimeFactor * (β * X) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_abs_frame_trade_le
  obtain ⟨C₂, hC₂, h₂⟩ := exists_abs_torus_trade_le
  refine ⟨C₁ + C₂, by positivity, fun q {ρ W M V R β X p ψ G} hW hM hρ h {τ} hτ hτ₁ k => ?_⟩
  have hV := zero_le_one.trans hρ.one_le
  have hβX : 0 ≤ β * X := mul_nonneg h.factor_nonneg h.square_nonneg
  have hL := q.one_le_smallTimeFactor
  have hB : 0 ≤ M * V ^ 3 * (β * X) := by positivity
  cases k with
  | some i =>
    refine (h₁ hW hM hρ h hτ hτ₁ i).trans ?_
    calc
      _ = C₁ * 1 * (M * V ^ 3 * (β * X)) := by ring
      _ ≤ (C₁ + C₂) * q.smallTimeFactor * (M * V ^ 3 * (β * X)) := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        exact mul_le_mul (by linarith) hL zero_le_one (by positivity)
      _ = _ := by ring
  | none =>
    set a := q.ε⁻¹ * q.Ω.1
    set b := q.ε⁻¹ * q.Ω.2
    have hs (j : Fin 2) : SmallBallSupport (R + |τ|) (joinedLinearBallAverage τ
        (smallTorusField (smallCoordinates j) ψ) : Cell → ℝ) := fun z hz =>
      joinedLinearBallAverage_eq_zero τ (h.support.torusField _) z hz
    have hs' (j : Fin 2) (c : ℝ) : SmallBallSupport (R + |τ|) ((c • joinedLinearBallAverage τ
        (smallTorusField (smallCoordinates j) ψ) : Ball) : Cell → ℝ) := fun z hz => by
      change c * _ = 0
      rw [hs j z hz, mul_zero]
    rw [ballField_none, ballField_none, map_add, map_smul, map_smul,
      smallBallPair_add_right hW.continuous p (hs' 0 a) (hs' 1 b),
      smallBallPair_add_left hW.continuous _ _ h.support, smallBallPair_smul_right,
      smallBallPair_smul_right, smallBallPair_smul_left, smallBallPair_smul_left]
    have e₀ := h₂ hW hM hρ h hτ hτ₁ 0
    have e₁ := h₂ hW hM hρ h hτ hτ₁ 1
    change |smallBallPair W p _ + smallBallPair W _ ψ| ≤ _ at e₀ e₁
    set u₀ := smallBallPair W p (joinedLinearBallAverage τ (smallTorusField (smallCoordinates 0) ψ))
    set u₁ := smallBallPair W p (joinedLinearBallAverage τ (smallTorusField (smallCoordinates 1) ψ))
    set v₀ := smallBallPair W (smallTorusField (smallCoordinates 0) (joinedLinearBallAverage τ p)) ψ
    set v₁ := smallBallPair W (smallTorusField (smallCoordinates 1) (joinedLinearBallAverage τ p)) ψ
    set D := C₂ * M * V ^ 3 * (β * X) with hD
    have hD₀ : 0 ≤ D := by positivity
    have hab : |a| + |b| ≤ q.smallTimeFactor := by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 q.eps_pos), ← mul_add]
      exact le_add_of_nonneg_left zero_le_one
    calc
      |a * u₀ + b * u₁ + (a * v₀ + b * v₁)| = |a * (u₀ + v₀) + b * (u₁ + v₁)| := by
        congr 1
        ring
      _ ≤ |a| * D + |b| * D := (abs_add_le _ _).trans (add_le_add
        ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left e₀ (abs_nonneg a)))
          ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left e₁ (abs_nonneg b))))
      _ = (|a| + |b|) * D := by ring
      _ ≤ q.smallTimeFactor * D := mul_le_mul_of_nonneg_right hab hD₀
      _ = C₂ * q.smallTimeFactor * (M * V ^ 3 * (β * X)) := by
        rw [hD]
        ring
      _ ≤ (C₁ + C₂) * q.smallTimeFactor * (M * V ^ 3 * (β * X)) := by
        gcongr
        linarith
      _ = _ := by ring

end JoinedParams

end NLW
