module

public import NLW.Radial.SmallProductBallPull
import all NLW.Radial.HyperbolicBallCover
import all NLW.Radial.JoinedHighOrderCloseModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The scaled rotations in a chart of the ball

Section 5.5 (the rotations in the ball). A rotation about the origin divided by the radius `S` is,
in the hyperbolic chart with center `c`, a vector field on the space variable with an explicit
formula. Its coefficients are polynomials in the chart variable, the time component, `c / S` and `c
/ (1 + √(1 + |c|²))`. These parameters are bounded for `|c| ≤ S` and `S ≥ 1`. The resulting bounds
of the derivatives are used in `SmallProductBallRelations`.
-/

public section

open Finset Metric Set
open scoped ContDiff RealInnerProductSpace

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

variable {T : Type*}

/-- The letters in the ball: the derivatives in the torus directions `t` and the
rotations about the origin divided by `S`. -/
@[expose] noncomputable def smallBallLetter (t : T → ℝ × ℝ) (S : ℝ) :
    T ⊕ Fin 3 → Derivation ℝ Ball Ball :=
  Sum.elim (fun i => smallTorusField (t i)) fun i => joinedAffineDerivation 0 (joinedBallRotation S i)

/-- With the two coordinate directions of the torus these are the letters of the
commuted equations. -/
theorem smallBallLetter_coordinate (S : ℝ) :
    smallBallLetter (fun i : Fin 2 => if i = 0 then ((1 : ℝ), (0 : ℝ)) else (0, 1)) S =
      joinedBallLetter S := by
  funext j
  rcases j with i | i <;> rfl

section Coefficients

private theorem rotation_antisymm (i : Fin 3) (x y : Space) :
    ⟪joinedRotation i x, y⟫ = -⟪x, joinedRotation i y⟫ := by
  fin_cases i <;> simp [joinedRotation, PiLp.inner_apply, Fin.sum_univ_three]

private theorem rotation_self (i : Fin 3) (x : Space) : ⟪x, joinedRotation i x⟫ = 0 := by
  have h := rotation_antisymm i x x
  rw [real_inner_comm] at h
  linarith

/-- The coefficient of a scaled rotation in a chart as a function of the chart
variable and the parameters `S⁻¹`, `c / (1 + √(1 + |c|²))` and `c / S`. -/
@[expose] noncomputable def smallRotationCoefficient (i : Fin 3)
    (x : Space × (ℝ × (Space × Space))) : Space :=
  x.2.1 • joinedRotation i x.1 + (⟪x.1, x.2.2.1⟫ + joinedHyperboloidTime x.1) •
    joinedRotation i x.2.2.2 - ⟪x.1, joinedRotation i x.2.2.1⟫ • x.2.2.2

/-- The parameters of the chart with center `c`. -/
@[expose] noncomputable def smallRotationParameter (S : ℝ) (c : Space) : ℝ × (Space × Space) :=
  (S⁻¹, ((1 + joinedHyperboloidTime c)⁻¹ • c, S⁻¹ • c))

private theorem contDiff_time : ContDiff ℝ ∞ joinedHyperboloidTime :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun _ => ne_of_gt (by positivity)

theorem contDiff_smallRotationCoefficient (i : Fin 3) :
    ContDiff ℝ ∞ (smallRotationCoefficient i) := by
  have h₁ : ContDiff ℝ ∞ fun x : Space × (ℝ × (Space × Space)) => x.1 := contDiff_fst
  have h₂ : ContDiff ℝ ∞ fun x : Space × (ℝ × (Space × Space)) => x.2.1 :=
    contDiff_fst.comp contDiff_snd
  have h₃ : ContDiff ℝ ∞ fun x : Space × (ℝ × (Space × Space)) => x.2.2.1 :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have h₄ : ContDiff ℝ ∞ fun x : Space × (ℝ × (Space × Space)) => x.2.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hM : ContDiff ℝ ∞ (joinedRotation i) := (joinedRotation i).contDiff
  exact ((h₂.smul (hM.comp h₁)).add (((h₁.inner ℝ h₃).add (contDiff_time.comp h₁)).smul
    (hM.comp h₄))).sub ((h₁.inner ℝ (hM.comp h₃)).smul h₄)

/-- The differential of the chart map takes the coefficient field to the scaled
rotation field. -/
theorem fderiv_boost_smallRotationCoefficient (i : Fin 3) (S : ℝ) (c w : Space) :
    fderiv ℝ (fun w => joinedHyperboloidBoost w (-c)) w
        (smallRotationCoefficient i (w, smallRotationParameter S c)) =
      S⁻¹ • joinedRotation i (joinedHyperboloidBoost w (-c)) := by
  have hTc : 0 < joinedHyperboloidTime c := Real.sqrt_pos.2 (by positivity)
  have hTw : 0 < joinedHyperboloidTime w := Real.sqrt_pos.2 (by positivity)
  have hsq : ‖c‖ ^ 2 = joinedHyperboloidTime c ^ 2 - 1 := by
    have := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + ‖c‖ ^ 2)
    unfold joinedHyperboloidTime
    linarith
  have hneg : joinedHyperboloidTime (-c) = joinedHyperboloidTime c := by
    simp only [joinedHyperboloidTime, norm_neg]
  have hd : 1 + joinedHyperboloidTime c ≠ 0 := by positivity
  rw [(boost_hasFDerivAt w (-c)).fderiv]
  set M := joinedRotation i
  set a := (1 + joinedHyperboloidTime c)⁻¹ with ha
  set α := ⟪w, c⟫
  set β := ⟪w, M c⟫
  set τ := joinedHyperboloidTime w with hτ
  -- the vector, up to the factor `S⁻¹`
  have hv : smallRotationCoefficient i (w, smallRotationParameter S c) =
      S⁻¹ • (M w + (a * α + τ) • M c - (a * β) • c) := by
    change S⁻¹ • M w + (⟪w, a • c⟫ + τ) • M (S⁻¹ • c) - ⟪w, M (a • c)⟫ • (S⁻¹ • c) = _
    rw [map_smul, map_smul, real_inner_smul_right, real_inner_smul_right]
    module
  have hB : joinedHyperboloidBoost w (-c) = w + (a * α + τ) • c := by
    change w + (⟪w, -c⟫ / (1 + joinedHyperboloidTime (-c)) - τ) • -c = _
    rw [hneg, inner_neg_right, ha]
    module
  have hL (q : Space) : boostLinearPart w (-c) q = q + (a * ⟪c, q⟫ + τ⁻¹ * ⟪w, q⟫) • c := by
    change q + ((1 + joinedHyperboloidTime (-c))⁻¹ * ⟪-c, q⟫ - τ⁻¹ * ⟪w, q⟫) • -c = _
    rw [hneg, inner_neg_left]
    module
  have hcw : ⟪c, M w⟫ = -β := by rw [real_inner_comm, rotation_antisymm]
  have hww : ⟪w, M w⟫ = 0 := rotation_self i w
  have hcc : ⟪c, M c⟫ = 0 := rotation_self i c
  have h₁ : ⟪c, M w + (a * α + τ) • M c - (a * β) • c⟫ = -β - a * β * ‖c‖ ^ 2 := by
    rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, hcw, hcc,
      real_inner_self_eq_norm_sq]
    ring
  have h₂ : ⟪w, M w + (a * α + τ) • M c - (a * β) • c⟫ = τ * β := by
    rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, hww]
    ring
  have hcoef : a * (-β - a * β * ‖c‖ ^ 2) + τ⁻¹ * (τ * β) = a * β := by
    rw [hsq, inv_mul_cancel_left₀ hTw.ne', ha]
    field_simp
    ring
  rw [hv, map_smul, hL, h₁, h₂, hcoef, hB, map_add, map_smul]
  module

end Coefficients

section Chart

theorem contDiff_smallRotationComponent (i l : Fin 3) (q : ℝ × (Space × Space)) :
    ContDiff ℝ ∞ fun w => ⟪smallAxis l, smallRotationCoefficient i (w, q)⟫ :=
  contDiff_const.inner ℝ ((contDiff_smallRotationCoefficient i).comp
    (contDiff_id.prodMk contDiff_const))

/-- A component of a scaled rotation in the chart with center `c`. -/
@[expose] noncomputable def smallRotationComponent (S : ℝ) (c : Space) (i l : Fin 3) : Ball :=
  smallSpaceFunction (fun w => ⟪smallAxis l,
    smallRotationCoefficient i (w, smallRotationParameter S c)⟫) (contDiff_smallRotationComponent i l _)

/-- The letters in the chart with center `c`. -/
@[expose] noncomputable def smallChartLetter (t : T → ℝ × ℝ) (S : ℝ) (c : Space) :
    T ⊕ Fin 3 → Derivation ℝ Ball Ball :=
  Sum.elim (fun i => smallTorusField (t i))
    fun i => ∑ l, smallRotationComponent S c i l • smallSpaceField (smallAxis l)

theorem smallChartLetter_rotation (t : T → ℝ × ℝ) (S : ℝ) (c : Space) (i : Fin 3) (f : Ball) :
    smallChartLetter t S c (Sum.inr i) f =
      ∑ l, smallRotationComponent S c i l * smallSpaceField (smallAxis l) f := by
  change (∑ l, smallRotationComponent S c i l • smallSpaceField (smallAxis l) :
    Derivation ℝ Ball Ball) f = _
  rw [_root_.sum_apply]
  rfl

/-- The letters commute with the passage to a chart. -/
theorem smallChart_letter (t : T → ℝ × ℝ) (S : ℝ) (c : Space) (j : T ⊕ Fin 3) (f : Ball) :
    smallChart c (smallBallLetter t S j f) = smallChartLetter t S c j (smallChart c f) := by
  rcases j with i | i
  · exact (smallTorusField_pull _ (t i) f).symm
  · rw [smallChartLetter_rotation]
    refine Subtype.ext <| funext fun z => ?_
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    set ξ := smallRotationCoefficient i (z.2, smallRotationParameter S c) with hξ
    have h₁ (l : Fin 3) : ((smallRotationComponent S c i l *
        smallSpaceField (smallAxis l) (smallChart c f) : Ball) : Cell → ℝ) z =
        fderiv ℝ (smallChart c f : Cell → ℝ) z (⟪smallAxis l, ξ⟫ • ((0, smallAxis l) : Cell)) := by
      rw [map_smul]
      change ⟪smallAxis l, ξ⟫ * (smallSpaceField (smallAxis l) (smallChart c f) : Cell → ℝ) z = _
      rw [smallSpaceField_apply, smul_eq_mul]
    simp only [h₁]
    rw [← map_sum]
    have h₂ : ∑ l, ⟪smallAxis l, ξ⟫ • ((0, smallAxis l) : Cell) = (0, ξ) := by
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum]
      · rw [Prod.snd_sum]
        exact smallAxis_expansion ξ
    rw [h₂, smallChart, fderiv_smallPull]
    change fderiv ℝ (f : Cell → ℝ) (z.1, joinedHyperboloidBoost z.2 (-c))
      (0 + joinedBallRotation S i (z.1, joinedHyperboloidBoost z.2 (-c))) = _
    rw [zero_add, joinedBallRotation_apply, hξ, fderiv_boost_smallRotationCoefficient]

theorem smallChart_word (t : T → ℝ × ℝ) (S : ℝ) (c : Space) (b : List (T ⊕ Fin 3)) (f : Ball) :
    smallChart c (derivationWord (smallBallLetter t S) b f) =
      derivationWord (smallChartLetter t S c) b (smallChart c f) := by
  induction b with
  | nil => rfl
  | cons j b ih => rw [derivationWord_cons, smallChart_letter, ih, derivationWord_cons]

end Chart

end NLW
