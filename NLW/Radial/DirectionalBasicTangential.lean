module

public import NLW.Radial.DirectionalLinearAverage
public import NLW.Radial.PrincipalSmallCutoff

import all NLW.Radial.PrincipalSmallCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The radial support of the directional average

Section 5.4. The directional average at a point depends only on the values at distance at most `|τ|`
in `x`. For `ε ≤ 1/16`, `|τ| ≤ 1` and coefficients which vanish for `κ < 1/4`, the small operator on
the outer interval with the directional averages vanishes outside `3/16 ≤ κ ≤ 1.4 K`, and it does
not change if the field is multiplied by the radial cutoff `smallPlateau`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

/-- The directional average at a point depends only on the values in the points whose radial
variable differs by at most `|τ|`. -/
theorem directionalBasic_average_congr {S τ : ℝ} {Ω : ℝ × ℝ} {f g : Smooth} {z : Outer}
    (h : ∀ w : Outer, |w.1 - z.1| ≤ |τ| → (f : Outer → ℝ) w = (g : Outer → ℝ) w) :
    (directionalOuterAverage S Ω τ f : Outer → ℝ) z =
      (directionalOuterAverage S Ω τ g : Outer → ℝ) z := by
  have hR (w : Outer) (hw : |w.1 - z.1| ≤ |τ|) : (joinedLinearRotationAverage S τ f : Outer → ℝ) w =
      (joinedLinearRotationAverage S τ g : Outer → ℝ) w := by
    rw [joinedLinearRotationAverage, smallRotationAverage_apply, smallRotationAverage_apply]
    exact integral_congr_ae (Eventually.of_forall fun k => h _ hw)
  change (joinedSmoothAverage joinedRadialUnit τ (joinedSmoothAverage (directionalOuterUnit Ω) τ
    (joinedLinearRotationAverage S τ f)) : Outer → ℝ) z =
      (joinedSmoothAverage joinedRadialUnit τ (joinedSmoothAverage (directionalOuterUnit Ω) τ
        (joinedLinearRotationAverage S τ g)) : Outer → ℝ) z
  refine joinedSmoothAverage_congr fun t ht => joinedSmoothAverage_congr fun s _ => hR _ ?_
  change |z.1 + t * 1 + s * 0 - z.1| ≤ |τ|
  rwa [mul_one, mul_zero, add_zero, add_sub_cancel_left]

namespace JoinedParams

variable {q : JoinedParams} {E : JoinedSmallOperator} {τ : ℝ}

/-- For `ε ≤ 1/16`, `|τ| ≤ 1` and coefficients which vanish for `κ < 1/4`, the operator with the
directional averages does not change if the field is multiplied by the radial cutoff
`smallPlateau`. -/
theorem directionalBasic_smallPlateau (hε : q.ε ≤ 1 / 16) (hτ : |τ| ≤ 1)
    (hsupp : E.OuterForall fun e => ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0)
    (g : Smooth) : q.directionalOuterPart E τ (q.smallPlateau * g) = q.directionalOuterPart E τ g
        := by
  have hK := q.one_le_K
  refine Subtype.ext <| funext fun z => directionalBasic_average_congr fun w _ => ?_
  let G := directionalOuterAverage q.S q.Ω τ (q.smallPlateau * g)
  let G' := directionalOuterAverage q.S q.Ω τ g
  change (q.innerCutoff * q.smallOuter E G : Outer → ℝ) w =
    (q.innerCutoff * q.smallOuter E G' : Outer → ℝ) w
  by_cases hw : 1 + q.ε * w.1 < 1 / 4 ∨ 13 / 10 * q.K ≤ 1 + q.ε * w.1
  · rw [cutoff_operator_eq_zero hsupp _ hw, cutoff_operator_eq_zero hsupp _ hw]
  obtain ⟨h₁, h₂⟩ := not_or.1 hw
  rw [not_lt] at h₁
  rw [not_le] at h₂
  have hnear : (G : Outer → ℝ) =ᶠ[𝓝 w] (G' : Outer → ℝ) := by
    have hc : Continuous fun y : Outer => 1 + q.ε * y.1 := by fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (show 3 / 16 < 1 + q.ε * w.1 by
        linarith)),
      hc.continuousAt.eventually (gt_mem_nhds h₂)] with y h₃ h₄
    refine directionalBasic_average_congr fun u hu => ?_
    obtain ⟨h₅, h₆⟩ := shift_le (q := q) hτ hu
    change (q.smallPlateau : Outer → ℝ) u * (g : Outer → ℝ) u = _
    rw [q.smallPlateau_eq_one (by linarith) (by linarith), one_mul]
  change (q.innerCutoff : Outer → ℝ) w * (q.smallOuter E G : Outer → ℝ) w =
    (q.innerCutoff : Outer → ℝ) w * (q.smallOuter E G' : Outer → ℝ) w
  have hd (i : SmallDirection) := joinedLinearDerivation_congr (q.outerField i) hnear
  rw [principalSmall_outer_apply, principalSmall_outer_apply, hnear.self_of_nhds]
  simp only [(hd _).self_of_nhds,
    fun i j => (joinedLinearDerivation_congr (q.outerField i) (hd j)).self_of_nhds]

/-- For `ε ≤ 1/16`, `|τ| ≤ 1` and coefficients which vanish for `κ < 1/4`, the operator with the
directional averages has values supported in `3/16 ≤ κ ≤ 1.4 K`. -/
theorem directionalBasic_eq_zero_of_kappa (hε : q.ε ≤ 1 / 16) (hτ : |τ| ≤ 1)
    (hsupp : E.OuterForall fun e => ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0)
    (g : Smooth) {z : Outer} (hz : 1 + q.ε * z.1 < 3 / 16 ∨ 7 / 5 * q.K ≤ 1 + q.ε * z.1) :
    (q.directionalOuterPart E τ g : Outer → ℝ) z = 0 := by
  have hK := q.one_le_K
  have h : (q.directionalOuterPart E τ g : Outer → ℝ) z =
      (directionalOuterAverage q.S q.Ω τ 0 : Outer → ℝ) z := by
    refine directionalBasic_average_congr fun w hw => ?_
    obtain ⟨h₁, h₂⟩ := shift_le (q := q) hτ hw
    refine cutoff_operator_eq_zero hsupp _ ?_
    rcases hz with hz | hz
    · left
      linarith
    · right
      linarith
  rw [h, map_zero]
  rfl

end JoinedParams

end NLW
