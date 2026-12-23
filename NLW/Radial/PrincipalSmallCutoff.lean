module

public import NLW.Radial.PrincipalSmallActual

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The averaged small operator does not see the field far from its support

Section 5.4, (5.37). Assume that the coefficients of the small operator on the outer interval vanish
for `κ < 1/4`; the cutoff there vanishes for `κ ≥ 1.3 K`. For `ε ≤ 1/16` and `|τ| ≤ 1` the function
`Π_τ χ E Π_τ F` therefore vanishes outside `3/16 ≤ κ ≤ 1.4 K`, and it does not change if `F` is
multiplied by `smallPlateau`. This smooth radial function is one for `1/8 ≤ κ ≤ 1.4 K` and zero for
`κ ≤ 1/16` and for `κ ≥ 1.45 K`. Hence, for periodic `g`, the product `smallPlateau * g` vanishes
for large `|x|`, so it is a field on the extended outer interval (`smallPlateau_inside`).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

section Average

/-- The average `Π_τ` at a point depends only on the values in the points whose radial variable
differs by at most `|τ|`. -/
theorem small_outerAverage_congr {S τ : ℝ} {f g : Smooth} {z : Outer}
    (h : ∀ w : Outer, |w.1 - z.1| ≤ |τ| → (f : Outer → ℝ) w = (g : Outer → ℝ) w) :
    (joinedLinearOuterAverage S τ f : Outer → ℝ) z =
      (joinedLinearOuterAverage S τ g : Outer → ℝ) z := by
  have hR (w : Outer) (hw : |w.1 - z.1| ≤ |τ|) : (joinedLinearRotationAverage S τ f : Outer → ℝ) w =
      (joinedLinearRotationAverage S τ g : Outer → ℝ) w := by
    rw [joinedLinearRotationAverage, smallRotationAverage_apply, smallRotationAverage_apply]
    exact integral_congr_ae (Eventually.of_forall fun k => h _ hw)
  have hT (i : Fin 2) {f' g' : Smooth}
      (h' : ∀ w : Outer, |w.1 - z.1| ≤ |τ| → (f' : Outer → ℝ) w = (g' : Outer → ℝ) w)
      (w : Outer) (hw : |w.1 - z.1| ≤ |τ|) :
      (joinedSmoothAverage (smallTorusUnit i) τ f' : Outer → ℝ) w =
        (joinedSmoothAverage (smallTorusUnit i) τ g' : Outer → ℝ) w := by
    refine joinedSmoothAverage_congr fun t _ => h' _ ?_
    change |w.1 + t * 0 - z.1| ≤ |τ|
    rwa [mul_zero, add_zero]
  change (joinedSmoothAverage joinedRadialUnit τ (joinedSmoothAverage (smallTorusUnit 0) τ
    (joinedSmoothAverage (smallTorusUnit 1) τ (joinedLinearRotationAverage S τ f))) : Outer → ℝ) z =
      (joinedSmoothAverage joinedRadialUnit τ (joinedSmoothAverage (smallTorusUnit 0) τ
        (joinedSmoothAverage (smallTorusUnit 1) τ (joinedLinearRotationAverage S τ g))) :
          Outer → ℝ) z
  refine joinedSmoothAverage_congr fun t ht => hT 0 (hT 1 hR) _ ?_
  change |z.1 + t * 1 - z.1| ≤ |τ|
  rwa [mul_one, add_sub_cancel_left]

end Average

namespace JoinedParams

variable (q : JoinedParams)

/-- A smooth radial function which is one for `1/8 ≤ κ ≤ 1.4 K` and zero outside
`1/16 < κ < 1.45 K`. -/
@[expose] noncomputable def smallPlateau : Smooth :=
  joinedSmoothRadialFunction (fun x => Real.smoothTransition (16 * (1 + q.ε * x) - 1) *
      Real.smoothTransition (29 - 20 * ((1 + q.ε * x) / q.K)))
    ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_const.add
      (contDiff_const.mul contDiff_id))).sub contDiff_const)).mul
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul
          ((contDiff_const.add (contDiff_const.mul contDiff_id)).div_const _)))))

theorem smallPlateau_apply (z : Outer) : (q.smallPlateau : Outer → ℝ) z =
    Real.smoothTransition (16 * (1 + q.ε * z.1) - 1) *
      Real.smoothTransition (29 - 20 * ((1 + q.ε * z.1) / q.K)) := rfl

theorem smallPlateau_periodic : q.smallPlateau ∈ smallPeriodic :=
  radialFunction_mem_smallPeriodic _

theorem smallPlateau_mem_Icc (z : Outer) : (q.smallPlateau : Outer → ℝ) z ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩

theorem smallPlateau_eq_one {z : Outer} (h₁ : 1 / 8 ≤ 1 + q.ε * z.1)
    (h₂ : 1 + q.ε * z.1 ≤ 7 / 5 * q.K) : (q.smallPlateau : Outer → ℝ) z = 1 := by
  have h₃ : (1 + q.ε * z.1) / q.K ≤ 7 / 5 := (div_le_iff₀ q.K_pos).2 h₂
  rw [smallPlateau_apply, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem smallPlateau_eq_zero {z : Outer}
    (h : 1 + q.ε * z.1 ≤ 1 / 16 ∨ 29 / 20 * q.K ≤ 1 + q.ε * z.1) :
    (q.smallPlateau : Outer → ℝ) z = 0 := by
  rw [smallPlateau_apply]
  rcases h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · have h₃ : 29 / 20 ≤ (1 + q.ε * z.1) / q.K := (le_div_iff₀ q.K_pos).2 h
    rw [Real.smoothTransition.zero_of_nonpos (x := 29 - 20 * ((1 + q.ε * z.1) / q.K))
      (by linarith), mul_zero]

/-- A periodic function multiplied by the radial cutoff is a field on the extended interval. -/
theorem smallPlateau_inside {g : Smooth} (hg : g ∈ smallPeriodic) :
    SmallInside (q.smallPlateau * g) := by
  refine ⟨mul_mem q.smallPlateau_periodic hg, (2 * q.K + 1) / q.ε, fun z hz => ?_⟩
  change (q.smallPlateau : Outer → ℝ) z * (g : Outer → ℝ) z = 0
  have hK := q.K_pos
  have h₁ : 2 * q.K + 1 < q.ε * |z.1| := by
    rw [mul_comm q.ε]
    exact (div_lt_iff₀ q.eps_pos).1 hz
  rw [q.smallPlateau_eq_zero, zero_mul]
  rcases le_total 0 z.1 with h | h
  · rw [abs_of_nonneg h] at h₁
    right
    linarith
  · rw [abs_of_nonpos h, mul_neg] at h₁
    left
    linarith

variable {q} {E : JoinedSmallOperator} {τ : ℝ}

private theorem shift_le {a b : ℝ} (hτ : |τ| ≤ 1) (h : |a - b| ≤ |τ|) :
    1 + q.ε * a ≤ 1 + q.ε * b + q.ε ∧ 1 + q.ε * b ≤ 1 + q.ε * a + q.ε := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 (h.trans hτ)
  have h₃ := mul_le_mul_of_nonneg_left h₁ q.eps_pos.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ q.eps_pos.le
  constructor <;> linarith

private theorem cutoff_operator_eq_zero
    (hsupp : E.OuterForall fun e => ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0)
    (g : Smooth) {z : Outer} (h : 1 + q.ε * z.1 < 1 / 4 ∨ 13 / 10 * q.K ≤ 1 + q.ε * z.1) :
    (q.innerCutoff * q.smallOuter E g : Outer → ℝ) z = 0 := by
  change (q.innerCutoff : Outer → ℝ) z * (q.smallOuter E g : Outer → ℝ) z = 0
  rcases h with h | h
  · rw [principalSmall_outer_apply, hsupp.2.2 z h, zero_mul, add_zero]
    simp only [hsupp.1 _ _ z h, hsupp.2.1 _ z h, zero_mul, Finset.sum_const_zero, add_zero, mul_zero]
  · have h₁ : (q.innerCutoff : Outer → ℝ) z = 0 :=
      joinedShellErrorCutoff_eq_zero q.K_pos (by linarith)
    rw [h₁, zero_mul]

/-- For `ε ≤ 1/16` and `|τ| ≤ 1` the averaged operator does not see the values of the field
outside `1/8 ≤ κ ≤ 1.4 K`. -/
theorem averagedOuter_smallPlateau (hε : q.ε ≤ 1 / 16) (hτ : |τ| ≤ 1)
    (hsupp : E.OuterForall fun e => ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0)
    (g : Smooth) : q.averagedOuter E τ (q.smallPlateau * g) = q.averagedOuter E τ g := by
  have hK := q.one_le_K
  refine Subtype.ext <| funext fun z => small_outerAverage_congr fun w _ => ?_
  let G := joinedLinearOuterAverage q.S τ (q.smallPlateau * g)
  let G' := joinedLinearOuterAverage q.S τ g
  change (q.innerCutoff * q.smallOuter E G : Outer → ℝ) w =
    (q.innerCutoff * q.smallOuter E G' : Outer → ℝ) w
  by_cases hw : 1 + q.ε * w.1 < 1 / 4 ∨ 13 / 10 * q.K ≤ 1 + q.ε * w.1
  · rw [cutoff_operator_eq_zero hsupp _ hw, cutoff_operator_eq_zero hsupp _ hw]
  obtain ⟨h₁, h₂⟩ := not_or.1 hw
  rw [not_lt] at h₁
  rw [not_le] at h₂
  have hnear : (G : Outer → ℝ) =ᶠ[𝓝 w] (G' : Outer → ℝ) := by
    have hc : Continuous fun y : Outer => 1 + q.ε * y.1 := by fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (show 3 / 16 < 1 + q.ε * w.1 by linarith)),
      hc.continuousAt.eventually (gt_mem_nhds h₂)] with y h₃ h₄
    refine small_outerAverage_congr fun u hu => ?_
    obtain ⟨h₅, h₆⟩ := shift_le (q := q) hτ hu
    change (q.smallPlateau : Outer → ℝ) u * (g : Outer → ℝ) u = _
    rw [q.smallPlateau_eq_one (by linarith) (by linarith), one_mul]
  change (q.innerCutoff : Outer → ℝ) w * (q.smallOuter E G : Outer → ℝ) w =
    (q.innerCutoff : Outer → ℝ) w * (q.smallOuter E G' : Outer → ℝ) w
  have hd (i : SmallDirection) := joinedLinearDerivation_congr (q.outerField i) hnear
  rw [principalSmall_outer_apply, principalSmall_outer_apply, hnear.self_of_nhds]
  simp only [(hd _).self_of_nhds,
    fun i j => (joinedLinearDerivation_congr (q.outerField i) (hd j)).self_of_nhds]

/-- For `ε ≤ 1/16` and `|τ| ≤ 1` the averaged operator has values supported in
`3/16 ≤ κ ≤ 1.4 K`. -/
theorem averagedOuter_eq_zero_of_kappa (hε : q.ε ≤ 1 / 16) (hτ : |τ| ≤ 1)
    (hsupp : E.OuterForall fun e => ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0)
    (g : Smooth) {z : Outer} (hz : 1 + q.ε * z.1 < 3 / 16 ∨ 7 / 5 * q.K ≤ 1 + q.ε * z.1) :
    (q.averagedOuter E τ g : Outer → ℝ) z = 0 := by
  have hK := q.one_le_K
  have h : (q.averagedOuter E τ g : Outer → ℝ) z =
      (joinedLinearOuterAverage q.S τ 0 : Outer → ℝ) z := by
    refine small_outerAverage_congr fun w hw => ?_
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
