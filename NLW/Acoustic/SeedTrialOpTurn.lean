module

public import NLW.Acoustic.SeedTrialOpBoost
import all NLW.Radial.JoinedRegularizationCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The rotation between the frame on the ball and the frames of the charts

Sections 5.1 and 6.1. The global frame `E_i = ∂_i + Y_i (1 + T)⁻¹ Y · ∂_Y` of the ball is
orthonormal. In the chart recentered at a point it differs from the frame of the chart by a
rotation, which is given by an explicit formula in the chart variable and `x / (1 + T(x))`. Its
derivatives at the center of the chart are bounded uniformly in the center in `SeedTrialOpTurnJet`.
-/

public section

open scoped ContDiff RealInnerProductSpace

namespace NLW

/-- The common denominator of the rotation in the chart recentered at `x`. It is one
at the center. -/
@[expose] noncomputable def seedTrialOpTurnDenom (x w : Space) : ℝ :=
  (1 + joinedHyperboloidTime w * joinedHyperboloidTime x) / (1 + joinedHyperboloidTime x) +
    ⟪w, (1 + joinedHyperboloidTime x)⁻¹ • x⟫

/-- The vector whose value in the frame at the image point is the image of the value of
`b` in the frame at `w`, for the chart recentered at `x`. -/
@[expose] noncomputable def seedTrialOpTurn (x w b : Space) : Space :=
  let a := (1 + joinedHyperboloidTime x)⁻¹ • x
  b + (((1 - joinedHyperboloidTime x) / (1 + joinedHyperboloidTime x) * ⟪w, b⟫ -
        ⟪a, b⟫ * (1 + joinedHyperboloidTime w)) /
      ((1 + joinedHyperboloidTime w) * seedTrialOpTurnDenom x w)) • w +
    ((⟪a, b⟫ * (1 - joinedHyperboloidTime w ^ 2) +
        ⟪w, b⟫ * (1 + joinedHyperboloidTime w + 2 * ⟪w, a⟫)) /
      ((1 + joinedHyperboloidTime w) * seedTrialOpTurnDenom x w)) • a

private theorem time_pos (x : Space) : 0 < joinedHyperboloidTime x := by
  unfold joinedHyperboloidTime
  positivity

private theorem time_sq (x : Space) : joinedHyperboloidTime x ^ 2 = 1 + ‖x‖ ^ 2 := by
  unfold joinedHyperboloidTime
  exact Real.sq_sqrt (by positivity)

private theorem time_neg (x : Space) : joinedHyperboloidTime (-x) = joinedHyperboloidTime x := by
  rw [joinedHyperboloidTime, norm_neg, joinedHyperboloidTime]

/-- The time coordinate of the image point is positive. -/
theorem joinedHyperboloidTime_boost_neg (w x : Space) :
    0 < joinedHyperboloidTime w * joinedHyperboloidTime x + ⟪w, x⟫ ∧
      joinedHyperboloidTime (joinedHyperboloidBoost w (-x)) =
        joinedHyperboloidTime w * joinedHyperboloidTime x + ⟪w, x⟫ := by
  have hW := time_pos w
  have hX := time_pos x
  have hlt : ‖w‖ * ‖x‖ < joinedHyperboloidTime w * joinedHyperboloidTime x := by
    refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hW.le hX.le) ?_
    rw [mul_pow, mul_pow, time_sq, time_sq]
    nlinarith [sq_nonneg ‖w‖, sq_nonneg ‖x‖]
  have hpos : 0 < joinedHyperboloidTime w * joinedHyperboloidTime x + ⟪w, x⟫ := by
    have := neg_le_of_abs_le (abs_real_inner_le_norm w x)
    linarith
  refine ⟨hpos, ?_⟩
  have h := one_add_norm_boost_sq w (-x)
  rw [time_neg, inner_neg_right, sub_neg_eq_add] at h
  rw [joinedHyperboloidTime, h, Real.sqrt_sq hpos.le]

private theorem denom_eq (x w : Space) :
    seedTrialOpTurnDenom x w * (1 + joinedHyperboloidTime x) =
      1 + (joinedHyperboloidTime w * joinedHyperboloidTime x + ⟪w, x⟫) := by
  have hX : 1 + joinedHyperboloidTime x ≠ 0 := (add_pos one_pos (time_pos x)).ne'
  rw [seedTrialOpTurnDenom, real_inner_smul_right]
  field_simp
  ring

theorem seedTrialOpTurnDenom_pos (x w : Space) : 0 < seedTrialOpTurnDenom x w := by
  have h := denom_eq x w
  have h1 := (joinedHyperboloidTime_boost_neg w x).1
  by_contra hn
  have h2 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hn)
    (by linarith [time_pos x] : 0 ≤ 1 + joinedHyperboloidTime x)
  linarith

/-- The boost carries the frame at `w` to the frame at the image point, turned by
`seedTrialOpTurn`. -/
theorem interiorHyperbolicFrameMap_turn (x w b : Space) :
    interiorHyperbolicFrameMap (joinedHyperboloidBoost w (-x)) (seedTrialOpTurn x w b) =
      fderiv ℝ (fun z => joinedHyperboloidBoost z (-x)) w (interiorHyperbolicFrameMap w b) := by
  obtain ⟨hZ, hT⟩ := joinedHyperboloidTime_boost_neg w x
  have hD := denom_eq x w
  have hD' := (seedTrialOpTurnDenom_pos x w).ne'
  have hW := time_pos w
  have hX := time_pos x
  have hw : ‖w‖ ^ 2 = joinedHyperboloidTime w ^ 2 - 1 := by rw [time_sq]; ring
  have hZ' : 1 + (joinedHyperboloidTime w * joinedHyperboloidTime x + ⟪w, x⟫) ≠ 0 :=
    (add_pos one_pos hZ).ne'
  have hF (y u : Space) : interiorHyperbolicFrameMap y u =
      u + (⟪y, u⟫ / (1 + joinedHyperboloidTime y)) • y := interiorHyperbolicFrameMap_apply y u
  have hu : fderiv ℝ (fun z => joinedHyperboloidBoost z (-x)) w (interiorHyperbolicFrameMap w b) =
      b + (⟪w, b⟫ / (1 + joinedHyperboloidTime w)) • w +
        ((⟪x, b⟫ + ⟪w, b⟫ * ⟪w, x⟫ / (1 + joinedHyperboloidTime w)) /
          (1 + joinedHyperboloidTime x) + ⟪w, b⟫) • x := by
    rw [fderiv_joinedHyperboloidBoost_apply, hF, time_neg]
    simp only [inner_add_right, inner_neg_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hw, real_inner_comm w x]
    match_scalars
    · ring
    · ring
    · field_simp
      ring
  have hin : ⟪joinedHyperboloidBoost w (-x), fderiv ℝ (fun z => joinedHyperboloidBoost z (-x)) w
      (interiorHyperbolicFrameMap w b)⟫ =
      (joinedHyperboloidTime w * joinedHyperboloidTime x + ⟪w, x⟫) *
        (joinedHyperboloidTime x * ⟪w, b⟫ + ⟪x, b⟫ +
          ⟪w, b⟫ * ⟪w, x⟫ / (1 + joinedHyperboloidTime w)) := by
    rw [inner_boost_fderiv, time_neg, hF]
    simp only [inner_add_right, inner_neg_left, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hw, real_inner_comm w x]
    field_simp
    ring
  generalize hm : joinedHyperboloidTime x * ⟪w, b⟫ + ⟪x, b⟫ +
    ⟪w, b⟫ * ⟪w, x⟫ / (1 + joinedHyperboloidTime w) = m at hin
  have hO : seedTrialOpTurn x w b = fderiv ℝ (fun z => joinedHyperboloidBoost z (-x)) w
      (interiorHyperbolicFrameMap w b) -
        (m / (1 + (joinedHyperboloidTime w * joinedHyperboloidTime x + ⟪w, x⟫))) •
          joinedHyperboloidBoost w (-x) := by
    have hD'' : seedTrialOpTurnDenom x w =
        (1 + (joinedHyperboloidTime w * joinedHyperboloidTime x + ⟪w, x⟫)) /
          (1 + joinedHyperboloidTime x) := (eq_div_iff (by positivity)).mpr hD
    rw [hu, ← hm, seedTrialOpTurn, hD'', joinedHyperboloidBoost, time_neg]
    obtain ⟨Z, hs⟩ : ∃ Z, ⟪w, x⟫ = Z - joinedHyperboloidTime w * joinedHyperboloidTime x :=
      ⟨_, eq_sub_of_add_eq' rfl⟩
    simp only [inner_neg_right, real_inner_smul_right, real_inner_smul_left, hs,
      add_sub_cancel] at hZ' ⊢
    match_scalars
    · ring
    · field_simp
      ring
    · field_simp
      ring
  have hB : ‖joinedHyperboloidBoost w (-x)‖ ^ 2 =
      (joinedHyperboloidTime w * joinedHyperboloidTime x + ⟪w, x⟫) ^ 2 - 1 := by
    rw [← hT, time_sq]
    ring
  have h : m / (1 + (joinedHyperboloidTime w * joinedHyperboloidTime x + ⟪w, x⟫)) =
      ⟪joinedHyperboloidBoost w (-x), seedTrialOpTurn x w b⟫ /
        (1 + (joinedHyperboloidTime w * joinedHyperboloidTime x + ⟪w, x⟫)) := by
    rw [hO, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hB, hin]
    field_simp
    ring
  rw [hF, hT, ← h, hO, sub_add_cancel]

end NLW
