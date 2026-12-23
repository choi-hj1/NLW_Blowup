module

public import NLW.Radial.JoinedLinearDefsCloseBall
public import NLW.Radial.JoinedLinearDefsPerturbOuter
import all NLW.Radial.JoinedLinearDefsSobolevBall
import NLW.Radial.HyperbolicWeightedRegularization
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The averaged perturbation on the ball

Proposition 5.3, steps 2 and 3 of the proof, on smooth joined fields and at the points of
`q.ballSet`. For a fixed width `0 < |τ| ≤ 1/100` the derivatives of order at most `k` of the
averaged small operator on the ball are bounded by `C` times the norm of the slots of order ten of
the field; `C` may depend on `τ` and `k`. For `|τ| ≤ 1/100` the values of the averaged operator
differ from those of the operator without averages by at most `C |τ|` times the norm of the slots of
order `13`, with `C` independent of `τ` and the field. A point of the average of width `|s| ≤ 1/100`
changes `κ` by a factor between `0.98` and `1.03`.
-/

public section

open Filter Finset MeasureTheory
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

namespace JoinedParams

variable (q : JoinedParams)

section Kappa

/-- The hyperbolic radius of a point of the average differs by at most the width. -/
private theorem arsinh_family {s : ℝ} (hs : |s| ≤ 1 / 100) {p : Space} (hp : ‖p‖ ≤ 1) (Y : Space) :
    |Real.arsinh ‖joinedHyperboloidBoost (s • p) (-Y)‖ - Real.arsinh ‖Y‖| ≤ 1 / 100 := by
  set Z := joinedHyperboloidBoost (s • p) (-Y) with hZ
  have h₀ (x : Space) : hyperbolicChartDist x 0 = Real.arsinh ‖x‖ := by
    rw [hyperbolicChartDist, joinedHyperboloidBoost_zero]
  have hv : ‖s • p‖ ≤ 1 / 100 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hp).trans hs
  have hd : hyperbolicChartDist Z Y ≤ 1 / 100 := by
    have h₁ : joinedHyperboloidBoost Z Y = s • p := by
      simpa only [neg_neg] using joinedHyperboloidBoost_neg_inverse (s • p) (-Y)
    rw [hyperbolicChartDist, h₁]
    refine le_trans ?_ hv
    exact (Real.arsinh_le_arsinh.2 (Real.self_le_sinh_iff.2 (norm_nonneg _))).trans_eq
      (Real.arsinh_sinh _)
  rw [← h₀, ← h₀, abs_le]
  constructor
  · have h := hyperbolicChartDist_triangle Y Z 0
    rw [hyperbolicChartDist_comm Y Z] at h
    linarith
  · have h := hyperbolicChartDist_triangle Z Y 0
    linarith

/-- A point of an average of width at most `1/100` has comparable `κ`. -/
theorem ballKappa_family {s : ℝ} (hs : |s| ≤ 1 / 100) {p : Cell} (hp : p ∈ joinedLinearBallParameters)
    (y : Cell) : 98 / 100 * q.ballKappa y.2 ≤ q.ballKappa (joinedLinearBallFamily s (p, y)).2 ∧
      q.ballKappa (joinedLinearBallFamily s (p, y)).2 ≤ 103 / 100 * q.ballKappa y.2 := by
  have h := abs_le.1 (arsinh_family hs (mem_closedBall_zero_iff.1 hp.2) y.2)
  have hαL := mul_pos q.alpha_pos q.L_pos
  set t := Real.arsinh ‖joinedHyperboloidBoost (s • p.2) (-y.2)‖ - Real.arsinh ‖y.2‖ with ht
  have he : q.ballKappa (joinedLinearBallFamily s (p, y)).2 = Real.exp (-2 * t) * q.ballKappa y.2 := by
    change Real.exp (-2 * Real.arsinh ‖joinedHyperboloidBoost (s • p.2) (-y.2)‖) / _ =
      Real.exp (-2 * t) * (Real.exp (-2 * Real.arsinh ‖y.2‖) / _)
    rw [← mul_div_assoc, ← Real.exp_add, ht]
    congr 2
    ring
  have hκ := q.ballKappa_pos y.2
  have h₁ : 98 / 100 ≤ Real.exp (-2 * t) := by
    have := Real.add_one_le_exp (-2 * t)
    linarith [h.2]
  have h₂ : Real.exp (-2 * t) ≤ 103 / 100 := by
    have h₃ := Real.add_one_le_exp (2 * t)
    have h₄ : 98 / 100 ≤ Real.exp (2 * t) := by linarith [h.1]
    have h₅ : Real.exp (-2 * t) = (Real.exp (2 * t))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [h₅, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    exact le_trans (by norm_num) h₄
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_right h₁ hκ.le, mul_le_mul_of_nonneg_right h₂ hκ.le⟩

/-- A compact region of the ball which contains the points of the averages of width at most
`1/100` of the points with `κ ≥ K`. -/
private noncomputable def largeSet : Set Cell :=
  (Set.Icc (-1 : ℝ) 2 ×ˢ Set.Icc (-1 : ℝ) 2) ×ˢ Metric.closedBall (0 : Space) (q.radiusAt (98 / 100))

private theorem isCompact_largeSet : IsCompact q.largeSet :=
  (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)

private theorem family_mem_largeSet {s : ℝ} (hs : |s| ≤ 1 / 100) {p : Cell}
    (hp : p ∈ joinedLinearBallParameters) {y : Cell} (hy : y ∈ q.ballSet) :
    joinedLinearBallFamily s (p, y) ∈ q.largeSet := by
  have hκ := q.K_le_ballKappa hy.2
  have h := (q.ballKappa_family hs hp y).1
  have hs' := abs_le.1 hs
  have hbound {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
      a + s * b ∈ Set.Icc (-1 : ℝ) 2 := by
    have h₁ : |s * b| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (hs.trans (by norm_num)) (abs_le.2 hb) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
    have h₂ := abs_le.1 h₁
    constructor <;> linarith [ha.1, ha.2]
  refine ⟨⟨hbound hy.1.1 hp.1.1, hbound hy.1.2 hp.1.2⟩, mem_closedBall_zero_iff.2
    ((q.le_ballKappa_iff (by norm_num)).1 ?_)⟩
  linarith

private theorem largeSet_kappa {y : Cell} (hy : y ∈ q.largeSet) : 98 / 100 * q.K ≤ q.ballKappa y.2 :=
  (q.le_ballKappa_iff (by norm_num)).2 (mem_closedBall_zero_iff.1 hy.2)

end Kappa

section Operator

/-- The components are bounded by one more derivative on a compact set. -/
private theorem ballFieldJet_le (Q : Set Cell) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Q, ∀ f : Ball,
    q.ballFieldJet k y f ≤ C * smallJet (joinedLinearPoint y) joinedLinearBallLetter (k + 1) f := by
  have hT (c : Option (Option (Fin 3))) : JoinedLinearTame Q joinedLinearBallLetter
      (fun k y f => smallJet (joinedLinearPoint y) joinedLinearBallLetter k f) 1 (q.ballComponent c) := by
    match c with
    | none => exact JoinedLinearTame.id.mono (fun _ _ _ => smallJet_le_succ _ _ _ _) zero_le_one
    | some none =>
      exact JoinedLinearTame.time (T := fun f => f)
        (fun i => JoinedLinearTame.id.field (Sum.inl i)) q.ε q.Ω
    | some (some i) => exact JoinedLinearTame.id.field (Sum.inr i)
  choose C hC h using fun c => hT c k
  refine ⟨∑ c, C c, sum_nonneg fun c _ => hC c, fun y hy f => ?_⟩
  rw [ballFieldJet, sum_mul]
  exact sum_le_sum fun c _ => h c y hy f

/-- The localized small operator on the ball is of order two. -/
private theorem exists_local_ball_le {Q : Set Cell} (hQ : IsCompact Q) (E : JoinedSmallOperator)
    (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Q, ∀ f : Ball, smallJet (joinedLinearPoint y)
      joinedLinearBallLetter k (q.ballOuterCutoff * q.smallBall E f) ≤
        C * smallJet (joinedLinearPoint y) joinedLinearBallLetter (k + 2) f := by
  obtain ⟨C, hC, h⟩ := ((q.tame_smallBall hQ E).mul_left hQ q.ballOuterCutoff) k
  obtain ⟨C', hC', h'⟩ := q.ballFieldJet_le Q (k + 1)
  refine ⟨C * C', mul_nonneg hC hC', fun y hy f => (h y hy f).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h' y hy f) hC

theorem averagedBall_apply (E : JoinedSmallOperator) (τ : ℝ) (f : Ball) : q.averagedBall E τ f =
    joinedLinearBallAverage τ (q.ballOuterCutoff * q.smallBall E (joinedLinearBallAverage τ f)) := rfl

/-- For a fixed width `0 < |τ| ≤ 1/100`, at the points of `q.ballSet`, the derivatives of order at
most `k` of the averaged small operator on the ball are bounded by `C` times the norm of the slots of
order ten of the field; `C` may depend on `τ` and `k`. -/
theorem exists_averagedBall_jet_le (E : JoinedSmallOperator) (i₀ : Option UnitSphere) {τ : ℝ}
    (hτ : τ ≠ 0) (hτ₁ : |τ| ≤ 1 / 100) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : q.fieldSpace),
      ∀ y ∈ q.ballSet, smallJet (joinedLinearPoint y) joinedLinearBallLetter k
        (q.averagedBall E τ (z : Ball × Smooth).1) ≤ C * ‖q.fieldJet 10 i₀ z‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_joinedLinearBallAverage_jet_le hτ q.isCompact_ballSet k
  obtain ⟨C₂, hC₂, h₂⟩ := q.exists_local_ball_le q.isCompact_largeSet E 0
  obtain ⟨C₃, hC₃, h₃⟩ := exists_joinedLinearBallAverage_jet_le hτ q.isCompact_largeSet 2
  obtain ⟨C₄, hC₄, h₄⟩ := q.exists_field_ball_jet_le i₀ 0
  refine ⟨C₁ * (C₂ * (C₃ * C₄)), by positivity, fun z y hy => ?_⟩
  set X := ‖q.fieldJet 10 i₀ z‖ with hX
  have hX₀ : 0 ≤ X := norm_nonneg _
  rw [averagedBall_apply, mul_assoc]
  refine h₁ _ y hy _ (by positivity) fun p hp => ?_
  have hy' := q.family_mem_largeSet hτ₁ hp hy
  refine (h₂ _ hy' _).trans ?_
  rw [mul_assoc C₂, mul_assoc C₃]
  refine mul_le_mul_of_nonneg_left (h₃ _ _ hy' _ (by positivity) fun p' hp' => ?_) hC₂
  refine h₄ z _ ?_
  have h₅ := (q.ballKappa_family hτ₁ hp' (joinedLinearBallFamily τ (p, y))).1
  linarith [q.largeSet_kappa hy', q.K_pos]

/-- For `|τ| ≤ 1/100`, at the points of `q.ballSet`, the value of the averaged small operator on the
ball differs from that of the operator without averages by at most `C |τ|` times the norm of the
slots of order `13` of the field, with `C` independent of `τ` and the field. -/
theorem exists_averagedBall_sub_le (E : JoinedSmallOperator) (i₀ : Option UnitSphere) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : q.fieldSpace) (τ : ℝ), |τ| ≤ 1 / 100 → ∀ y ∈ q.ballSet,
      |(q.averagedBall E τ (z : Ball × Smooth).1 : Cell → ℝ) y -
        (q.averagedBall E 0 (z : Ball × Smooth).1 : Cell → ℝ) y| ≤ C * |τ| * ‖q.fieldJet 13 i₀ z‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_joinedLinearBallAverage_le q.isCompact_ballSet
  obtain ⟨C₂, hC₂, h₂⟩ := q.exists_local_ball_le q.isCompact_largeSet E 0
  obtain ⟨C₃, hC₃, h₃⟩ := exists_joinedLinearBallAverage_sub_le q.isCompact_largeSet 2
  obtain ⟨C₄, hC₄, h₄⟩ := q.exists_field_ball_jet_le i₀ 3
  obtain ⟨C₅, hC₅, h₅⟩ := exists_joinedLinearBallAverage_sub_le q.isCompact_ballSet 0
  obtain ⟨C₆, hC₆, h₆⟩ := q.exists_local_ball_le q.isCompact_largeSet E 1
  refine ⟨C₁ * (C₂ * (C₃ * C₄)) + C₅ * (C₆ * C₄), by positivity, fun z τ hτ y hy => ?_⟩
  set f := (z : Ball × Smooth).1 with hf
  set X := ‖q.fieldJet 13 i₀ z‖ with hX
  have hX₀ : 0 ≤ X := norm_nonneg _
  have hτ₂ : |τ| ≤ 1 := hτ.trans (by norm_num)
  let Q (u : Ball) : Ball := q.ballOuterCutoff * q.smallBall E u
  have hsplit : q.averagedBall E τ f - q.averagedBall E 0 f =
      joinedLinearBallAverage τ (Q (joinedLinearBallAverage τ f - f)) +
        (joinedLinearBallAverage τ (Q f) - Q f) := by
    have h : Q (joinedLinearBallAverage τ f - f) = Q (joinedLinearBallAverage τ f) - Q f := by
      change _ * q.smallBall E _ = _
      rw [map_sub, mul_sub]
    rw [averagedBall_zero, averagedBall_apply, h, map_sub]
    abel
  have hval : (q.averagedBall E τ f : Cell → ℝ) y - (q.averagedBall E 0 f : Cell → ℝ) y =
      (joinedLinearBallAverage τ (Q (joinedLinearBallAverage τ f - f)) : Cell → ℝ) y +
        ((joinedLinearBallAverage τ (Q f) - Q f : Ball) : Cell → ℝ) y :=
    congrArg (fun u : Ball => (u : Cell → ℝ) y) hsplit
  rw [hval]
  have e₁ : |(joinedLinearBallAverage τ (Q (joinedLinearBallAverage τ f - f)) : Cell → ℝ) y| ≤
      C₁ * (C₂ * (C₃ * |τ| * (C₄ * X))) := by
    refine h₁ _ τ hτ₂ y hy _ (by positivity) fun p hp => ?_
    have hy' := q.family_mem_largeSet hτ hp hy
    refine (h₂ _ hy' _).trans (mul_le_mul_of_nonneg_left ?_ hC₂)
    refine h₃ f τ hτ₂ _ hy' _ (by positivity) fun s hs p' hp' => h₄ z _ ?_
    have h₅ := (q.ballKappa_family (hs.trans hτ) hp' (joinedLinearBallFamily τ (p, y))).1
    linarith [q.largeSet_kappa hy', q.K_pos]
  have e₂ : |((joinedLinearBallAverage τ (Q f) - Q f : Ball) : Cell → ℝ) y| ≤
      C₅ * |τ| * (C₆ * (C₄ * X)) := by
    refine h₅ (Q f) τ hτ₂ y hy _ (by positivity) fun s hs p hp => ?_
    have hy' := q.family_mem_largeSet (hs.trans hτ) hp hy
    refine (h₆ _ hy' f).trans (mul_le_mul_of_nonneg_left (h₄ z _ ?_) hC₆)
    linarith [q.largeSet_kappa hy', q.K_pos]
  refine (abs_add_le _ _).trans ((add_le_add e₁ e₂).trans_eq ?_)
  ring

/-- For `|τ| ≤ 1/100` the averaged small operator on the ball vanishes for `κ < 1.05 K`. -/
theorem joinedLinearDefs_averagedBall_eq_zero (E : JoinedSmallOperator) {τ : ℝ} (hτ : |τ| ≤ 1 / 100) (f : Ball)
    {y : Cell} (hy : q.ballKappa y.2 < 21 / 20 * q.K) : (q.averagedBall E τ f : Cell → ℝ) y = 0 := by
  obtain ⟨m, -, -, h⟩ := exists_joinedLinearBallAverage_eq_integral
  rw [averagedBall_apply, h]
  refine (setIntegral_congr_fun isCompact_joinedLinearBallParameters.measurableSet
    (g := fun _ => (0 : ℝ)) fun p hp => ?_).trans (integral_zero _ _)
  have h₁ := (q.ballKappa_family hτ hp y).2
  change m p * ((q.ballOuterCutoff : Cell → ℝ) _ * _) = 0
  rw [q.ballOuterCutoff_eq_zero (by linarith [q.K_pos]), zero_mul, mul_zero]

end Operator

end JoinedParams

end NLW
