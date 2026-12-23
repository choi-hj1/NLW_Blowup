module

public import NLW.Radial.JoinedLinearDefsNorm
import Mathlib.Tactic.Linarith

/-! # The operator is bounded on the joined fields

Section 5.1, (5.8). For `1 ≤ j` the slots of order `j - 1` of the operator applied to a smooth
joined field are bounded by the slots of order `j` of the field. Hence the operator extends to the
Hilbert space of fields of order `j`, and on smooth jets it is given by its formula. The constants
are qualitative: they depend on all the parameters.
-/

public section

open Filter Finset
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

variable (q : JoinedParams)

section Regions

/-- On the ball `ξ ≤ ξ(x_c)` one has `κ ≥ K`. -/
theorem K_le_ballKappa {Y : Space} (hY : Y ∈ hyperbolicChartClosedBall 0 q.xiCut) :
    q.K ≤ q.ballKappa Y := by
  have h : hyperbolicChartDist Y 0 ≤ q.xiCut := hY
  rw [hyperbolicChartDist, joinedHyperboloidBoost_zero] at h
  have h₁ : radialKappa q.α q.L q.xiCut = q.K := radialKappa_radialXi q.alpha_pos q.L_pos q.K_pos
  rw [← h₁]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by linarith))
    (mul_pos q.alpha_pos q.L_pos).le

theorem kappa_le_K {x : ℝ} (hx : x ≤ q.right) : q.kappa x ≤ q.K := by
  have h : 1 + q.ε * x ≤ q.K := by
    have h₁ := mul_le_mul_of_nonneg_left hx q.eps_pos.le
    rw [right, mul_div_cancel₀ _ q.eps_pos.ne'] at h₁
    linarith
  rw [kappa, joinedLinearClamp]
  linarith [mul_nonpos_of_nonneg_of_nonpos (joinedLinearBand_mem_Icc (7 / 10) (9 / 5)
    ((1 + q.ε * x) / q.K)).1 (sub_nonpos.2 h)]

theorem isOpen_overlap : IsOpen q.overlap := isOpen_Ioo

/-- Near a point of the overlap the two components of a joined field represent each other. -/
theorem fieldSpace_eventuallyEq (z : q.fieldSpace) {w : Outer} (hw : w.1 ∈ q.overlap) :
    ((z : Ball × Smooth).2 : Outer → ℝ) =ᶠ[𝓝 w] (q.transition (z : Ball × Smooth).1 : Outer → ℝ) :=
  (continuousAt_fst.eventually (q.isOpen_overlap.mem_nhds hw)).mono fun y hy =>
    sub_eq_zero.1 (z.2.2.2.2 y (Set.notMem_compl_iff.2 hy))

/-- The part of the ball with `K ≤ κ ≤ 1.4 K`. -/
private theorem isCompact_seam : IsCompact (q.ballSet ∩ {y | q.ballKappa y.2 ≤ 7 / 5 * q.K}) :=
  q.isCompact_ballSet.inter_right
    (isClosed_le (q.continuous_ballKappa.comp continuous_snd) continuous_const)

private theorem seam_bounds {y : Cell} (hy : y ∈ q.ballSet ∩ {y | q.ballKappa y.2 ≤ 7 / 5 * q.K}) :
    9 / 10 * q.K < q.ballKappa y.2 ∧ q.ballKappa y.2 < 3 / 2 * q.K := by
  have h₁ := q.K_le_ballKappa hy.1.2
  have h₂ : q.ballKappa y.2 ≤ 7 / 5 * q.K := hy.2
  have hK := q.K_pos
  constructor <;> linarith

/-- The points of the outer interval over the part `K ≤ κ ≤ 1.4 K` of the ball. -/
@[expose] noncomputable def seamSet : Set Outer :=
  q.ballPoint '' (q.ballSet ∩ {y | q.ballKappa y.2 ≤ 7 / 5 * q.K})

theorem isCompact_seamSet : IsCompact q.seamSet :=
  q.isCompact_seam.image_of_continuousOn fun y hy => (q.continuousAt_ballPoint
    (q.ne_zero_of_ballKappa ((q.seam_bounds hy).2.trans (by linarith [q.K_pos])))).continuousWithinAt

theorem seamSet_mem {w : Outer} (hw : w ∈ q.seamSet) : w.1 ∈ q.overlap ∧ ‖w.2.2‖ = 1 := by
  obtain ⟨y, hy, rfl⟩ := hw
  obtain ⟨h₁, h₂⟩ := q.seam_bounds hy
  exact ⟨q.ballOuter_mem_overlap h₁ h₂,
    q.norm_ballPoint (q.ne_zero_of_ballKappa (h₂.trans (by linarith [q.K_pos])))⟩

/-- The ball representation of an outer source which vanishes for `κ > 1.4 K`. -/
theorem exists_sourceToBall_ball_le (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Smooth,
    (∀ w : Outer, 7 / 5 * q.K < 1 + q.ε * w.1 → (g : Outer → ℝ) w = 0) → ∀ y ∈ q.ballSet, ∀ M : ℝ,
      0 ≤ M → (q.ballPoint y ∈ q.seamSet → q.outerPoint (q.ballPoint y) = y →
        smallJet (joinedLinearPoint (q.ballPoint y)) q.outerLetter k g ≤ M) →
      smallJet (joinedLinearPoint y) joinedLinearBallLetter k (q.sourceToBall g) ≤ C * M := by
  obtain ⟨C, hC, h⟩ := q.exists_sourceToBall_jet_le q.isCompact_seamSet
    (fun w hw => q.seamSet_mem hw) k
  refine ⟨C, hC, fun g hg y hy M hM hgM => ?_⟩
  by_cases hκ : q.ballKappa y.2 ≤ 7 / 5 * q.K
  · have hy' : q.ballPoint y ∈ q.seamSet := ⟨y, ⟨hy, hκ⟩, rfl⟩
    obtain ⟨h₁, h₂⟩ := q.seam_bounds ⟨hy, hκ⟩
    have hp := q.outerPoint_ballPoint h₁ h₂
    have h₃ := h _ hy' g
    rw [hp] at h₃
    exact h₃.trans (mul_le_mul_of_nonneg_left (hgM hy' hp) hC)
  · have h₀ : (q.sourceToBall g : Cell → ℝ) =ᶠ[𝓝 y] ((0 : Ball) : Cell → ℝ) := by
      filter_upwards [(q.continuous_ballKappa.comp continuous_snd).continuousAt.eventually
        (lt_mem_nhds (not_le.1 hκ))] with w hw
      rw [sourceToBall_apply, hg _ (by rw [ballPoint, one_add_eps_ballOuter]; exact hw), mul_zero]
      rfl
    rw [joinedLinearJet_congr _ k h₀, smallJet_zero]
    exact mul_nonneg hC hM

/-- The outer representation of a source on the ball which vanishes for `κ < 1.05 K` is zero near
the outer interval. -/
theorem sourceTransition_eventually_zero {g : Ball}
    (hg : ∀ y : Cell, q.ballKappa y.2 < 21 / 20 * q.K → (g : Cell → ℝ) y = 0) {w : Outer}
    (hw : w ∈ q.outerSet) : (q.sourceTransition g : Outer → ℝ) =ᶠ[𝓝 w] ((0 : Smooth) : Outer → ℝ) := by
  have hy : ‖w.2.2‖ = 1 := mem_sphere_zero_iff_norm.1 hw.2.2
  have h₁ : q.ballKappa (q.outerPoint w).2 < 21 / 20 * q.K := by
    change q.ballKappa (q.radius w.1 • w.2.2) < _
    rw [q.ballKappa_radius_smul w.1 hy]
    linarith [q.kappa_le_K hw.1.2, q.K_pos]
  filter_upwards [((q.continuous_ballKappa.comp (continuous_snd.comp
    q.continuous_outerPoint)).continuousAt (x := w)).eventually (gt_mem_nhds h₁)] with v hv
  change q.sourceFactor v.1 * (g : Cell → ℝ) (q.outerPoint v) = 0
  rw [hg _ hv, mul_zero]

end Regions

section Zero

theorem averagedOuter_zero (E : JoinedSmallOperator) (F : Smooth) :
    q.averagedOuter E 0 F = q.innerCutoff * q.smallOuter E F := by
  have h (u : Smooth) : joinedLinearOuterAverage q.S 0 u = u :=
    congrArg (fun T : Smooth →ₗ[ℝ] Smooth => T u) (joinedLinearOuterAverage_zero q.S)
  change joinedLinearOuterAverage q.S 0 (q.innerCutoff * q.smallOuter E
    (joinedLinearOuterAverage q.S 0 F)) = _
  rw [h, h]

theorem averagedBall_zero (E : JoinedSmallOperator) (f : Ball) :
    q.averagedBall E 0 f = q.ballOuterCutoff * q.smallBall E f := by
  have h (u : Ball) : joinedLinearBallAverage 0 u = u :=
    congrArg (fun T : Ball →ₗ[ℝ] Ball => T u) joinedLinearBallAverage_zero
  change joinedLinearBallAverage 0 (q.ballOuterCutoff * q.smallBall E
    (joinedLinearBallAverage 0 f)) = _
  rw [h, h]

theorem innerCutoff_eq_zero {w : Outer} (hw : 13 / 10 * q.K ≤ 1 + q.ε * w.1) :
    (q.innerCutoff : Outer → ℝ) w = 0 :=
  joinedShellErrorCutoff_eq_zero q.K_pos (by linarith)

theorem ballOuterCutoff_eq_zero {y : Cell} (hy : q.ballKappa y.2 ≤ 11 / 10 * q.K) :
    (q.ballOuterCutoff : Cell → ℝ) y = 0 := by
  change 1 - joinedShellErrorCutoff q.K (q.ballKappa y.2) = 0
  rw [joinedShellErrorCutoff_eq_one q.K_pos (by linarith), sub_self]

theorem smallOuter_congr (E : JoinedSmallOperator) {F F' : Smooth} {w : Outer}
    (h : (F : Outer → ℝ) =ᶠ[𝓝 w] (F' : Outer → ℝ)) :
    (q.smallOuter E F : Outer → ℝ) =ᶠ[𝓝 w] (q.smallOuter E F' : Outer → ℝ) := by
  have h₁ (k) := joinedLinearDerivation_congr (q.outerField k) h
  have h₂ (n k) := joinedLinearDerivation_congr (q.outerField k) (h₁ n)
  filter_upwards [h, eventually_all.2 h₁, eventually_all.2 fun n => eventually_all.2 (h₂ n)]
    with v hv hv₁ hv₂
  simp only [smallOuter_apply]
  change (∑ k, ∑ n, E.outer₂ k n * q.outerField k (q.outerField n F) : Smooth).1 v +
      (∑ k, E.outer₁ k * q.outerField k F : Smooth).1 v + (E.outer₀ : Outer → ℝ) v * _ =
    (∑ k, ∑ n, E.outer₂ k n * q.outerField k (q.outerField n F') : Smooth).1 v +
      (∑ k, E.outer₁ k * q.outerField k F' : Smooth).1 v + (E.outer₀ : Outer → ℝ) v * _
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, MulMemClass.coe_mul, Pi.mul_apply,
    hv, hv₁, hv₂]

/-- The bound of the operator on the ball at each point. -/
theorem exists_operator_ball_le (P₁ : Smooth) (E : JoinedSmallOperator) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ q.ballSet, ∀ z : q.fieldSpace, smallJet (joinedLinearPoint y)
      joinedLinearBallLetter k (q.smoothOperator P₁ E 0 0 z).1 ≤
        C * q.ballFieldJet (k + 1) y (z : Ball × Smooth).1 := by
  obtain ⟨C₁, hC₁, h₁⟩ := ((q.tame_ballOperator q.isCompact_ballSet).add
    ((q.tame_smallBall q.isCompact_ballSet E).mul_left q.isCompact_ballSet q.ballOuterCutoff)) k
  obtain ⟨C₂, hC₂, h₂⟩ := q.exists_sourceToBall_ball_le k
  obtain ⟨C₃, hC₃, h₃⟩ := ((q.tame_smallOuter_transition q.isCompact_seamSet
    (fun w hw => q.overlap_subset_clampInterval (q.seamSet_mem hw).1) E).mul_left
      q.isCompact_seamSet q.innerCutoff) k
  refine ⟨C₁ + C₂ * C₃, by positivity, fun y hy z => ?_⟩
  rw [smoothOperator_fst, averagedBall_zero, averagedOuter_zero, add_mul, mul_assoc C₂]
  refine (smallJet_add_le _ _ _ _ _).trans (add_le_add (h₁ y hy _) (h₂ _ (fun w hw => ?_) y hy _
    (mul_nonneg hC₃ (q.ballFieldJet_nonneg _ _ _)) fun hw hp => ?_))
  · change (q.innerCutoff : Outer → ℝ) w * _ = 0
    rw [q.innerCutoff_eq_zero (by linarith [q.K_pos]), zero_mul]
  · have hF := q.smallOuter_congr E (q.fieldSpace_eventuallyEq z (q.seamSet_mem hw).1)
    have h := h₃ _ hw (z : Ball × Smooth).1
    dsimp only at h
    rw [hp] at h
    refine le_of_eq_of_le (joinedLinearJet_congr _ k ?_) h
    exact hF.mono fun v hv => congrArg ((q.innerCutoff : Outer → ℝ) v * ·) hv

/-- The bound of the operator on the outer interval at each point. -/
theorem exists_operator_outer_le (P₁ : Smooth) (E : JoinedSmallOperator) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ q.outerSet, ∀ z : q.fieldSpace, smallJet (joinedLinearPoint w)
      q.outerLetter k (q.smoothOperator P₁ E 0 0 z).2 ≤
        C * q.outerFieldJet (k + 1) w (z : Ball × Smooth).2 := by
  obtain ⟨C, hC, h⟩ := (((q.tame_outerOperator q.isCompact_outerSet P₁ 0).add
    (q.tame_large q.isCompact_outerSet P₁)).add
      ((q.tame_smallOuter q.isCompact_outerSet E).mul_left q.isCompact_outerSet q.innerCutoff)) k
  refine ⟨C, hC, fun w hw z => le_of_eq_of_le (joinedLinearJet_congr _ k ?_) (h w hw _)⟩
  have h₀ : (q.sourceTransition (q.averagedBall E 0 (z : Ball × Smooth).1) : Outer → ℝ) =ᶠ[𝓝 w]
      ((0 : Smooth) : Outer → ℝ) := q.sourceTransition_eventually_zero (fun y hy => by
    rw [averagedBall_zero]
    change (q.ballOuterCutoff : Cell → ℝ) y * _ = 0
    rw [q.ballOuterCutoff_eq_zero (by linarith [q.K_pos]), zero_mul]) hw
  filter_upwards [h₀] with v hv
  rw [smoothOperator_snd, averagedOuter_zero]
  change _ + (q.sourceTransition (q.averagedBall E 0 (z : Ball × Smooth).1) : Outer → ℝ) v = _
  rw [hv]
  exact add_zero _

end Zero

/-- Section 5.1: for `1 ≤ j` the operator on smooth joined fields is bounded from the slots of order
`j` to the slots of order `j - 1`. -/
theorem exists_norm_operatorJet_le (P₁ : Smooth) (E : JoinedSmallOperator) {j : ℕ} (hj : 1 ≤ j)
    (i₀ : Option UnitSphere) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : q.fieldSpace,
      ‖q.operatorJet P₁ E j i₀ z‖ ≤ C * ‖q.fieldJet j i₀ z‖ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact q.exists_norm_sourceJet_le i₀ (T := fun z => q.smoothOperator P₁ E 0 0 z)
    (q.exists_operator_ball_le P₁ E k) (q.exists_operator_outer_le P₁ E k)

/-- Section 5.1, (5.8): for `1 ≤ j` the operator on the fields of order `j` is given on smooth
joined fields by its formula. -/
theorem operator_fieldJet (P₁ : Smooth) (E : JoinedSmallOperator) {j : ℕ} (hj : 1 ≤ j)
    (i₀ : Option UnitSphere) (z : q.fieldSpace) :
    q.operator P₁ E j i₀ (joinedHigherSourceOf (V := q.fieldSpace) (q.fieldJet j i₀) z) =
      q.sourceJet (j - 1) i₀ (q.smoothOperator P₁ E 0 0 z) := by
  obtain ⟨C, -, h⟩ := q.exists_norm_operatorJet_le P₁ E hj i₀
  exact q.operator_fieldJet_of_bound h z

end JoinedParams

end NLW
