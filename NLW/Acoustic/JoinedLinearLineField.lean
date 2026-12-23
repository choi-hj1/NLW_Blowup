module

public import NLW.Acoustic.JoinedLinearLineReadback
public import NLW.Radial.JoinedLinearDefsPoint
import all NLW.Radial.JoinedRegularizationCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The physical function of a joined field

Proposition 5.3(ii). A joined field is a pair of functions on the ball and on the outer interval
which represent each other near the interface. The file defines the physical function of a pair as a
linear map and proves, for joined fields, that its pullback to the ball is the first component for
`κ > 0.9 K`, that its pullback to the outer interval times the amplitude is the second component on
the unit sphere for `κ < 1.5 K`, that it vanishes for `|y| = 1`, and that it is periodic in the
angles.
-/

public section

open Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

variable (q : JoinedParams)

/-- The outer variable of `κ = 1.3 K`. -/
@[expose] noncomputable def lineInnerSeam : ℝ := (13 / 10 * q.K - 1) / q.ε

theorem lineInnerSeam_mem : q.lineInnerSeam ∈ q.overlap := by
  have h : q.ε * q.lineInnerSeam = 13 / 10 * q.K - 1 := mul_div_cancel₀ _ q.eps_pos.ne'
  rw [mem_overlap, h]
  constructor <;> linarith [q.K_pos]

theorem right_lt_lineInnerSeam : q.right < q.lineInnerSeam :=
  div_lt_div_of_pos_right (by linarith [q.K_pos]) q.eps_pos

end JoinedParams

/-- The physical radius of a point of the ball. -/
theorem norm_lineBallPoint (y : Cell) :
    ‖(lineBallPoint y).2‖ = Real.tanh (Real.arsinh ‖y.2‖) := by
  have hT := joinedHyperboloidTime_pos y.2
  change ‖(joinedHyperboloidTime y.2)⁻¹ • y.2‖ = _
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hT).le, Real.tanh_eq_sinh_div_cosh, Real.sinh_arsinh,
    Real.cosh_arsinh, joinedHyperboloidTime, div_eq_inv_mul]

theorem line_strictMono_tanh : StrictMono Real.tanh := fun s t h => by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_lt_div_iff₀ (Real.cosh_pos s) (Real.cosh_pos t)]
  have h₁ : 0 < Real.sinh (t - s) := Real.sinh_pos_iff.2 (sub_pos.2 h)
  rw [Real.sinh_sub] at h₁
  linarith

namespace LineChart

variable {q : JoinedParams} (c : LineChart q)

theorem sq_rad_lt : c.rad q.lineInnerSeam ^ 2 < c.rad q.right ^ 2 :=
  pow_lt_pow_left₀ (c.strictAnti_rad q.right_lt_lineInnerSeam)
    (c.rad_mem q.lineInnerSeam_mem).1.le two_ne_zero

theorem sq_rad_right_lt : c.rad q.right ^ 2 < 1 :=
  pow_lt_one₀ (c.rad_mem q.right_mem_overlap).1.le (c.rad_mem q.right_mem_overlap).2 two_ne_zero

theorem sq_rad_pos : 0 < c.rad q.lineInnerSeam ^ 2 :=
  pow_pos (c.rad_mem q.lineInnerSeam_mem).1 2

/-- The physical function of a pair of functions. -/
@[expose] noncomputable def readField : Ball × Smooth →ₗ[ℝ] Ball :=
  lineReadBall (c.rad q.lineInnerSeam ^ 2) (c.rad q.right ^ 2) (sq_rad_lt c) (sq_rad_right_lt c) ∘ₗ
      LinearMap.fst ℝ Ball Smooth +
    c.readOuter (c.rad q.lineInnerSeam ^ 2) (c.rad q.right ^ 2) (sq_rad_pos c) (sq_rad_lt c) ∘ₗ
      LinearMap.snd ℝ Ball Smooth

theorem readField_apply (z : Ball × Smooth) (p : Cell) : (c.readField z : Cell → ℝ) p =
    lineRadialCut (c.rad q.lineInnerSeam ^ 2) (c.rad q.right ^ 2) p.2 *
        (z.1 : Cell → ℝ) (lineBallInverse p) +
      (1 - lineRadialCut (c.rad q.lineInnerSeam ^ 2) (c.rad q.right ^ 2) p.2) *
        ((c.amplitude (c.inv ‖p.2‖))⁻¹ * (z.2 : Outer → ℝ) (c.outerInverse p)) := rfl

/-- At a point of the overlap both representations give the same physical value. -/
private theorem readField_overlap (z : q.fieldSpace) {w : Outer} (hw : w.1 ∈ q.overlap)
    (hy : ‖w.2.2‖ = 1) : (c.readField z : Cell → ℝ) (c.outerPoint w) =
      ((z : Ball × Smooth).1 : Cell → ℝ) (q.outerPoint w) ∧
    c.amplitude w.1 * ((z : Ball × Smooth).1 : Cell → ℝ) (q.outerPoint w) =
      ((z : Ball × Smooth).2 : Outer → ℝ) w := by
  have hr := (c.rad_mem hw).1
  have hF : ((z : Ball × Smooth).2 : Outer → ℝ) w =
      c.amplitude w.1 * ((z : Ball × Smooth).1 : Cell → ℝ) (q.outerPoint w) := by
    have h := sub_eq_zero.1 (z.2.2.2.2 w (Set.notMem_compl_iff.2 hw))
    rw [c.amplitude_eq w.1 hw]
    exact h
  refine ⟨?_, hF.symm⟩
  have hi := c.outerInverse_point hr hy
  have hb : lineBallInverse (c.outerPoint w) = q.outerPoint w := by
    rw [← c.lineBallPoint_outerPoint hw hy, lineBallInverse_point]
  have hx : c.inv ‖(c.outerPoint w).2‖ = w.1 := congrArg Prod.fst hi
  rw [readField_apply, hi, hb, hx, hF, inv_mul_cancel_left₀ (c.amplitude_pos _).ne']
  ring

/-- The pullback to the ball of the physical function of a joined field is its first component for
`κ > 0.9 K`. -/
theorem lineBallPull_readField (z : q.fieldSpace) {y : Cell} (hy : 9 / 10 * q.K < q.ballKappa y.2) :
    (lineBallPull (c.readField z) : Cell → ℝ) y = ((z : Ball × Smooth).1 : Cell → ℝ) y := by
  rw [lineBallPull_apply]
  by_cases h : q.ballKappa y.2 < 3 / 2 * q.K
  · have ho := q.ballOuter_mem_overlap hy h
    have hn := q.norm_ballPoint (y := y) (q.ne_zero_of_ballKappa (h.trans (by linarith [q.K_pos])))
    have hp := q.outerPoint_ballPoint hy h
    have h₁ := (c.readField_overlap z (w := q.ballPoint y) ho hn).1
    rwa [hp, ← c.lineBallPoint_outerPoint ho hn, hp] at h₁
  · have hr : ‖(lineBallPoint y).2‖ ^ 2 ≤ c.rad q.lineInnerSeam ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [norm_lineBallPoint, c.rad_eq _ q.lineInnerSeam_mem]
      refine line_strictMono_tanh.monotone ?_
      have hL : 0 < q.α * q.L := mul_pos q.alpha_pos q.L_pos
      have h₁ : radialKappa q.α q.L (q.xi q.lineInnerSeam) = 13 / 10 * q.K := by
        rw [JoinedParams.xi, radialKappa_radialXi q.alpha_pos q.L_pos (q.kappa_pos _),
          q.kappa_eq_of_mem (q.overlap_subset_clampInterval q.lineInnerSeam_mem)]
        rw [JoinedParams.lineInnerSeam, mul_div_cancel₀ _ q.eps_pos.ne']
        ring
      have h₂ : radialKappa q.α q.L (q.xi q.lineInnerSeam) ≤
          radialKappa q.α q.L (Real.arsinh ‖y.2‖) := by
        rw [h₁]
        have h₃ : 3 / 2 * q.K ≤ radialKappa q.α q.L (Real.arsinh ‖y.2‖) := not_lt.1 h
        linarith [q.K_pos]
      have h₄ := (div_le_div_iff_of_pos_right hL).1 h₂
      have h₅ := Real.exp_le_exp.1 h₄
      linarith
    rw [readField_apply, lineRadialCut_eq_one (sq_rad_lt c) hr, lineBallInverse_point, one_mul,
      sub_self, zero_mul, add_zero]

/-- On the unit sphere and for `κ < 1.5 K`, the amplitude times the pullback of the physical
function of a joined field to the outer interval is its second component. -/
theorem outerPull_readField (z : q.fieldSpace) {w : Outer}
    (hw : w ∈ joinedLinearOrderLocus q.lineOuterRange) :
    c.amplitude w.1 * (c.outerPull (c.readField z) : Outer → ℝ) w =
      ((z : Ball × Smooth).2 : Outer → ℝ) w := by
  obtain ⟨hx, hy⟩ := hw
  rw [outerPull_apply]
  by_cases h : (9 / 10 * q.K - 1) / q.ε < w.1
  · obtain ⟨h₁, h₂⟩ := c.readField_overlap z (w := w) ⟨h, hx⟩ hy
    rw [h₁, h₂]
  · have hlt : w.1 < q.right := (not_lt.1 h).trans_lt
      (div_lt_div_of_pos_right (by linarith [q.K_pos]) q.eps_pos)
    have hr₁ := c.strictAnti_rad hlt
    have hr₀ := (c.rad_mem q.right_mem_overlap).1
    have hr : 0 < c.rad w.1 := hr₀.trans hr₁
    have hn : ‖(c.outerPoint w).2‖ = c.rad w.1 := by
      change ‖c.rad w.1 • w.2.2‖ = _
      rw [norm_smul, hy, mul_one, Real.norm_of_nonneg hr.le]
    have h0 : lineRadialCut (c.rad q.lineInnerSeam ^ 2) (c.rad q.right ^ 2) (c.outerPoint w).2 = 0 := by
      refine lineRadialCut_eq_zero (sq_rad_lt c) ?_
      rw [hn]
      exact pow_le_pow_left₀ hr₀.le hr₁.le 2
    rw [readField_apply, h0, c.outerInverse_point hr hy, hn, c.inv_rad, zero_mul, zero_add, sub_zero,
      one_mul, mul_inv_cancel_left₀ (c.amplitude_pos _).ne']

/-- The physical function of a joined field vanishes on the unit sphere. -/
theorem readField_eq_zero (z : q.fieldSpace) {p : Cell} (hp : ‖p.2‖ = 1) :
    (c.readField z : Cell → ℝ) p = 0 := by
  have h0 : lineRadialCut (c.rad q.lineInnerSeam ^ 2) (c.rad q.right ^ 2) p.2 = 0 := by
    refine lineRadialCut_eq_zero (sq_rad_lt c) ?_
    rw [hp, one_pow]
    exact (sq_rad_right_lt c).le
  have hi : c.inv ‖p.2‖ = q.left := by rw [hp, ← c.rad_left, c.inv_rad]
  have hF : ((z : Ball × Smooth).2 : Outer → ℝ) (c.outerInverse p) = 0 := by
    have h := z.2.2.2.1 (c.outerInverse p).2
    rw [← hi] at h
    exact h
  rw [readField_apply, h0, hF, mul_zero, mul_zero, zero_mul, zero_add]

/-- The physical function of a joined field is periodic in the two angles. -/
theorem readField_periodic (z : q.fieldSpace) :
    c.readField z ∈ joinedLinearBallPeriodic := fun i p => by
  have h₁ : (p + joinedLinearTorusUnit i).2 = p.2 := add_zero _
  have h₂ : lineBallInverse (p + joinedLinearTorusUnit i) =
      lineBallInverse p + joinedLinearTorusUnit i := by
    refine Prod.ext rfl ?_
    change (Real.sqrt (1 - ‖(p + joinedLinearTorusUnit i).2‖ ^ 2))⁻¹ •
      (p + joinedLinearTorusUnit i).2 = _ + 0
    rw [h₁, add_zero]
    rfl
  have h₃ : c.outerInverse (p + joinedLinearTorusUnit i) =
      c.outerInverse p + smallTorusUnit i := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change c.inv ‖(p + joinedLinearTorusUnit i).2‖ = c.inv ‖p.2‖ + 0
      rw [h₁, add_zero]
    · change p.1 + (if i = 0 then (1, 0) else (0, 1)) -
          c.phase (c.inv ‖(p + joinedLinearTorusUnit i).2‖) • q.Ω =
        p.1 - c.phase (c.inv ‖p.2‖) • q.Ω + (if i = 0 then (1, 0) else (0, 1))
      rw [h₁]
      abel
    · change ‖(p + joinedLinearTorusUnit i).2‖⁻¹ • (p + joinedLinearTorusUnit i).2 =
        ‖p.2‖⁻¹ • p.2 + 0
      rw [h₁, add_zero]
  rw [readField_apply, readField_apply, h₁, h₂, h₃, z.2.1 i, z.2.2.1 i]

end LineChart

end NLW
