module

public import NLW.Acoustic.JoinedLinearLineOuter
public import NLW.Radial.JoinedLinearDefsTransition
import all NLW.Radial.JoinedRegularizationCompact
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The physical representation of a joined field

Proposition 5.3(ii): the single physical representation is obtained by reversing the translation and
the multiplication by `d_b` in (5.2) on the outer interval, with a smooth continuation of the
translation and of the positive factors beyond the region of use. For a joined field `(f, F)` the
physical function is `f` in hyperboloid coordinates inside and `amplitude⁻¹ F` after the inverse
translation outside. The file defines the two pieces with radial cutoffs, as smooth functions on all
of space, and shows that near the interface the two physical points agree. The pieces are combined
in `JoinedLinearLineField`, where periodicity in the angles and vanishing on the unit sphere are
proved.
-/

public section

open Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- A radial cutoff: one for `|y|² ≤ a` and zero for `b ≤ |y|²`. -/
@[expose] noncomputable def lineRadialCut (a b : ℝ) (y : Space) : ℝ :=
  Real.smoothTransition ((b - ‖y‖ ^ 2) / (b - a))

section Cut

variable {a b : ℝ}

theorem contDiff_lineRadialCut : ContDiff ℝ ∞ (lineRadialCut a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.norm_sq ℝ)).div_const _)

theorem lineRadialCut_eq_one (hab : a < b) {y : Space} (hy : ‖y‖ ^ 2 ≤ a) :
    lineRadialCut a b y = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hab)).2 (by linarith))

theorem lineRadialCut_eq_zero (hab : a < b) {y : Space} (hy : b ≤ ‖y‖ ^ 2) :
    lineRadialCut a b y = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 hab).le)

end Cut

/-- The hyperboloid coordinates `y / √(1 - |y|²)` of a physical point of the open unit ball. -/
@[expose] noncomputable def lineBallInverse (p : Cell) : Cell :=
  (p.1, (Real.sqrt (1 - ‖p.2‖ ^ 2))⁻¹ • p.2)

theorem contDiffAt_lineBallInverse {p : Cell} (hp : ‖p.2‖ < 1) :
    ContDiffAt ℝ ∞ lineBallInverse p := by
  have h₀ : 0 < 1 - ‖p.2‖ ^ 2 := by nlinarith [norm_nonneg p.2]
  have h₁ : ContDiffAt ℝ ∞ (fun p : Cell => 1 - ‖p.2‖ ^ 2) p :=
    contDiffAt_const.sub (contDiffAt_snd.norm_sq ℝ)
  exact contDiffAt_fst.prodMk (((h₁.sqrt h₀.ne').inv (Real.sqrt_pos.2 h₀).ne').smul contDiffAt_snd)

theorem lineBallPoint_inverse {p : Cell} (hp : ‖p.2‖ < 1) :
    lineBallPoint (lineBallInverse p) = p := by
  have h₀ : 0 < 1 - ‖p.2‖ ^ 2 := by nlinarith [norm_nonneg p.2]
  have hs := Real.sqrt_pos.2 h₀
  have hT : joinedHyperboloidTime ((Real.sqrt (1 - ‖p.2‖ ^ 2))⁻¹ • p.2) =
      (Real.sqrt (1 - ‖p.2‖ ^ 2))⁻¹ := by
    rw [joinedHyperboloidTime, norm_smul, mul_pow, Real.norm_of_nonneg (inv_pos.2 hs).le,
      inv_pow, Real.sq_sqrt h₀.le]
    have h : 1 + (1 - ‖p.2‖ ^ 2)⁻¹ * ‖p.2‖ ^ 2 = (1 - ‖p.2‖ ^ 2)⁻¹ := by
      field_simp
      ring
    rw [h, Real.sqrt_inv]
  refine Prod.ext rfl ?_
  change (joinedHyperboloidTime ((Real.sqrt (1 - ‖p.2‖ ^ 2))⁻¹ • p.2))⁻¹ •
    (Real.sqrt (1 - ‖p.2‖ ^ 2))⁻¹ • p.2 = p.2
  rw [hT, inv_inv, smul_inv_smul₀ hs.ne']

theorem lineBallInverse_point (y : Cell) : lineBallInverse (lineBallPoint y) = y := by
  have hT := joinedHyperboloidTime_pos y.2
  have hsq : joinedHyperboloidTime y.2 ^ 2 = 1 + ‖y.2‖ ^ 2 := by
    rw [joinedHyperboloidTime, Real.sq_sqrt (by positivity)]
  have h : 1 - ‖(joinedHyperboloidTime y.2)⁻¹ • y.2‖ ^ 2 = (joinedHyperboloidTime y.2)⁻¹ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (inv_pos.2 hT).le]
    field_simp
    linarith
  refine Prod.ext rfl ?_
  change (Real.sqrt (1 - ‖(joinedHyperboloidTime y.2)⁻¹ • y.2‖ ^ 2))⁻¹ •
    (joinedHyperboloidTime y.2)⁻¹ • y.2 = y.2
  rw [h, Real.sqrt_sq (inv_pos.2 hT).le, inv_inv, smul_inv_smul₀ hT.ne']

theorem norm_lineBallPoint_lt (y : Cell) : ‖(lineBallPoint y).2‖ < 1 := by
  have hT := joinedHyperboloidTime_pos y.2
  change ‖(joinedHyperboloidTime y.2)⁻¹ • y.2‖ < 1
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hT).le, inv_mul_lt_iff₀ hT, mul_one,
    joinedHyperboloidTime]
  exact Real.lt_sqrt_of_sq_lt (by linarith)

/-- The part of the physical function which comes from the ball, cut off to `|y|² < b`. -/
@[expose] noncomputable def lineReadBall (a b : ℝ) (hab : a < b) (hb : b < 1) :
    Ball →ₗ[ℝ] Ball where
  toFun f := ⟨fun p => lineRadialCut a b p.2 * (f : Cell → ℝ) (lineBallInverse p),
    mem_joinedSmoothAlgebra <| contDiff_iff_contDiffAt.2 fun p => by
      by_cases hp : ‖p.2‖ ^ 2 < 1
      · have hp' : ‖p.2‖ < 1 := by nlinarith [norm_nonneg p.2]
        exact (contDiff_lineRadialCut.comp contDiff_snd).contDiffAt.mul
          ((joinedSmoothAlgebra_contDiff f).contDiffAt.comp p (contDiffAt_lineBallInverse hp'))
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        have hc : Continuous fun p : Cell => ‖p.2‖ ^ 2 := (continuous_norm.comp continuous_snd).pow 2
        filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (hb.trans_le (not_lt.1 hp)))]
          with x hx
        rw [lineRadialCut_eq_zero hab (le_of_lt hx), zero_mul]⟩
  map_add' f g := Subtype.ext <| funext fun p => mul_add _ _ _
  map_smul' t f := Subtype.ext <| funext fun p => mul_left_comm _ _ _

theorem lineReadBall_apply {a b : ℝ} (hab : a < b) (hb : b < 1) (f : Ball) (p : Cell) :
    (lineReadBall a b hab hb f : Cell → ℝ) p =
      lineRadialCut a b p.2 * (f : Cell → ℝ) (lineBallInverse p) := rfl

namespace LineChart

variable {q : JoinedParams} (c : LineChart q)

/-- The point of the outer interval of a physical point. -/
@[expose] noncomputable def outerInverse (p : Cell) : Outer :=
  (c.inv ‖p.2‖, p.1 - c.phase (c.inv ‖p.2‖) • q.Ω, ‖p.2‖⁻¹ • p.2)

theorem contDiffAt_outerInverse {p : Cell} (hp : p.2 ≠ 0) : ContDiffAt ℝ ∞ c.outerInverse p := by
  have h₀ : ContDiffAt ℝ ∞ (fun p : Cell => ‖p.2‖) p := contDiffAt_snd.norm ℝ hp
  have h₁ : ContDiffAt ℝ ∞ (fun p : Cell => c.inv ‖p.2‖) p :=
    c.contDiff_inv.contDiffAt.comp p h₀
  exact h₁.prodMk ((contDiffAt_fst.sub ((c.contDiff_phase.contDiffAt.comp p h₁).smul
    contDiffAt_const)).prodMk ((h₀.inv (norm_ne_zero_iff.2 hp)).smul contDiffAt_snd))

theorem outerPoint_inverse {p : Cell} (hp : p.2 ≠ 0) : c.outerPoint (c.outerInverse p) = p := by
  refine Prod.ext (sub_add_cancel _ _) ?_
  change c.rad (c.inv ‖p.2‖) • ‖p.2‖⁻¹ • p.2 = p.2
  rw [c.rad_inv, smul_inv_smul₀ (norm_ne_zero_iff.2 hp)]

/-- The point of the outer interval is recovered where the radius is positive. -/
theorem outerInverse_point {z : Outer} (hz : 0 < c.rad z.1) (hy : ‖z.2.2‖ = 1) :
    c.outerInverse (c.outerPoint z) = z := by
  have hn : ‖(c.outerPoint z).2‖ = c.rad z.1 := by
    change ‖c.rad z.1 • z.2.2‖ = _
    rw [norm_smul, hy, mul_one, Real.norm_of_nonneg hz.le]
  have h₁ : c.inv ‖(c.outerPoint z).2‖ = z.1 := by rw [hn, c.inv_rad]
  refine Prod.ext h₁ (Prod.ext ?_ ?_)
  · change z.2.1 + c.phase z.1 • q.Ω - c.phase (c.inv ‖(c.outerPoint z).2‖) • q.Ω = z.2.1
    rw [h₁, add_sub_cancel_right]
  · change ‖(c.outerPoint z).2‖⁻¹ • c.rad z.1 • z.2.2 = z.2.2
    rw [hn, inv_smul_smul₀ hz.ne']

/-- The part of the physical function which comes from the outer interval, cut off to
`a < |y|²`. -/
@[expose] noncomputable def readOuter (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    Smooth →ₗ[ℝ] Ball where
  toFun F := ⟨fun p => (1 - lineRadialCut a b p.2) * ((c.amplitude (c.inv ‖p.2‖))⁻¹ *
      (F : Outer → ℝ) (c.outerInverse p)),
    mem_joinedSmoothAlgebra <| contDiff_iff_contDiffAt.2 fun p => by
      by_cases hp : p.2 = 0
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        have hc : Continuous fun p : Cell => ‖p.2‖ ^ 2 := (continuous_norm.comp continuous_snd).pow 2
        have h₀ : ‖p.2‖ ^ 2 < a := by rwa [hp, norm_zero, zero_pow two_ne_zero]
        filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h₀)] with x hx
        rw [lineRadialCut_eq_one hab (le_of_lt hx), sub_self, zero_mul]
      · have h₁ : ContDiffAt ℝ ∞ (fun p : Cell => c.amplitude (c.inv ‖p.2‖)) p :=
          (c.contDiff_amplitude.comp c.contDiff_inv).contDiffAt.comp p (contDiffAt_snd.norm ℝ hp)
        exact (contDiffAt_const.sub (contDiff_lineRadialCut.comp contDiff_snd).contDiffAt).mul
          ((h₁.inv (c.amplitude_pos _).ne').mul
            ((joinedSmoothAlgebra_contDiff F).contDiffAt.comp p (c.contDiffAt_outerInverse hp)))⟩
  map_add' f g := Subtype.ext <| funext fun p =>
    (by intros; ring : ∀ s t x y : ℝ, s * (t * (x + y)) = s * (t * x) + s * (t * y)) _ _ _ _
  map_smul' t f := Subtype.ext <| funext fun p =>
    (by intros; ring : ∀ s r x : ℝ, s * (r * (t * x)) = t * (s * (r * x))) _ _ _

theorem readOuter_apply {a b : ℝ} (ha : 0 < a) (hab : a < b) (F : Smooth) (p : Cell) :
    (c.readOuter a b ha hab F : Cell → ℝ) p = (1 - lineRadialCut a b p.2) *
      ((c.amplitude (c.inv ‖p.2‖))⁻¹ * (F : Outer → ℝ) (c.outerInverse p)) := rfl

section Overlap

/-- On the overlap the radius is `radius / √(1 + radius²)`, and it lies between zero and one. -/
theorem rad_mul_time {x : ℝ} (hx : x ∈ q.overlap) {y : Space} (hy : ‖y‖ = 1) :
    (joinedHyperboloidTime (q.radius x • y))⁻¹ * q.radius x = c.rad x := by
  have hc := Real.cosh_pos (q.xi x)
  have hT : joinedHyperboloidTime (q.radius x • y) = Real.cosh (q.xi x) := by
    rw [joinedHyperboloidTime, norm_smul, hy, mul_one, Real.norm_of_nonneg (q.radius_pos x).le,
      JoinedParams.radius, ← Real.cosh_sq', Real.sqrt_sq hc.le]
  rw [hT, c.rad_eq x hx, Real.tanh_eq_sinh_div_cosh, JoinedParams.radius, div_eq_inv_mul]

theorem rad_mem {x : ℝ} (hx : x ∈ q.overlap) : 0 < c.rad x ∧ c.rad x < 1 := by
  have hc := Real.cosh_pos (q.xi x)
  rw [c.rad_eq x hx, Real.tanh_eq_sinh_div_cosh]
  refine ⟨div_pos (Real.sinh_pos_iff.2 (q.xi_pos x)) hc, (div_lt_one hc).2 ?_⟩
  exact Real.sinh_lt_cosh _

/-- On the overlap and on the unit sphere the two physical points agree. -/
theorem lineBallPoint_outerPoint {z : Outer} (hz : z.1 ∈ q.overlap) (hy : ‖z.2.2‖ = 1) :
    lineBallPoint (q.outerPoint z) = c.outerPoint z := by
  refine Prod.ext ?_ ?_
  · change z.2.1 + q.phase z.1 • q.Ω = z.2.1 + c.phase z.1 • q.Ω
    rw [c.phase_eq z.1 hz]
  · change (joinedHyperboloidTime (q.radius z.1 • z.2.2))⁻¹ • q.radius z.1 • z.2.2 =
      c.rad z.1 • z.2.2
    rw [smul_smul, c.rad_mul_time hz hy]

/-- Every smooth function on the ball is, on a ball of the hyperboloid coordinates, the pullback of
a smooth physical function. -/
theorem _root_.NLW.exists_lineBallPull_eq {r : ℝ} (hr₀ : 0 < r) (hr : r < 1) (f : Ball) :
    ∃ g : Ball, ∀ y : Cell, ‖(lineBallPoint y).2‖ ≤ r →
      (lineBallPull g : Cell → ℝ) y = (f : Cell → ℝ) y := by
  obtain ⟨b, hb₁, hb₂⟩ := exists_between (show r ^ 2 < 1 by nlinarith)
  refine ⟨lineReadBall (r ^ 2) b hb₁ hb₂ f, fun y hy => ?_⟩
  rw [lineBallPull_apply, lineReadBall_apply, lineBallInverse_point,
    lineRadialCut_eq_one hb₁ (pow_le_pow_left₀ (norm_nonneg _) hy 2), one_mul]

end Overlap

end LineChart

end NLW
