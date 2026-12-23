module

public import NLW.Radial.JoinedLinearBridgeTorus
public import NLW.Radial.JoinedLinearDefsOperator
import all NLW.Radial.JoinedRegularizationCompact
import all NLW.Radial.JoinedHighOrderCloseModel
import NLW.Radial.JetBox
import NLW.Radial.RatioExpansion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outer representation read in the coordinates of the ball

Section 5.1, (5.2), and Section 6.5. The region in which the joined solution is used reaches beyond
the interface `κ = K`. There the field is given by the outer function `F`, and `f = d_b⁻¹ F(x, Θ + Ω
H_b / ε, ω)` in the coordinates `Y = sinh ξ ω`. The file defines the amplitude and the phase for all
positive `ξ`, the point of the outer variables at a point `Y ≠ 0`, and the pullback of a smooth
function of the outer variables, cut off near the center, as a linear map into the smooth functions
on the ball.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The integral of a smooth function on the positive half line is smooth. -/
private theorem contDiffOn_primitive {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Ioi 0)) {a : ℝ}
    (ha : 0 < a) : ContDiffOn ℝ ∞ (fun t => ∫ u in a..t, g u) (Ioi 0) := by
  have hd (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : HasDerivAt (fun t => ∫ u in a..t, g u) (g t) t := by
    have hc : ContinuousOn g (uIcc a t) := hg.continuousOn.mono fun u hu =>
      (lt_min ha ht).trans_le hu.1
    exact intervalIntegral.integral_hasDerivAt_right hc.intervalIntegrable
      (hg.continuousOn.stronglyMeasurableAtFilter isOpen_Ioi t ht)
      (hg.continuousOn.continuousAt (Ioi_mem_nhds ht))
  refine (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).2
    ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt, ?_⟩
  exact hg.congr fun t ht => (hd t ht).deriv

namespace JoinedParams

variable (q : JoinedParams)

/-- The amplitude `d_b` as a function of the hyperbolic radius. -/
@[expose] noncomputable def amplitudeAt (s : ℝ) : ℝ := Real.exp (∫ u in q.xiCut..s,
  (Real.cosh u / Real.sinh u - radialConjugationB q.α) / radialA q.α (q.v u))

/-- The phase `-H_b / ε` as a function of the hyperbolic radius. -/
@[expose] noncomputable def phaseAt (s : ℝ) : ℝ := -(1 / q.ε) * ∫ u in q.xiCut..s,
  ((1 + 2 * q.α) * q.v u - Real.sqrt (1 + 2 * q.α)) / radialA q.α (q.v u)

theorem amplitude_eq_at (x : ℝ) : q.amplitude x = q.amplitudeAt (q.xi x) := rfl

theorem phase_eq_at (x : ℝ) : q.phase x = q.phaseAt (q.xi x) := rfl

theorem amplitudeAt_pos (s : ℝ) : 0 < q.amplitudeAt s := Real.exp_pos _

theorem contDiffOn_amplitudeAt : ContDiffOn ℝ ∞ q.amplitudeAt (Ioi 0) := by
  refine Real.contDiff_exp.comp_contDiffOn (contDiffOn_primitive ?_ q.xiCut_pos)
  refine ContDiffOn.div (ContDiffOn.sub (ContDiffOn.div Real.contDiff_cosh.contDiffOn
    Real.contDiff_sinh.contDiffOn fun u hu => (Real.sinh_pos_iff.2 hu).ne') contDiffOn_const)
      q.contDiff_radialA.contDiffOn fun u _ => (q.coefficient_bounds u).2.1.ne'

theorem contDiffOn_phaseAt : ContDiffOn ℝ ∞ q.phaseAt (Ioi 0) := by
  refine contDiffOn_const.mul (contDiffOn_primitive (ContDiff.contDiffOn ?_) q.xiCut_pos)
  exact ((contDiff_const.mul q.slope.smooth).sub contDiff_const).div q.contDiff_radialA
    fun u => (q.coefficient_bounds u).2.1.ne'

/-- The hyperbolic radius of a point of the ball. -/
@[expose] noncomputable def hyperbolicRadius (Y : Space) : ℝ := Real.arsinh ‖Y‖

theorem hyperbolicRadius_pos {Y : Space} (hY : Y ≠ 0) : 0 < hyperbolicRadius Y :=
  Real.arsinh_pos_iff.2 (norm_pos_iff.2 hY)

theorem contDiffAt_hyperbolicRadius {Y : Space} (hY : Y ≠ 0) :
    ContDiffAt ℝ ∞ hyperbolicRadius Y :=
  Real.contDiff_arsinh.contDiffAt.comp Y (contDiffAt_norm ℝ hY)

theorem contDiffAt_comp_radius {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Ioi 0)) {Y : Space}
    (hY : Y ≠ 0) : ContDiffAt ℝ ∞ (fun Y => g (hyperbolicRadius Y)) Y :=
  (hg.contDiffAt (Ioi_mem_nhds (hyperbolicRadius_pos hY))).comp Y (contDiffAt_hyperbolicRadius hY)

/-- The point `(x, Θ + Ω H_b / ε, ω)` of the outer variables at the point `(Θ, sinh ξ ω)` of the
ball, for all positive `ξ`. -/
@[expose] noncomputable def readPoint (y : Cell) : Outer :=
  (q.ballOuter y.2, y.1 - q.phaseAt (hyperbolicRadius y.2) • q.Ω, ‖y.2‖⁻¹ • y.2)

theorem contDiffAt_ballOuter {Y : Space} (hY : Y ≠ 0) : ContDiffAt ℝ ∞ q.ballOuter Y :=
  ((q.contDiffAt_ballKappa hY).sub contDiffAt_const).div_const _

theorem contDiffAt_direction {Y : Space} (hY : Y ≠ 0) :
    ContDiffAt ℝ ∞ (fun Y : Space => ‖Y‖⁻¹ • Y) Y :=
  ((contDiffAt_norm ℝ hY).inv (norm_ne_zero_iff.2 hY)).smul contDiffAt_id

theorem contDiffAt_readPoint {y : Cell} (hy : y.2 ≠ 0) : ContDiffAt ℝ ∞ q.readPoint y := by
  have h {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Space → F}
      (hg : ContDiffAt ℝ ∞ g y.2) : ContDiffAt ℝ ∞ (fun y : Cell => g y.2) y :=
    hg.comp y contDiffAt_snd
  exact (h (q.contDiffAt_ballOuter hy)).prodMk ((contDiffAt_fst.sub
    ((h (contDiffAt_comp_radius q.contDiffOn_phaseAt hy)).smul contDiffAt_const)).prodMk
      (h (contDiffAt_direction hy)))

/-- For `4 K / 5 ≤ κ ≤ 17 K / 10` the radius `ξ` at the outer variable of `Y` is the hyperbolic
radius `arsinh |Y|`. -/
theorem xi_ballOuter {Y : Space} (h₁ : 4 / 5 * q.K ≤ q.ballKappa Y)
    (h₂ : q.ballKappa Y ≤ 17 / 10 * q.K) : q.xi (q.ballOuter Y) = hyperbolicRadius Y := by
  have h : 1 + q.ε * q.ballOuter Y = q.ballKappa Y := by
    rw [ballOuter, mul_div_cancel₀ _ q.eps_pos.ne', add_sub_cancel]
  rw [xi, q.kappa_eq (h ▸ h₁) (h ▸ h₂), h]
  exact radialXi_radialKappa q.alpha_pos q.L_pos _

section Cutoff

private noncomputable def farProfile (K κ : ℝ) : ℝ :=
  1 - Real.smoothTransition ((κ - 3 / 2 * K) / (K / 2))

private theorem contDiff_farProfile (K : ℝ) : ContDiff ℝ ∞ (farProfile K) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))

private theorem farProfile_eq_zero {K κ : ℝ} (hK : 0 < K) (h : 2 * K ≤ κ) : farProfile K κ = 0 := by
  rw [farProfile, Real.smoothTransition.one_of_one_le, sub_self]
  exact (le_div_iff₀ (by positivity)).2 (by linarith)

/-- A smooth function on the ball which is one for `κ ≤ 1.5 K` and zero for `κ ≥ 2 K`, in
particular near the center. -/
noncomputable def farCutoff : Ball :=
  q.ballCutoff (farProfile q.K) (contDiff_farProfile q.K) 0 fun _ h => farProfile_eq_zero q.K_pos h

theorem farCutoff_eq_one {y : Cell} (h : q.ballKappa y.2 ≤ 3 / 2 * q.K) :
    (q.farCutoff : Cell → ℝ) y = 1 := by
  change farProfile q.K (q.ballKappa y.2) = 1
  rw [farProfile, Real.smoothTransition.zero_of_nonpos, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [q.K_pos])

theorem farCutoff_eq_zero {y : Cell} (h : 2 * q.K ≤ q.ballKappa y.2) :
    (q.farCutoff : Cell → ℝ) y = 0 := farProfile_eq_zero q.K_pos h

theorem farCutoff_congr {y y' : Cell} (h : y.2 = y'.2) :
    (q.farCutoff : Cell → ℝ) y = (q.farCutoff : Cell → ℝ) y' := by
  change farProfile q.K (q.ballKappa y.2) = farProfile q.K (q.ballKappa y'.2)
  rw [h]

/-- Near the center the cutoff vanishes. -/
theorem eventually_farCutoff_eq_zero {y : Cell} (hy : y.2 = 0) :
    ∀ᶠ z in 𝓝 y, (q.farCutoff : Cell → ℝ) z = 0 := by
  have h : 2 * q.K < q.ballKappa y.2 := by
    rw [hy]
    exact lt_trans (by linarith [q.K_pos]) q.three_mul_K_lt_ballKappa_zero
  filter_upwards [(q.continuous_ballKappa.comp continuous_snd).continuousAt.eventually
    (lt_mem_nhds h)] with z hz
  exact q.farCutoff_eq_zero hz.le

/-- The product of the cutoff with a function which is smooth away from the center. -/
theorem contDiff_farCutoff_mul {g : Cell → ℝ} (hg : ∀ y : Cell, y.2 ≠ 0 → ContDiffAt ℝ ∞ g y) :
    ContDiff ℝ ∞ fun y => (q.farCutoff : Cell → ℝ) y * g y := contDiff_iff_contDiffAt.2 fun y => by
  by_cases hy : y.2 = 0
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [q.eventually_farCutoff_eq_zero hy] with z hz
    rw [hz, zero_mul]
  · exact (joinedSmoothAlgebra_contDiff q.farCutoff).contDiffAt.mul (hg y hy)

/-- A function smooth away from the center, cut off near the center. -/
@[expose] noncomputable def cutBall (g : Cell → ℝ) (hg : ∀ y : Cell, y.2 ≠ 0 → ContDiffAt ℝ ∞ g y) :
    Ball := ⟨fun y => (q.farCutoff : Cell → ℝ) y * g y,
  mem_joinedSmoothAlgebra (q.contDiff_farCutoff_mul hg)⟩

end Cutoff

/-- The pullback `F(x, Θ + Ω H_b / ε, ω)` of a smooth function of the outer variables, cut off near
the center. -/
@[expose] noncomputable def outerPull : Smooth →ₗ[ℝ] Ball where
  toFun F := q.cutBall (fun y => (F : Outer → ℝ) (q.readPoint y)) fun y hy =>
    (joinedSmoothAlgebra_contDiff F).contDiffAt.comp y (q.contDiffAt_readPoint hy)
  map_add' _ _ := Subtype.ext <| funext fun _ => mul_add _ _ _
  map_smul' _ _ := Subtype.ext <| funext fun _ => mul_left_comm _ _ _

theorem outerPull_apply (F : Smooth) (y : Cell) : (q.outerPull F : Cell → ℝ) y =
    (q.farCutoff : Cell → ℝ) y * (F : Outer → ℝ) (q.readPoint y) := rfl

theorem outerPull_eq (F : Smooth) {y : Cell} (h : q.ballKappa y.2 ≤ 3 / 2 * q.K) :
    (q.outerPull F : Cell → ℝ) y = (F : Outer → ℝ) (q.readPoint y) := by
  rw [outerPull_apply, q.farCutoff_eq_one h, one_mul]

end JoinedParams

end NLW
