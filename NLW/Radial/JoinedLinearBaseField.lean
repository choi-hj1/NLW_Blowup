module

public import NLW.Radial.JoinedLinearBasePair
public import NLW.Radial.JoinedLinearDefsOperator
import all NLW.Radial.JoinedHighOrderActualFields
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The joined field of a regular solution of one mode

Section 5.6. A regular solution of one mode with zero radial function at `x_-` gives a smooth joined
field: periodic in the torus variables, with zero values at `x_-`, and with the transition rule on
the overlap for all values of the space variable. The unperturbed operator on this field is the
source of the mode, on the ball and near the outer interval on the unit sphere.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The small operator with zero coefficients. -/
@[expose] noncomputable def joinedLinearBaseSmall : JoinedSmallOperator where
  outer₂ _ _ := 0
  outer₁ _ := 0
  outer₀ := 0
  ball₂ _ _ := 0
  ball₁ _ := 0
  ball₀ := 0

namespace JoinedParams

variable (q : JoinedParams)

/-- The unperturbed joined operator: `L_b` on the ball and `L_x` on the outer interval. -/
@[expose] noncomputable def baseOperator : Ball × Smooth →ₗ[ℝ] Ball × Smooth :=
  q.smoothOperator 0 joinedLinearBaseSmall 0 0

private theorem averaged_zero (τ : ℝ) : q.averagedOuter joinedLinearBaseSmall τ = 0 ∧
    q.averagedBall joinedLinearBaseSmall τ = 0 := by
  have h₁ : q.smallOuter joinedLinearBaseSmall = 0 := LinearMap.ext fun F => by
    simp [smallOuter, joinedLinearBaseSmall]
  have h₂ : q.smallBall joinedLinearBaseSmall = 0 := LinearMap.ext fun F => by
    simp [smallBall, joinedLinearBaseSmall]
  constructor
  · rw [averagedOuter, h₁]
    simp
  · rw [averagedBall, h₂]
    simp

theorem baseOperator_apply (z : Ball × Smooth) :
    q.baseOperator z = (q.ballOperator z.1, (q.calculus 0 0).L z.2) := by
  obtain ⟨h₁, h₂⟩ := q.averaged_zero 0
  refine Prod.ext ?_ ?_
  · rw [baseOperator, smoothOperator_fst, h₁, h₂]
    simp
  · rw [baseOperator, smoothOperator_snd, h₁, h₂]
    have h₃ : (q.calculus 0 0).T 0 z.2 = 0 := by
      have h₄ : (q.calculus 0 0).P₁ = 0 := rfl
      rw [JoinedOuterCalculus.T, h₄, zero_mul, map_zero, map_zero, zero_smul, add_zero]
    rw [h₃]
    simp

/-- The smooth function on the outer interval given by a mode. -/
@[expose] noncomputable def _root_.NLW.joinedLinearBaseOuterField (m : ℤ × ℤ) {H : Space → ℝ}
    (hH : ContDiff ℝ ∞ H) {X : ℝ → ℂ} (hX : ContDiff ℝ ∞ X) : Smooth :=
  ⟨fun z => (X z.1 * joinedLinearBasePhase m z.2.1).re * H z.2.2, mem_joinedSmoothAlgebra
    ((Complex.reCLM.contDiff.comp ((hX.comp contDiff_fst).mul ((contDiff_joinedLinearBasePhase
      m).comp (contDiff_fst.comp contDiff_snd)))).mul (hH.comp (contDiff_snd.comp contDiff_snd)))⟩

/-- The outer representation of a periodic field is periodic. -/
theorem joinedTransition_mem_smallPeriodic {d : ℝ → ℝ} (hd : ContDiff ℝ ∞ d) {f : Ball}
    (hf : f ∈ joinedLinearBallPeriodic) :
    joinedTransition hd q.contDiff_phase q.contDiff_radius q.Ω f ∈ smallPeriodic := fun i z => by
  rw [joinedTransition_apply, joinedTransition_apply]
  have h₁ : (z + smallTorusUnit i).1 = z.1 := add_zero _
  have h₂ := hf i (z.2.1 + q.phase z.1 • q.Ω, q.radius z.1 • z.2.2)
  rw [h₁, ← h₂]
  refine congrArg (fun y : Cell => _ * (f : Cell → ℝ) y) (Prod.ext ?_ ?_)
  · exact add_right_comm _ _ _
  · change q.radius z.1 • (z.2.2 + 0) = q.radius z.1 • z.2.2 + 0
    rw [add_zero, add_zero]

/-- The cutoff which is one on the overlap. -/
private noncomputable def seam (x : ℝ) : ℝ :=
  joinedLinearBand (4 / 5) (8 / 5) ((1 + q.ε * x) / q.K)

private theorem contDiff_seam : ContDiff ℝ ∞ q.seam :=
  (contDiff_joinedLinearBand _ _).comp ((contDiff_const.add
    (contDiff_const.mul contDiff_id)).div_const _)

private theorem seam_eq_one {x : ℝ} (hx : x ∈ q.overlap) : q.seam x = 1 := by
  obtain ⟨h₁, h₂⟩ := q.mem_overlap.1 hx
  refine joinedLinearBand_eq_one ?_ ?_
  · rw [le_div_iff₀ q.K_pos]
    linarith
  · rw [div_le_iff₀ q.K_pos]
    linarith

private theorem seam_eq_zero {x : ℝ} (hx : 1 + q.ε * x ≤ 4 / 5 * q.K ∨ 8 / 5 * q.K ≤ 1 + q.ε * x) :
    q.seam x = 0 := by
  refine joinedLinearBand_eq_zero (hx.imp (fun h => ?_) fun h => ?_)
  · rwa [div_le_iff₀ q.K_pos]
  · rwa [le_div_iff₀ q.K_pos]

variable {q} {m : ℤ × ℤ} {l : ℕ} {H : Space → ℝ} {β g w X : ℝ → ℂ}

/-- Section 5.6: the joined field of a regular solution of one mode with zero radial function at
`x_-`. -/
theorem IsModePair.exists_field (h : q.IsModePair m l β g w X) (hH : IsSolidHarmonic l H)
    (hleft : X q.left = 0) : ∃ z ∈ q.fieldSpace,
      IsJoinedLinearBaseBallMode m H q.modeRadius w (z.1 : Cell → ℝ) ∧
      IsJoinedLinearBaseBallMode m H q.modeRadius β ((q.baseOperator z).1 : Cell → ℝ) ∧
      IsJoinedLinearBaseOuterMode m H q.shellInterval g ((q.baseOperator z).2 : Outer → ℝ) := by
  let f := joinedLinearBaseBallField m hH.contDiff h.smooth_ball h.even_ball
  have hf := isJoinedLinearBaseBallMode_field m hH.contDiff h.smooth_ball h.even_ball q.modeRadius
  have hfp : f ∈ joinedLinearBallPeriodic :=
    joinedLinearBaseBallField_mem_periodic m hH.contDiff h.smooth_ball h.even_ball
  let θ : Smooth := joinedSmoothRadialFunction q.seam q.contDiff_seam
  let G := joinedLinearBaseOuterField m hH.contDiff h.smooth_shell
  let F : Smooth := θ * q.transition f + (1 - θ) * G
  have hF (z : Outer) : (F : Outer → ℝ) z = q.seam z.1 * (q.transition f : Outer → ℝ) z +
      (1 - q.seam z.1) * (G : Outer → ℝ) z := rfl
  have hGp : G ∈ smallPeriodic := fun i z => by
    change (X (z.1 + 0) * joinedLinearBasePhase m (z.2.1 + if i = 0 then (1, 0) else (0, 1))).re *
      H (z.2.2 + 0) = _
    rw [add_zero, add_zero, joinedLinearBasePhase_periodic]
    rfl
  have hθp : θ ∈ smallPeriodic := fun i z => congrArg q.seam (add_zero z.1)
  have hz : (f, F) ∈ q.fieldSpace := by
    refine ⟨hfp, add_mem (mul_mem hθp (q.joinedTransition_mem_smallPeriodic _ hfp))
      (mul_mem (sub_mem (one_mem _) hθp) hGp), fun y => ?_, fun z hz => ?_⟩
    · change (F : Outer → ℝ) (q.left, y) = 0
      have h₁ : 1 + q.ε * q.left = 1 - 3 * q.K := by
        rw [left, mul_div_cancel₀ _ q.eps_pos.ne']
        ring
      rw [hF, q.seam_eq_zero (Or.inl (by rw [h₁]; linarith [q.one_le_K])), zero_mul, zero_add]
      change _ * ((X q.left * joinedLinearBasePhase m y.1).re * H y.2) = 0
      rw [hleft, zero_mul, Complex.zero_re, zero_mul, mul_zero]
    · change (F : Outer → ℝ) z - (q.transition f : Outer → ℝ) z = 0
      rw [hF, q.seam_eq_one (not_not.1 hz)]
      ring
  have hFm : IsJoinedLinearBaseOuterMode m H q.shellInterval X (F : Outer → ℝ) :=
    fun Θ y hy x hx => by
      rw [hF]
      change q.seam x * (q.transition f : Outer → ℝ) (x, Θ, y) + (1 - q.seam x) *
        ((X x * joinedLinearBasePhase m Θ).re * H y) = _
      by_cases hs : 1 + q.ε * x ≤ 4 / 5 * q.K ∨ 8 / 5 * q.K ≤ 1 + q.ε * x
      · rw [q.seam_eq_zero hs]
        ring
      · obtain ⟨h₁, h₂⟩ := not_or.1 hs
        have h₃ := hf.transition hH q.contDiff_amplitude univ Θ y hy x (mem_univ x)
        change (q.transition f : Outer → ℝ) (x, Θ, y) = _ at h₃
        rw [h₃, ← h.transition x (not_le.1 h₁) (not_le.1 h₂)]
        ring
  refine ⟨(f, F), hz, hf, ?_, ?_⟩
  · rw [baseOperator_apply]
    exact isJoinedLinearBaseBallMode_ballOperator rfl hH h.smooth_ball hf h.ball
  · rw [baseOperator_apply]
    exact isJoinedLinearBaseOuterMode_operator hH q.isOpen_shellInterval h.smooth_shell h.shell
      hFm 0 0

end JoinedParams

end NLW
