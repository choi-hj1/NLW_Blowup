module

public import NLW.Radial.JoinedLinearBaseBallSolve
public import NLW.Radial.JoinedLinearBaseOuterMode
public import NLW.Radial.JoinedLinearDefsRates
import NLW.Radial.JoinedKernelSupports
import NLW.Radial.JoinedLinearDefsConjugate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The change of representation of one mode

Proposition 5.3, step 1 of the proof (the inverse of the radial operator). The outer representation
of a mode on the ball is a mode on the outer interval, with an explicit radial function. By the
conjugation of the two operators, the representation of a solution of the mode equation on the ball
solves the shell equation of the mode near the interface.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

variable (q : JoinedParams)

/-- The hyperbolic radius with `κ = K / 2`. It is larger than all radii `ξ(x)`. -/
@[expose] noncomputable def modeRadius : ℝ := radialXi q.α q.L (q.K / 2)

private theorem radialXi_lt {κ κ' : ℝ} (h₀ : 0 < κ) (h : κ < κ') :
    radialXi q.α q.L κ' < radialXi q.α q.L κ := radialXi_lt_of_kappa_lt q.alpha_pos q.L_pos h₀ h

theorem modeRadius_pos : 0 < q.modeRadius :=
  q.radialXi_pos (half_pos q.K_pos) (by linarith [q.K_pos])

theorem xi_lt_modeRadius (x : ℝ) : q.xi x < q.modeRadius :=
  q.radialXi_lt (half_pos q.K_pos) (lt_of_lt_of_le (by linarith [q.K_pos]) (q.kappa_mem x).1)

theorem xi_mem (x : ℝ) : q.xi x ∈ Ioo 0 q.modeRadius := ⟨q.xi_pos x, q.xi_lt_modeRadius x⟩

theorem xiCut_lt_modeRadius : q.xiCut < q.modeRadius :=
  q.radialXi_lt (half_pos q.K_pos) (by linarith [q.K_pos])

/-- The radial function of the outer representation with amplitude `d` of a mode on the ball with
radial function `w`. -/
@[expose] noncomputable def modeTransition (m : ℤ × ℤ) (l : ℕ) (d : ℝ → ℝ) (w : ℝ → ℂ) (x : ℝ) : ℂ
    :=
  ((d x * Real.sinh (q.xi x) ^ l : ℝ) : ℂ) * joinedLinearBasePhase m (q.phase x • q.Ω) * w (q.xi x)

variable {q} {m : ℤ × ℤ} {l : ℕ} {H : Space → ℝ} {d : ℝ → ℝ} {w β : ℝ → ℂ}

theorem contDiff_modeTransition (hd : ContDiff ℝ ∞ d) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (q.modeTransition m l d w) :=
  ((Complex.ofRealCLM.contDiff.comp (hd.mul ((Real.contDiff_sinh.comp q.contDiff_xi).pow l))).mul
    ((contDiff_joinedLinearBasePhase m).comp (q.contDiff_phase.smul contDiff_const))).mul
      (hw.comp q.contDiff_xi)

theorem modeTransition_add_mul (w w' : ℝ → ℂ) (a : ℂ) (x : ℝ) :
    q.modeTransition m l d (fun s => w s + a * w' s) x =
      q.modeTransition m l d w x + a * q.modeTransition m l d w' x := by
  rw [modeTransition, modeTransition, modeTransition]
  ring

/-- The outer representation of a mode on the ball. -/
theorem _root_.NLW.IsJoinedLinearBaseBallMode.transition (hH : IsSolidHarmonic l H) {f : Ball}
    (hf : IsJoinedLinearBaseBallMode m H q.modeRadius w f) (hd : ContDiff ℝ ∞ d) (I : Set ℝ) :
    IsJoinedLinearBaseOuterMode m H I (q.modeTransition m l d w)
      (joinedTransition hd q.contDiff_phase q.contDiff_radius q.Ω f : Outer → ℝ) :=
  fun Θ y hy x _ => by
    rw [joinedTransition_apply]
    change d x * (f : Cell → ℝ) (Θ + q.phase x • q.Ω, Real.sinh (q.xi x) • y) = _
    have h : joinedLinearBasePhase m (Θ + q.phase x • q.Ω) =
        joinedLinearBasePhase m Θ * joinedLinearBasePhase m (q.phase x • q.Ω) := by
      rw [joinedLinearBasePhase, joinedLinearBasePhase, joinedLinearBasePhase, ← Complex.exp_add]
      congr 1
      rw [Prod.fst_add, Prod.snd_add]
      push_cast
      ring
    rw [hf _ y hy _ (q.xi_mem x), h, hH.homogeneous, modeTransition]
    have h₁ : ((d x * Real.sinh (q.xi x) ^ l : ℝ) : ℂ) * joinedLinearBasePhase m (q.phase x • q.Ω) *
        w (q.xi x) * joinedLinearBasePhase m Θ = ((d x * Real.sinh (q.xi x) ^ l : ℝ) : ℂ) *
          (w (q.xi x) * (joinedLinearBasePhase m Θ * joinedLinearBasePhase m (q.phase x • q.Ω))) :=
              by
      ring
    rw [h₁, Complex.re_ofReal_mul]
    ring

/-- The smooth function on the ball given by a mode with an even radial function. -/
@[expose] noncomputable def _root_.NLW.joinedLinearBaseBallField (m : ℤ × ℤ) {H : Space → ℝ}
    (hH : ContDiff ℝ ∞ H) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (he : Function.Even w) : Ball :=
  ⟨fun y => (w (acousticChartRadius 0 y.2) * joinedLinearBasePhase m y.1).re * H y.2,
    mem_joinedSmoothAlgebra <| by
      have h₁ : ContDiff ℝ ∞ fun y : Cell => (w (acousticChartRadius 0 y.2)).re :=
        (contDiff_even_comp_acousticChartRadius (Complex.reCLM.contDiff.comp hw)
          (fun s => congrArg Complex.re (he s)) 0).comp contDiff_snd
      have h₂ : ContDiff ℝ ∞ fun y : Cell => (w (acousticChartRadius 0 y.2)).im :=
        (contDiff_even_comp_acousticChartRadius (Complex.imCLM.contDiff.comp hw)
          (fun s => congrArg Complex.im (he s)) 0).comp contDiff_snd
      have h₃ := (contDiff_joinedLinearBasePhase m).comp (contDiff_fst (𝕜 := ℝ) (F := Space) (n :=
          ∞))
      simp only [Complex.mul_re]
      exact ((h₁.mul (Complex.reCLM.contDiff.comp h₃)).sub
        (h₂.mul (Complex.imCLM.contDiff.comp h₃))).mul (hH.comp contDiff_snd)⟩

theorem _root_.NLW.isJoinedLinearBaseBallMode_field (m : ℤ × ℤ) {H : Space → ℝ} (hH : ContDiff ℝ ∞
    H)
    {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (he : Function.Even w) (T : ℝ) :
    IsJoinedLinearBaseBallMode m H T w (joinedLinearBaseBallField m hH hw he : Cell → ℝ) :=
  fun Θ y hy s hs => by
    change (w (acousticChartRadius 0 (Real.sinh s • y)) * joinedLinearBasePhase m Θ).re * _ = _
    rw [acousticChartRadius, joinedHyperboloidBoost_zero, norm_smul, hy, mul_one,
      Real.norm_of_nonneg (Real.sinh_nonneg_iff.2 hs.1.le), Real.arsinh_sinh]

theorem _root_.NLW.joinedLinearBaseBallField_mem_periodic (m : ℤ × ℤ) {H : Space → ℝ}
    (hH : ContDiff ℝ ∞ H) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (he : Function.Even w) :
    joinedLinearBaseBallField m hH hw he ∈ joinedLinearBallPeriodic := fun i y => by
  change (w (acousticChartRadius 0 (y.2 + 0)) * joinedLinearBasePhase m
    (y.1 + if i = 0 then (1, 0) else (0, 1))).re * H (y.2 + 0) = _
  rw [add_zero, joinedLinearBasePhase_periodic]
  rfl

theorem isJoinedLinearBaseBallMode_ballOperator {ν : ℝ}
    (hν : ν = joinedLinearBaseFrequency m q.ε q.Ω) (hH : IsSolidHarmonic l H)
    (hw : ContDiff ℝ ∞ w) {f : Ball} (hf : IsJoinedLinearBaseBallMode m H q.modeRadius w f)
    (hs : IsJoinedLinearBaseBallSolution l q.α ν q.v q.modeRadius β w) :
    IsJoinedLinearBaseBallMode m H q.modeRadius β (q.ballOperator f : Cell → ℝ) := by
  subst hν
  have h₁ := contDiff_infty_iff_deriv.1 hw
  have h₂ := contDiff_infty_iff_deriv.1 h₁.2
  exact hf.operator hH q.isBallProfile (fun s => (q.coefficient_bounds s).2.1.ne') q.ε q.Ω
    hw.contDiffOn (fun s _ => (h₁.1 s).hasDerivAt) (fun s _ => (h₂.1 s).hasDerivAt) hs

theorem outerP_pos (x : ℝ) : 0 < joinedOuterP q.ε q.ℓ q.α q.v x := by
  rw [joinedOuterP, joinedOuterBlend]
  have hc := joinedOuterCutoff_mem_Icc (radialCut q.ε) (q.ε * x + 1)
  by_cases h : q.ε * x + 1 ≤ 1 / 4 ∨ 3 * radialCut q.ε ≤ q.ε * x + 1
  · rw [joinedOuterCutoff_eq_zero (show 0 < radialCut q.ε from q.K_pos) h, zero_mul, add_zero]
    exact pow_pos q.eps_pos 2
  · obtain ⟨h₁, h₂⟩ := not_or.1 h
    have h₃ : 0 < q.ε * x + 1 := by linarith [not_le.1 h₁]
    have h₄ : 0 < outerPrincipal q.α (q.ε ^ 2 * q.ℓ) q.v (q.ε * x + 1) := by
      have h₅ : 0 < radialXi q.α (q.ε ^ 2 * q.ℓ) (q.ε * x + 1) :=
        q.radialXi_pos h₃ (not_le.1 h₂).le
      have h₆ := q.slope.bounds _ h₅
      rw [outerPrincipal_eq_mul_radialA q.alpha_pos (show 0 < q.ε ^ 2 * q.ℓ from q.L_pos) h₃ h₆.1
        (h₆.2.trans (sub_lt_self _ q.alpha_pos))]
      exact mul_pos h₃ (q.coefficient_bounds _).2.1
    have h₅ : 0 < q.ε ^ 2 := pow_pos q.eps_pos 2
    set c := joinedOuterCutoff (radialCut q.ε) (q.ε * x + 1)
    set P := outerPrincipal q.α (q.ε ^ 2 * q.ℓ) q.v (q.ε * x + 1)
    rcases hc.1.eq_or_lt with h₆ | h₆
    · rw [← h₆]
      linarith
    · nlinarith [mul_pos h₆ h₄, mul_nonneg (sub_nonneg.2 hc.2) h₅.le]

/-- The shell equation of a mode with a smooth radial function. -/
@[expose] def IsShellSolution (q : JoinedParams) (m : ℤ × ℤ) (l : ℕ) (I : Set ℝ) (g X : ℝ → ℂ) :
    Prop :=
  ∀ x ∈ I, deriv (fun x => (joinedOuterP q.ε q.ℓ q.α q.v x : ℂ) * deriv X x) x =
    g x - q.modeDrift m * deriv X x + q.modePotential l x * X x

theorem isJoinedLinearBaseOuterMode_operator {I : Set ℝ} {g X : ℝ → ℂ} (hH : IsSolidHarmonic l H)
    (hI : IsOpen I) (hX : ContDiff ℝ ∞ X) (hs : q.IsShellSolution m l I g X) {F : Smooth}
    (hF : IsJoinedLinearBaseOuterMode m H I X F) (P₁ : Smooth) (τ : ℝ) :
    IsJoinedLinearBaseOuterMode m H I g ((q.calculus P₁ τ).L F : Outer → ℝ) := by
  have h₁ := contDiff_infty_iff_deriv.1 hX
  have hP (x : ℝ) : (joinedOuterP q.ε q.ℓ q.α q.v x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (q.outerP_pos x).ne'
  have hJ : ContDiff ℝ ∞ fun x => (joinedOuterP q.ε q.ℓ q.α q.v x : ℂ) * deriv X x :=
    (Complex.ofRealCLM.contDiff.comp q.contDiff_outerP).mul h₁.2
  refine hF.operator q hH hI P₁ τ (fun x _ => (q.outerP_pos x).ne')
    (J := fun x => (joinedOuterP q.ε q.ℓ q.α q.v x : ℂ) * deriv X x) (fun x _ => ?_) fun x hx => ?_
  · rw [mul_div_cancel_left₀ _ (hP x)]
    exact (h₁.1 x).hasDerivAt
  · rw [mul_div_cancel_left₀ _ (hP x), ← hs x hx]
    exact (hJ.differentiable (by simp) x).hasDerivAt

/-- Proposition 5.3, step 1 of the proof (the inverse of the radial operator): near the interface
the outer representation of a solution on the ball solves the shell equation with the transformed
source. -/
theorem isShellSolution_modeTransition (hH : IsSolidHarmonic l H) {y : Space} (hy : ‖y‖ = 1)
    (hHy : H y ≠ 0) (hw : ContDiff ℝ ∞ w) (he : Function.Even w)
    (hs : IsJoinedLinearBaseBallSolution l q.α (joinedLinearBaseFrequency m q.ε q.Ω) q.v
      q.modeRadius β w) :
    q.IsShellSolution m l q.clampInterval (q.modeTransition m l q.sourceFactor β)
      (q.modeTransition m l q.amplitude w) := by
  let X := q.modeTransition m l q.amplitude w
  let G : ℝ → ℂ := fun x => deriv (fun x => (joinedOuterP q.ε q.ℓ q.α q.v x : ℂ) * deriv X x) x +
    q.modeDrift m * deriv X x - q.modePotential l x * X x
  suffices h : ∀ x ∈ q.clampInterval, G x = q.modeTransition m l q.sourceFactor β x from
    fun x hx => by
      rw [← h x hx]
      change deriv (fun x => (joinedOuterP q.ε q.ℓ q.α q.v x : ℂ) * deriv X x) x =
        deriv (fun x => (joinedOuterP q.ε q.ℓ q.α q.v x : ℂ) * deriv X x) x +
          q.modeDrift m * deriv X x - q.modePotential l x * X x - q.modeDrift m * deriv X x +
            q.modePotential l x * X x
      ring
  intro x hx
  -- the real part of a complex multiple of the equation
  have key (c : ℂ) : (c * G x).re = (c * q.modeTransition m l q.sourceFactor β x).re := by
    have hcw : ContDiff ℝ ∞ fun s => c * w s := contDiff_const.mul hw
    have hce : Function.Even fun s => c * w s := fun s => congrArg (c * ·) (he s)
    let f := joinedLinearBaseBallField m hH.contDiff hcw hce
    have hf := isJoinedLinearBaseBallMode_field m hH.contDiff hcw hce q.modeRadius
    have hcs : IsJoinedLinearBaseBallSolution l q.α (joinedLinearBaseFrequency m q.ε q.Ω) q.v
        q.modeRadius (fun s => c * β s) (fun s => c * w s) := by
      have hz : IsJoinedLinearBaseBallSolution l q.α (joinedLinearBaseFrequency m q.ε q.Ω) q.v
          q.modeRadius (fun _ => 0) (fun _ => 0) := fun s _ => by simp
      simpa only [zero_add] using hz.add_mul hs contDiff_const hw c
    have hb := isJoinedLinearBaseBallMode_ballOperator rfl hH hcw hf hcs
    have h₁ := hb.transition hH q.contDiff_sourceFactor q.clampInterval
    have h₂ := hf.transition hH q.contDiff_amplitude q.clampInterval
    have hX : q.modeTransition m l q.amplitude (fun s => c * w s) = fun x => c * X x :=
      funext fun x => by
        change q.modeTransition m l q.amplitude (fun s => c * w s) x =
          c * q.modeTransition m l q.amplitude w x
        rw [modeTransition, modeTransition]
        ring
    rw [hX] at h₂
    have hXc : ContDiff ℝ ∞ X := contDiff_modeTransition q.contDiff_amplitude hw
    have hd := contDiff_infty_iff_deriv.1 hXc
    have hJ : ContDiff ℝ ∞ fun x => (joinedOuterP q.ε q.ℓ q.α q.v x : ℂ) * deriv X x :=
      (Complex.ofRealCLM.contDiff.comp q.contDiff_outerP).mul hd.2
    have hshell : q.IsShellSolution m l q.clampInterval (fun x => c * G x) fun x => c * X x :=
      fun x _ => by
        have h₃ : deriv (fun x => c * X x) = fun x => c * deriv X x :=
          funext fun x => ((hd.1 x).hasDerivAt.const_mul c).deriv
        have h₄ : (fun x => (joinedOuterP q.ε q.ℓ q.α q.v x : ℂ) * deriv (fun x => c * X x) x) =
            fun x => c * ((joinedOuterP q.ε q.ℓ q.α q.v x : ℂ) * deriv X x) := by
          rw [h₃]
          funext x
          ring
        rw [h₄, ((hJ.differentiable (by simp) x).hasDerivAt.const_mul c).deriv, h₃]
        change _ = c * (_ + _ - _) - _ + _
        ring
    have h₅ := isJoinedLinearBaseOuterMode_operator hH q.isOpen_clampInterval
      (contDiff_const.mul hXc) hshell h₂ 0 0
    have h₆ := q.outer_transition 0 0 f (z := (x, 0, y)) hx hy
    have h₇ := (h₅ 0 y hy x hx).symm.trans (h₆.trans (h₁ 0 y hy x hx))
    have h₈ : joinedLinearBasePhase m 0 = 1 := by simp [joinedLinearBasePhase]
    rw [h₈, mul_one, mul_one] at h₇
    have h₉ := mul_right_cancel₀ hHy h₇
    rw [h₉, modeTransition, modeTransition]
    congr 1
    ring
  have h₁ := key 1
  have h₂ := key (-Complex.I)
  rw [one_mul, one_mul] at h₁
  rw [neg_mul, neg_mul, Complex.neg_re, Complex.neg_re, Complex.I_mul_re, Complex.I_mul_re, neg_neg,
    neg_neg] at h₂
  exact Complex.ext h₁ h₂

end JoinedParams

end NLW
