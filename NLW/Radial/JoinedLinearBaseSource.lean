module

public import NLW.Radial.JoinedLinearBaseShoot
import NLW.Radial.JetBox
import NLW.Radial.JoinedKernelSupports
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Sources of one mode supported in the outer interval

Proposition 5.3, step 1 of the proof (the inverse of the radial operator). A smooth source of one
mode on the outer interval which vanishes for `κ ≥ 0.97 K` is the outer representation of a smooth
source on the ball near the interface, and the latter vanishes on a neighborhood of the ball `ξ ≤
ξ(x_c)`. With the injectivity of the operator, `JoinedLinearBaseShoot` then shows that such a source
is attained by a smooth joined field.
-/

public section

open Filter Set
open scoped ContDiff Topology ComplexConjugate

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

variable (q : JoinedParams)

/-- The outer variable of a hyperbolic radius. -/
private noncomputable def radiusOuter (s : ℝ) : ℝ := (radialKappa q.α q.L s - 1) / q.ε

private theorem one_add_radiusOuter (s : ℝ) : 1 + q.ε * q.radiusOuter s = radialKappa q.α q.L s :=
    by
  rw [radiusOuter, mul_div_cancel₀ _ q.eps_pos.ne', add_sub_cancel]

private theorem contDiff_radiusOuter : ContDiff ℝ ∞ q.radiusOuter :=
  (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).div_const _).sub
    contDiff_const).div_const _

private theorem radialKappa_strictAnti : StrictAnti (radialKappa q.α q.L) := fun s t h =>
  div_lt_div_of_pos_right (Real.exp_lt_exp.2 (by linarith)) (mul_pos q.alpha_pos q.L_pos)

private theorem three_lt_radialKappa {s : ℝ} (hs : s ≤ 0) : 3 * q.K < radialKappa q.α q.L s := by
  have h := q.three_mul_K_lt_ballKappa_zero
  rw [ballKappa, norm_zero, Real.arsinh_zero] at h
  exact h.trans_le (q.radialKappa_strictAnti.antitone hs)

/-- The hyperbolic radius with `κ = 0.97 K`. -/
@[expose] noncomputable def sourceRadius : ℝ := radialXi q.α q.L (97 / 100 * q.K)

theorem xiCut_lt_sourceRadius : q.xiCut < q.sourceRadius :=
  radialXi_lt_of_kappa_lt q.alpha_pos q.L_pos (by linarith [q.K_pos]) (by linarith [q.K_pos])

theorem sourceRadius_lt_modeRadius : q.sourceRadius < q.modeRadius :=
  radialXi_lt_of_kappa_lt q.alpha_pos q.L_pos (half_pos q.K_pos) (by linarith [q.K_pos])

private theorem lt_radialKappa {s : ℝ} (hs : s < q.sourceRadius) :
    97 / 100 * q.K < radialKappa q.α q.L s := by
  have h := q.radialKappa_strictAnti hs
  rwa [sourceRadius, radialKappa_radialXi q.alpha_pos q.L_pos (by linarith [q.K_pos])] at h

/-- The radial function on the ball of a source of one mode on the outer interval. -/
private noncomputable def insideHalf (m : ℤ × ℤ) (l : ℕ) (g : ℝ → ℂ) (s : ℝ) : ℂ :=
  g (q.radiusOuter s) * ((q.sourceFactor (q.radiusOuter s) * Real.sinh s ^ l : ℝ) : ℂ)⁻¹ *
    conj (joinedLinearBasePhase m (q.phase (q.radiusOuter s) • q.Ω))

variable {q} {m : ℤ × ℤ} {l : ℕ} {g : ℝ → ℂ}

private theorem insideHalf_eq_zero (hg₀ : ∀ x, 97 / 100 * q.K ≤ 1 + q.ε * x → g x = 0) {s : ℝ}
    (hs : 97 / 100 * q.K ≤ radialKappa q.α q.L s) : q.insideHalf m l g s = 0 := by
  rw [insideHalf, hg₀ _ (by rwa [one_add_radiusOuter]), zero_mul, zero_mul]

private theorem contDiff_insideHalf (hg : ContDiff ℝ ∞ g)
    (hg₀ : ∀ x, 97 / 100 * q.K ≤ 1 + q.ε * x → g x = 0) : ContDiff ℝ ∞ (q.insideHalf m l g) :=
  contDiff_iff_contDiffAt.2 fun s => by
    by_cases hs : 97 / 100 * q.K < radialKappa q.α q.L s
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      have hc : Continuous (radialKappa q.α q.L) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const _
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hs)] with t ht
      exact insideHalf_eq_zero hg₀ (le_of_lt ht)
    · have hs₀ : 0 < s := by
        by_contra h
        have h₁ := q.three_lt_radialKappa (not_lt.1 h)
        linarith [not_lt.1 hs, q.K_pos]
      have hx := q.contDiff_radiusOuter
      have hne : ((q.sourceFactor (q.radiusOuter s) * Real.sinh s ^ l : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (mul_pos (q.sourceFactor_pos _)
          (pow_pos (Real.sinh_pos_iff.2 hs₀) l)).ne'
      have h₁ : ContDiff ℝ ∞ fun s => ((q.sourceFactor (q.radiusOuter s) * Real.sinh s ^ l : ℝ) :
          ℂ) :=
        Complex.ofRealCLM.contDiff.comp ((q.contDiff_sourceFactor.comp hx).mul
          (Real.contDiff_sinh.pow l))
      exact ((hg.comp hx).contDiffAt.mul (h₁.contDiffAt.inv hne)).mul
        (Complex.conjCLE.contDiff.comp ((contDiff_joinedLinearBasePhase m).comp
          ((q.contDiff_phase.comp hx).smul contDiff_const))).contDiffAt

private theorem phase_mul_conj (Θ : ℝ × ℝ) :
    joinedLinearBasePhase m Θ * conj (joinedLinearBasePhase m Θ) = 1 := by
  rw [conj_joinedLinearBasePhase, ← joinedLinearBasePhase_add, add_neg_cancel,
    joinedLinearBasePhase_zero]

/-- A source of one mode on the outer interval which vanishes for `κ ≥ 0.97 K` is the outer
representation of a source on the ball which vanishes near the ball `ξ ≤ ξ(x_c)`. -/
theorem exists_insideSource (hg : ContDiff ℝ ∞ g)
    (hg₀ : ∀ x, 97 / 100 * q.K ≤ 1 + q.ε * x → g x = 0) :
    ∃ β : ℝ → ℂ, ContDiff ℝ ∞ β ∧ Function.Even β ∧ (∀ s ∈ Ioo 0 q.sourceRadius, β s = 0) ∧
      ∀ x ∈ q.clampInterval, g x = q.modeTransition m l q.sourceFactor β x := by
  have hK := q.K_pos
  have hneg {s : ℝ} (hs : 0 < s) : q.insideHalf m l g (-s) = 0 :=
    insideHalf_eq_zero hg₀ (by linarith [q.three_lt_radialKappa (by linarith : -s ≤ 0)])
  have hc := contDiff_insideHalf (m := m) (l := l) hg hg₀
  refine ⟨fun s => q.insideHalf m l g s + q.insideHalf m l g (-s), hc.add (hc.comp contDiff_neg),
    fun s => ?_, fun s hs => ?_, fun x hx => ?_⟩
  · change _ + q.insideHalf m l g (- -s) = _
    rw [neg_neg, add_comm]
  · change q.insideHalf m l g s + q.insideHalf m l g (-s) = 0
    rw [hneg hs.1, insideHalf_eq_zero hg₀ (q.lt_radialKappa hs.2).le, add_zero]
  · have hκ : radialKappa q.α q.L (q.xi x) = 1 + q.ε * x := by
      rw [xi, radialKappa_radialXi q.alpha_pos q.L_pos (q.kappa_pos x), kappa_eq_of_mem hx]
    have hxx : q.radiusOuter (q.xi x) = x := by
      rw [radiusOuter, hκ, add_sub_cancel_left, mul_div_cancel_left₀ _ q.eps_pos.ne']
    have hne : ((q.sourceFactor x * Real.sinh (q.xi x) ^ l : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (mul_pos (q.sourceFactor_pos _)
        (pow_pos (Real.sinh_pos_iff.2 (q.xi_pos x)) l)).ne'
    rw [modeTransition, hneg (q.xi_pos x), add_zero, insideHalf, hxx]
    have h := phase_mul_conj (m := m) (q.phase x • q.Ω)
    have h₁ := mul_inv_cancel₀ hne
    linear_combination (-(g x)) * h₁ - g x * (((q.sourceFactor x * Real.sinh (q.xi x) ^ l : ℝ) : ℂ)
        *
      ((q.sourceFactor x * Real.sinh (q.xi x) ^ l : ℝ) : ℂ)⁻¹) * h

end JoinedParams

end NLW
