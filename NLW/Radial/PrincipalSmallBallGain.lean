module

public import NLW.Radial.PrincipalSmallBallWeight

import NLW.Radial.BallRadialCutoff
import NLW.Radial.BasicBCloseConnectClock
import NLW.Radial.PhysicalJoinedCore
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The radial factor of the time test on the ball

Section 5.2, (5.17). In the clock of the ball the time test `t (∂_τ F - F)`, paired with a source,
has a radial density relative to the weighted hyperbolic volume. This module defines this factor and
proves that it is bounded by the constant `C_ρ` of the weight comparison of the clock and Lipschitz
in the hyperbolic radius, with the constant `6 C_ρ / (a₀ ε²)` for `α ≤ 1/4`. Multiplied by the
localized weight it is a Lipschitz test relative to this weight. -/

public section

open MeasureTheory Set
open scoped ContDiff Interval

namespace NLW

namespace JoinedParams

/-- The density of the time test on the ball in the clock, relative to the weighted hyperbolic
volume. -/
@[expose] noncomputable def smallBallGain (q : JoinedParams) (rc : ℝ) (ξ ϱ : ℝ → ℝ) (r : ℝ) : ℝ :=
  q.S ^ 2 * (q.ε ^ (3 / 64 : ℝ) * q.ε ^ 2 / 2 * Real.exp (-(∫ u in r..rc,
    joinedClockRate q.ε (radialConjugationB q.α) ξ (fun s => radialA q.α (q.v (ξ s))) u))) *
      (Real.exp (ξ rc - ξ r - ∫ u in r..rc, ϱ u) / Real.sinh (ξ rc)) ^ 2

variable {q : JoinedParams} {a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ}

theorem smallBallGain_nonneg (q : JoinedParams) (rc : ℝ) (ξ ϱ : ℝ → ℝ) (r : ℝ) :
    0 ≤ q.smallBallGain rc ξ ϱ r := by
  have := q.eps_pos
  unfold smallBallGain
  positivity

section Clock

variable (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)

include H

private theorem continuous_rate : Continuous (joinedClockRate q.ε (radialConjugationB q.α) ξ
    (fun s => radialA q.α (q.v (ξ s)))) := by
  have hA : Continuous fun s => radialA q.α (q.v (ξ s)) := (H.contDiff_jacobian q.slope).continuous
  unfold joinedClockRate
  exact continuous_const.sub ((Real.smoothTransition.continuous.comp ((continuous_const.mul
    H.smooth.continuous).sub continuous_const)).mul (continuous_const.sub ((continuous_const.mul
      hA).add continuous_const)))

private theorem hasDerivAt_gain (r : ℝ) : HasDerivAt (q.smallBallGain rc ξ ϱ)
    (q.smallBallGain rc ξ ϱ r * (joinedClockRate q.ε (radialConjugationB q.α) ξ
      (fun s => radialA q.α (q.v (ξ s))) r + 2 * (ϱ r - radialA q.α (q.v (ξ r))))) r := by
  set γ := joinedClockRate q.ε (radialConjugationB q.α) ξ (fun s => radialA q.α (q.v (ξ s)))
  have hγ : Continuous γ := continuous_rate H
  have hϱ := H.remainder_smooth.continuous
  have h₁ : HasDerivAt (fun r => ∫ u in r..rc, γ u) (-γ r) r :=
    intervalIntegral.integral_hasDerivAt_left (hγ.intervalIntegrable _ _)
      (hγ.stronglyMeasurableAtFilter _ _) hγ.continuousAt
  have h₂ : HasDerivAt (fun r => ∫ u in r..rc, ϱ u) (-ϱ r) r :=
    intervalIntegral.integral_hasDerivAt_left (hϱ.intervalIntegrable _ _)
      (hϱ.stronglyMeasurableAtFilter _ _) hϱ.continuousAt
  have h₃ : HasDerivAt (fun r => Real.exp (-(∫ u in r..rc, γ u)))
      (Real.exp (-(∫ u in r..rc, γ u)) * γ r) r := (h₁.neg.congr_deriv (neg_neg _)).exp
  have h₄ : HasDerivAt (fun r => Real.exp (ξ rc - ξ r - ∫ u in r..rc, ϱ u))
      (Real.exp (ξ rc - ξ r - ∫ u in r..rc, ϱ u) * (ϱ r - radialA q.α (q.v (ξ r)))) r :=
    ((((H.hasDerivAt r).const_sub (ξ rc)).sub h₂).congr_deriv (by ring)).exp
  have h₅ : HasDerivAt (fun r => (Real.exp (ξ rc - ξ r - ∫ u in r..rc, ϱ u) / Real.sinh (ξ rc)) ^ 2)
      ((Real.exp (ξ rc - ξ r - ∫ u in r..rc, ϱ u) / Real.sinh (ξ rc)) ^ 2 *
        (2 * (ϱ r - radialA q.α (q.v (ξ r))))) r := by
    refine ((h₄.div_const (Real.sinh (ξ rc))).fun_pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  refine (((h₃.const_mul (q.ε ^ (3 / 64 : ℝ) * q.ε ^ 2 / 2)).const_mul (q.S ^ 2)).mul h₅).congr_deriv ?_
  change _ = q.S ^ 2 * (q.ε ^ (3 / 64 : ℝ) * q.ε ^ 2 / 2 * Real.exp (-(∫ u in r..rc, γ u))) *
    (Real.exp (ξ rc - ξ r - ∫ u in r..rc, ϱ u) / Real.sinh (ξ rc)) ^ 2 * _
  ring

private theorem continuous_gain : Continuous (q.smallBallGain rc ξ ϱ) :=
  continuous_iff_continuousAt.2 fun r => (hasDerivAt_gain H r).continuousAt

private theorem le_of_Ioc {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (h : ∀ r ∈ Ioc 0 rc, f r ≤ C)
    {r : ℝ} (hr : r ∈ Icc 0 rc) : f r ≤ C := by
  rw [← closure_Ioc H.time_pos.ne] at hr
  exact le_on_closure h hf.continuousOn continuousOn_const hr

private theorem amplitude_div {r : ℝ} (hr : 0 < r) :
    joinedRegularAmplitude rc ξ ϱ r ^ 2 / Real.sinh (ξ r) ^ 2 =
      (Real.exp (ξ rc - ξ r - ∫ u in r..rc, ϱ u) / Real.sinh (ξ rc)) ^ 2 := by
  have hs : Real.sinh (ξ r) ≠ 0 := (Real.sinh_pos_iff.2 (clock_pos H hr)).ne'
  rw [joinedRegularAmplitude, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 hs)]

/-- For `0 ≤ r ≤ r_c` the radial factor is at most the constant `C_ρ > 0` of the weight comparison
of the clock. -/
theorem smallBallGain_le (hCρ : 0 < Cρ) {r : ℝ} (hr : r ∈ Icc 0 rc) :
    q.smallBallGain rc ξ ϱ r ≤ Cρ := by
  refine le_of_Ioc H (continuous_gain H) (fun r hr => ?_) hr
  have h := (H.weight r hr).2
  have h₁ : q.ε ^ (1 / 64 : ℝ) ≤ 1 :=
    Real.rpow_le_one q.eps_pos.le q.eps_lt_one.le (by norm_num)
  refine le_trans (le_of_eq ?_) (h.trans (mul_le_of_le_one_right hCρ.le h₁))
  rw [mul_div_assoc, amplitude_div H hr.1, radialWeight, radialWeightRho, add_zero, inv_one, mul_one]
  rfl

private theorem rate_bounds {r : ℝ} (hr : r ∈ Icc 0 rc) (hα : q.α ≤ 1 / 4) :
    |joinedClockRate q.ε (radialConjugationB q.α) ξ (fun s => radialA q.α (q.v (ξ s))) r +
      2 * (ϱ r - radialA q.α (q.v (ξ r)))| ≤ 6 := by
  have hα₀ := q.alpha_pos
  have hB := radialConjugationB_le_one hα₀.le hα
  have hγ₀ := H.rate_antitone hr.1
  have hγ₁ := H.rate_antitone hr.2
  rw [joinedClockRate_of_le (r := 0) (by rw [H.zero]; norm_num)] at hγ₀
  rw [joinedClockRate_of_ge (r := rc) (by linarith [H.two_le_seam])] at hγ₁
  have hε := q.eps_pos
  have hε₃ : q.ε ^ 3 ≤ 1 := pow_le_one₀ hε.le q.eps_lt_one.le
  have hAc := H.coefficient (ξ rc)
  have hγ₂ : 0 ≤ (2 - q.ε ^ 3) * radialA q.α (q.v (ξ rc)) + q.ε ^ 5 :=
    add_nonneg (mul_nonneg (by linarith) hAc.2.1.le) (by positivity)
  have hA := H.coefficient (ξ r)
  have hϱ (s : ℝ) (hs : s ∈ Ioc 0 rc) : ϱ s ∈ Icc 0 (3 * q.α) := by
    have hy := clock_pos H hs.1
    rw [H.remainder_eq s hs.1]
    exact conjugationRemainder_mem_Icc hα₀ hα hy (q.slope.bounds _ hy)
      (q.slope.equation _ hy).2.2.2.1 (q.slope.ode _ hy)
  have h₁ : ϱ r ≤ 3 * q.α := le_of_Ioc H H.remainder_smooth.continuous (fun s hs => (hϱ s hs).2) hr
  have h₂ : -ϱ r ≤ 0 := le_of_Ioc H (f := fun s => -ϱ s) H.remainder_smooth.continuous.neg
    (fun s hs => neg_nonpos.2 (hϱ s hs).1) hr
  refine abs_le.2 ⟨by linarith, by linarith⟩

/-- The radial factor is Lipschitz in the clock. -/
private theorem gain_sub_le (hCρ : 0 < Cρ) (hα : q.α ≤ 1 / 4) {r r' : ℝ} (hr : r ∈ Icc 0 rc)
    (hr' : r' ∈ Icc 0 rc) :
    |q.smallBallGain rc ξ ϱ r' - q.smallBallGain rc ξ ϱ r| ≤ Cρ * 6 * |r' - r| :=
  Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc 0 rc) (f := q.smallBallGain rc ξ ϱ)
    (f' := fun r => q.smallBallGain rc ξ ϱ r * (joinedClockRate q.ε (radialConjugationB q.α) ξ
      (fun s => radialA q.α (q.v (ξ s))) r + 2 * (ϱ r - radialA q.α (q.v (ξ r)))))
    (fun u _ => (hasDerivAt_gain H u).hasDerivWithinAt)
    (fun u hu => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (q.smallBallGain_nonneg rc ξ ϱ u)]
      exact mul_le_mul (smallBallGain_le H hCρ hu) (rate_bounds H hu hα) (abs_nonneg _) hCρ.le)
    (convex_Icc 0 rc) hr hr'

private theorem clock_sub_le (ha₀ : 0 < a₀) {r r' : ℝ} (hr : r ∈ Icc 0 rc) (hr' : r' ∈ Icc 0 rc) :
    |r' - r| ≤ (a₀ * q.ε ^ 2)⁻¹ * |ξ r' - ξ r| := by
  have hc : 0 < a₀ * q.ε ^ 2 := mul_pos ha₀ (pow_pos q.eps_pos 2)
  have h {s t : ℝ} (hs : s ∈ Icc 0 rc) (ht : t ∈ Icc 0 rc) (hst : s ≤ t) :
      a₀ * q.ε ^ 2 * (t - s) ≤ ξ t - ξ s :=
    Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc 0 rc) H.smooth.continuous.continuousOn
      (fun u _ => (H.hasDerivAt u).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [interior_Icc] at hu
        rw [(H.hasDerivAt u).deriv]
        exact H.lower u ⟨hu.1, hu.2.le⟩) s hs t ht hst
  rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
  rcases le_total r r' with h₁ | h₁
  · rw [abs_of_nonneg (sub_nonneg.2 h₁)]
    exact (h hr hr' h₁).trans (le_abs_self _)
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h₁), abs_sub_comm (ξ r')]
    exact (h hr' hr h₁).trans (le_abs_self _)

end Clock

/-- The radial factor of the time test as a function on the hyperbolic space, constant beyond the
interface. -/
@[expose] noncomputable def smallBallGainAt (q : JoinedParams) (rc : ℝ) (ξ ϱ : ℝ → ℝ) (Y : Space) : ℝ :=
  q.smallBallGain rc ξ ϱ (Function.invFunOn ξ (Icc 0 rc) (min (Real.arsinh ‖Y‖) (ξ rc)))

section Test

variable (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)

include H

private theorem inverse_clock (Y : Space) :
    Function.invFunOn ξ (Icc 0 rc) (min (Real.arsinh ‖Y‖) (ξ rc)) ∈ Icc 0 rc ∧
      ξ (Function.invFunOn ξ (Icc 0 rc) (min (Real.arsinh ‖Y‖) (ξ rc))) =
        min (Real.arsinh ‖Y‖) (ξ rc) := by
  have h : min (Real.arsinh ‖Y‖) (ξ rc) ∈ ξ '' Icc 0 rc := by
    refine intermediate_value_Icc H.time_pos.le H.smooth.continuous.continuousOn ⟨?_, min_le_right _ _⟩
    rw [H.zero]
    exact le_min (Real.arsinh_nonneg_iff.2 (norm_nonneg _)) (clock_pos H H.time_pos).le
  exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩

/-- The radial factor along the clock. -/
theorem smallBallGainAt_clock {r : ℝ} (hr : r ∈ Ioc 0 rc) (y : UnitSphere) :
    q.smallBallGainAt rc ξ ϱ (Real.sinh (ξ r) • (y : Space)) = q.smallBallGain rc ξ ϱ r := by
  have hs := Real.sinh_pos_iff.2 (clock_pos H hr.1)
  have h := (inverse_clock H (Real.sinh (ξ r) • (y : Space))).2
  have hn : ‖Real.sinh (ξ r) • (y : Space)‖ = Real.sinh (ξ r) := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 y.2, mul_one, Real.norm_of_nonneg hs.le]
  rw [hn, Real.arsinh_sinh, min_eq_left (H.strictMono.monotone hr.2)] at h
  rw [smallBallGainAt, hn, Real.arsinh_sinh, min_eq_left (H.strictMono.monotone hr.2),
    H.strictMono.injective h]

end Test

/-- Section 5.2, (5.17). For an actual radial clock with constants `a₀, C_ρ > 0` and `α ≤ 1/4`, the
weight times the radial factor of the time test is a Lipschitz test relative to the weight, with the
constant `C C_ρ (1 + (a₀ ε²)⁻¹)`, `C` numerical. -/
theorem exists_smallBallTest_gain : ∃ C : ℝ, 0 ≤ C ∧ ∀ {q : JoinedParams} {a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ},
    IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc → 0 < a₀ → 0 < Cρ → q.α ≤ 1 / 4 →
    ∀ i : Option UnitSphere, SmallBallTest (q.ballWeight i)
      (fun Y => q.ballWeight i Y * q.smallBallGainAt rc ξ ϱ Y) (C * Cρ * (1 + (a₀ * q.ε ^ 2)⁻¹)) := by
  obtain ⟨C, hC, h⟩ := exists_smallBallTest_ballWeight
  refine ⟨C + 7, by positivity, fun {q a₀ Cρ rc ξ ϱ} H ha₀ hCρ hα i => ?_⟩
  have hε := q.eps_pos
  set I := (a₀ * q.ε ^ 2)⁻¹ with hI
  have hI₀ : 0 < I := by positivity
  have hg₀ (Y : Space) : 0 ≤ q.smallBallGainAt rc ξ ϱ Y := q.smallBallGain_nonneg _ _ _ _
  have hg (Y : Space) : q.smallBallGainAt rc ξ ϱ Y ≤ Cρ :=
    smallBallGain_le H hCρ (inverse_clock H Y).1
  have hr (x y : Space) : |Real.arsinh ‖y‖ - Real.arsinh ‖x‖| ≤ ‖joinedHyperboloidBoost x y‖ := by
    refine (abs_arsinh_norm_sub_le x y).trans ?_
    rw [hyperbolicChartDist]
    exact (Real.self_le_sinh_iff.2 (Real.arsinh_nonneg_iff.2 (norm_nonneg _))).trans_eq
      (Real.sinh_arsinh _)
  have hl (x y : Space) : |q.smallBallGainAt rc ξ ϱ y - q.smallBallGainAt rc ξ ϱ x| ≤
      Cρ * 6 * I * |Real.arsinh ‖y‖ - Real.arsinh ‖x‖| := by
    have hx := inverse_clock H x
    have hy := inverse_clock H y
    refine (gain_sub_le H hCρ hα hx.1 hy.1).trans ?_
    rw [mul_assoc (Cρ * 6)]
    refine mul_le_mul_of_nonneg_left ((clock_sub_le H ha₀ hx.1 hy.1).trans
      (mul_le_mul_of_nonneg_left ?_ hI₀.le)) (by positivity)
    rw [hx.2, hy.2]
    refine (abs_min_sub_min_le_max _ _ _ _).trans_eq ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
  have hcont : Continuous (q.smallBallGainAt rc ξ ϱ) := by
    refine continuous_iff_continuousAt.2 fun x => tendsto_iff_dist_tendsto_zero.2 ?_
    have h₁ : Filter.Tendsto (fun y : Space => Cρ * 6 * I * |Real.arsinh ‖y‖ - Real.arsinh ‖x‖|)
        (nhds x) (nhds 0) := by
      have h₂ : Continuous fun y : Space => Cρ * 6 * I * |Real.arsinh ‖y‖ - Real.arsinh ‖x‖| :=
        continuous_const.mul ((Real.continuous_arsinh.comp continuous_norm).sub continuous_const).abs
      have h₃ := h₂.tendsto x
      rwa [sub_self, abs_zero, mul_zero] at h₃
    exact squeeze_zero (fun _ => dist_nonneg) (fun y => hl x y) h₁
  have hw := h q i
  have hρ (x : Space) : 0 ≤ q.ballWeight i x := (q.ballWeight_pos i x).le
  have hM : C * Cρ + Cρ * 6 * I + Cρ ≤ (C + 7) * Cρ * (1 + I) := by
    have h₁ : 0 ≤ C * Cρ * I := by positivity
    have h₂ : 0 ≤ Cρ * I := by positivity
    linarith
  refine ⟨hw.continuous.mul hcont, fun x => ?_, fun x y hxy => ?_⟩
  · rw [abs_of_nonneg (mul_nonneg (hρ x) (hg₀ x)), mul_comm]
    refine mul_le_mul_of_nonneg_right ((hg x).trans (le_trans ?_ hM)) (hρ x)
    have h₁ : 0 ≤ C * Cρ + Cρ * 6 * I := by positivity
    linarith
  · have hn := norm_nonneg (joinedHyperboloidBoost x y)
    have h₁ := hw.lipschitz x y hxy
    have h₂ := (hl x y).trans (mul_le_mul_of_nonneg_left (hr x y) (by positivity))
    calc
      _ = |(q.ballWeight i y - q.ballWeight i x) * q.smallBallGainAt rc ξ ϱ y +
          q.ballWeight i x * (q.smallBallGainAt rc ξ ϱ y - q.smallBallGainAt rc ξ ϱ x)| := by
        congr 1
        ring
      _ ≤ C * ‖joinedHyperboloidBoost x y‖ * q.ballWeight i x * Cρ +
          q.ballWeight i x * (Cρ * 6 * I * ‖joinedHyperboloidBoost x y‖) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (hg₀ y)]
          exact mul_le_mul h₁ (hg y) (hg₀ y) (mul_nonneg (mul_nonneg hC hn) (hρ x))
        · rw [abs_mul, abs_of_nonneg (hρ x)]
          exact mul_le_mul_of_nonneg_left h₂ (hρ x)
      _ = (C * Cρ + Cρ * 6 * I) * (‖joinedHyperboloidBoost x y‖ * q.ballWeight i x) := by ring
      _ ≤ (C + 7) * Cρ * (1 + I) * (‖joinedHyperboloidBoost x y‖ * q.ballWeight i x) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hn (hρ x))
      _ = _ := by ring

end JoinedParams

end NLW
