module

public import NLW.Radial.PrincipalSmallBallNorm

import NLW.Radial.SmallProductBallWeight
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The localized weight is Lipschitz relative to itself

(5.11). The localized weight of the ball changes at hyperbolic distance `d ≤ 1/2` at most by `C d`
times its value, with a constant which depends on the radial cutoff only, not on `ε`, on the
localization exponent or on the direction. -/

public section

open Set
open scoped ContDiff InnerProductSpace

namespace NLW

/-- The hyperbolic radius is Lipschitz with constant one for the hyperbolic distance. -/
theorem abs_arsinh_norm_sub_le (x x' : Space) :
    |Real.arsinh ‖x'‖ - Real.arsinh ‖x‖| ≤ hyperbolicChartDist x x' := by
  have h₁ := hyperbolicChartDist_triangle x x' 0
  have h₂ := hyperbolicChartDist_triangle x' x 0
  rw [hyperbolicChartDist_comm x' x] at h₂
  rw [hyperbolicChartDist_zero, hyperbolicChartDist_zero] at h₁ h₂
  exact abs_sub_le_iff.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

private theorem cosh_sub_one_le {d : ℝ} (hd : |d| ≤ 1) : Real.cosh d - 1 ≤ d ^ 2 := by
  have h₁ : d ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hd
  have h₂ := Real.cosh_le_exp_half_sq d
  have h₃ := Real.abs_exp_sub_one_le (x := d ^ 2 / 2) (by rw [abs_of_nonneg (by positivity)]; linarith)
  rw [abs_of_nonneg (a := d ^ 2 / 2) (by positivity)] at h₃
  linarith [(abs_le.1 h₃).2]

private theorem direction_sq_le {x x' : Space} (hx : x ≠ 0) (hx' : x' ≠ 0)
    (h : hyperbolicChartDist x x' ≤ 1) :
    ‖x‖ * ‖x'‖ * ‖‖x'‖⁻¹ • x' - ‖x‖⁻¹ • x‖ ^ 2 ≤ 2 * hyperbolicChartDist x x' ^ 2 := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hr' : 0 < ‖x'‖ := norm_pos_iff.mpr hx'
  have hc := cosh_sub_one_le (d := hyperbolicChartDist x x')
    (by rwa [abs_of_nonneg (hyperbolicChartDist_nonneg x x')])
  rw [hyperbolicChartDist, cosh_arsinh_norm_joinedHyperboloidBoost, ← hyperbolicChartDist] at hc
  have ht : 1 + ‖x‖ * ‖x'‖ ≤ joinedHyperboloidTime x * joinedHyperboloidTime x' := by
    rw [joinedHyperboloidTime, joinedHyperboloidTime, ← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    linarith only [sq_nonneg (‖x‖ - ‖x'‖),
      show (1 + ‖x‖ ^ 2) * (1 + ‖x'‖ ^ 2) - (1 + ‖x‖ * ‖x'‖) ^ 2 = (‖x‖ - ‖x'‖) ^ 2 by ring]
  have he : ‖x‖ * ‖x'‖ * ‖‖x'‖⁻¹ • x' - ‖x‖⁻¹ • x‖ ^ 2 = 2 * (‖x‖ * ‖x'‖ - ⟪x, x'⟫_ℝ) := by
    rw [norm_sub_rev, norm_sub_sq_real, norm_smul, norm_smul, norm_inv, norm_inv, norm_norm, norm_norm,
      inv_mul_cancel₀ hr.ne', inv_mul_cancel₀ hr'.ne', real_inner_smul_left, real_inner_smul_right]
    field_simp
    ring
  rw [he]
  linarith only [hc, ht]

private theorem exp_le_sinh {s : ℝ} (hs : 1 / 2 ≤ s) : Real.exp s ≤ 4 * Real.sinh s := by
  have h₁ : s ≤ Real.sinh s := Real.self_le_sinh_iff.2 (by linarith)
  have h₂ : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h₃ := Real.sinh_eq s
  linarith

private theorem unit_dist_le {x ystar : Space} (hy : ‖ystar‖ = 1) : ‖‖x‖⁻¹ • x - ystar‖ ≤ 2 := by
  have h : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  exact (norm_sub_le _ _).trans (by linarith)

/-- The radial part of the localized weight. -/
private noncomputable def radialPart (ψ : ℝ → ℝ) (k s : ℝ) : ℝ := ψ s * Real.exp (k * s)

section Radial

variable {ψ : ℝ → ℝ} {L k : ℝ}

private theorem radialPart_deriv (hψ : IsControlledBallCutoff ψ L) (s : ℝ) :
    HasDerivAt (radialPart ψ k) (deriv ψ s * Real.exp (k * s) + k * radialPart ψ k s) s := by
  have h₁ := (hψ.smooth.differentiable (by simp) s).hasDerivAt
  have h₂ : HasDerivAt (fun s => Real.exp (k * s)) (Real.exp (k * s) * (k * 1)) s :=
    ((hasDerivAt_id s).const_mul k).exp
  refine (h₁.mul h₂).congr_deriv ?_
  rw [radialPart]
  ring

private theorem le_one (hψ : IsControlledBallCutoff ψ L) (s : ℝ) : ψ s ≤ 1 :=
  (hψ.monotone (le_max_left s 2)).trans_eq (hψ.one _ (le_max_right s 2))

private theorem deriv_part_le (hψ : IsControlledBallCutoff ψ L) (hk : 0 ≤ k) (hk₂ : k ≤ 2) {s u : ℝ}
    (hu : 0 ≤ u) (h : |u - s| ≤ 1 / 2) :
    |deriv ψ u * Real.exp (k * u) + k * radialPart ψ k u| ≤
      (L + 2) * Real.exp 7 * (1 + radialPart ψ k s) := by
  have hL := hψ.two_le
  have h₁ := abs_sub_le_iff.1 h
  have hp : 0 ≤ radialPart ψ k s := mul_nonneg (hψ.nonneg s) (Real.exp_pos _).le
  have hψu := hψ.nonneg u
  have hψ₁ := le_one hψ u
  have he := Real.exp_pos (k * u)
  rcases le_total s 3 with h₃ | h₃
  · have h₂ : Real.exp (k * u) ≤ Real.exp 7 := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul hk₂ (show u ≤ 7 / 2 by linarith) hu zero_le_two
      linarith
    calc
      _ ≤ |deriv ψ u| * Real.exp (k * u) + k * radialPart ψ k u := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_of_pos he, abs_of_nonneg (a := k * radialPart ψ k u)
          (mul_nonneg hk (mul_nonneg hψu he.le))]
      _ ≤ L * Real.exp 7 + 2 * (1 * Real.exp 7) := by
        rw [radialPart]
        have := hψ.deriv_le u
        gcongr
      _ = (L + 2) * Real.exp 7 * 1 := by ring
      _ ≤ _ := by gcongr; linarith
  · have h₂ : deriv ψ u = 0 := by
      have h₄ : ψ =ᶠ[nhds u] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds (show (2 : ℝ) < u by linarith)] with t ht
        exact hψ.one t (le_of_lt ht)
      rw [h₄.deriv_eq, deriv_const]
    have hs : radialPart ψ k s = Real.exp (k * s) := by
      rw [radialPart, hψ.one s (by linarith), one_mul]
    have hu₁ : radialPart ψ k u = Real.exp (k * u) := by
      rw [radialPart, hψ.one u (by linarith), one_mul]
    rw [h₂, zero_mul, zero_add, hu₁, hs, abs_of_nonneg (by positivity)]
    have h₅ : Real.exp (k * u) ≤ Real.exp 7 * Real.exp (k * s) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (show u ≤ s + 1 / 2 by linarith) hk
      linarith
    have h₆ := Real.exp_pos (k * s)
    have h₇ := Real.exp_pos 7
    calc
      _ ≤ 2 * (Real.exp 7 * Real.exp (k * s)) := by gcongr
      _ ≤ (L + 2) * (Real.exp 7 * (1 + Real.exp (k * s))) := by gcongr <;> linarith
      _ = _ := by ring

private theorem radialPart_sub_le (hψ : IsControlledBallCutoff ψ L) (hk : 0 ≤ k) (hk₂ : k ≤ 2)
    {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') (h : |s' - s| ≤ 1 / 2) :
    |radialPart ψ k s' - radialPart ψ k s| ≤
      (L + 2) * Real.exp 7 * (1 + radialPart ψ k s) * |s' - s| := by
  set S : Set ℝ := Icc 0 (max s s') ∩ {u | |u - s| ≤ 1 / 2} with hS
  have hc : Convex ℝ S := by
    refine (convex_Icc _ _).inter ?_
    have h₁ : {u : ℝ | |u - s| ≤ 1 / 2} = Metric.closedBall s (1 / 2) := by
      ext u
      rw [Metric.mem_closedBall, Real.dist_eq, mem_ofPred_eq]
    rw [h₁]
    exact convex_closedBall _ _
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := S) (f := radialPart ψ k)
    (f' := fun u => deriv ψ u * Real.exp (k * u) + k * radialPart ψ k u)
    (fun u _ => (radialPart_deriv hψ u).hasDerivWithinAt)
    (fun u hu => deriv_part_le hψ hk hk₂ hu.1.1 hu.2) hc
    ⟨⟨hs, le_max_left _ _⟩, by rw [mem_ofPred_eq, sub_self, abs_zero]; norm_num⟩
    ⟨⟨hs', le_max_right _ _⟩, h⟩

private theorem radialPart_angle_le (hψ : IsControlledBallCutoff ψ L) (hk₂ : k ≤ 2) {x x' : Space}
    (h : hyperbolicChartDist x x' ≤ 1 / 2) :
    radialPart ψ k (Real.arsinh ‖x'‖) * ‖‖x'‖⁻¹ • x' - ‖x‖⁻¹ • x‖ ^ 2 ≤
      (8 * hyperbolicChartDist x x') ^ 2 := by
  set s := Real.arsinh ‖x‖ with hs
  set s' := Real.arsinh ‖x'‖ with hs'
  set t := ‖‖x'‖⁻¹ • x' - ‖x‖⁻¹ • x‖
  have hd := hyperbolicChartDist_nonneg x x'
  rcases le_total s' 1 with h₁ | h₁
  · rw [radialPart, hψ.zero s' h₁, zero_mul, zero_mul]
    positivity
  have h₂ := abs_sub_le_iff.1 ((abs_arsinh_norm_sub_le x x').trans h)
  have hs₁ : 1 / 2 ≤ s := by linarith [h₂.1]
  have hx : x ≠ 0 := by
    rintro rfl
    rw [hs, norm_zero, Real.arsinh_zero] at hs₁
    norm_num at hs₁
  have hx' : x' ≠ 0 := by
    rintro rfl
    rw [hs', norm_zero, Real.arsinh_zero] at h₁
    norm_num at h₁
  have h₃ := direction_sq_le hx hx' (h.trans (by norm_num))
  have h₄ := exp_le_sinh hs₁
  have h₅ := exp_le_sinh (show 1 / 2 ≤ s' by linarith)
  rw [hs, Real.sinh_arsinh, ← hs] at h₄
  rw [hs', Real.sinh_arsinh, ← hs'] at h₅
  have h₆ : Real.exp (1 / 2) ≤ 2 := by
    have := Real.abs_exp_sub_one_le (x := (1 / 2 : ℝ)) (by rw [abs_of_nonneg] <;> norm_num)
    rw [abs_of_nonneg (a := (1 / 2 : ℝ)) (by norm_num)] at this
    linarith [(abs_le.1 this).2]
  have h₇ : radialPart ψ k s' ≤ 2 * (Real.exp s * Real.exp s') := by
    calc
      _ ≤ 1 * Real.exp (2 * s') := by
        rw [radialPart]
        have := le_one hψ s'
        gcongr
      _ ≤ Real.exp (1 / 2) * (Real.exp s * Real.exp s') := by
        rw [one_mul, ← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith [h₂.1])
      _ ≤ _ := by gcongr
  have ht := sq_nonneg t
  calc
    _ ≤ 2 * (4 * ‖x‖ * (4 * ‖x'‖)) * t ^ 2 := by
      refine mul_le_mul_of_nonneg_right (h₇.trans ?_) ht
      gcongr
    _ = 32 * (‖x‖ * ‖x'‖ * t ^ 2) := by ring
    _ ≤ 32 * (2 * hyperbolicChartDist x x' ^ 2) := mul_le_mul_of_nonneg_left h₃ (by norm_num)
    _ = _ := by ring

end Radial

private theorem angular_sub_le {c p p' D D' t K d : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1) (hp : 0 ≤ p)
    (hp' : 0 ≤ p') (hD : 0 ≤ D) (hD₂ : D ≤ 2) (hD' : 0 ≤ D') (ht : 0 ≤ t) (hDD : |D' - D| ≤ t)
    (hK : 0 ≤ K) (hd : 0 ≤ d) (hd₁ : d ≤ 1 / 2) (h₁ : |p' - p| ≤ K * (1 + p) * d)
    (h₂ : p' * t ^ 2 ≤ (8 * d) ^ 2) :
    |c * p' * D' ^ 2 - c * p * D ^ 2| ≤
      (4 * K + 40) * d * (1 + c * p * D ^ 2 + c * p' * D' ^ 2) := by
  have ha : 0 ≤ c * p * D ^ 2 := by positivity
  have ha' : 0 ≤ c * p' * D' ^ 2 := by positivity
  have hcD : c * D ^ 2 ≤ 4 := by
    have h₃ : D ^ 2 ≤ 4 := (pow_le_pow_left₀ hD hD₂ 2).trans_eq (by norm_num)
    exact (mul_le_mul hc₁ h₃ (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hfirst : |c * D ^ 2 * (p' - p)| ≤ K * d * (4 + c * p * D ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc
      _ ≤ c * D ^ 2 * (K * (1 + p) * d) := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = K * d * (c * D ^ 2 + c * p * D ^ 2) := by ring
      _ ≤ _ := by gcongr
  have hsecond : |c * p' * (D' ^ 2 - D ^ 2)| ≤ 8 * d * (1 + c * p' * D' ^ 2) + 32 * d := by
    set u := √(c * p') with hu
    have hu₂ : u ^ 2 = c * p' := Real.sq_sqrt (by positivity)
    have hu₀ : 0 ≤ u := Real.sqrt_nonneg _
    have hut : u * t ≤ 8 * d := by
      refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
      calc
        _ = c * (p' * t ^ 2) := by rw [mul_pow, hu₂]; ring
        _ ≤ 1 * (8 * d) ^ 2 := mul_le_mul hc₁ h₂ (by positivity) zero_le_one
        _ = _ := one_mul _
    have h₃ : |D' ^ 2 - D ^ 2| ≤ t * (2 * D' + t) := by
      rw [show D' ^ 2 - D ^ 2 = (D' - D) * (D' + D) by ring, abs_mul,
        abs_of_nonneg (add_nonneg hD' hD)]
      have h₄ := (abs_sub_le_iff.1 hDD).2
      exact mul_le_mul hDD (by linarith) (add_nonneg hD' hD) ht
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc
      _ ≤ c * p' * (t * (2 * D' + t)) := mul_le_mul_of_nonneg_left h₃ (by positivity)
      _ = u * t * (2 * (u * D')) + (u * t) ^ 2 := by rw [← hu₂]; ring
      _ ≤ 8 * d * (1 + (u * D') ^ 2) + (8 * d) ^ 2 := by
        have h₅ : 2 * (u * D') ≤ 1 + (u * D') ^ 2 := by linarith [sq_nonneg (u * D' - 1)]
        gcongr
      _ ≤ 8 * d * (1 + (u * D') ^ 2) + 32 * d := by
        have h₆ := mul_le_mul_of_nonneg_left hd₁ hd
        linarith
      _ = _ := by rw [mul_pow, hu₂]
  have h₇ : c * p' * D' ^ 2 - c * p * D ^ 2 = c * D ^ 2 * (p' - p) + c * p' * (D' ^ 2 - D ^ 2) := by
    ring
  rw [h₇]
  refine (abs_add_le _ _).trans ((add_le_add hfirst hsecond).trans ?_)
  have h₈ := mul_nonneg (mul_nonneg hK hd) ha
  have h₉ := mul_nonneg (mul_nonneg hK hd) ha'
  have h₁₀ := mul_nonneg hd ha
  have h₁₁ := mul_nonneg hd ha'
  linarith

/-- (5.11). At hyperbolic distance `d ≤ 1/2` the localized weight changes at most by `C d` times its
value. The constant depends on the radial cutoff only. -/
theorem exists_hyperbolicBallRho_sub_le {ψ : ℝ → ℝ} {L : ℝ} (hψ : IsControlledBallCutoff ψ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 → ∀ (N₀ : ℕ) {ystar : Space}, ‖ystar‖ = 1 →
      ∀ {x x' : Space}, hyperbolicChartDist x x' ≤ 1 / 2 →
        |hyperbolicBallRho ε N₀ ψ ystar x' - hyperbolicBallRho ε N₀ ψ ystar x| ≤
          C * hyperbolicChartDist x x' * hyperbolicBallRho ε N₀ ψ ystar x := by
  have hL := hψ.two_le
  have hV := one_le_ballWeightFactor
  set K : ℝ := (L + 2) * Real.exp 7 with hKdef
  have hK : 0 ≤ K := by positivity
  refine ⟨(4 * K + 40) * (ballWeightFactor + 1), by positivity,
    fun {ε} hε hε₁ N₀ {ystar} hy {x x'} h => ?_⟩
  have hd := hyperbolicChartDist_nonneg x x'
  have hk₀ : 0 ≤ 2 - 2 * ε ^ 3 := by linarith [pow_le_one₀ (n := 3) hε hε₁]
  have hk₂ : 2 - 2 * ε ^ 3 ≤ 2 := by linarith [pow_nonneg hε 3]
  have hs (z : Space) : 0 ≤ Real.arsinh ‖z‖ := Real.arsinh_nonneg_iff.2 (norm_nonneg _)
  have hr := abs_arsinh_norm_sub_le x x'
  have h₁ := radialPart_sub_le hψ hk₀ hk₂ (hs x) (hs x') (hr.trans h)
  have hp (z : Space) : 0 ≤ radialPart ψ (2 - 2 * ε ^ 3) (Real.arsinh ‖z‖) :=
    mul_nonneg (hψ.nonneg _) (Real.exp_pos _).le
  have h₂ : |‖‖x'‖⁻¹ • x' - ystar‖ - ‖‖x‖⁻¹ • x - ystar‖| ≤ ‖‖x'‖⁻¹ • x' - ‖x‖⁻¹ • x‖ := by
    refine (abs_norm_sub_norm_le _ _).trans_eq ?_
    rw [sub_sub_sub_cancel_right]
  have h₃ := angular_sub_le (pow_nonneg hε (2 * N₀)) (pow_le_one₀ hε hε₁) (hp x) (hp x')
    (norm_nonneg _) (unit_dist_le (x := x) hy) (norm_nonneg _) (norm_nonneg _) h₂ hK hd h
    (h₁.trans (mul_le_mul_of_nonneg_left hr (mul_nonneg hK (by linarith [hp x]))))
    (radialPart_angle_le hψ hk₂ h)
  have he (z : Space) : hyperbolicBallRho ε N₀ ψ ystar z = (1 + ε ^ (2 * N₀) *
      radialPart ψ (2 - 2 * ε ^ 3) (Real.arsinh ‖z‖) * ‖‖z‖⁻¹ • z - ystar‖ ^ 2)⁻¹ := by
    rw [hyperbolicBallRho, radialPart, ← mul_assoc]
  have hcomp := hyperbolicBallRho_le_of_dist_le_one hε hε₁ N₀ hψ.toIsBallAngularCutoff (le_one hψ) hy
    (x := x') (x' := x) (by rw [hyperbolicChartDist_comm]; linarith)
  have hpos (z : Space) := hyperbolicBallRho_pos ε N₀ hψ.nonneg ystar z
  have ha (z : Space) : 0 < 1 + ε ^ (2 * N₀) *
      radialPart ψ (2 - 2 * ε ^ 3) (Real.arsinh ‖z‖) * ‖‖z‖⁻¹ • z - ystar‖ ^ 2 := by
    have := hpos z
    rw [he, inv_pos] at this
    exact this
  set ρ := hyperbolicBallRho ε N₀ ψ ystar x
  set ρ' := hyperbolicBallRho ε N₀ ψ ystar x'
  set a := ε ^ (2 * N₀) * radialPart ψ (2 - 2 * ε ^ 3) (Real.arsinh ‖x‖) * ‖‖x‖⁻¹ • x - ystar‖ ^ 2
  set a' := ε ^ (2 * N₀) * radialPart ψ (2 - 2 * ε ^ 3) (Real.arsinh ‖x'‖) *
    ‖‖x'‖⁻¹ • x' - ystar‖ ^ 2
  have hρ : ρ * (1 + a) = 1 := by
    rw [show ρ = (1 + a)⁻¹ from he x]
    exact inv_mul_cancel₀ (ha x).ne'
  have hρ' : ρ' * (1 + a') = 1 := by
    rw [show ρ' = (1 + a')⁻¹ from he x']
    exact inv_mul_cancel₀ (ha x').ne'
  have h₄ : ρ' - ρ = -(ρ * ρ' * (a' - a)) := by linear_combination ρ * hρ' - ρ' * hρ
  have hp₀ : 0 < ρ := hpos x
  have hp₁ : 0 < ρ' := hpos x'
  rw [h₄, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ρ * ρ' * ((4 * K + 40) * hyperbolicChartDist x x' * (1 + a + a')) :=
      mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ ≤ ρ * ρ' * ((4 * K + 40) * hyperbolicChartDist x x' * ((1 + a) + (1 + a'))) := by
      gcongr
      linarith
    _ = (4 * K + 40) * hyperbolicChartDist x x' * (ρ' * (ρ * (1 + a)) + ρ * (ρ' * (1 + a'))) := by
      ring
    _ ≤ (4 * K + 40) * hyperbolicChartDist x x' * (ballWeightFactor * ρ * 1 + ρ * 1) := by
      rw [hρ, hρ']
      gcongr
    _ = _ := by ring

namespace JoinedParams

/-- (5.11). The localized weight, or the weight one of the center, is a Lipschitz test relative to
itself. The constant is numerical. -/
theorem exists_smallBallTest_ballWeight : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : JoinedParams)
    (i : Option UnitSphere), SmallBallTest (q.ballWeight i) (q.ballWeight i) C := by
  obtain ⟨L, hψ⟩ := isControlledBallCutoff_joinedBallCutoff
  obtain ⟨C, hC, h⟩ := exists_hyperbolicBallRho_sub_le hψ
  have hV := one_le_ballWeightFactor
  refine ⟨C + 2 * (ballWeightFactor + 1), by positivity, fun q i => ⟨q.continuous_ballWeight i,
    fun x => ?_, fun x x' hx => ?_⟩⟩
  · have hp := q.ballWeight_pos i x
    rw [abs_of_pos hp]
    exact le_mul_of_one_le_left hp.le (by linarith)
  · have hp := q.ballWeight_pos i x
    have hp' := q.ballWeight_pos i x'
    have hn := norm_nonneg (joinedHyperboloidBoost x x')
    have hd : hyperbolicChartDist x x' ≤ ‖joinedHyperboloidBoost x x'‖ := by
      rw [hyperbolicChartDist]
      refine (Real.self_le_sinh_iff.2 (Real.arsinh_nonneg_iff.2 hn)).trans_eq (Real.sinh_arsinh _)
    rcases le_total ‖joinedHyperboloidBoost x x'‖ (1 / 2) with h₁ | h₁
    · have h₂ : |q.ballWeight i x' - q.ballWeight i x| ≤
          C * hyperbolicChartDist x x' * q.ballWeight i x := by
        cases i with
        | none =>
          change |(1 : ℝ) - 1| ≤ C * hyperbolicChartDist x x' * 1
          rw [sub_self, abs_zero]
          exact mul_nonneg (mul_nonneg hC (hyperbolicChartDist_nonneg _ _)) zero_le_one
        | some y =>
          exact h q.eps_pos.le q.eps_lt_one.le q.N₀ (norm_eq_of_mem_sphere y) (hd.trans h₁)
      refine h₂.trans (mul_le_mul_of_nonneg_right ?_ hp.le)
      exact mul_le_mul (by linarith) hd (hyperbolicChartDist_nonneg _ _) (by positivity)
    · have h₂ := q.ballWeight_le_mul i x' x (by
        rw [hyperbolicChartDist_comm]
        exact hd.trans hx)
      calc
        _ ≤ (ballWeightFactor + 1) * q.ballWeight i x := by
          refine abs_sub_le_iff.2 ⟨by linarith, by nlinarith⟩
        _ ≤ (ballWeightFactor + 1) * q.ballWeight i x * (2 * ‖joinedHyperboloidBoost x x'‖) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
        _ = 2 * (ballWeightFactor + 1) * ‖joinedHyperboloidBoost x x'‖ * q.ballWeight i x := by ring
        _ ≤ _ := by
          gcongr
          linarith

end JoinedParams

end NLW
