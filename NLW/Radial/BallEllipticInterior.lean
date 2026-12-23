module

public import NLW.Radial.BallEllipticCover
public import NLW.Radial.BallEllipticEventual

import NLW.Radial.Interior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weighted interior estimate for the spatial part of the ball operator

Section 5.5 (the elliptic part of (5.44)). For the actual radial solution, all spatial derivatives
of a family of time derivatives on a ball of radius `R` are bounded, in every weight comparable at
distance at most one, by the time derivatives, one spatial derivative and the sources on the ball of
radius `R + ε`, with a polynomial loss in `ε`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace NLW

/-- The operator `L_b` in a recentered chart is the original one at the corresponding
point. -/
theorem ballChartOperator_ballBoost (α : ℝ) {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    (ho : Function.Odd v) {g₀ g₁ g₂ : Space → ℝ} (h₀ : ContDiff ℝ ∞ g₀) (h₁ : ContDiff ℝ ∞ g₁)
    (c x : Space) :
    ballChartOperator α v (-c) (ballBoost c g₀) (ballBoost c g₁) (ballBoost c g₂) x =
      ballChartOperator α v 0 g₀ g₁ g₂ (joinedHyperboloidBoost x (-c)) := by
  have hV : ballVelocityDerivative v (-c) (ballBoost c g₁) =
      fun z => ballVelocityDerivative v 0 g₁ (joinedHyperboloidBoost z (-c)) :=
    ballVelocityDerivative_comp_boost v (h₁.differentiable (by simp)) (-c)
  have hS : ballSpatialOperator α v (-c) (ballBoost c g₀) x =
      ballSpatialOperator α v 0 g₀ (joinedHyperboloidBoost x (-c)) :=
    ballSpatialOperator_comp_boost α hv ho h₀ (-c) x
  simp only [ballChartOperator, hV, hS, acousticChartRadius_boost]
  rfl

private theorem familyFullSq_comparable (M : ℕ) : ∃ C ≥ (1 : ℝ), ∀ g h : ℕ → Space → ℝ,
    (∀ n, ContDiff ℝ ∞ (g n)) → (∀ n, ContDiff ℝ ∞ (h n)) → ∀ c y : Space, ‖y‖ ≤ 1 →
      familyFullSq ballJetSq M g (joinedHyperboloidBoost y (-c)) ≤
        ENNReal.ofReal C * familyFullSq chartJetSq M (fun n => ballBoost c (g n)) y ∧
      familyDataSq chartJetSq M (fun n => ballBoost c (g n)) (fun n => ballBoost c (h n)) y ≤
        ENNReal.ofReal C * familyDataSq ballJetSq M g h (joinedHyperboloidBoost y (-c)) := by
  obtain ⟨C, hC, H⟩ := exists_chartJetSq_comparable (M + 1)
  refine ⟨C, hC, fun g h hg hh c y hy => ⟨?_, ?_⟩⟩
  · simp only [familyFullSq, Finset.mul_sum]
    exact Finset.sum_le_sum fun n _ => (H (g n) (hg n) c y hy (M - n) (by omega)).2
  · simp only [familyDataSq, mul_add, Finset.mul_sum]
    exact add_le_add
      (Finset.sum_le_sum fun n _ => (H (g n) (hg n) c y hy (min 1 (M - n)) (by omega)).1)
      (Finset.sum_le_sum fun n _ => (H (h n) (hh n) c y hy (M - 2 - n) (by omega)).1)

/-- The estimate over one hyperbolic chart ball, with the intrinsic derivatives. -/
private theorem exists_hyperbolic_chart_estimate (M : ℕ) : ∃ (C : ℝ) (q : ℕ), 1 ≤ C ∧
    ∀ (α : ℝ) (v : ℝ → ℝ), ContDiff ℝ ∞ v → Function.Odd v → ∀ (r Λ P : ℝ), 0 < r →
      2 * Real.sinh r ≤ 1 → 1 ≤ Λ → Λ ≤ P → (Real.sinh r)⁻¹ ≤ P →
      120 * Λ ^ 2 * Real.sinh r ≤ 1 → ∀ c : Space,
      (ballOperatorData α v (-c)).Regular (M + 1) (Real.sinh r) Λ →
      ∀ g h : ℕ → Space → ℝ, (∀ n, ContDiff ℝ ∞ (g n)) → (∀ n, ContDiff ℝ ∞ (h n)) →
      (∀ n x, ballChartOperator α v 0 (g n) (g (n + 1)) (g (n + 2)) x = h n x) →
      ∫⁻ x in hyperbolicChartClosedBall c r, familyFullSq ballJetSq M g x ∂hyperbolicChartVolume ≤
        ENNReal.ofReal (C * P ^ q) * ∫⁻ x in hyperbolicChartClosedBall c (2 * r),
          familyDataSq ballJetSq M g h x ∂hyperbolicChartVolume := by
  obtain ⟨C₁, hC₁, h₁⟩ := familyFullSq_comparable M
  obtain ⟨C₂, q, hC₂, h₂⟩ := exists_chart_family_lintegral_le M
  refine ⟨C₁ * (C₂ * (C₁ * 2)), q, one_le_mul_of_one_le_of_one_le hC₁
    (one_le_mul_of_one_le_of_one_le hC₂ (one_le_mul_of_one_le_of_one_le hC₁ one_le_two)), ?_⟩
  intro α v hv ho r Λ P hr hr₁ hΛ₁ hΛP hrP hsmall c hreg g h hg hh heq
  have hs : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have hs₂ : 2 * Real.sinh r ≤ Real.sinh (2 * r) := by
    rw [Real.sinh_two_mul]
    nlinarith only [Real.one_le_cosh r, hs]
  have hc : Real.cosh (2 * r) ≤ 2 := by
    rw [Real.cosh_two_mul, Real.cosh_sq]
    nlinarith only [hr₁, hs]
  have hP : 0 < P := (inv_pos.mpr hs).trans_le hrP
  have hC₁₀ : 0 < C₁ := zero_lt_one.trans_le hC₁
  have hC₂₀ : 0 < C₂ := zero_lt_one.trans_le hC₂
  have hG (n : ℕ) := contDiff_ballBoost c (hg n)
  have hH (n : ℕ) := contDiff_ballBoost c (hh n)
  have heq' := ballOperatorData_equation (α := α) hv ho (-c) (G := fun n => ballBoost c (g n))
    (H := fun n => ballBoost c (h n)) hG fun n x => by
      rw [ballChartOperator_ballBoost α hv ho (hg n) (hg (n + 1))]
      exact heq n _
  have hchart := h₂ (Real.sinh r) Λ P _ hs (by linarith only [hr₁, hs]) hΛ₁ hΛP hrP
    hsmall hreg _ _ hG hH heq'
  calc
    _ ≤ ∫⁻ y in closedBall (0 : Space) (Real.sinh r),
        familyFullSq ballJetSq M g (joinedHyperboloidBoost y (-c)) :=
      lintegral_hyperbolicChartClosedBall_le c r _
    _ ≤ ∫⁻ y in closedBall (0 : Space) (Real.sinh r),
        ENNReal.ofReal C₁ * familyFullSq chartJetSq M (fun n => ballBoost c (g n)) y := by
      refine setLIntegral_mono' measurableSet_closedBall fun y hy => ?_
      exact (h₁ g h hg hh c y ((mem_closedBall_zero_iff.mp hy).trans
        (by linarith only [hr₁, hs]))).1
    _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal (C₂ * P ^ q) *
        ∫⁻ y in closedBall (0 : Space) (2 * Real.sinh r),
          familyDataSq chartJetSq M (fun n => ballBoost c (g n)) (fun n => ballBoost c (h n)) y) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr
    _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal (C₂ * P ^ q) * (ENNReal.ofReal C₁ *
        ∫⁻ y in closedBall (0 : Space) (Real.sinh (2 * r)),
          familyDataSq ballJetSq M g h (joinedHyperboloidBoost y (-c)))) := by
      gcongr
      refine (setLIntegral_mono' measurableSet_closedBall fun y hy =>
        (h₁ g h hg hh c y ((mem_closedBall_zero_iff.mp hy).trans hr₁)).2).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (lintegral_mono_set (closedBall_subset_closedBall hs₂)) _
    _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal (C₂ * P ^ q) * (ENNReal.ofReal C₁ * (ENNReal.ofReal 2 *
        ∫⁻ x in hyperbolicChartClosedBall c (2 * r),
          familyDataSq ballJetSq M g h x ∂hyperbolicChartVolume))) := by
      gcongr
      refine (lintegral_chart_closedBall_le c (2 * r) _).trans ?_
      gcongr
    _ = _ := by
      rw [← mul_assoc (ENNReal.ofReal C₁) (ENNReal.ofReal 2), ← ENNReal.ofReal_mul hC₁₀.le,
        ← mul_assoc (ENNReal.ofReal (C₂ * P ^ q)), ← ENNReal.ofReal_mul (by positivity),
        ← mul_assoc (ENNReal.ofReal C₁), ← ENNReal.ofReal_mul hC₁₀.le]
      congr 2
      ring

private theorem chartRadius_le_of_chart {c : Space} {R ρ s : ℝ} (hc : hyperbolicChartDist c 0 ≤ R)
    (hs : 2 * ρ ≤ s) (x : Space) (hx : x ∈ closedBall (0 : Space) (2 * ρ)) :
    acousticChartRadius (-c) x ≤ R + s := by
  have h₀ (z : Space) : hyperbolicChartDist z 0 = Real.arsinh ‖z‖ := by
    rw [hyperbolicChartDist, joinedHyperboloidBoost_zero]
  have h₁ := hyperbolicChartDist_triangle (joinedHyperboloidBoost x (-c)) c 0
  have h₂ : hyperbolicChartDist (joinedHyperboloidBoost x (-c)) c = Real.arsinh ‖x‖ := by
    have h := joinedHyperboloidBoost_neg_inverse x (-c)
    rw [neg_neg] at h
    rw [hyperbolicChartDist, h]
  have h₃ : Real.arsinh ‖x‖ ≤ ‖x‖ := by
    have h := Real.self_le_sinh_iff.mpr (Real.arsinh_nonneg_iff.mpr (norm_nonneg x))
    rwa [Real.sinh_arsinh] at h
  rw [h₀, h₂] at h₁
  change Real.arsinh ‖joinedHyperboloidBoost x (-c)‖ ≤ _
  linarith only [h₁, h₃, hc, hs, mem_closedBall_zero_iff.mp hx]

/-- Section 5.5, the elliptic part of (5.44): the weighted interior estimate for the actual ball
operator. For all small `ε`, let `h n` be the image under `L_b` of a family `g n` of time
derivatives. On the ball of radius `R` all spatial derivatives of `g n` of order `i`, `i + n ≤ M`,
are bounded in square integral by those with `i ≤ 1` and by the spatial derivatives of `h n` of
order `i`, `i + n + 2 ≤ M`, on the ball of radius `R + ε`, with a loss `W ^ 2 ε⁻¹ ^ c`. The weight
is any function comparable with constant `W` at distance at most one. The exponent `c` depends only
on `M`, and the radius is at most `ξ_K + 1`. -/
theorem eventually_ball_interior_estimate (M : ℕ) :
    ∃ c : ℕ, ∀ {ℓ : ℝ}, 0 < ℓ → ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      let K := radialCut ε
      ∀ α : ℝ, 0 < α → α < 1 / 2 → |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α → ∀ v : ℝ → ℝ, IsActualRadialSlope α v →
          ∀ (w : Space → ℝ) (W : ℝ), 0 ≤ W →
            (∀ x x', hyperbolicChartDist x x' ≤ 1 → w x ≤ W * w x') →
          ∀ R R' : ℝ, R + ε ≤ R' → R' ≤ radialXi α L K + 1 →
          ∀ g h : ℕ → Space → ℝ, (∀ n, ContDiff ℝ ∞ (g n)) → (∀ n, ContDiff ℝ ∞ (h n)) →
            (∀ n x, ballChartOperator α v 0 (g n) (g (n + 1)) (g (n + 2)) x = h n x) →
            ∫⁻ x in hyperbolicChartClosedBall 0 R,
                ENNReal.ofReal (w x) * familyFullSq ballJetSq M g x ∂hyperbolicChartVolume ≤
              ENNReal.ofReal (W ^ 2 * ε⁻¹ ^ c) * ∫⁻ x in hyperbolicChartClosedBall 0 R',
                ENNReal.ofReal (w x) * familyDataSq ballJetSq M g h x ∂hyperbolicChartVolume := by
  obtain ⟨q₀, h₀⟩ := eventually_ballOperatorData_regular (M + 1)
  obtain ⟨C₁, q₁, hC₁, h₁⟩ := exists_hyperbolic_chart_estimate M
  obtain ⟨N₀, hN₀, h₂⟩ := exists_weighted_sum_over_charts
  refine ⟨(2 * q₀ + 2) * q₁ + 1, fun {ℓ} hℓ => ?_⟩
  obtain ⟨C₀, hC₀, h₀⟩ := h₀ hℓ
  let B : ℝ := 120 * C₀ ^ 2
  have hC₀₂ : 1 ≤ C₀ ^ 2 := one_le_pow₀ hC₀
  have hB : C₀ ≤ B := by
    have : C₀ ≤ C₀ ^ 2 := le_self_pow₀ hC₀ two_ne_zero
    simp only [B]
    linarith only [this, hC₀₂]
  have hB₁ : 120 ≤ B := by simp only [B]; linarith only [hC₀₂]
  have hB₀ : 0 < B := by linarith only [hB₁]
  have hε₀ : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hε₁ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  filter_upwards [h₀, hε₀, hε₁, (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_ge_atTop
    (N₀ * (C₁ * B ^ q₁))] with ε h₀ hε hε₁ hεC
  intro L K α hα hα₁ hround hlog v hv w W hW hw R R' hR hR' g h hg hh heq
  have hp : 0 < ε ^ (2 * q₀ + 2) := pow_pos hε _
  let ρ := ε ^ (2 * q₀ + 2) / B
  have hρ : 0 < ρ := div_pos hp hB₀
  have hε₂ : ε ^ (2 * q₀ + 2) ≤ ε := pow_le_of_le_one hε.le hε₁.le (by omega)
  have hρε : ρ ≤ ε / 120 := div_le_div₀ hε.le hε₂ (by norm_num) hB₁
  have hsinh : Real.sinh (Real.arsinh ρ) = ρ := Real.sinh_arsinh ρ
  have hr : 0 < Real.arsinh ρ := Real.arsinh_pos_iff.mpr hρ
  have hrρ : Real.arsinh ρ ≤ ρ := by
    have h := Real.self_le_sinh_iff.mpr hr.le
    rwa [hsinh] at h
  have hΛ₁ : 1 ≤ C₀ / ε ^ q₀ :=
    (one_le_div (pow_pos hε _)).mpr ((pow_le_one₀ hε.le hε₁.le).trans hC₀)
  have hΛP : C₀ / ε ^ q₀ ≤ B / ε ^ (2 * q₀ + 2) :=
    div_le_div₀ hB₀.le hB hp (pow_le_pow_of_le_one hε.le hε₁.le (by omega))
  have hsmall : 120 * (C₀ / ε ^ q₀) ^ 2 * ρ ≤ 1 := by
    have h : 120 * (C₀ / ε ^ q₀) ^ 2 * ρ = ε ^ 2 := by
      have h₁ := (pow_pos hε q₀).ne'
      have h₂ : C₀ ≠ 0 := by linarith only [hC₀]
      simp only [ρ, B]
      field_simp
      ring
    rw [h]
    exact pow_le_one₀ hε.le hε₁.le
  have hsum := h₂ (R := R) (R' := R') (W := W) (w := w) (K := C₁ * (B / ε ^ (2 * q₀ + 2)) ^ q₁)
    (F := familyFullSq ballJetSq M g) (D := familyDataSq ballJetSq M g h) hr
    (by linarith only [hrρ, hρε, hε₁]) (by linarith only [hrρ, hρε, hR, hε]) hW hw fun c hc => by
      refine h₁ α v hv.smooth hv.odd (Real.arsinh ρ) (C₀ / ε ^ q₀) (B / ε ^ (2 * q₀ + 2)) hr
        (by rw [hsinh]; linarith only [hρε, hε₁]) hΛ₁ hΛP (by rw [hsinh, inv_div])
        (by rw [hsinh]; exact hsmall) c ?_ g h hg hh heq
      rw [hsinh]
      refine h₀ α hα hα₁ hround hlog v hv (-c) ρ hρ (by linarith only [hρε, hε₁]) fun x hx => ?_
      refine (chartRadius_le_of_chart hc (s := ε) (by linarith only [hρε, hε]) x hx).trans ?_
      exact hR.trans hR'
  refine hsum.trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [div_eq_mul_inv, mul_pow, ← inv_pow, ← pow_mul, pow_succ]
  have hi : 0 < ε⁻¹ := inv_pos.mpr hε
  calc
    _ = N₀ * (C₁ * B ^ q₁) * (W ^ 2 * ε⁻¹ ^ ((2 * q₀ + 2) * q₁)) := by ring
    _ ≤ ε⁻¹ * (W ^ 2 * ε⁻¹ ^ ((2 * q₀ + 2) * q₁)) := mul_le_mul_of_nonneg_right hεC (by positivity)
    _ = _ := by ring

end NLW
