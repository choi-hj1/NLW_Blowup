module

public import NLW.Radial.BallEllipticField
public import NLW.Radial.BallEllipticWeight

import all NLW.Radial.Asymptotic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The interior estimate for the localized weights

Section 5.5 (the elliptic part of (5.44)). The interior estimate of order `m` is stated on the
domains `{κ ≥ a K}` and `{κ ≥ b K}`, `1 / 4 ≤ b < a`, for the weight one and for all weights `ρ`
localized at a point `ω_*` of the sphere. The exponent of the loss depends only on `m`. In
particular it does not depend on the localization exponent `N₀`, and the estimate is uniform in `N₀`
and `ω_*`.
-/

public section

open Filter Finset MeasureTheory
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The weights of the norms in the ball: the weight one and the weight `ρ` localized at
the point `y` of the sphere. -/
@[expose] noncomputable def ballLocalWeight (ε : ℝ) (N₀ : ℕ) (ψ : ℝ → ℝ) :
    Option UnitSphere → Space → ℝ
  | none, _ => 1
  | some y, x => hyperbolicBallRho ε N₀ ψ y x

theorem ballLocalWeight_nonneg (ε : ℝ) (N₀ : ℕ) {ψ : ℝ → ℝ} (hψ : IsBallAngularCutoff ψ)
    (i : Option UnitSphere) (x : Space) : 0 ≤ ballLocalWeight ε N₀ ψ i x := by
  cases i with
  | none => exact zero_le_one
  | some y => exact (hyperbolicBallRho_pos ε N₀ hψ.nonneg _ x).le

theorem measurable_ballLocalWeight (ε : ℝ) (N₀ : ℕ) {ψ : ℝ → ℝ} (hψ : IsBallAngularCutoff ψ)
    (i : Option UnitSphere) : Measurable (ballLocalWeight ε N₀ ψ i) := by
  cases i with
  | none => exact measurable_const
  | some y =>
    change Measurable fun x => hyperbolicBallRho ε N₀ ψ y x
    unfold hyperbolicBallRho
    have h₁ : Measurable fun x : Space => Real.arsinh ‖x‖ :=
      (Real.continuous_arsinh.comp continuous_norm).measurable
    have h₂ : Measurable fun x : Space => ‖‖x‖⁻¹ • x - (y : Space)‖ :=
      ((measurable_norm.inv.smul measurable_id).sub measurable_const).norm
    exact ((((measurable_const.mul (hψ.smooth.continuous.measurable.comp h₁)).mul
      (Real.measurable_exp.comp (measurable_const.mul h₁))).mul (h₂.pow_const 2)).const_add 1).inv

theorem ballLocalWeight_le {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (N₀ : ℕ) {ψ : ℝ → ℝ}
    (hψ : IsBallAngularCutoff ψ) (hψ₁ : ∀ s, ψ s ≤ 1) (i : Option UnitSphere) {x x' : Space}
    (h : hyperbolicChartDist x x' ≤ 1) :
    ballLocalWeight ε N₀ ψ i x ≤ ballWeightFactor * ballLocalWeight ε N₀ ψ i x' := by
  cases i with
  | none => exact one_le_ballWeightFactor.trans_eq (mul_one _).symm
  | some y =>
    have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
    exact hyperbolicBallRho_le_of_dist_le_one hε hε₁ N₀ hψ hψ₁ hy h

private theorem radialXi_sub {α L K a b : ℝ} (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (ha : 0 < a)
    (hb : 0 < b) : radialXi α L (b * K) = radialXi α L (a * K) + Real.log (a / b) / 2 := by
  have h : 1 / (α * L * (b * K)) = 1 / (α * L * (a * K)) * (a / b) := by
    field_simp
  rw [radialXi, radialXi, h, Real.log_mul (by positivity) (by positivity)]
  ring

private theorem radialXi_le_add_one {α L K b : ℝ} (hα : 0 < α) (hL : 0 < L) (hK : 0 < K)
    (hb : 1 / 4 ≤ b) : radialXi α L (b * K) ≤ radialXi α L K + 1 := by
  have hb₀ : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have h := radialXi_sub hα hL hK one_pos hb₀
  rw [one_mul] at h
  rw [h]
  have h₁ : Real.log (1 / b) ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    have h₂ : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    have h₃ : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h₄ : 1 / b ≤ 4 := by rw [div_le_iff₀ hb₀]; linarith only [hb]
    rw [h₃]
    nlinarith only [h₂, h₄]
  linarith only [h₁]

/-- Section 5.5, the elliptic part of (5.44), for the localized weights and the domains `{κ ≥ a K}`
and `{κ ≥ b K}`, `1 / 4 ≤ b < a`, in the coordinates `sinh ξ ω`. For all small `ε` the derivatives
`∇^i ∂_τ^n Y^b f` of order `i + n + |b| ≤ m + 1`, `|b| ≤ m`, on the first domain are bounded in
square integral by `ε ^ (-q)` times the square integrals of `Y^b f, ∇ Y^b f, ∂_τ Y^b f`, `|b| ≤ m`,
and of `∇^i Y^b L_b f`, `i + |b| < m`, on the second. The exponent `q` depends only on `m`, and the
bound is uniform in the localization exponent `N₀`, the direction and the measure in the torus
variables. -/
theorem eventually_ball_level_estimate (m : ℕ) :
    ∃ q : ℕ, ∀ {ℓ : ℝ}, 0 < ℓ → ∀ {a b : ℝ}, 1 / 4 ≤ b → b < a → ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      let K := radialCut ε
      ∀ α : ℝ, 0 < α → α < 1 / 2 → |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α → ∀ v : ℝ → ℝ, IsActualRadialSlope α v →
          ∀ (hb : IsBallProfile v) (σ : Measure (ℝ × ℝ)) (N₀ : ℕ) {ψ : ℝ → ℝ},
          IsBallAngularCutoff ψ → (∀ s, ψ s ≤ 1) → ∀ i : Option UnitSphere,
          ∀ {J : Type} [Fintype J] (Y : J → Derivation ℝ Ball Ball) (c : J → ℝ) (Ω : ℝ × ℝ),
            let P := ballActualOperator hb α ε Ω
            let D := ballTimeField ε Ω
            let w := ballLocalWeight ε N₀ ψ i
            let R := radialXi α L (a * K)
            let R' := radialXi α L (b * K)
            IsBallLetterSystem P D Y c (ε⁻¹ ^ 3) → ∀ f : Ball,
              ballFullIntegral σ w R D Y m f ≤ ENNReal.ofReal (ε⁻¹ ^ q) *
                (ballTangentialIntegral σ w R' D Y m f + ballSourceIntegral σ w R' Y m (P f)) := by
  obtain ⟨q, hq⟩ := eventually_ball_order_estimate m
  refine ⟨q + 1, fun {ℓ} hℓ {a b} hb hab => ?_⟩
  have hb₀ : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have hlog₀ : 0 < Real.log (a / b) / 2 := half_pos (Real.log_pos ((one_lt_div hb₀).mpr hab))
  filter_upwards [hq hℓ, Ioo_mem_nhdsGT (lt_min one_pos hlog₀),
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_ge_atTop (ballWeightFactor ^ 2)] with ε hε hε₀ hεW
  intro L K α hα hα₁ hround hlog v hv hprof σ N₀ ψ hψ hψ₁ i J _ Y c Ω P D w R R' hs f
  have hε₁ : 0 < ε := hε₀.1
  have hε₂ : ε < 1 := hε₀.2.trans_le (min_le_left _ _)
  have hL : 0 < L := mul_pos (pow_pos hε₁ 2) hℓ
  have hK : 0 < K := Real.rpow_pos_of_pos hε₁ _
  have hR : R + ε ≤ R' := by
    change radialXi α L (a * K) + ε ≤ radialXi α L (b * K)
    rw [radialXi_sub hα hL hK (hb₀.trans hab) hb₀]
    linarith only [hε₀.2.trans_le (min_le_right _ _)]
  refine (hε α hα hα₁ hround hlog v hv σ w ballWeightFactor (measurable_ballLocalWeight ε N₀ hψ i)
    (zero_le_one.trans one_le_ballWeightFactor)
    (fun x x' h => ballLocalWeight_le hε₁.le hε₂.le N₀ hψ hψ₁ i h) R R' hR
    (radialXi_le_add_one hα hL hK hb) Y c Ω hs f).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  exact (mul_le_mul_of_nonneg_right hεW (pow_nonneg (inv_pos.mpr hε₁).le q)).trans_eq
    (pow_succ' _ _).symm

end NLW
