module

public import NLW.Radial.SmallProductBallActual
public import NLW.Radial.SmallProductBallBoost
public import NLW.Radial.BallEllipticWeight
public import NLW.Radial.BallEllipticParams
import all NLW.Radial.Asymptotic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The averaged small operator inside the ball

Proposition 5.8, (5.43), with the averages in (5.37). This module applies the estimate of the
averaged operators on the ball to the operator `Π_τ (1 - χ) E Π_τ` of the joined problem, with the
weights `1` and `ρ`. The weights are continuous and change by a numerical factor over hyperbolic
distance one. The operator is supported away from the interface: the cutoff vanishes for `κ < 1.1
K`, and `ξ(K) - ξ(1.1 K) = log(1.1) / 2` is larger than the width of the average for `|τ| ≤ 1/100`.
The estimate assumes `SmallBallOperator` for the cut operator.
-/

public section

open Filter Finset MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

section Support

variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K] {κ : Measure K} {U : K → ℝ × ℝ}
  {Y : K → Space} {s R : ℝ} {A : Ball →ₗ[ℝ] Ball}

/-- An average of width `s` increases the radius of the support by at most `s`. -/
theorem kernelAverage_eq_zero (hK : SmallBallKernel κ U Y s) (hA : SmallKernelAverage κ U Y A)
    {F : Ball} (hF : ∀ z : Cell, R < hyperbolicChartDist z.2 0 → (F : Cell → ℝ) z = 0) (z : Cell)
    (hz : R + s < hyperbolicChartDist z.2 0) : (A F : Cell → ℝ) z = 0 := by
  rw [hA]
  refine (integral_congr_ae (Eventually.of_forall fun k => hF _ ?_)).trans (integral_zero _ _)
  change R < hyperbolicChartDist (joinedHyperboloidBoost (Y k) (-z.2)) 0
  have h₁ : hyperbolicChartDist (joinedHyperboloidBoost (Y k) (-z.2)) z.2 =
      hyperbolicChartDist (Y k) 0 := by
    have h := hyperbolicChartDist_boost (Y k) 0 (-z.2)
    rwa [seedLocal_boost_pole] at h
  have h₂ := hyperbolicChartDist_triangle z.2 (joinedHyperboloidBoost (Y k) (-z.2)) 0
  rw [hyperbolicChartDist_comm z.2 (joinedHyperboloidBoost (Y k) (-z.2)), h₁] at h₂
  linarith [hK.near k]

theorem joinedLinearBallAverage_eq_zero (τ : ℝ) {F : Ball}
    (hF : ∀ z : Cell, R < hyperbolicChartDist z.2 0 → (F : Cell → ℝ) z = 0) (z : Cell)
    (hz : R + |τ| < hyperbolicChartDist z.2 0) :
    (joinedLinearBallAverage τ F : Cell → ℝ) z = 0 := by
  have h₁ := kernelAverage_eq_zero (smallBallKernel_boost τ) (smallKernelAverage_boost τ) hF
  have h₂ := kernelAverage_eq_zero (smallBallKernel_torus (if (1 : Fin 2) = 0 then (1, 0) else (0, 1)) τ)
    (smallKernelAverage_torus (if (1 : Fin 2) = 0 then (1, 0) else (0, 1)) τ) h₁
  have h₃ := kernelAverage_eq_zero (smallBallKernel_torus (if (0 : Fin 2) = 0 then (1, 0) else (0, 1)) τ)
    (smallKernelAverage_torus (if (0 : Fin 2) = 0 then (1, 0) else (0, 1)) τ) h₂
  exact h₃ z (by rwa [add_zero, add_zero])

end Support

/-- The localized weight on the ball is continuous, since the angular cutoff vanishes near
the origin. -/
theorem continuous_hyperbolicBallRho {ψ : ℝ → ℝ} (hψ : IsBallAngularCutoff ψ) (ε : ℝ) (N : ℕ)
    (y : Space) : Continuous (hyperbolicBallRho ε N ψ y) := by
  have hr : Continuous fun x : Space => Real.arsinh ‖x‖ := Real.continuous_arsinh.comp continuous_norm
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x = 0
  · have h : ∀ᶠ z : Space in 𝓝 x, Real.arsinh ‖z‖ < 1 := by
      refine hr.continuousAt.eventually (gt_mem_nhds ?_)
      change Real.arsinh ‖x‖ < 1
      rw [hx, norm_zero, Real.arsinh_zero]
      exact one_pos
    refine (continuousAt_const (y := (1 : ℝ))).congr (h.mono fun z hz => ?_)
    rw [hyperbolicBallRho, hψ.zero _ hz.le, mul_zero, zero_mul, zero_mul, add_zero, inv_one]
  · have h₁ : ContinuousAt (fun z : Space => ‖‖z‖⁻¹ • z - y‖ ^ 2) x :=
      (((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 hx)).smul continuousAt_id).sub
        continuousAt_const).norm.pow 2
    have h₂ : Continuous fun z : Space => ε ^ (2 * N) * ψ (Real.arsinh ‖z‖) *
        Real.exp ((2 - 2 * ε ^ 3) * Real.arsinh ‖z‖) :=
      (continuous_const.mul (hψ.smooth.continuous.comp hr)).mul
        (Real.continuous_exp.comp (continuous_const.mul hr))
    refine (continuousAt_const.add (h₂.continuousAt.mul h₁)).inv₀ (ne_of_gt ?_)
    have h₃ := hyperbolicBallRho_pos ε N hψ.nonneg y x
    exact inv_pos.1 h₃

namespace JoinedParams

variable (q : JoinedParams)

theorem continuous_ballWeight (i : Option UnitSphere) : Continuous (q.ballWeight i) := by
  cases i with
  | none => exact continuous_const
  | some y => exact continuous_hyperbolicBallRho isBallAngularCutoff_joinedBallCutoff _ _ _

/-- The weights on the ball change by a numerical factor over hyperbolic distance one. -/
theorem ballWeight_le_mul (i : Option UnitSphere) (x x' : Space)
    (h : hyperbolicChartDist x x' ≤ 1) : q.ballWeight i x ≤ ballWeightFactor * q.ballWeight i x' := by
  cases i with
  | none => exact one_le_ballWeightFactor.trans_eq (mul_one _).symm
  | some y =>
    exact hyperbolicBallRho_le_of_dist_le_one q.eps_pos.le q.eps_lt_one.le q.N₀
      isBallAngularCutoff_joinedBallCutoff (fun s => (joinedBallCutoff_mem_Icc s).2)
      (mem_sphere_zero_iff_norm.1 y.2) h

/-- The support `κ ≥ 1.1 K` of the cut operator has a fixed distance to the interface. -/
theorem radialXi_add_lt_xiCut :
    radialXi q.α q.L (11 / 10 * q.K) + 2 * (1 / 100) + 1 / 100 < q.xiCut := by
  have hK := q.K_pos
  have hα := q.alpha_pos
  have hL := q.L_pos
  have h₁ : Real.log (1 / (q.α * q.L * q.K)) - Real.log (1 / (q.α * q.L * (11 / 10 * q.K))) =
      Real.log (11 / 10) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  have h₂ := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 11 / 10 by norm_num)
  norm_num at h₂
  unfold xiCut radialXi
  linarith

theorem sinh_radialXi_le_S : Real.sinh (radialXi q.α q.L (11 / 10 * q.K)) ≤ q.S := by
  have hK := q.K_pos
  have hK₁ := q.one_le_K
  have hp : 0 < q.α * q.L := mul_pos q.alpha_pos q.L_pos
  have h₁ : radialXi q.α q.L (11 / 10 * q.K) ≤ radialXi q.α q.L 1 := by
    unfold radialXi
    refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) zero_le_two
    exact one_div_le_one_div_of_le (by rw [mul_one]; exact hp)
      (mul_le_mul_of_nonneg_left (by linarith) hp.le)
  have h₂ : 0 ≤ Real.sinh (radialXi q.α q.L 1) :=
    Real.sinh_nonneg_iff.2 (q.radialXi_pos one_pos (by linarith)).le
  exact (Real.sinh_le_sinh.2 h₁).trans (le_div_self h₂ q.eps_pos q.eps_lt_one.le)

/-- The averaged small operator on the ball vanishes near the interface and beyond. -/
theorem averagedBall_eq_zero (E : JoinedSmallOperator) {τ : ℝ} (hτ : |τ| ≤ 1 / 100) (g : Ball)
    (z : Cell) (hz : q.xiCut - 1 / 100 ≤ hyperbolicChartDist z.2 0) :
    (q.averagedBall E τ g : Cell → ℝ) z = 0 := by
  rw [averagedBall_eq]
  refine joinedLinearBallAverage_eq_zero τ (q.smallBallCut_support E _) z ?_
  linarith [q.radialXi_add_lt_xiCut]

/-- Proposition 5.8, (5.43), with averages, inside the ball: the commutators of the averaged small
operator with the words of order at most `m` in the letters, and its derivatives of order at most `m
- 1`, in the norm with the weight `1` or `ρ` over the ball `ξ ≤ ξ(x_c)`. The energy on the right
contains derivatives of order at most `m + 1` of the field. It is assumed that the cut operator
satisfies `SmallBallOperator` with the bound `η`, that `S ≥ 1` and that `g` is of period one. The
squared norms are at most `(C η) ^ 2` times the energy. The constant `C` depends only on `m`, on the
set of torus directions and on `Ω₀`. It is uniform for `|τ| ≤ 1/100`, including `τ = 0`.
-/
theorem exists_averagedBall_le (T : Type*) [Fintype T] (m : ℕ) {Ω₀ : ℝ} (hΩ₀ : 0 ≤ Ω₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : JoinedParams), 1 ≤ q.S → ∀ {t : T → ℝ × ℝ}, SmallDirections t q.Ω Ω₀ →
      ∀ {E : JoinedSmallOperator} {η : ℝ}, SmallBallOperator t q.Ω m (1 / 100)
          (radialXi q.α q.L (11 / 10 * q.K)) η (q.smallBallCut E) →
        ∀ {τ : ℝ}, |τ| ≤ 1 / 100 → ∀ (i : Option UnitSphere) {g : Ball}, g ∈ smallBallPeriodic →
          (∀ b : List (T ⊕ Fin 3), b.length ≤ m →
            smallBallSq (q.ballWeight i) q.xiCut (fun p x => ENNReal.ofReal
              (((derivationWord (smallBallLetter t q.S) b (q.averagedBall E τ g) -
                q.averagedBall E τ (derivationWord (smallBallLetter t q.S) b g) : Ball) :
                  Cell → ℝ) (p, x) ^ 2)) ≤
            ENNReal.ofReal ((C * η) ^ 2) * smallBallEnergy t q.Ω (q.ballWeight i) q.xiCut m g) ∧
          ∀ n, n + 1 ≤ m → smallBallSq (q.ballWeight i) q.xiCut
              (fun p x => smallJetSq t n (smallChart x (q.averagedBall E τ g)) (p, 0)) ≤
            ENNReal.ofReal ((C * η) ^ 2) * smallBallEnergy t q.Ω (q.ballWeight i) q.xiCut m g := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_smallBallAverage_ballAverage T m
  obtain ⟨C, hC, h⟩ := exists_smallBallAveraged_le (T := T) m hΩ₀ (C₁ * ballWeightFactor ^ 3)
  have hW := one_le_ballWeightFactor
  have hW₀ : 0 ≤ ballWeightFactor := zero_le_one.trans hW
  refine ⟨C * ballWeightFactor, by positivity,
    fun q hS {t} ht {E η} hE {τ} hτ i {g} hg => ?_⟩
  have hA := h₁ t q.Ω q.S (q.continuous_ballWeight i) (fun x => (q.ballWeight_pos i x).le) hW
    (q.ballWeight_le_mul i) (hτ.trans (by norm_num))
  exact h ht hS q.sinh_radialXi_le_S (by norm_num) (by norm_num)
    (by linarith [q.radialXi_add_lt_xiCut]) hW₀ (q.ballWeight_le_mul i) hE hA hg

end JoinedParams

end NLW
