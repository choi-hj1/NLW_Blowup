module

public import NLW.Radial.JoinedHighOrderActualFinal
public import NLW.Radial.JoinedLinearDefsAverage
public import NLW.Radial.JoinedLinearDefsSpace

import all NLW.Radial.Asymptotic
import NLW.Radial.ScaleLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The full average of the outer interval in the weighted norms

Lemma B.1 and the weight (5.11). For all small `ε` and the rounded exponent (the conditions
`JoinedLinearOrderRange`) the radius `J / ε` of the outer representation is at least one and
dominates `exp ξ(x_c)`. Hence every weight of the joined norms varies by a factor at most three over
unit distance on the sphere of radius `J / ε`, and the tangential part of the average `Π_τ` has norm
at most three on the periodic functions, for every width `τ`. -/

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer

/-- The conditions on the parameters used in the estimate of order `m`. They hold for all small
`ε` and every odd exponent rounding the exponent parameter. -/
structure JoinedLinearOrderRange (q : JoinedParams) : Prop where
  eps_le : q.ε ≤ 1 / 4
  four_le_K : 4 ≤ q.K
  round : |1 / q.α - q.ε ^ 2 * q.ℓ * Real.exp (1 / q.ε)| ≤ 1 / 2
  log_le : |Real.log (1 / (q.α * (q.ε ^ 2 * q.ℓ))) - 1 / q.ε| ≤ q.α

theorem eventually_joinedLinearOrderRange {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ pexp : ℕ, Odd pexp → |(pexp : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((pexp : ℝ) - 1) →
        JoinedLinearOrderRange q := by
  filter_upwards [eventually_joinedActual_rounding hℓ, tendsto_radialCut_atTop.eventually_ge_atTop 4,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with ε hround hK hε
  rintro pexp hodd hp q rfl rfl hα
  obtain ⟨-, -, h₁, h₂⟩ := hround pexp hodd hp
  rw [← hα] at h₁ h₂
  exact ⟨hε.2.le, hK, h₁, h₂⟩

namespace JoinedLinearOrderRange

variable {q : JoinedParams} (h : JoinedLinearOrderRange q)

include h

theorem four_le_inv : 4 ≤ q.ε⁻¹ := by
  rw [le_inv_comm₀ (by norm_num) q.eps_pos, ← one_div]
  exact h.eps_le

theorem one_le_inv : 1 ≤ q.ε⁻¹ := (by norm_num : (1 : ℝ) ≤ 4).trans h.four_le_inv

theorem one_le_radialXi : 1 ≤ radialXi q.α q.L 1 := by
  have h₁ : 4 ≤ 1 / q.ε := by
    rw [one_div]
    exact h.four_le_inv
  have h₂ := (abs_le.mp h.log_le).1
  have h₃ := q.alpha_lt
  change 1 ≤ Real.log (1 / (q.α * (q.ε ^ 2 * q.ℓ) * 1)) / 2
  rw [mul_one]
  linarith only [h₁, h₂, h₃]

omit h in
/-- The coordinate `ξ` decreases in `κ`. -/
theorem radialXi_le {κ κ' : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ κ') : radialXi q.α q.L κ' ≤ radialXi q.α q.L κ := by
  have hp : 0 < q.α * q.L := mul_pos q.alpha_pos q.L_pos
  have hκ'' := hκ.trans_le hκ'
  unfold radialXi
  exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
    (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hκ' hp.le))) zero_le_two

/-- The radius `J / ε` dominates `exp ξ` for `κ ≥ 1`. -/
theorem exp_radialXi_le {κ : ℝ} (hκ : 1 ≤ κ) : Real.exp (radialXi q.α q.L κ) ≤ q.S := by
  have h₁ := h.one_le_radialXi
  have h₂ : Real.exp (radialXi q.α q.L 1) ≤ 4 * Real.sinh (radialXi q.α q.L 1) := by
    have h₃ : Real.exp (-radialXi q.α q.L 1) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [h₁])
    have h₄ := Real.add_one_le_exp (radialXi q.α q.L 1)
    rw [Real.sinh_eq]
    linarith only [h₁, h₃, h₄]
  refine (Real.exp_le_exp.2 (radialXi_le one_pos hκ)).trans (h₂.trans ?_)
  have hs : 0 ≤ Real.sinh (radialXi q.α q.L 1) := Real.sinh_nonneg_iff.2 (by linarith only [h₁])
  change _ ≤ Real.sinh (radialXi q.α q.L 1) / q.ε
  rw [div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_left h.four_le_inv hs

theorem sinh_radialXi_le {κ : ℝ} (hκ : 1 ≤ κ) : Real.sinh (radialXi q.α q.L κ) ≤ q.S := by
  refine le_trans ?_ (h.exp_radialXi_le hκ)
  have h₁ := (Real.exp_pos (-radialXi q.α q.L κ)).le
  have h₂ := (Real.exp_pos (radialXi q.α q.L κ)).le
  rw [Real.sinh_eq]
  linarith only [h₁, h₂]

theorem one_le_S : 1 ≤ q.S := by
  refine le_trans ?_ (h.exp_radialXi_le le_rfl)
  exact Real.one_le_exp (zero_le_one.trans h.one_le_radialXi)

end JoinedLinearOrderRange

private theorem norm_sub_le_arccos {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - y‖ ≤ Real.arccos ⟪x, y⟫_ℝ := by
  have h₀ := abs_le.1 (abs_real_inner_le_norm x y)
  rw [hx, hy, mul_one] at h₀
  have h₁ := Real.one_sub_sq_div_two_le_cos (x := Real.arccos ⟪x, y⟫_ℝ)
  rw [Real.cos_arccos h₀.1 h₀.2] at h₁
  refine abs_le_of_sq_le_sq' ?_ (Real.arccos_nonneg _) |>.2
  rw [norm_sub_sq_real, hx, hy]
  linarith only [h₁]

/-- The weights of the joined norms vary by a factor at most three over unit distance on the sphere
of radius `J / ε`. -/
theorem JoinedLinearOrderRange.weightBound {q : JoinedParams} (h : JoinedLinearOrderRange q)
    (i : Option UnitSphere) : SmallWeightBound q.S 3 (q.outerWeight i) := by
  intro z hz z' hz' harc
  cases i with
  | none =>
    change (1 : ℝ) ≤ 3 * 1
    norm_num
  | some y =>
    have hS := q.S_pos
    set H := (q.ε ^ q.N₀ * Real.exp ((1 - q.ε ^ 3) * q.xiCut)) ^ 2 with hH
    have hH₀ : 0 ≤ H := sq_nonneg _
    have hHS : H ≤ q.S ^ 2 := by
      refine pow_le_pow_left₀ (mul_nonneg (pow_nonneg q.eps_pos.le _) (Real.exp_pos _).le) ?_ 2
      have h₁ : q.ε ^ q.N₀ ≤ 1 := pow_le_one₀ q.eps_pos.le q.eps_lt_one.le
      have h₂ : Real.exp ((1 - q.ε ^ 3) * q.xiCut) ≤ q.S := by
        refine (Real.exp_le_exp.2 ?_).trans (h.exp_radialXi_le q.one_le_K)
        exact mul_le_of_le_one_left q.xiCut_pos.le (sub_le_self _ (pow_nonneg q.eps_pos.le 3))
      exact (mul_le_of_le_one_left (Real.exp_pos _).le h₁).trans h₂
    have hd : q.S ^ 2 * ‖z.2 - z'.2‖ ^ 2 ≤ 1 := by
      have h₁ : ‖z.2 - z'.2‖ ≤ Real.arccos ⟪z'.2, z.2⟫_ℝ := by
        rw [norm_sub_rev]
        exact norm_sub_le_arccos (mem_sphere_zero_iff_norm.1 hz'.2) (mem_sphere_zero_iff_norm.1 hz.2)
      rw [← mul_pow]
      refine pow_le_one₀ (mul_nonneg hS.le (norm_nonneg _)) ?_
      exact (mul_le_mul_of_nonneg_left h₁ hS.le).trans harc.le
    have hHd : H * ‖z.2 - z'.2‖ ^ 2 ≤ 1 :=
      (mul_le_mul_of_nonneg_right hHS (sq_nonneg _)).trans hd
    have htri : ‖z'.2 - y‖ ^ 2 ≤ 2 * ‖z.2 - y‖ ^ 2 + 2 * ‖z.2 - z'.2‖ ^ 2 := by
      have h₁ : ‖z'.2 - (y : Space)‖ ≤ ‖z.2 - (y : Space)‖ + ‖z.2 - z'.2‖ := by
        rw [show z'.2 - (y : Space) = (z.2 - y) - (z.2 - z'.2) by abel]
        exact norm_sub_le _ _
      refine (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans ?_
      linarith only [sq_nonneg (‖z.2 - (y : Space)‖ - ‖z.2 - z'.2‖),
        show (‖z.2 - (y : Space)‖ + ‖z.2 - z'.2‖) ^ 2 + (‖z.2 - (y : Space)‖ - ‖z.2 - z'.2‖) ^ 2 =
          2 * ‖z.2 - (y : Space)‖ ^ 2 + 2 * ‖z.2 - z'.2‖ ^ 2 by ring]
    change (1 + H * ‖z.2 - (y : Space)‖ ^ 2)⁻¹ ≤ 3 * (1 + H * ‖z'.2 - (y : Space)‖ ^ 2)⁻¹
    have h₁ : 0 < 1 + H * ‖z.2 - (y : Space)‖ ^ 2 := by positivity
    have h₂ : 0 < 1 + H * ‖z'.2 - (y : Space)‖ ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ h₂, inv_mul_le_iff₀ h₁]
    have h₃ := mul_le_mul_of_nonneg_left htri hH₀
    have h₄ : 0 ≤ H * ‖z.2 - (y : Space)‖ ^ 2 := by positivity
    linarith only [h₃, h₄, hHd]

/-- The tangential part of the average `Π_τ` has norm at most three on the periodic functions
in every weighted norm, for every width. -/
theorem JoinedLinearOrderRange.tangentialAverage {q : JoinedParams} (h : JoinedLinearOrderRange q)
    (i : Option UnitSphere) (τ : ℝ) : SmallTangentialAverage q.S (q.continuous_outerWeight i)
      (joinedLinearTangentialAverage q.S τ) 3 := by
  have hΘ : ∀ Θ Θ' y, q.outerWeight i (Θ, y) = q.outerWeight i (Θ', y) := by
    cases i <;> exact fun _ _ _ => rfl
  have h₁ := smallTangentialAverage_rotation (q.continuous_outerWeight i) (by norm_num)
    (h.weightBound i) (smallRotationFamily_joinedLinearWidth q.S_pos τ)
  have h₂ := (smallTangentialAverage_torus (S := q.S) (q.continuous_outerWeight i) hΘ 1 τ).comp h₁
    zero_le_one
  have h₃ := (smallTangentialAverage_torus (S := q.S) (q.continuous_outerWeight i) hΘ 0 τ).comp h₂
    zero_le_one
  rw [one_mul, one_mul] at h₃
  exact h₃

end NLW
