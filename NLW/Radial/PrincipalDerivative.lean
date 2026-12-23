module

public import NLW.Radial.FiniteOrders
public import NLW.Radial.Principal

import NLW.Radial.LogBounds
import NLW.Radial.LogCoefficient
import NLW.Radial.RatioExpansion
import NLW.Radial.ScaleBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Logarithmic derivatives of the principal radial coefficient -/

public section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NLW

/-- Each fixed logarithmic derivative of the principal coefficient with
`2 * L * κ²` subtracted is uniformly bounded by `C * L² * κ³`. -/
theorem exists_eventually_radial_principal_logDeriv_bound (m : ℕ) :
    ∃ C ≥ 0, ∀ ℓ k₀ : ℝ, 0 < ℓ → 0 < k₀ →
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
        let L := ε ^ 2 * ℓ
        ∀ α : ℝ, 0 < α → α < 1 / 2 →
          |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
          |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
          ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v →
            (∀ t : ℝ, 0 < t →
              DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
                ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
                  2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
            (∀ t : ℝ, 0 < t →
              (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
            ∀ κ ∈ Icc k₀ (8 * radialCut ε),
              |radialLogDeriv m (fun k =>
                radialP α k (radialRatio α L v (radialXi α L k)) - 2 * L * k ^ 2) κ| ≤
                C * L ^ 2 * κ ^ 3 := by
  obtain ⟨A, hA, hleading⟩ := exists_eventually_radial_leading_logDeriv_bounds m
  choose D hD hD_bound using fun i => exists_bound_radial_log_deriv_radial_coefficient i A hA
  let B : ℝ := ∑ i ∈ Finset.range (m + 1), D i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => hD i
  have hle {i : ℕ} (hi : i ≤ m) : D i ≤ B :=
    Finset.single_le_sum (fun j _ => hD j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  refine ⟨2 ^ m * B, mul_nonneg (pow_nonneg zero_le_two _) hB, ?_⟩
  intro ℓ k₀ hℓ hk₀
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  filter_upwards [hpos, hleading ℓ k₀ hℓ hk₀, eventually_radial_principal hℓ hk₀,
    eventually_rounded_radial_scale_bounds hℓ hk₀ (B := 257) (by norm_num),
    eventually_mul_lt_of_mem_Ioc_radialCut hℓ zero_lt_one] with ε hε hlead hprincipal hscale hsmall
  intro L α hα hαhalf hround hlog v hvs hv hcompare κ hκmem
  let R := fun k => radialRatio α L v (radialXi α L k)
  let y := fun k => k * R k
  let H := fun k => (1 - 1 / y k) + α * ((3 - 2 * (α * y k)) / (2 - α * y k)) - 2 * (L * k)
  have hL : 0 < L := mul_pos (pow_pos hε _) hℓ
  have hκ : 0 < κ := hk₀.trans_le hκmem.1
  have hτ : L * κ ≤ 1 := (hsmall κ ⟨hκ, hκmem.2⟩).le
  obtain ⟨_, hy₁, hy₂, hR, _⟩ := hprincipal α hα hαhalf hround hlog v hv hcompare κ hκmem
  obtain ⟨hαy, hαsmall⟩ := hscale α hα hround κ _ hκmem.1 hR hy₂
  have hαy₁ : α * y κ ≤ 1 := (mul_assoc α κ (R κ)).symm.le.trans (hαy.trans (by norm_num))
  have hατ : α ≤ (L * κ) ^ 2 := by
    rw [mul_pow]
    exact hαsmall
  have hy : ContDiffAt ℝ ∞ y κ := contDiffAt_radial_scaled_ratio hα hL hvs hκ
  have hy0 : y κ ≠ 0 := (zero_lt_one.trans hy₁).ne'
  have hd0 : 2 - α * y κ ≠ 0 :=
    (sub_pos.mpr (hαy₁.trans_lt (by norm_num))).ne'
  have hH : ContDiffAt ℝ ∞ H κ := by
    have hr : ContDiffAt ℝ ∞ (fun k => 1 / y k) κ := contDiffAt_const.div hy hy0
    have hnum : ContDiffAt ℝ ∞ (fun k => 3 - 2 * (α * y k)) κ := by fun_prop
    have hden : ContDiffAt ℝ ∞ (fun k => 2 - α * y k) κ := by fun_prop
    have hlin : ContDiffAt ℝ ∞ (fun k => 2 * (L * k)) κ := by fun_prop
    exact ((contDiffAt_const.sub hr).add (contDiffAt_const.mul (hnum.div hden hd0))).sub hlin
  have hHb (i : ℕ) (hi : i ≤ m) : |radialLogDeriv i H κ| ≤ B * (L * κ) ^ 2 := by
    have hjet (j : ℕ) (hj : j ≤ i) := hlead α hα hαhalf hround hlog v hvs hv hcompare κ hκmem j
      (hj.trans hi)
    have h := hD_bound i hκ hα hL hτ hατ hy hy₁.le hαy₁
      (fun j hj => (hjet j hj).1) (fun j hj => (hjet j hj).2)
    exact h.trans (mul_le_mul_of_nonneg_right (hle hi) (sq_nonneg _))
  have heq : (fun k => radialP α k (R k) - 2 * L * k ^ 2) =ᶠ[𝓝 κ] fun k => k * H k := by
    filter_upwards [lt_mem_nhds hκ] with k hk
    have hcancel : k * (1 / (k * R k)) = 1 / R k := by
      simp only [one_div, mul_inv_rev, mul_left_comm k (R k)⁻¹, mul_inv_cancel₀ hk.ne', mul_one]
    dsimp [H, y, radialP]
    rw [mul_assoc α k (R k), ← hcancel]
    ring
  change |radialLogDeriv m (fun k => radialP α k (R k) - 2 * L * k ^ 2) κ| ≤ _
  rw [radial_log_deriv_congr_of_eventually_eq m heq]
  have hid (i : ℕ) (_hi : i ≤ m) : |radialLogDeriv i id κ| ≤ κ := by
    simp only [radial_log_deriv_id_at, abs_of_pos hκ, le_refl]
  calc
    _ ≤ 2 ^ m * κ * (B * (L * κ) ^ 2) :=
      abs_radialLogDeriv_mul_le m hκ contDiffAt_id hH hid hHb
    _ = (2 ^ m * B) * L ^ 2 * κ ^ 3 := by ring

end NLW
