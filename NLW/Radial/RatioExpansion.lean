module

public import NLW.Radial.FiniteOrders

import NLW.Radial.LogBounds
import NLW.Radial.SmoothRatio
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

/-! # Differentiated radial expansion for the ratio -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- The radius is smooth in the scaled coordinate at every positive point. -/
theorem contDiffAt_radial_xi {α L κ : ℝ} (hα : 0 < α) (hL : 0 < L) (hκ : 0 < κ) :
    ContDiffAt ℝ ∞ (radialXi α L) κ := by
  have hscale := mul_pos hα hL
  have hlocal : radialXi α L =ᶠ[𝓝 κ] fun x => (-Real.log (α * L) - Real.log x) / 2 := by
    filter_upwards [Ioi_mem_nhds hκ] with x hx
    have hlog := Real.log_exp (-2 * radialXi α L x)
    rw [← mul_radial_kappa_eq_exp hα.ne' hL.ne', radialKappa_radialXi hα hL hx,
      Real.log_mul hscale.ne' hx.ne'] at hlog
    linarith only [hlog]
  have hlog : ContDiffAt ℝ ∞ Real.log κ := contDiffAt_id.log hκ.ne'
  exact ((contDiffAt_const.sub hlog).div_const 2).congr_of_eventuallyEq hlocal

/-- The scaled product `κ * R` is a smooth function of positive `κ`. -/
theorem contDiffAt_radial_scaled_ratio {α L κ : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hv : ContDiff ℝ ∞ v) (hκ : 0 < κ) :
    ContDiffAt ℝ ∞ (fun k => k * radialRatio α L v (radialXi α L k)) κ := by
  have hcomp := (contDiff_radial_kappa_mul_ratio hα hL hv).contDiffAt.comp κ
    (contDiffAt_radial_xi hα hL hκ)
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hκ] with k hk
  change k * radialRatio α L v (radialXi α L k) =
    radialKappa α L (radialXi α L k) * radialRatio α L v (radialXi α L k)
  rw [radialKappa_radialXi hα hL hk]

private theorem abs_radialLogDeriv_reciprocal_mul_le (m : ℕ) {f : ℝ → ℝ} {κ A : ℝ}
    (hκ : 0 < κ) (hf : ContDiffAt ℝ ∞ f κ)
    (hA : ∀ i ≤ m, |radialLogDeriv i f κ| ≤ A) :
    |radialLogDeriv m (fun k => (1 / k) * f k) κ| ≤ 2 ^ m * A / κ := by
  have hrec : ContDiffAt ℝ ∞ (fun k : ℝ => 1 / k) κ :=
    contDiffAt_const.div contDiffAt_id hκ.ne'
  have hbound (i : ℕ) (_hi : i ≤ m) : |radialLogDeriv i (fun k => 1 / k) κ| ≤ 1 / κ := by
    rw [radial_log_deriv_one_div_at i hκ.ne', abs_div, abs_neg_one_pow, abs_of_pos hκ]
  calc
    _ ≤ 2 ^ m * (1 / κ) * A := abs_radialLogDeriv_mul_le m hκ hrec hf hbound hA
    _ = _ := by rw [mul_right_comm, mul_one_div]

/-- The same radial Taylor coefficients approximate the ratio itself, with
the inverse coordinate factor in each logarithmic derivative error. -/
theorem exists_common_radial_ratio_series :
    ∃ c : ℕ → ℝ, c 0 = 1 ∧ c 1 = 2 ∧
      ∀ m j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ ℓ k₀ : ℝ, 0 < ℓ → 0 < k₀ →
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
                  let f := fun k => radialRatio α L v (radialXi α L k) -
                    (1 / k) * radialTaylorValue c j (L * k)
                  |radialLogDeriv m f κ| ≤ C * (L * κ) ^ (j + 1) / κ := by
  obtain ⟨c, hc₀, hc₁, hseries⟩ := exists_common_radial_series_finite_orders
  refine ⟨c, hc₀, hc₁, fun m j => ?_⟩
  obtain ⟨A, hA, hest⟩ := hseries m j
  refine ⟨2 ^ m * A, mul_nonneg (pow_nonneg zero_le_two _) hA, ?_⟩
  intro ℓ k₀ hℓ hk₀
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  filter_upwards [hpos, hest ℓ k₀ hℓ hk₀] with ε hε hεEst
  intro L α hα hαhalf hround hlog v hvs hv hcompare κ hκmem
  let g := fun k => k * radialRatio α L v (radialXi α L k) - radialTaylorValue c j (L * k)
  let f := fun k => radialRatio α L v (radialXi α L k) - (1 / k) * radialTaylorValue c j (L * k)
  have hL : 0 < L := mul_pos (pow_pos hε _) hℓ
  have hκ : 0 < κ := hk₀.trans_le hκmem.1
  have hpoly : ContDiff ℝ ∞ (fun k : ℝ => radialTaylorValue c j (L * k)) := by
    unfold radialTaylorValue
    exact ContDiff.sum fun i _ => contDiff_const.mul ((contDiff_const.mul contDiff_id).pow i)
  have hg : ContDiffAt ℝ ∞ g κ :=
    (contDiffAt_radial_scaled_ratio hα hL hvs hκ).sub hpoly.contDiffAt
  have hf : f =ᶠ[𝓝 κ] fun k => (1 / k) * g k := by
    filter_upwards [Ioi_mem_nhds hκ] with k hk
    have hk' : 0 < k := hk
    dsimp only [f, g]
    rw [mul_sub, ← mul_assoc, one_div_mul_cancel hk'.ne', one_mul]
  change |radialLogDeriv m f κ| ≤ (2 ^ m * A) * (L * κ) ^ (j + 1) / κ
  rw [radial_log_deriv_congr_of_eventually_eq m hf, mul_assoc]
  exact abs_radialLogDeriv_reciprocal_mul_le m hκ hg
    (hεEst α hα hαhalf hround hlog v hvs hv hcompare κ hκmem).2

end NLW
