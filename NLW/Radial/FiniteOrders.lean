module

public import NLW.Radial.CommonSeries

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.NormNum

/-! # Simultaneous radial expansion estimates through a finite derivative order -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- A single smallness threshold and a single constant control all
logarithmic derivatives up to any fixed order. -/
theorem exists_common_radial_series_finite_orders :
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
                  let f := fun k => k * radialRatio α L v (radialXi α L k) -
                    radialTaylorValue c j (L * k)
                  |f κ| ≤ C * (L * κ) ^ (j + 1) ∧
                    ∀ i ≤ m, |radialLogDeriv i f κ| ≤ C * (L * κ) ^ (j + 1) := by
  obtain ⟨c, hc₀, hc₁, hseries⟩ := exists_common_radial_series
  refine ⟨c, hc₀, hc₁, fun m j => ?_⟩
  choose D hD hest using fun i => hseries i j
  let indices := Finset.range (m + 1)
  let C := ∑ i ∈ indices, D i
  have hle (i : ℕ) (hi : i ≤ m) : D i ≤ C :=
    Finset.single_le_sum (fun r _ => hD r) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  refine ⟨C, Finset.sum_nonneg (fun i _ => hD i), ?_⟩
  intro ℓ k₀ hℓ hk₀
  have hall := (indices.eventually_all).mpr (fun i _ => hest i ℓ k₀ hℓ hk₀)
  filter_upwards [hall] with ε hε
  intro L α hα hαhalf hround hlog v hvs hv hcompare κ hκ
  have hpow : 0 ≤ (L * κ) ^ (j + 1) :=
    pow_nonneg (mul_nonneg (mul_nonneg (sq_nonneg ε) hℓ.le) (hk₀.le.trans hκ.1)) _
  have hαv (i : ℕ) (hi : i ≤ m) :=
    hε i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      α hα hαhalf hround hlog v hvs hv hcompare κ hκ
  refine ⟨(hαv 0 (Nat.zero_le m)).2.trans
    (mul_le_mul_of_nonneg_right (hle 0 (Nat.zero_le m)) hpow), ?_⟩
  intro i hi
  exact (hαv i hi).1.trans (mul_le_mul_of_nonneg_right (hle i hi) hpow)

/-- The errors from the constant and linear parts of the radial expansion have
their expected orders simultaneously under any fixed number of logarithmic
derivatives. -/
theorem exists_eventually_radial_leading_logDeriv_bounds (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧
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
              ∀ κ ∈ Icc k₀ (8 * radialCut ε), ∀ i ≤ m,
                let y := fun k => k * radialRatio α L v (radialXi α L k)
                |radialLogDeriv i (fun k => y k - 1) κ| ≤ A * (L * κ) ∧
                  |radialLogDeriv i (fun k => y k - (1 + 2 * (L * k))) κ| ≤
                    A * (L * κ) ^ 2 := by
  obtain ⟨c, hc₀, hc₁, hseries⟩ := exists_common_radial_series_finite_orders
  obtain ⟨A₀, hA₀, h₀⟩ := hseries m 0
  obtain ⟨A₁, _, h₁⟩ := hseries m 1
  refine ⟨max A₀ A₁, hA₀.trans (le_max_left _ _), ?_⟩
  intro ℓ k₀ hℓ hk₀
  filter_upwards [h₀ ℓ k₀ hℓ hk₀, h₁ ℓ k₀ hℓ hk₀] with ε hε₀ hε₁
  intro L α hα hαhalf hround hlog v hvs hv hcompare κ hκ i hi
  have hnonneg : 0 ≤ L * κ := mul_nonneg (mul_nonneg (sq_nonneg ε) hℓ.le) (hk₀.le.trans hκ.1)
  have hp₀ (t : ℝ) : radialTaylorValue c 0 t = 1 := by
    norm_num [radialTaylorValue, hc₀]
  have hp₁ (t : ℝ) : radialTaylorValue c 1 t = 1 + 2 * t := by
    norm_num [radialTaylorValue, Finset.sum_range_succ, hc₀, hc₁]
  have hb₀ := (hε₀ α hα hαhalf hround hlog v hvs hv hcompare κ hκ).2 i hi
  have hb₁ := (hε₁ α hα hαhalf hround hlog v hvs hv hcompare κ hκ).2 i hi
  simp only [hp₀, Nat.zero_add, pow_one] at hb₀
  simp only [hp₁] at hb₁
  exact ⟨hb₀.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnonneg),
    hb₁.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩

end NLW
