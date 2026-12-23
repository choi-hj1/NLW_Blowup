module

public import NLW.Radial.JoinedLinearBasicErrors

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficient of the outer errors is small

Proposition 5.7, step 5 of the proof. With the logarithmic gradient `ε ^ 4 / 1000` of the weight,
the bound `ε ^ 4` of the exponentially small coefficients and a small bound `b` of `P_b`, the
coefficient `outerBudget` is at most `C (ε + r) + 5 (1 + 4 D)² θ + 1/16`, where `r` stands for `√(λ
K)`. The bound for `P_b` and the constant `C` depend on `m`, `D`, `s`, `C₁`, `M` and `f`. The term
with `θ`, the error of Lemma 5.5, has the factor `5 (1 + 4 D)²`, which depends on `D` only. So, as
in Proposition 5.3, one can choose `N` after `m` and the fixed numerical cutoff and wave constants,
before the direction-dependent operator bounds, `ℓ` and `ε`; that choice is not made in this file.
-/

public section

open Filter Set
open scoped Topology

namespace NLW.JoinedParams

private theorem K_sq_mul (q : JoinedParams) : (q.K / q.ε) ^ 2 * q.ε ^ 4 ≤ q.ε := by
  have hε := q.eps_pos
  have h₁ : q.K ^ 2 * q.ε ≤ 1 := by
    have h₂ : q.K ^ 2 * q.ε = q.ε ^ (15 / 16 : ℝ) := by
      rw [K, radialCut, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
      nth_rewrite 2 [← Real.rpow_one q.ε]
      rw [← Real.rpow_add hε]
      norm_num
    rw [h₂]
    exact Real.rpow_le_one hε.le q.eps_lt_one.le (by norm_num)
  have h₂ : (q.K / q.ε) ^ 2 * q.ε ^ 4 = q.K ^ 2 * q.ε * q.ε := by
    field_simp
  rw [h₂]
  exact mul_le_of_le_one_left hε.le h₁

/-- Proposition 5.7, step 5 of the proof: the coefficient of the errors on the outer interval. The
numbers `M` and `f` are the constants of the averages and of the flows, which depend on the velocity
of the torus only. -/
theorem exists_outerBudget_le (m : ℕ) {D s C₁ M f : ℝ} (hD : 1 ≤ D) (hs : 0 ≤ s) (hC₁ : 0 ≤ C₁)
    (hM : 1 ≤ M) (hf : 1 ≤ f) : ∃ b > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ q : JoinedParams,
      q.averageConstant = M → q.basicFlowSize = f → ∀ j ≤ m, ∀ {r θ : ℝ}, 0 ≤ r →
        q.outerBudget D s θ (q.ε ^ 4 / 1000)
          (6 * (q.ε ^ 4 / 1000) * (1 + smallShellProfile.radialDerivativeMass)) r C₁ b (q.ε ^ 4) j ≤
            C * (q.ε + r) + 5 * (1 + 4 * D) ^ 2 * θ + 1 / 16 := by
  set A := 1 + smallShellProfile.radialDerivativeMass with hA
  have hA₀ : 0 ≤ A := by linarith [smallShellProfile.radialDerivativeMass_nonneg]
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hf₀ : 0 < f := zero_lt_one.trans_le hf
  set c₁ := f * C₁ * ((4 + 3 * m) * (25 + 5 * D) * (6 * A)) with hc₁
  set c₂ := f * C₁ * (5 * D + 5 * (2 * M + m) * D + 5 + 20 * m) with hc₂
  set c₃ := D ^ 2 * s + 10 * s + 144 * D ^ 2 * ((13 + M) * f * s) +
    5 * (9 + 4 * m + 2 * M) * (f * C₁ * s) with hc₃
  have h₁ : 0 ≤ c₁ := by positivity
  have h₂ : 0 ≤ c₂ := by positivity
  have h₃ : 0 ≤ c₃ := by positivity
  refine ⟨1 / (80 * ((6 + M + D) * f * (s + 1))), by positivity, c₁ + c₂ + c₃, by positivity,
    fun q hqM hqf j hj r θ hr => ?_⟩
  have hε := q.eps_pos
  have hε₁ := q.eps_lt_one.le
  have hjm : (j : ℝ) ≤ m := Nat.cast_le.2 hj
  have hj₀ : (0 : ℝ) ≤ j := j.cast_nonneg
  have hK := q.K_sq_mul
  have hK₀ : 0 ≤ (q.K / q.ε) ^ 2 := sq_nonneg _
  have hε₄ : q.ε ^ 4 / 1000 ≤ q.ε := by
    have h := pow_le_of_le_one hε.le hε₁ (show (4 : ℕ) ≠ 0 by norm_num)
    linarith
  rw [outerBudget, hqM, hqf, radialBudget]
  have a₁ : f * C₁ * ((4 + 3 * j) * (25 + 5 * D) * (6 * (q.ε ^ 4 / 1000) * A)) ≤ c₁ * q.ε := by
    calc
      _ ≤ f * C₁ * ((4 + 3 * m) * (25 + 5 * D) * (6 * q.ε * A)) := by gcongr
      _ = _ := by rw [hc₁]; ring
  have a₂ : f * C₁ * ((5 * D + 5 * (2 * M + j) * D + 5 + 20 * j) * r) ≤ c₂ * r := by
    calc
      _ ≤ f * C₁ * ((5 * D + 5 * (2 * M + m) * D + 5 + 20 * m) * r) := by gcongr
      _ = _ := by rw [hc₂]; ring
  have a₃ : 720 * D ^ 2 * (q.K / q.ε) ^ 2 * (q.ε ^ 4 / 1000 * s) ≤ D ^ 2 * s * q.ε := by
    calc
      _ = 720 / 1000 * (D ^ 2 * s) * ((q.K / q.ε) ^ 2 * q.ε ^ 4) := by ring
      _ ≤ 720 / 1000 * (D ^ 2 * s) * q.ε := mul_le_mul_of_nonneg_left hK (by positivity)
      _ ≤ _ := by
        have h : 0 ≤ D ^ 2 * s * q.ε := by positivity
        linarith
  have a₄ : 5 * ((6 + M + D) * (f * (1 / (80 * ((6 + M + D) * f * (s + 1))))) + 2 * q.ε) * s ≤
      1 / 16 + 10 * s * q.ε := by
    have h : (6 + M + D) * (f * (1 / (80 * ((6 + M + D) * f * (s + 1))))) = 1 / (80 * (s + 1)) := by
      field_simp
    have h' : 5 * (1 / (80 * (s + 1))) * s ≤ 1 / 16 := by
      rw [show 5 * (1 / (80 * (s + 1))) * s = s / (16 * (s + 1)) by field_simp; ring,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    rw [h]
    linarith
  have a₅ : 144 * D ^ 2 * (q.K / q.ε) ^ 2 * ((13 + M) * (f * q.ε ^ 4) * s) ≤
      144 * D ^ 2 * ((13 + M) * f * s) * q.ε := by
    calc
      _ = 144 * D ^ 2 * ((13 + M) * f * s) * ((q.K / q.ε) ^ 2 * q.ε ^ 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hK (by positivity)
  have a₆ : 5 * (9 + 4 * j + 2 * M) * (f * C₁ * q.ε * s) ≤
      5 * (9 + 4 * m + 2 * M) * (f * C₁ * s) * q.ε := by
    calc
      _ ≤ 5 * (9 + 4 * m + 2 * M) * (f * C₁ * q.ε * s) := by gcongr
      _ = _ := by ring
  have a₇ : c₁ * q.ε + c₂ * r + c₃ * q.ε ≤ (c₁ + c₂ + c₃) * (q.ε + r) := by
    have e₁ := mul_nonneg h₁ hr
    have e₂ := mul_nonneg h₂ hε.le
    have e₃ := mul_nonneg h₃ hr
    linarith
  have a₈ : c₃ * q.ε = D ^ 2 * s * q.ε + 10 * s * q.ε + 144 * D ^ 2 * ((13 + M) * f * s) * q.ε +
      5 * (9 + 4 * m + 2 * M) * (f * C₁ * s) * q.ε := by
    rw [hc₃]
    ring
  linarith

/-- The scale `√(λ K)`. -/
theorem sqrt_lam_mul_K (q : JoinedParams) : √(q.lam * q.K) = q.ε ^ (1 / 128 : ℝ) := by
  have hε := q.eps_pos
  have h : q.lam * q.K = q.ε ^ (1 / 64 : ℝ) := by
    rw [lam, K, radialCut, ← Real.rpow_add hε]
    norm_num
  rw [h, Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le]
  norm_num

/-- The remaining terms tend to zero with `ε`. -/
theorem eventually_budget_terms_le (C C' : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, C * (ε + ε ^ (1 / 128 : ℝ)) + C' * ε ^ (1 / 2 : ℝ) ≤ 1 / 16 := by
  have hp {p : ℝ} (hp : 0 < p) : Tendsto (fun ε : ℝ => ε ^ p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne'] using
      (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.mono_left nhdsWithin_le_nhds
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h : Tendsto (fun ε : ℝ => C * (ε + ε ^ (1 / 128 : ℝ)) + C' * ε ^ (1 / 2 : ℝ)) (𝓝[>] 0)
      (𝓝 0) := by
    simpa using ((he.add (hp (show (0 : ℝ) < 1 / 128 by norm_num))).const_mul C).add
      ((hp (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul C')
  exact h.eventually_le_const (by norm_num)

end NLW.JoinedParams
