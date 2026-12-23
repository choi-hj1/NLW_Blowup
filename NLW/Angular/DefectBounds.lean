module

public import NLW.Angular.Determinant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds for the projected radial frequency defect

Bounds on the temporal frequencies and oriented determinant give two-sided
bounds on the radial frequency defect of a sum triple.
-/

public section

namespace NLW

/-- Scaling both vectors by the same scalar scales their determinant by its square. -/
theorem planar_det_smul_smul (Λ : ℝ) (u v : ℝ × ℝ) :
    planarDet (Λ • u) (Λ • v) = Λ ^ 2 * planarDet u v := by
  change (Λ * u.1) * (Λ * v.2) - (Λ * u.2) * (Λ * v.1) =
    Λ ^ 2 * (u.1 * v.2 - u.2 * v.1)
  ring

/-- The projected radial frequency defect lies in `[Λ² / 512, 6 Λ²]` under the
stated bounds on the input frequencies and determinant. -/
theorem radial_frequency_defect_bounds {Λ : ℝ} {u v : ℝ × ℝ} (hΛ : 0 < Λ)
    (hu₁ : 1 ≤ projectedFrequency Λ u) (hu₈ : projectedFrequency Λ u ≤ 8)
    (hv₁ : 1 ≤ projectedFrequency Λ v) (hv₈ : projectedFrequency Λ v ≤ 8)
    (hdet₂ : 2 * Λ ^ 2 ≤ planarDet u v) (hdet₄ : planarDet u v ≤ 4 * Λ ^ 2) :
    Λ ^ 2 / 512 ≤ radialFrequency u (projectedFrequency Λ u) +
      radialFrequency v (projectedFrequency Λ v) -
      radialFrequency (u + v) (projectedFrequency Λ u + projectedFrequency Λ v) ∧
    radialFrequency u (projectedFrequency Λ u) + radialFrequency v (projectedFrequency Λ v) -
      radialFrequency (u + v) (projectedFrequency Λ u + projectedFrequency Λ v) ≤ 6 * Λ ^ 2 := by
  rw [← projected_frequency_add Λ u v]
  change Λ ^ 2 / 512 ≤ radialFrequencyDefect Λ u v ∧
    radialFrequencyDefect Λ u v ≤ 6 * Λ ^ 2
  let n := projectedFrequency Λ u
  let m := projectedFrequency Λ v
  have hn : 0 < n := lt_of_lt_of_le (by norm_num) hu₁
  have hm : 0 < m := lt_of_lt_of_le (by norm_num) hv₁
  have hsum : projectedFrequency Λ (u + v) ≠ 0 := by
    rw [projected_frequency_add]
    exact (add_pos hn hm).ne'
  rw [radial_frequency_defect_eq_det_sq Λ u v hn.ne' hm.ne' hsum, projected_frequency_add]
  change Λ ^ 2 / 512 ≤ 3 * planarDet u v ^ 2 / (4 * Λ ^ 2 * n * m * (n + m)) ∧
    3 * planarDet u v ^ 2 / (4 * Λ ^ 2 * n * m * (n + m)) ≤ 6 * Λ ^ 2
  have hdenom : 0 < 4 * Λ ^ 2 * n * m * (n + m) := by positivity
  have hsum₂ : 2 ≤ n + m := by
    calc
      2 = 1 + 1 := by norm_num
      _ ≤ n + m := add_le_add hu₁ hv₁
  have hsum₁₆ : n + m ≤ 16 := by
    calc
      n + m ≤ 8 + 8 := add_le_add hu₈ hv₈
      _ = 16 := by norm_num
  have hprod₂ : 2 ≤ n * m * (n + m) := by
    have hnm : 1 ≤ n * m := one_le_mul_of_one_le_of_one_le hu₁ hv₁
    simpa only [one_mul] using mul_le_mul hnm hsum₂ (by norm_num) (mul_nonneg hn.le hm.le)
  have hprod₁₀₂₄ : n * m * (n + m) ≤ 1024 := by
    calc
      n * m * (n + m) ≤ (8 * 8) * 16 :=
        mul_le_mul (mul_le_mul hu₈ hv₈ hm.le (by norm_num)) hsum₁₆
          (add_nonneg hn.le hm.le) (by norm_num)
      _ = 1024 := by norm_num
  have hsq₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * Λ ^ 2) hdet₂ 2
  have hsq₄ := pow_le_pow_left₀ ((by positivity : 0 ≤ 2 * Λ ^ 2).trans hdet₂) hdet₄ 2
  constructor
  · apply (le_div_iff₀ hdenom).2
    have h := mul_le_mul_of_nonneg_left hprod₁₀₂₄ (by positivity : 0 ≤ Λ ^ 4)
    nlinarith only [h, hsq₂, sq_nonneg (Λ ^ 2)]
  · apply (div_le_iff₀ hdenom).2
    have h := mul_le_mul_of_nonneg_left hprod₂ (by positivity : 0 ≤ Λ ^ 4)
    nlinarith only [h, hsq₄]

end NLW
