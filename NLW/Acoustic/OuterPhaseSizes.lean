module

public import NLW.Acoustic.OuterPhaseBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The sizes of the inward and of the outgoing waves

Theorem 2 (Section 6.4). The velocity waves `qᵢ` have the sizes (3.28) and (4.6), which are assumed
here as hypotheses. The primitive is obtained by division by twice the radial frequency. On the
inward side this is `λᵢ(1) ≍ Λ²`. On the outgoing side it is `λᵢ(κ) = 2 λᵢ(1) / (1 + ςᵢ)` with `ςᵢ =
√(1 + 4 |vᵢ|² (1 - κ)) ≲ Λ`, and the wave has the factor `ςᵢ^(-1/2)`, so that the primitive loses at
most `√Λ`. The constants are numerical if those of the hypotheses are.
-/

public section

noncomputable section

open Set
open scoped Topology

namespace NLW

variable {ι : Type*} {c Λ M δ : ℝ} {s : Finset ι} {w : ι → OuterPhaseWave}

private theorem pow_four_eq {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    Λ ^ 4 = Λ ^ (7 / 2 : ℝ) * Λ ^ (1 / 2 : ℝ) ∧ 1 ≤ Λ ^ (1 / 2 : ℝ) := by
  have hΛ₀ : 0 < Λ := one_pos.trans_le hΛ
  refine ⟨?_, Real.one_le_rpow hΛ (by norm_num)⟩
  rw [← Real.rpow_add hΛ₀, ← Real.rpow_natCast]
  norm_num

/-- The sizes of the inward waves. The velocity `q` and its derivative in the phase are at most `c δ
/ (Λ² M)`, as in (3.28) with `δ = exp (-c' Λ² (κ - 1))`. The radial frequency is `-σ` with `Λ² / c ≤
σ ≤ c Λ²`, and the entries of the primitive are `-q / (2 σ)`. -/
theorem outerPhaseWaveSize_inward {σ q q' : ι → ℝ} (hc : 1 ≤ c) (hΛ : 1 ≤ Λ) (hM : 0 < M) (hδ : 0 ≤ δ)
    (hcard : (s.card : ℝ) ≤ 4 * M) (hn : ∀ i ∈ s, |(w i).slope| ≤ c)
    (hk : ∀ i ∈ s, ‖(w i).space‖ ≤ c * Λ)
    (hσ : ∀ i ∈ s, Λ ^ 2 / c ≤ σ i ∧ σ i ≤ c * Λ ^ 2) (hr : ∀ i ∈ s, (w i).radial = -σ i)
    (hq : ∀ i ∈ s, max |q i| |q' i| ≤ c * δ / (Λ ^ 2 * M))
    (h₁ : ∀ i ∈ s, (w i).first = -(q i / (2 * σ i))) (h₂ : ∀ i ∈ s, (w i).second = -(q' i / (2 * σ i))) :
    OuterPhaseWaveSize (c ^ 2) Λ M δ s w := by
  have hc₀ : 0 < c := one_pos.trans_le hc
  have hΛ₀ : 0 < Λ := one_pos.trans_le hΛ
  have hcc : c ≤ c ^ 2 := by
    rw [pow_two]
    exact le_mul_of_one_le_left hc₀.le hc
  obtain ⟨e₄, e₁⟩ := pow_four_eq hΛ
  have hp : 0 < Λ ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos hΛ₀ _
  have hσ₀ (i : ι) (hi : i ∈ s) : 0 < σ i := (by positivity : 0 < Λ ^ 2 / c).trans_le (hσ i hi).1
  have hmax (i : ι) (hi : i ∈ s) : max |(w i).first| |(w i).second| = max |q i| |q' i| / (2 * σ i) := by
    have h2 : 0 < 2 * σ i := mul_pos two_pos (hσ₀ i hi)
    rw [h₁ i hi, h₂ i hi, abs_neg, abs_neg, abs_div, abs_div, abs_of_pos h2,
      max_div_div_right h2.le]
  refine ⟨hcard, fun i hi ↦ (hn i hi).trans hcc, fun i hi ↦ ?_, fun i hi ↦ (hk i hi).trans (by gcongr),
    fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hr i hi, abs_neg, abs_of_pos (hσ₀ i hi)]
    exact (hσ i hi).2.trans (by gcongr)
  · rw [hmax i hi, div_le_iff₀ (mul_pos two_pos (hσ₀ i hi))]
    calc max |q i| |q' i| ≤ c * δ / (Λ ^ 2 * M) := hq i hi
      _ = c ^ 2 * δ / (Λ ^ 4 * M) * (Λ ^ 2 / c) := by field_simp
      _ ≤ c ^ 2 * δ / (Λ ^ (7 / 2 : ℝ) * M) * (2 * σ i) := by
        have h₃ : Λ ^ 2 / c ≤ 2 * σ i := by linarith only [(hσ i hi).1, hσ₀ i hi]
        have h₄ : Λ ^ (7 / 2 : ℝ) ≤ Λ ^ 4 := by
          rw [e₄]
          exact le_mul_of_one_le_right hp.le e₁
        gcongr
  · rw [hmax i hi, hr i hi, abs_neg, abs_of_pos (hσ₀ i hi)]
    have h₃ : σ i * (max |q i| |q' i| / (2 * σ i)) = max |q i| |q' i| / 2 := by
      have := (hσ₀ i hi).ne'
      field_simp
    rw [h₃]
    have h₄ : 0 ≤ c * δ / (Λ ^ 2 * M) := by positivity
    calc _ ≤ c * δ / (Λ ^ 2 * M) := by linarith only [hq i hi, h₄]
      _ ≤ _ := by gcongr

/-- The sizes of the outgoing waves. The velocity `q` and its derivative in the phase are at most
`c δ z^(-1/2) / (Λ² M)` with `1 ≤ z ≤ c Λ`, and the radial frequency is `-2 σ / (1 + z)` with
`Λ² / c ≤ σ ≤ c Λ²`. The entries of the primitive are `-q (1 + z) / (4 σ)`. -/
theorem outerPhaseWaveSize_outgoing {σ z q q' : ι → ℝ} (hc : 1 ≤ c) (hΛ : 1 ≤ Λ) (hM : 0 < M)
    (hδ : 0 ≤ δ) (hcard : (s.card : ℝ) ≤ 4 * M) (hn : ∀ i ∈ s, |(w i).slope| ≤ c)
    (hk : ∀ i ∈ s, ‖(w i).space‖ ≤ c * Λ)
    (hσ : ∀ i ∈ s, Λ ^ 2 / c ≤ σ i ∧ σ i ≤ c * Λ ^ 2) (hz : ∀ i ∈ s, 1 ≤ z i ∧ z i ≤ c * Λ)
    (hr : ∀ i ∈ s, (w i).radial = -(2 * σ i / (1 + z i)))
    (hq : ∀ i ∈ s, max |q i| |q' i| * z i ^ (1 / 2 : ℝ) ≤ c * δ / (Λ ^ 2 * M))
    (h₁ : ∀ i ∈ s, (w i).first = -(q i * (1 + z i) / (4 * σ i)))
    (h₂ : ∀ i ∈ s, (w i).second = -(q' i * (1 + z i) / (4 * σ i))) :
    OuterPhaseWaveSize (c ^ 3) Λ M δ s w := by
  have hc₀ : 0 < c := one_pos.trans_le hc
  have hΛ₀ : 0 < Λ := one_pos.trans_le hΛ
  have hcc : c ≤ c ^ 3 := by simpa using pow_le_pow_right₀ hc (show 1 ≤ 3 by norm_num)
  obtain ⟨e₄, e₁⟩ := pow_four_eq hΛ
  have hp : 0 < Λ ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos hΛ₀ _
  have hp' : 0 < Λ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hΛ₀ _
  have hσ₀ (i : ι) (hi : i ∈ s) : 0 < σ i := (by positivity : 0 < Λ ^ 2 / c).trans_le (hσ i hi).1
  have hz₀ (i : ι) (hi : i ∈ s) : 0 < 1 + z i := by linarith only [(hz i hi).1]
  set Q := fun i ↦ max |q i| |q' i|
  have hQ₀ (i : ι) : 0 ≤ Q i := (abs_nonneg _).trans (le_max_left _ _)
  have hmax (i : ι) (hi : i ∈ s) : max |(w i).first| |(w i).second| = Q i * ((1 + z i) / (4 * σ i)) := by
    have h2 : 0 ≤ (1 + z i) / (4 * σ i) := div_nonneg (hz₀ i hi).le (by linarith only [hσ₀ i hi])
    rw [h₁ i hi, h₂ i hi, abs_neg, abs_neg, mul_div_assoc, mul_div_assoc, abs_mul, abs_mul,
      abs_of_nonneg h2, ← max_mul_of_nonneg _ _ h2]
  refine ⟨hcard, fun i hi ↦ (hn i hi).trans hcc, fun i hi ↦ ?_, fun i hi ↦ (hk i hi).trans (by gcongr),
    fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hr i hi, abs_neg, abs_of_pos (div_pos (by linarith only [hσ₀ i hi]) (hz₀ i hi)),
      div_le_iff₀ (hz₀ i hi)]
    have h₃ : 2 * σ i ≤ c * Λ ^ 2 * (1 + z i) := by
      have h₄ := mul_le_mul_of_nonneg_left (show 2 ≤ 1 + z i by linarith only [(hz i hi).1])
        (show 0 ≤ c * Λ ^ 2 by positivity)
      linarith only [h₄, (hσ i hi).2]
    exact h₃.trans (by
      have := (hz₀ i hi).le
      gcongr)
  · -- The factor `1 + z ≤ 2 z` against `z^(-1/2)` costs `√z ≤ c √Λ`.
    have hz₁ : 0 < z i := one_pos.trans_le (hz i hi).1
    set y := z i ^ (1 / 2 : ℝ) with hy
    have hy₀ : 0 < y := Real.rpow_pos_of_pos hz₁ _
    have hyy : y * y = z i := by
      rw [hy, ← Real.rpow_add hz₁]
      norm_num
    have hyΛ : y ≤ c * Λ ^ (1 / 2 : ℝ) := by
      calc y ≤ (c * Λ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hz₁.le (hz i hi).2 (by norm_num)
        _ = c ^ (1 / 2 : ℝ) * Λ ^ (1 / 2 : ℝ) := Real.mul_rpow hc₀.le hΛ₀.le
        _ ≤ _ := by
          have h₃ : c ^ (1 / 2 : ℝ) ≤ c := by
            simpa using Real.rpow_le_rpow_of_exponent_le hc (show (1 / 2 : ℝ) ≤ 1 by norm_num)
          gcongr
    have hσi : 1 / σ i ≤ c / Λ ^ 2 := by
      rw [one_div]
      exact (inv_anti₀ (by positivity) (hσ i hi).1).trans_eq (inv_div _ _)
    rw [hmax i hi]
    have h₃ : Q i * (1 + z i) ≤ 2 * (c * δ / (Λ ^ 2 * M)) * y := by
      calc Q i * (1 + z i) ≤ Q i * (2 * (y * y)) := by
            refine mul_le_mul_of_nonneg_left ?_ (hQ₀ i)
            rw [hyy]
            linarith only [(hz i hi).1]
        _ = 2 * (Q i * y) * y := by ring
        _ ≤ _ := by
          have := hq i hi
          gcongr
    calc Q i * ((1 + z i) / (4 * σ i)) = 1 / 4 * (Q i * (1 + z i)) * (1 / σ i) := by ring
      _ ≤ 1 / 4 * (2 * (c * δ / (Λ ^ 2 * M)) * (c * Λ ^ (1 / 2 : ℝ))) * (c / Λ ^ 2) := by
        have h₅ : 0 ≤ 1 / σ i := (one_div_pos.mpr (hσ₀ i hi)).le
        have h₆ : Q i * (1 + z i) ≤ 2 * (c * δ / (Λ ^ 2 * M)) * (c * Λ ^ (1 / 2 : ℝ)) :=
          h₃.trans (mul_le_mul_of_nonneg_left hyΛ (by positivity))
        exact mul_le_mul (mul_le_mul_of_nonneg_left h₆ (by norm_num)) hσi h₅ (by positivity)
      _ = 1 / 2 * (c ^ 3 * δ / (Λ ^ (7 / 2 : ℝ) * M)) * (Λ ^ (7 / 2 : ℝ) * Λ ^ (1 / 2 : ℝ) / Λ ^ 4) := by
        field_simp
        ring
      _ = 1 / 2 * (c ^ 3 * δ / (Λ ^ (7 / 2 : ℝ) * M)) := by
        rw [← e₄, div_self (by positivity), mul_one]
      _ ≤ _ := by
        have h₇ : 0 ≤ c ^ 3 * δ / (Λ ^ (7 / 2 : ℝ) * M) := by positivity
        linarith only [h₇]
  · rw [hmax i hi, hr i hi, abs_neg, abs_of_pos (div_pos (by linarith only [hσ₀ i hi]) (hz₀ i hi))]
    have h₃ : 2 * σ i / (1 + z i) * (Q i * ((1 + z i) / (4 * σ i))) = Q i / 2 := by
      have := (hσ₀ i hi).ne'
      have := (hz₀ i hi).ne'
      field_simp
      ring
    rw [h₃]
    have h₄ : 0 ≤ c * δ / (Λ ^ 2 * M) := by positivity
    have h₅ : Q i ≤ c * δ / (Λ ^ 2 * M) :=
      (le_mul_of_one_le_right (hQ₀ i) (Real.one_le_rpow (hz i hi).1 (by norm_num))).trans (hq i hi)
    calc _ ≤ c * δ / (Λ ^ 2 * M) := by linarith only [h₅, h₄]
      _ ≤ _ := by gcongr

/-- The exponential factor of (3.28) for `κ ≥ 2` is as small as `OuterPhaseFar` asks, for `Λ` large
depending on the constants only. -/
theorem exists_outerPhase_damping_small {c' : ℝ} (hc : 1 ≤ c) (hc' : 0 < c') : ∃ Λ₀ ≥ (1 : ℝ),
    ∀ Λ ≥ Λ₀, ∀ κ ≥ (2 : ℝ),
      Real.exp (-(c' * Λ ^ 2 * (κ - 1))) ≤ 1 / (64 * c ^ 2 * Λ * κ ^ 2) := by
  have hc₀ : 0 < c := one_pos.trans_le hc
  refine ⟨max 1 (512 * c ^ 2 / c' ^ 2), le_max_left _ _, fun Λ hΛ κ hκ ↦ ?_⟩
  have hΛ₁ : 1 ≤ Λ := (le_max_left _ _).trans hΛ
  have hΛ₂ : 512 * c ^ 2 / c' ^ 2 ≤ Λ := (le_max_right _ _).trans hΛ
  have hΛ₀ : 0 < Λ := one_pos.trans_le hΛ₁
  have hκ₀ : 0 < κ := two_pos.trans_le hκ
  -- With `x = c' Λ² κ / 2` the exponential is at most `2 / x²`.
  set x := c' * Λ ^ 2 * κ / 2 with hx
  have hx₀ : 0 < x := by positivity
  have h₁ : x ≤ c' * Λ ^ 2 * (κ - 1) := by
    have : 0 ≤ c' * Λ ^ 2 * (κ / 2 - 1) := mul_nonneg (by positivity) (by linarith only [hκ])
    rw [hx]
    linarith only [this]
  have h₂ : x ^ 2 / 2 ≤ Real.exp x := by
    have := Real.quadratic_le_exp_of_nonneg hx₀.le
    linarith only [this, hx₀]
  calc Real.exp (-(c' * Λ ^ 2 * (κ - 1))) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (neg_le_neg h₁)
    _ = 1 / Real.exp x := by rw [Real.exp_neg, one_div]
    _ ≤ 1 / (x ^ 2 / 2) := one_div_le_one_div_of_le (by positivity) h₂
    _ = 8 / (c' ^ 2 * Λ ^ 4 * κ ^ 2) := by
      rw [hx]
      field_simp
      ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have h₃ : 512 * c ^ 2 ≤ Λ * c' ^ 2 := (div_le_iff₀ (by positivity)).mp hΛ₂
      calc 8 * (64 * c ^ 2 * Λ * κ ^ 2) = 512 * c ^ 2 * (Λ * κ ^ 2) := by ring
        _ ≤ Λ * c' ^ 2 * (Λ * κ ^ 2) := by gcongr
        _ = c' ^ 2 * Λ ^ 2 * κ ^ 2 := by ring
        _ ≤ c' ^ 2 * Λ ^ 4 * κ ^ 2 := by
          have h₄ : Λ ^ 2 ≤ Λ ^ 4 := pow_le_pow_right₀ hΛ₁ (by norm_num)
          gcongr

end NLW
