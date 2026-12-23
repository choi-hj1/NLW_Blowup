module

public import NLW.Oscillator.PoleInverse
import NLW.Oscillator.PoleVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform parameter variation of the principal pole inverse -/

public section

open Metric Set

namespace NLW

/-- On a common small right half-disk, any two pole preimages of size at most twice
the input modulus satisfy a uniform logarithmically weighted parameter estimate.
The same constant controls the preimages normalized by the input. -/
theorem exists_pole_inverse_variation_bounds :
    ∃ r C : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ 0 < C ∧
      ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) (1 / 16) → t ∈ Icc (0 : ℝ) (1 / 16) →
        ∀ {w q q' : ℂ}, 0 < w.re → ‖w‖ < r / 2 →
          ‖q‖ ≤ 2 * ‖w‖ → ‖q'‖ ≤ 2 * ‖w‖ →
          poleH s q = polePower s w → poleH t q' = polePower t w →
          ‖q - q'‖ ≤ C * |s - t| * ‖w‖ * (1 + |Real.log ‖w‖|) ∧
          ‖q / w - q' / w‖ ≤ C * |s - t| * (1 + |Real.log ‖w‖|) := by
  obtain ⟨R, _, hR, hR₄, _, hdisk⟩ := exists_poleH_disk_bounds
  obtain ⟨ρ, B, hρ, _, hB, hchart⟩ := exists_pole_chart_variation_bounds
  refine ⟨min R ρ, 2 * (16 + 2 * B), lt_min hR hρ, (min_le_left _ _).trans hR₄,
    by positivity, ?_⟩
  intro s t hs ht w q q' hw hwr hq hq' he he'
  have hwR : 2 * ‖w‖ ≤ R := by
    linarith only [hwr, min_le_left R ρ]
  have hwρ : 2 * ‖w‖ ≤ ρ := by
    linarith only [hwr, min_le_right R ρ]
  have hw₁ : ‖w‖ ≤ 1 := by linarith only [hwR, hR₄]
  have hmem {z : ℂ} (hz : ‖z‖ ≤ 2 * ‖w‖) : z ∈ closedBall (0 : ℂ) R := by
    simpa only [mem_closedBall, dist_zero_right] using hz.trans hwR
  have hlocal {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) : ‖z‖ ≤ R := by
    simpa only [mem_closedBall, dist_zero_right] using hz
  have hlower := one_sub_mul_norm_sub_le_of_norm_deriv_sub_one_le
    (δ := (1 : ℝ) / 4) (convex_closedBall (0 : ℂ) R)
    (fun z hz => (hdisk s hs z (hlocal hz)).1)
    (fun z hz => (hdisk s hs z (hlocal hz)).2.1.trans (min_le_left _ _))
    (hmem hq) (hmem hq')
  have hvariation : ‖poleH s q' - poleH t q'‖ ≤ B * |s - t| * ‖q'‖ ^ 3 := by
    simpa only [poleH, poleCorrection] using (hchart q' (hq'.trans hwρ) s hs).2.2 t ht
  have hq'₁ : ‖q'‖ ≤ 1 := (hq'.trans (hwR.trans hR₄)).trans (by norm_num)
  have hcubic : ‖q'‖ ^ 3 ≤ 2 * ‖w‖ := by
    calc
      ‖q'‖ ^ 3 = ‖q'‖ * ‖q'‖ ^ 2 := by ring
      _ ≤ ‖q'‖ * 1 := mul_le_mul_of_nonneg_left
        (by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg q') hq'₁ 2)
        (norm_nonneg q')
      _ ≤ 2 * ‖w‖ := by simpa only [mul_one] using hq'
  have hchart_le : ‖poleH s q' - poleH t q'‖ ≤
      (2 * B) * |s - t| * ‖w‖ * (1 + |Real.log ‖w‖|) := by
    calc
      _ ≤ B * |s - t| * (2 * ‖w‖) :=
        hvariation.trans (mul_le_mul_of_nonneg_left hcubic (by positivity))
      _ = (2 * B) * |s - t| * ‖w‖ := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by
        linarith only [abs_nonneg (Real.log ‖w‖)])
  have hpower_le : ‖poleH s q - poleH t q'‖ ≤
      16 * |s - t| * ‖w‖ * (1 + |Real.log ‖w‖|) := by
    rw [he, he']
    exact norm_pole_power_sub_le hs ht hw hw₁
  have hupper : ‖poleH s q - poleH s q'‖ ≤
      (16 + 2 * B) * |s - t| * ‖w‖ * (1 + |Real.log ‖w‖|) := by
    calc
      _ ≤ ‖poleH s q - poleH t q'‖ + ‖poleH t q' - poleH s q'‖ := by
        simpa only [sub_add_sub_cancel] using
          norm_add_le (poleH s q - poleH t q') (poleH t q' - poleH s q')
      _ ≤ _ := by
        rw [norm_sub_rev (poleH t q') (poleH s q')]
        convert add_le_add hpower_le hchart_le using 1
        ring
  have hbound : ‖q - q'‖ ≤
      (2 * (16 + 2 * B)) * |s - t| * ‖w‖ * (1 + |Real.log ‖w‖|) := by
    have hhalf : (1 / 2 : ℝ) * ‖q - q'‖ ≤ ‖poleH s q - poleH s q'‖ := by
      linarith only [hlower, norm_nonneg (q - q')]
    calc
      ‖q - q'‖ = 2 * ((1 / 2 : ℝ) * ‖q - q'‖) := by ring
      _ ≤ 2 * ((16 + 2 * B) * |s - t| * ‖w‖ * (1 + |Real.log ‖w‖|)) :=
        mul_le_mul_of_nonneg_left (hhalf.trans hupper) (by norm_num)
      _ = _ := by ring
  refine ⟨hbound, ?_⟩
  have hw₀ : w ≠ 0 := by
    intro h
    simp only [h, Complex.zero_re, lt_self_iff_false] at hw
  rw [← sub_div, norm_div, div_le_iff₀ (norm_pos_iff.mpr hw₀)]
  convert hbound using 1
  ring

end NLW
