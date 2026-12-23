module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Scalar Riccati tail bound above the logarithmic scale (Section 8.8, Lemma 8.13) -/

public section

open Filter
open scoped Topology

namespace NLW

/-- Above the logarithmic threshold, dividing the scalar Riccati tail factor by `H`
leaves a bound of `H ^ (7 / 2 : ℝ)`. -/
theorem riccati_high_scale_tail_le {H a k : ℝ} (hH : 0 < H) (_hH_le : H ≤ 1)
    (hk : 1 ≤ k) (hscale : 9 * Real.log (1 / H) ≤ a * k) :
    (k⁻¹ * Real.exp (-a * k / 2)) / H ≤ H ^ (7 / 2 : ℝ) := by
  rw [one_div, Real.log_inv] at hscale
  have hexp : Real.exp (-a * k / 2) ≤ H ^ (9 / 2 : ℝ) := by
    rw [Real.rpow_def_of_pos hH]
    exact Real.exp_le_exp.mpr (by linarith only [hscale])
  have hpow : H ^ (9 / 2 : ℝ) = H ^ (7 / 2 : ℝ) * H := by
    rw [show (9 / 2 : ℝ) = 7 / 2 + 1 by norm_num, Real.rpow_add_one hH.ne']
  calc
    (k⁻¹ * Real.exp (-a * k / 2)) / H ≤ Real.exp (-a * k / 2) / H := by
      apply div_le_div_of_nonneg_right _ hH.le
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hk) (Real.exp_pos _).le
    _ ≤ H ^ (7 / 2 : ℝ) := (div_le_iff₀ hH).2 (hexp.trans_eq hpow)

/-- Along a scale `H` tending to zero, the scalar tail factor divided by `H` is
eventually smaller than any positive tolerance, uniformly in admissible `a` and `k`. -/
theorem eventually_riccati_high_scale_tail_abs_lt {ι : Type*} {l : Filter ι} {H : ι → ℝ}
    (hH : Tendsto H l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ a k : ℝ, 0 < H n → H n ≤ 1 → 1 ≤ k →
      9 * Real.log (1 / H n) ≤ a * k →
      |(k⁻¹ * Real.exp (-a * k / 2)) / H n| < ε := by
  have hcont : ContinuousAt (fun x : ℝ => x ^ (7 / 2 : ℝ)) 0 :=
    Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))
  have hpow : Tendsto (fun n => H n ^ (7 / 2 : ℝ)) l (𝓝 0) := by
    change Tendsto ((fun x : ℝ => x ^ (7 / 2 : ℝ)) ∘ H) l (𝓝 0)
    simpa only [Real.zero_rpow (by norm_num : (7 / 2 : ℝ) ≠ 0)] using
      hcont.tendsto.comp hH
  filter_upwards [(tendsto_order.1 hpow).2 ε hε] with n hn a k hpos hle hk hscale
  have hnonneg : 0 ≤ (k⁻¹ * Real.exp (-a * k / 2)) / H n :=
    div_nonneg (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hk)) (Real.exp_pos _).le) hpos.le
  rw [abs_of_nonneg hnonneg]
  exact (riccati_high_scale_tail_le hpos hle hk hscale).trans_lt hn

/-- Any eventually admissible choice of `a` and `k` has a normalized tail tending
to zero. Taking the filter to be `atTop` on `ℕ` gives the sequential statement. -/
theorem tendsto_riccati_high_scale_tail {ι : Type*} {l : Filter ι} {H a k : ι → ℝ}
    (hH : Tendsto H l (𝓝 0))
    (hscale : ∀ᶠ n in l, 0 < H n ∧ H n ≤ 1 ∧ 1 ≤ k n ∧
      9 * Real.log (1 / H n) ≤ a n * k n) :
    Tendsto (fun n => ((k n)⁻¹ * Real.exp (-a n * k n / 2)) / H n) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 (fun ε hε => ?_)
  filter_upwards [eventually_riccati_high_scale_tail_abs_lt hH hε, hscale] with n hn hs
  obtain ⟨hpos, hle, hk, hlog⟩ := hs
  simpa only [Real.dist_eq, sub_zero] using hn (a n) (k n) hpos hle hk hlog

end NLW
