module

public import NLW.Radial.CutScale
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The lowest null height of the seed problem

Section 6.1 and Section 6.3. The source of the seed problem is the one of the outer prescription
only above the cutoff of Corollary 4.4 in the last layer, that is for `κ ≥ 1 + ε² (M₁ log (1/ε) + C₀
+ 1)`. This number is the height `low` of the seed problem. The comparison of Section 6.3 needs a
number `a` with `low < 1 + ε² (c₀ - a - 10 M - 9)`, so `a` cannot be a constant. The number `a =
-M₁' log (1/ε)` is possible for every `M₁' > M₁`.

* `seedFixedPointLow`: the definition of `low`;
* `eventually_seedFixedPointLow`: its position with respect to `1` and `K`, for small `ε`;
* `eventually_seedFixedPointLow_placement`: the inequalities for `a`, for small `ε`.
-/

public section

open Filter Set
open scoped Topology

namespace NLW

/-- The height `1 + ε² (M₁ log (1/ε) + C₀ + 1)` above the interior taper with the constants `M₁` and
`C₀`. -/
@[expose] noncomputable def seedFixedPointLow (M₁ C₀ ε : ℝ) : ℝ :=
  1 + ε ^ 2 * (M₁ * Real.log ε⁻¹ + C₀ + 1)

private theorem tendsto_sq_mul_log (M₁ C₀ : ℝ) :
    Tendsto (fun ε : ℝ => ε ^ 2 * (M₁ * Real.log ε⁻¹ + C₀)) (𝓝[>] 0) (𝓝 0) := by
  have h₁ : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
    have h := Real.continuous_mul_log.tendsto 0
    simp only [zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h₃ : Tendsto (fun ε : ℝ => -(M₁ * (ε * (ε * Real.log ε))) + ε * ε * C₀) (𝓝[>] 0) (𝓝 0) := by
    have h := ((h₁.mul h₂).const_mul M₁).neg.add ((h₁.mul h₁).mul_const C₀)
    simpa only [mul_zero, neg_zero, zero_mul, add_zero] using h
  refine h₃.congr fun ε => ?_
  rw [Real.log_inv]
  ring

/-- Let `M₁, C₀ ≥ 0`. For small `ε` the height `low = seedFixedPointLow M₁ C₀ ε` satisfies
`1 < low < 2` and `low < K / 2` with `K = radialCut ε`. In particular `9 / 10 ≤ low` and
`1 - ε ^ (1/8) / 2 ≤ low`. -/
theorem eventually_seedFixedPointLow {M₁ C₀ : ℝ} (hM₁ : 0 ≤ M₁) (hC₀ : 0 ≤ C₀) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    1 < seedFixedPointLow M₁ C₀ ε ∧ seedFixedPointLow M₁ C₀ ε < 2 ∧ 9 / 10 ≤ seedFixedPointLow M₁ C₀ ε ∧
      1 - ε ^ (1 / 8 : ℝ) / 2 ≤ seedFixedPointLow M₁ C₀ ε ∧ seedFixedPointLow M₁ C₀ ε < radialCut ε / 2 := by
  filter_upwards [(tendsto_sq_mul_log M₁ (C₀ + 1)).eventually_lt_const one_pos,
    tendsto_radialCut_atTop.eventually_ge_atTop 4, Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with ε h₁ h₂ hε
  have h₃ : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε.1).2 hε.2.le)
  have h₄ : 0 < ε ^ 2 * (M₁ * Real.log ε⁻¹ + C₀ + 1) := by
    have := mul_nonneg hM₁ h₃
    have := hε.1
    positivity
  have h₅ : 0 ≤ ε ^ (1 / 8 : ℝ) := Real.rpow_nonneg hε.1.le _
  rw [← add_assoc] at h₁
  unfold seedFixedPointLow
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [h₁, h₂, h₄, h₅]

/-- Let `M₁ < M₁'`, and let `C₀`, `M`, `R₀`, `cmin` and `σ > 0` be fixed before `ε`. For small `ε`
the number `a = -M₁' log (1/ε)` satisfies `a + 8 M + 8 ≤ R₀`, `-σ ≤ ε² a - ε²`, `a ≤ 0`, and
`low < 1 + ε² (c₀ - a - 10 M - 9)` for `low = seedFixedPointLow M₁ C₀ ε` and all `c₀ ≥ cmin`. It is
assumed that `0 ≤ M₁`. The constant `M₁'` is a constant of the comparison and `M₁` one of the
source, so the comparison constant must be the larger one. -/
theorem eventually_seedFixedPointLow_placement {M₁ M₁' : ℝ} (hM₁ : 0 ≤ M₁) (h : M₁ < M₁') (C₀ M R₀ cmin : ℝ)
    {σ : ℝ} (hσ : 0 < σ) : ∀ᶠ ε : ℝ in 𝓝[>] 0, -(M₁' * Real.log (1 / ε)) ≤ 0 ∧
      -(M₁' * Real.log (1 / ε)) + 8 * M + 8 ≤ R₀ ∧ -σ ≤ ε ^ 2 * -(M₁' * Real.log (1 / ε)) - ε ^ 2 ∧
      ∀ c₀ ≥ cmin, seedFixedPointLow M₁ C₀ ε <
        1 + ε ^ 2 * (c₀ - -(M₁' * Real.log (1 / ε)) - 10 * M - 9) := by
  have hM₁' : 0 < M₁' := hM₁.trans_lt h
  have hlog : Tendsto (fun ε : ℝ => Real.log ε⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin, hlog.eventually_ge_atTop 0,
    hlog.eventually_ge_atTop ((8 * M + 8 - R₀) / M₁'),
    hlog.eventually_gt_atTop ((C₀ + 1 - cmin + 10 * M + 9) / (M₁' - M₁)),
    (tendsto_sq_mul_log M₁' 1).eventually_le_const hσ] with ε hε h₀ h₁ h₂ h₃
  have hε₂ : 0 < ε ^ 2 := pow_pos hε 2
  rw [div_le_iff₀ hM₁'] at h₁
  rw [div_lt_iff₀ (sub_pos.2 h)] at h₂
  rw [one_div]
  refine ⟨neg_nonpos.2 (mul_nonneg hM₁'.le h₀), by linarith only [h₁], by linarith only [h₃], fun c₀ hc₀ => ?_⟩
  unfold seedFixedPointLow
  have h₄ : M₁ * Real.log ε⁻¹ + C₀ + 1 < c₀ - -(M₁' * Real.log ε⁻¹) - 10 * M - 9 := by linarith only [h₂, hc₀]
  linarith only [mul_lt_mul_of_pos_left h₄ hε₂]

end NLW
