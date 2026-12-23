module

public import NLW.Acoustic.VanishCloseRayGeomOuterField
public import NLW.Acoustic.VanishCloseRayGeomCoreSeed

import NLW.Acoustic.VanishCloseRayGeomBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The smallness conditions for the end at zero magnitude

Section 7.7: all the errors `o(1)` tend to zero with `ε`, for fixed angular parameters. The
constants of the outer region are bounded by a power of the interface `K = ε^(-1/32)`, and the
errors contain a factor `ε` or `α`. The square root of the time average `O(ε)` is multiplied by the
eighth power of `K`, which is still small.

* `eventually_rayGeom_weight_budget`: the outer errors.
* `eventually_rayGeom_core_budget`: the loss in the core.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

private theorem eventually_mul_le (D : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, D * ε ≤ b := by
  have h₀ : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h : Tendsto (fun ε : ℝ ↦ D * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using h₀.const_mul D
  exact (h.eventually (gt_mem_nhds hb)).mono fun _ h ↦ h.le

/-- The scale `z = K⁸ √ε` of all outer errors: it tends to zero, and it bounds the products of small
powers of `K` with `ε`. -/
private theorem scale_bounds {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let K := radialCut ε
    let z := K ^ 8 * √ε
    1 ≤ K ∧ 0 ≤ z ∧ z ^ 4 ≤ ε ∧ (∀ m ≤ 24, K ^ m * ε ≤ z) ∧ ∀ m ≤ 32, K ^ m * ε ≤ 1 := by
  intro K z
  have hK : 1 ≤ K := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
  have hK₀ : 0 < K := one_pos.trans_le hK
  have hs : 0 < √ε := Real.sqrt_pos.mpr hε
  have hs₂ : √ε * √ε = ε := Real.mul_self_sqrt hε.le
  have h₃₂ (m : ℕ) (hm : m ≤ 32) : K ^ m * ε ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (radialCut_pow_le_inv hε hε₁ hm) hε.le
    rwa [inv_mul_cancel₀ hε.ne'] at h
  have h₁₆ : K ^ 16 * √ε ≤ 1 := by
    refine (sq_le_one_iff₀ (by positivity)).mp ?_
    calc (K ^ 16 * √ε) ^ 2 = K ^ 32 * (√ε * √ε) := by ring
      _ ≤ 1 := by rw [hs₂]; exact h₃₂ 32 le_rfl
  refine ⟨hK, by positivity, ?_, fun m hm ↦ ?_, h₃₂⟩
  · calc (K ^ 8 * √ε) ^ 4 = K ^ 32 * (√ε * √ε) * (√ε * √ε) := by ring
      _ = K ^ 32 * ε * ε := by rw [hs₂]
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (h₃₂ 32 le_rfl) hε.le
      _ = ε := one_mul ε
  · calc K ^ m * ε ≤ K ^ 24 * ε := by gcongr
      _ = K ^ 24 * (√ε * √ε) := by rw [hs₂]
      _ = K ^ 8 * √ε * (K ^ 16 * √ε) := by ring
      _ ≤ K ^ 8 * √ε * 1 := by gcongr
      _ = z := mul_one _

/-- **The outer errors are small** for small `ε`, uniformly for `α ≤ ε ^ 22`: the conditions of
`RayGeomPhaseData.outer_field` and the outer part of the budget of `ResolvedRayWeightedGeometry`. -/
theorem eventually_rayGeom_weight_budget {C C₀ C₁ b : ℝ} (hC : 1 ≤ C) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hb : 0 < b) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α ≤ ε ^ 22 →
      let K := radialCut ε
      let e₀ := raySmallMotionError α (5 * C * K) (rayOuterConst C K) C (C * ε)
      16 * (α * rayOuterConst C K ^ 3) ≤ 1 ∧ C * ε ≤ 1 ∧
        2 * rayGeomWeightConst C K C₁ * (4 * (2 * (C₁ * ε) + e₀) + √(4 * (2 * (C₁ * ε) + e₀))) +
          (rayGeomRateLoss α ε C K + rayGeomPrimitiveLoss α ε C K C₁ C₀) ≤ b := by
  have hC' : 0 < C := one_pos.trans_le hC
  -- the constants
  let Q := 5 * C
  let B₁ := 1300 * Q ^ 8
  let A₁ := (1 + C₁) * (100 * C ^ 2 * B₁)
  let E₁ := 115 * (C * B₁ * Q * C) ^ 2 + 39 * Q ^ 7
  let F₁ := 4 * (2 * C₁ + E₁)
  let D := 2 * A₁ * (F₁ + √F₁) + (7 * B₁ ^ 2 + 20 * Q ^ 4 * C + 640 * Q ^ 9) +
    C₁ * (E₁ + 2 * Q * (1 + C₀) * C)
  have hD : 0 ≤ D := by positivity
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one),
    eventually_mul_le (16 * B₁ ^ 3) one_pos, eventually_mul_le C one_pos,
    eventually_mul_le (D ^ 4) (pow_pos hb 4)] with ε hε hε₁ h₁ h₂ h₃ α hα hαε
  have hε₀ : (0 : ℝ) < ε := hε
  obtain ⟨hK, hz₀, hz₄, hzm, hm₁⟩ := scale_bounds hε₀ hε₁.le
  intro K e₀
  set z := K ^ 8 * √ε
  have hK₀ : 0 < K := one_pos.trans_le hK
  have hαε₂ : α ≤ ε * ε := by
    refine hαε.trans ?_
    calc ε ^ 22 ≤ ε ^ 2 := pow_le_pow_of_le_one hε₀.le hε₁.le (by norm_num)
      _ = ε * ε := pow_two ε
  have hαm (m : ℕ) (hm : m ≤ 32) : α * K ^ m ≤ ε := by
    calc α * K ^ m ≤ ε * ε * K ^ m := by gcongr
      _ = ε * (K ^ m * ε) := by ring
      _ ≤ ε * 1 := by gcongr; exact hm₁ m hm
      _ = ε := mul_one ε
  have hεz : ε ≤ z := by simpa only [pow_zero, one_mul] using hzm 0 (by norm_num)
  have hB : rayOuterConst C K = B₁ * K ^ 8 := by
    change 1300 * (5 * C * K) ^ 8 = 1300 * (5 * C) ^ 8 * K ^ 8
    ring
  have hP : 5 * C * K = Q * K := rfl
  -- the error of the motion
  have he₀ : e₀ ≤ E₁ * ε := by
    have h₄ : K ^ 18 * ε ^ 2 ≤ ε := by
      calc K ^ 18 * ε ^ 2 = K ^ 18 * ε * ε := by ring
        _ ≤ 1 * ε := by gcongr; exact hm₁ 18 (by norm_num)
        _ = ε := one_mul ε
    have e₁ : e₀ = 115 * (C * B₁ * Q * C) ^ 2 * (K ^ 18 * ε ^ 2) + 39 * Q ^ 7 * (α * K ^ 7) := by
      change raySmallMotionError α (5 * C * K) (rayOuterConst C K) C (C * ε) = _
      rw [raySmallMotionError, hB, hP]
      ring
    rw [e₁]
    calc _ ≤ 115 * (C * B₁ * Q * C) ^ 2 * ε + 39 * Q ^ 7 * ε := by
          gcongr
          exact hαm 7 (by norm_num)
      _ = E₁ * ε := by ring
  have he₀p : 0 ≤ e₀ := by
    change 0 ≤ raySmallMotionError α (5 * C * K) (rayOuterConst C K) C (C * ε)
    rw [raySmallMotionError]
    positivity
  have hs : 4 * (2 * (C₁ * ε) + e₀) ≤ F₁ * ε := by
    change _ ≤ 4 * (2 * C₁ + E₁) * ε
    linarith only [he₀]
  have hsq : √(4 * (2 * (C₁ * ε) + e₀)) ≤ √F₁ * √ε := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hs
  have hA : rayGeomWeightConst C K C₁ = A₁ * K ^ 8 := by
    rw [rayGeomWeightConst, rayGeomRateConst, hB]
    ring
  have hT₁ : 2 * rayGeomWeightConst C K C₁ * (4 * (2 * (C₁ * ε) + e₀) +
      √(4 * (2 * (C₁ * ε) + e₀))) ≤ 2 * A₁ * (F₁ + √F₁) * z := by
    rw [hA]
    calc _ ≤ 2 * (A₁ * K ^ 8) * (F₁ * ε + √F₁ * √ε) := by gcongr
      _ = 2 * A₁ * (F₁ * (K ^ 8 * ε) + √F₁ * z) := by ring
      _ ≤ 2 * A₁ * (F₁ * z + √F₁ * z) := by gcongr; exact hzm 8 (by norm_num)
      _ = _ := by ring
  have hT₂ : rayGeomRateLoss α ε C K ≤ (7 * B₁ ^ 2 + 20 * Q ^ 4 * C + 640 * Q ^ 9) * z := by
    have e₁ : rayGeomRateLoss α ε C K = 7 * B₁ ^ 2 * (α * K ^ 16) + 20 * Q ^ 4 * C * (K ^ 4 * ε) +
        640 * Q ^ 9 * (α * K ^ 9) := by
      rw [rayGeomRateLoss, hB, hP]
      ring
    rw [e₁]
    calc _ ≤ 7 * B₁ ^ 2 * z + 20 * Q ^ 4 * C * z + 640 * Q ^ 9 * z := by
          gcongr
          · exact (hαm 16 (by norm_num)).trans hεz
          · exact hzm 4 (by norm_num)
          · exact (hαm 9 (by norm_num)).trans hεz
      _ = _ := by ring
  have hT₃ : rayGeomPrimitiveLoss α ε C K C₁ C₀ ≤ C₁ * (E₁ + 2 * Q * (1 + C₀) * C) * z := by
    have e₁ : rayGeomPrimitiveLoss α ε C K C₁ C₀ =
        C₁ * (e₀ + 2 * Q * (1 + C₀) * C * (K ^ 1 * ε)) := by
      rw [rayGeomPrimitiveLoss, hP]
      ring
    rw [e₁]
    calc _ ≤ C₁ * (E₁ * z + 2 * Q * (1 + C₀) * C * z) := by
          gcongr
          · exact he₀.trans (by gcongr)
          · exact hzm 1 (by norm_num)
      _ = _ := by ring
  have hDz : D * z ≤ b := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hb.le ?_
    calc (D * z) ^ 4 = D ^ 4 * z ^ 4 := mul_pow _ _ _
      _ ≤ D ^ 4 * ε := by gcongr
      _ ≤ b ^ 4 := h₃
  refine ⟨?_, h₂, ?_⟩
  · calc 16 * (α * rayOuterConst C K ^ 3) = 16 * B₁ ^ 3 * (α * K ^ 24) := by rw [hB]; ring
      _ ≤ 16 * B₁ ^ 3 * ε := by gcongr; exact hαm 24 (by norm_num)
      _ ≤ 1 := h₁
  · refine le_trans ?_ hDz
    change _ ≤ (2 * A₁ * (F₁ + √F₁) + (7 * B₁ ^ 2 + 20 * Q ^ 4 * C + 640 * Q ^ 9) +
      C₁ * (E₁ + 2 * Q * (1 + C₀) * C)) * z
    linarith only [hT₁, hT₂, hT₃]

/-- **The loss in the core is small** for small `ε`, with the conditions of `RayGeomSeed.core_error` for
corrections of size `ε ^ n`, `n ≥ 3`. -/
theorem eventually_rayGeom_core_budget {n : ℕ} (hn : 3 ≤ n) {ℓ ϖ b : ℝ} (hℓ : 0 < ℓ) (hϖ : 0 ≤ ϖ)
    (hb : 0 < b) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (α : ℝ) (Ω : ℝ × ℝ), 0 < α → α ≤ ε → ‖Ω‖ ≤ ϖ →
      let B := (1 + ϖ) * ε ^ 2
      ε ^ n ≤ B ∧ ε ^ n * ‖ε⁻¹ • Ω‖ ≤ B ∧ ε ^ n * ‖ε⁻¹ • Ω‖ ^ 2 ≤ ϖ ^ 2 ∧ ε * B / 2 ≤ 1 / 16 ∧
        22 * (ε * B / 2) ≤ ε ^ 2 * ℓ * radialCut ε ∧
          rayGeomCoreLoss α (ε ^ 2 * ℓ) (radialCut ε) ε B (ϖ ^ 2) ≤ b := by
  let D := ϖ ^ 2 + 162 * (1 + ϖ) + 50 * (1 + ϖ) ^ 2 / ℓ
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one),
    tendsto_radialCut_atTop.eventually_ge_atTop 1,
    eventually_mul_le (1 + ϖ) (show (0 : ℝ) < 1 / 8 by norm_num),
    eventually_mul_le (11 * (1 + ϖ)) hℓ, eventually_mul_le D hb]
    with ε hε hε₁ hK h₁ h₂ h₃ α Ω hα hαε hΩ
  have hε₀ : (0 : ℝ) < ε := hε
  intro B
  have hϖ₁ : 0 < 1 + ϖ := by linarith only [hϖ]
  have hK₀ : 0 < radialCut ε := one_pos.trans_le hK
  have pw {j k : ℕ} (h : j ≤ k) : ε ^ k ≤ ε ^ j := pow_le_pow_of_le_one hε₀.le hε₁.le h
  have hn₃ : ε ^ n ≤ ε ^ 3 := pw hn
  have hr : ‖ε⁻¹ • Ω‖ ≤ ε⁻¹ * ϖ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hε₀.le]
    gcongr
  have hB₃ : ε * B = (1 + ϖ) * ε ^ 3 := by
    change ε * ((1 + ϖ) * ε ^ 2) = _
    ring
  have h₃₁ : ε ^ 3 ≤ ε := by simpa only [pow_one] using pw (j := 1) (k := 3) (by norm_num)
  have hx : ε * B / 2 ≤ (1 + ϖ) * ε / 2 := by
    rw [hB₃]
    gcongr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc ε ^ n ≤ ε ^ 2 := pw (by omega)
      _ ≤ (1 + ϖ) * ε ^ 2 := le_mul_of_one_le_left (by positivity) (by linarith only [hϖ])
  · calc ε ^ n * ‖ε⁻¹ • Ω‖ ≤ ε ^ 3 * (ε⁻¹ * ϖ) := by gcongr
      _ = ϖ * ε ^ 2 := by field_simp
      _ ≤ (1 + ϖ) * ε ^ 2 := by gcongr; linarith only
  · calc ε ^ n * ‖ε⁻¹ • Ω‖ ^ 2 ≤ ε ^ 3 * (ε⁻¹ * ϖ) ^ 2 := by gcongr
      _ = ε * ϖ ^ 2 := by field_simp
      _ ≤ 1 * ϖ ^ 2 := by gcongr
      _ = ϖ ^ 2 := one_mul _
  · linarith only [hx, h₁]
  · calc 22 * (ε * B / 2) = 11 * (1 + ϖ) * ε * ε ^ 2 := by rw [hB₃]; ring
      _ ≤ ℓ * ε ^ 2 := by gcongr
      _ = ε ^ 2 * ℓ * 1 := by ring
      _ ≤ ε ^ 2 * ℓ * radialCut ε := by gcongr
  · refine le_trans ?_ h₃
    have e₁ : 200 * (ε * B / 2) ^ 2 / (ε ^ 2 * ℓ * radialCut ε) =
        50 * (1 + ϖ) ^ 2 / ℓ * (ε ^ 4 / radialCut ε) := by
      rw [hB₃]
      field_simp
      ring
    have h₄ : ε ^ 4 / radialCut ε ≤ ε := by
      refine (div_le_self (by positivity) hK).trans ?_
      simpa only [pow_one] using pw (j := 1) (k := 4) (by norm_num)
    have h₅ : α * ε * ϖ ^ 2 ≤ ϖ ^ 2 * ε := by
      have h₆ : α * ε ≤ 1 * ε := by gcongr; exact hαε.trans hε₁.le
      have := mul_le_mul_of_nonneg_right h₆ (sq_nonneg ϖ)
      linarith only [this]
    have h₆ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 50 * (1 + ϖ) ^ 2 / ℓ by positivity)
    rw [rayGeomCoreLoss, e₁]
    change _ ≤ (ϖ ^ 2 + 162 * (1 + ϖ) + 50 * (1 + ϖ) ^ 2 / ℓ) * ε
    linarith only [h₅, h₆, hx]

end NLW
