module

public import NLW.Acoustic.VanishCloseRayGeomOuterFields
public import NLW.Scalar.RayPrimitivePatch

import NLW.Acoustic.VanishCloseRayGeomBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The smallness conditions of the path estimates

Table 1, the order of the constants: `C`, `C₀`, `n₀`, `c₄`, `Cχ` and the bound of the frequencies
are fixed, with the scale `ℓ`, and then `ε` is small. The budgets are proved for `0 < α ≤ ε ^ 22`.

* `RayGeomPathBudget`: the conditions; `B` bounds the first jets of the correction.
* `eventually_rayGeomPathBudget`: they hold for small `ε` with `L = ε² ℓ`, `K = radialCut ε`
  and `B = (1 + ϖ) ε`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace NLW

/-- The smallness conditions for the fields of `VanishClosePathEstimates`. -/
structure RayGeomPathBudget (α L K ε B C C₀ n₀ c₄ Cχ : ℝ) : Prop where
  α_le : α ≤ 1 / 1028
  L_pos : 0 < L
  scale : α * L * K ≤ 1 / 2
  two_le_K : 2 ≤ K
  ε_nonneg : 0 ≤ ε
  ε_le : ε ≤ 1
  slow : α * C ≤ 1 / 2
  clock_small : α * (K * C ^ 2 + 4 * C ^ 2) ≤ 1 / (C * K)
  clock : rayGeomClockError α K C ≤ 1 / 2
  correction : ε * B ≤ 1 / 6
  center : (4 + C₀) * (4 * (α * ε * B / 2)) ≤ 1 / 8
  core : 7 * (1 + C₀) * (ε * B / 2) ≤ 1
  core_low : 7 * (1 + C₀) * (ε * B / 2) ≤ n₀ * c₄ / 4
  outer : (1 + C₀) * rayGeomClockError α K C ≤ n₀ / 2
  patch : rayPrimitivePatchError Cχ (2 * 514 ^ 2 + 2) 514 α (α * ε / 2)
    (7 * (1 + C₀) * (ε * B / 2) / c₄) ((1 + C₀) * rayGeomClockError α K C) ≤ n₀ / 2
  distance : 8 * (√α * (ε * B)) ≤ n₀
  cutoff : Cχ * (8 * (√α * (ε * B))) ≤ min (1 / (128 * C ^ 2)) (3 * L * K / (64 * 514 ^ 2)) / 2

private theorem eventually_mul_le' (D : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, D * ε ≤ b := by
  have h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < b / (|D| + 1) :=
    nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
  filter_upwards [h, eventually_mem_nhdsWithin] with ε hε hpos
  have hp : (0 : ℝ) < ε := hpos
  have h₁ := (lt_div_iff₀ (by positivity)).1 hε
  have h₂ := mul_le_mul_of_nonneg_right (le_abs_self D) hp.le
  linarith only [h₁, h₂, hp]

/-- The clock error in terms of `ε`. -/
private theorem clockError_le {α K ε C : ℝ} (hα : 0 < α) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hK₂ : α * K ^ 2 ≤ ε) :
    rayGeomClockError α K C ≤ 7 * C ^ 3 * ε ∧
      α * (K * C ^ 2 + 4 * C ^ 2) * (C * K) ≤ 7 * C ^ 3 * ε := by
  have hC₀ : 0 < C := one_pos.trans_le hC
  have hK₀ : 0 < K := one_pos.trans_le hK
  have hKK : K ≤ K ^ 2 := le_self_pow₀ hK two_ne_zero
  have e₁ : rayGeomClockError α K C = C ^ 3 * (α * (6 * K + K ^ 2)) := by
    rw [rayGeomClockError, pathOuterError]
    field_simp
    ring
  have e₂ : α * (K * C ^ 2 + 4 * C ^ 2) * (C * K) = C ^ 3 * (α * (4 * K + K ^ 2)) := by ring
  have h₁ : α * (6 * K + K ^ 2) ≤ 7 * ε := by
    have h := mul_le_mul_of_nonneg_left hKK hα.le
    linarith only [h, hK₂]
  have h₂ : α * (4 * K + K ^ 2) ≤ 7 * ε := by
    have h := mul_pos hα hK₀
    linarith only [h, h₁]
  have hC₃ : 0 ≤ C ^ 3 := by positivity
  rw [e₁, e₂]
  exact ⟨(mul_le_mul_of_nonneg_left h₁ hC₃).trans_eq (by ring),
    (mul_le_mul_of_nonneg_left h₂ hC₃).trans_eq (by ring)⟩

/-- The patch error is a multiple of `ε`. -/
private theorem patchError_le {Cχ Cm α ε E Eo D₁ D₂ : ℝ} (hα : 0 < α) (hαε : α ≤ ε) (hCχ : 0 ≤ Cχ)
    (hCm : 0 ≤ Cm) (hE : E ≤ D₁ * ε) (hEo : Eo ≤ D₂ * ε) :
    rayPrimitivePatchError Cχ Cm 514 α (α * ε / 2) E Eo ≤
      (D₁ + D₂ + 1028 + 2 * Cχ * Cm) * ε := by
  have e : Cχ / α * (Cm * (α ^ 2 + α * ε / 2)) = Cχ * Cm * (α + ε / 2) := by
    field_simp
  have h : Cχ * Cm * (α + ε / 2) ≤ Cχ * Cm * (2 * ε) := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCχ hCm)
    linarith only [hαε, hα]
  rw [rayPrimitivePatchError, e]
  linarith only [h, hE, hEo, hαε]

/-- The conditions of the path estimates hold for small `ε`, uniformly for `α ≤ ε ^ 22`. -/
theorem eventually_rayGeomPathBudget {ℓ ϖ C C₀ n₀ c₄ Cχ : ℝ} (hℓ : 0 < ℓ) (hϖ : 0 ≤ ϖ) (hC : 1 ≤ C)
    (hC₀ : 0 ≤ C₀) (hn₀ : 0 < n₀) (hc₄ : 0 < c₄) (hCχ : 0 ≤ Cχ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α ≤ ε ^ 22 →
      RayGeomPathBudget α (ε ^ 2 * ℓ) (radialCut ε) ε ((1 + ϖ) * ε) C C₀ n₀ c₄ Cχ := by
  have hCp : 0 < C := one_pos.trans_le hC
  let D₀ := 7 * (1 + C₀) * (1 + ϖ)
  let D₂ := (1 + C₀) * (7 * C ^ 3)
  let D₃ := 8 * (1 + ϖ)
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one),
    tendsto_radialCut_atTop.eventually_ge_atTop 2,
    eventually_mul_le' 1 (by norm_num : (0 : ℝ) < 1 / 1028),
    eventually_mul_le' ℓ (half_pos one_pos), eventually_mul_le' C (half_pos one_pos),
    eventually_mul_le' (7 * C ^ 3) (half_pos one_pos),
    eventually_mul_le' (1 + ϖ) (by norm_num : (0 : ℝ) < 1 / 6),
    eventually_mul_le' ((4 + C₀) * (2 * (1 + ϖ))) (by norm_num : (0 : ℝ) < 1 / 8),
    eventually_mul_le' D₀ (show 0 < min 1 (n₀ * c₄ / 4) by positivity),
    eventually_mul_le' D₂ (half_pos hn₀),
    eventually_mul_le' (D₀ / c₄ + D₂ + 1028 + 2 * Cχ * (2 * 514 ^ 2 + 2)) (half_pos hn₀),
    eventually_mul_le' D₃ hn₀,
    eventually_mul_le' (Cχ * D₃)
      (show 0 < min (1 / (128 * C ^ 2)) (3 * ℓ / (64 * 514 ^ 2)) / 2 by positivity)]
    with ε hε hε₁ hK b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ b₁₁ α hα hαε
  have hε₀ : (0 : ℝ) < ε := hε
  set K := radialCut ε
  have hK₁ : 1 ≤ K := one_le_two.trans hK
  have hK₀ : 0 < K := two_pos.trans_le hK
  have pw (k : ℕ) (hk : k ≠ 0) : ε ^ k ≤ ε := pow_le_of_le_one hε₀.le hε₁.le hk
  have hα₂ : α ≤ ε ^ 2 := hαε.trans (pow_le_pow_of_le_one hε₀.le hε₁.le (by norm_num))
  have hα₁ : α ≤ ε := hαε.trans (pw 22 (by norm_num))
  have hinv : ε ^ 2 * ε⁻¹ = ε := by field_simp
  have hαK₂ : α * K ^ 2 ≤ ε := by
    calc α * K ^ 2 ≤ ε ^ 2 * ε⁻¹ := by
          gcongr
          exact radialCut_pow_le_inv hε₀ hε₁.le (by norm_num)
      _ = ε := hinv
  have hαK : α * K ≤ ε :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hK₁ two_ne_zero) hα.le).trans hαK₂
  obtain ⟨hcl, hcl'⟩ := clockError_le hα hC hK₁ hαK₂
  have hroot : √α ≤ ε :=
    Real.sqrt_le_iff.mpr ⟨hε₀.le, hα₂⟩
  have hB : ε * ((1 + ϖ) * ε) ≤ (1 + ϖ) * ε := mul_le_of_le_one_left (by positivity) hε₁.le
  have hE : 7 * (1 + C₀) * (ε * ((1 + ϖ) * ε) / 2) ≤ D₀ * ε := by
    have h := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 7 * (1 + C₀))
    have h₀ : 0 ≤ 7 * (1 + C₀) * (ε * ((1 + ϖ) * ε)) := by positivity
    dsimp only [D₀]
    linarith only [h, h₀]
  have hEo : (1 + C₀) * rayGeomClockError α K C ≤ D₂ * ε :=
    (mul_le_mul_of_nonneg_left hcl (by positivity)).trans_eq (by ring)
  have hΔ : 8 * (√α * (ε * ((1 + ϖ) * ε))) ≤ D₃ * ε * ε ^ 2 := by
    calc 8 * (√α * (ε * ((1 + ϖ) * ε))) ≤ 8 * (ε * (ε * ((1 + ϖ) * ε))) := by gcongr
      _ = D₃ * ε * ε ^ 2 := by ring
  have hε₂ : ε ^ 2 ≤ 1 := pow_le_one₀ hε₀.le hε₁.le
  refine ⟨by linarith only [hα₁, b₁], by positivity, ?_, hK, hε₀.le, hε₁.le, ?_, ?_, hcl.trans b₄,
    hB.trans b₅, ?_, hE.trans (b₇.trans (min_le_left _ _)), hE.trans (b₇.trans (min_le_right _ _)),
    hEo.trans b₈, ?_, ?_, ?_⟩
  · calc α * (ε ^ 2 * ℓ) * K = α * K * ε ^ 2 * ℓ := by ring
      _ ≤ ε * 1 * ℓ := by gcongr
      _ = ℓ * ε := by ring
      _ ≤ 1 / 2 := b₂
  · calc α * C ≤ ε * C := by gcongr
      _ = C * ε := by ring
      _ ≤ 1 / 2 := b₃
  · rw [le_div_iff₀ (by positivity)]
    linarith only [hcl', b₄]
  · have h₁ : α * ε * ((1 + ϖ) * ε) ≤ (1 + ϖ) * ε := by
      rw [mul_assoc]
      exact (mul_le_of_le_one_left (by positivity) (hα₁.trans hε₁.le)).trans hB
    have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (4 + C₀) * 2)
    linarith only [h₂, b₆]
  · refine (patchError_le hα hα₁ hCχ (by norm_num) (D₁ := D₀ / c₄) ?_ hEo).trans b₉
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hE hc₄.le
  · refine hΔ.trans ((mul_le_of_le_one_right (by positivity) hε₂).trans b₁₀)
  · have h₁ : Cχ * (8 * (√α * (ε * ((1 + ϖ) * ε)))) ≤ Cχ * D₃ * ε * ε ^ 2 :=
      (mul_le_mul_of_nonneg_left hΔ hCχ).trans_eq (by ring)
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_right b₁₁ (sq_nonneg ε))
    have h₃ : 0 ≤ ε ^ 2 := sq_nonneg ε
    refine h₂.trans ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (le_min ?_ ?_) zero_le_two
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) h₃).trans ?_
      exact mul_le_of_le_one_right (by positivity) hε₂
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) h₃).trans ?_
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      have h₄ : 0 ≤ 3 * (ε ^ 2 * ℓ) := by positivity
      have h₅ := le_mul_of_one_le_right h₄ hK₁
      linarith only [h₅]

end NLW
