module

public import NLW.Acoustic.VanishCloseRayGeomSmall
public import NLW.Acoustic.VanishCloseRayGeomFar
public import NLW.Radial.CutScale

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The budgets of the outer slope up to `κ = K`

Step 1 of the proof of Lemma 7.6, the outer slope. With `K = ε^(-1/32)` and `L = ε² ℓ` the constants
of the outer coefficients up to `κ = K` are bounded by a power of `1/ε`. The budgets are proved for
`0 < α ≤ ε ^ 22` and small `ε`.

* `eventually_rayGeom_slope_budgets`: the conditions of `RayGeomPhaseData.outer_slope`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

/-- `K ^ n ≤ 1 / ε` for `n ≤ 32`. -/
theorem radialCut_pow_le_inv {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) {n : ℕ} (hn : n ≤ 32) :
    radialCut ε ^ n ≤ ε⁻¹ := by
  have h₁ : 1 ≤ radialCut ε :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
  refine (pow_le_pow_right₀ h₁ hn).trans_eq ?_
  rw [radialCut, ← Real.rpow_natCast, ← Real.rpow_mul hε.le,
    show (-(1 : ℝ) / 32 * (32 : ℕ)) = -1 by norm_num, Real.rpow_neg_one]

private theorem eventually_mul_pow_le (D : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, D * ε ≤ b := by
  have h₀ : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h : Tendsto (fun ε : ℝ ↦ D * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using h₀.const_mul D
  exact (h.eventually (gt_mem_nhds hb)).mono fun _ h ↦ h.le

private theorem raySlopeConst_le {V C K : ℝ} (hV : 0 ≤ V) (hP : 1 ≤ 5 * C * K) :
    raySlopeConst V C K ≤
      400 * (3 + 3 * V + (1300 ^ 2 + (1 + V) * 1300)) * (5 * C * K) ^ 23 := by
  set P := 5 * C * K
  have h₁ : (1300 * P ^ 8) ^ 2 + (1 + V) * (1300 * P ^ 8) ≤
      (1300 ^ 2 + (1 + V) * 1300) * P ^ 16 := by
    have h₂ : P ^ 8 ≤ P ^ 16 := pow_le_pow_right₀ hP (by norm_num)
    have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (1 + V) * 1300)
    calc _ = 1300 ^ 2 * P ^ 16 + (1 + V) * 1300 * P ^ 8 := by ring
      _ ≤ 1300 ^ 2 * P ^ 16 + (1 + V) * 1300 * P ^ 16 := by linarith only [h₃]
      _ = _ := by ring
  have h₂ : 3 + 3 * V ≤ (3 + 3 * V) * P ^ 16 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hP)
  change 400 * P ^ 7 * (3 + 3 * V + ((1300 * P ^ 8) ^ 2 + (1 + V) * (1300 * P ^ 8))) ≤ _
  calc _ ≤ 400 * P ^ 7 * ((3 + 3 * V) * P ^ 16 + (1300 ^ 2 + (1 + V) * 1300) * P ^ 16) := by
        gcongr
    _ = _ := by ring

/-- The conditions for the outer slope up to `κ = K` hold for all small `ε`, uniformly for `α ≤ ε ^
22`; the exponent parameter of (2.5) satisfies this bound for small `ε`. -/
theorem eventually_rayGeom_slope_budgets {C V Λ c ℓ : ℝ} (hC : 1 ≤ C) (hV : 0 ≤ V) (hΛ : 1 ≤ Λ)
    (hc : 0 < c) (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α ≤ ε ^ 22 →
      let K := radialCut ε
      RayGeomRange α (ε ^ 2 * ℓ) K ε Λ C c K ∧
        3200 * C ^ 3 * (5 * C * K) ^ 7 * α ≤ 1 ∧
        6 * (14 * (1 + V) * raySlopeConst V C K ^ 4) ^ 2 * √α ≤ 1 / (8 * C ^ 2) / 32 := by
  have hC₀ : 0 < C := one_pos.trans_le hC
  have hm : 0 < min c 1 := lt_min hc one_pos
  let D := 400 * (3 + 3 * V + (1300 ^ 2 + (1 + V) * 1300)) * (5 * C) ^ 23
  have hD : 0 < D := by positivity
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one),
    tendsto_radialCut_atTop.eventually_ge_atTop 2, eventually_mul_pow_le ℓ one_pos,
    eventually_mul_pow_le 32 one_pos, eventually_mul_pow_le Λ one_pos,
    eventually_mul_pow_le (100 * (5 * C) ^ 6) one_pos,
    eventually_mul_pow_le (1600 * C ^ 3 * (5 * C) ^ 7) hm,
    eventually_mul_pow_le (3200 * C ^ 3 * (5 * C) ^ 7) one_pos,
    eventually_mul_pow_le (6 * (14 * (1 + V) * D ^ 4) ^ 2) (b := 1 / (8 * C ^ 2) / 32)
      (by positivity)]
    with ε hε hε₁ hK₂ e₁ e₂ e₃ e₄ e₅ e₆ e₇ α hα hαε K
  have hε₀ : (0 : ℝ) < ε := hε
  have hK : 0 < K := radialCut_pos hε₀
  have hKn (n : ℕ) (hn : n ≤ 32) : K ^ n * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (radialCut_pow_le_inv hε₀ hε₁.le hn) hε₀.le
    rwa [inv_mul_cancel₀ hε₀.ne'] at this
  have hpow (n : ℕ) (hn : n ≤ 22) : α ≤ ε ^ n :=
    hαε.trans (pow_le_pow_of_le_one hε₀.le hε₁.le hn)
  have hL₁ : ε ^ 2 * ℓ ≤ 1 := by
    calc ε ^ 2 * ℓ = ε * (ℓ * ε) := by ring
      _ ≤ 1 * 1 := by gcongr
      _ = 1 := one_mul 1
  have hαL : α * (ε ^ 2 * ℓ) ≤ α := mul_le_of_le_one_right hα.le hL₁
  have hαε₁ : α ≤ ε := by simpa only [pow_one] using hpow 1 (by norm_num)
  have hP (n : ℕ) (hn : n ≤ 32) : (5 * C * K) ^ n * α ≤ (5 * C) ^ n * ε ^ 21 := by
    calc (5 * C * K) ^ n * α ≤ (5 * C * K) ^ n * ε ^ 22 := by gcongr
      _ = (5 * C) ^ n * ε ^ 21 * (K ^ n * ε) := by ring
      _ ≤ (5 * C) ^ n * ε ^ 21 * 1 := by gcongr; exact hKn n hn
      _ = _ := mul_one _
  have hε₂₁ : ε ^ 21 ≤ ε := pow_le_of_le_one hε₀.le hε₁.le (by norm_num)
  have hε₃ : ε ^ 21 ≤ ε * ε ^ 2 := by
    calc ε ^ 21 ≤ ε ^ 3 := pow_le_pow_of_le_one hε₀.le hε₁.le (by norm_num)
      _ = ε * ε ^ 2 := by ring
  refine ⟨?_, ?_, ?_⟩
  · exact
      { α_pos := hα
        α_lt := by linarith only [hαε₁, hε₁]
        L_pos := by positivity
        L_le := hL₁
        core := by
          have h₁ : α * (ε ^ 2 * ℓ) * K ≤ ε ^ 2 * (K ^ 1 * ε) := by
            calc α * (ε ^ 2 * ℓ) * K ≤ α * K := by gcongr
              _ ≤ ε ^ 3 * K := by gcongr; exact hpow 3 (by norm_num)
              _ = _ := by ring
          have h₂ : ε ^ 2 * (K ^ 1 * ε) ≤ ε ^ 2 * 1 := by gcongr; exact hKn 1 (by norm_num)
          have h₃ : ε ^ 2 < 1 := pow_lt_one₀ hε₀.le hε₁ (by norm_num)
          linarith only [h₁, h₂, h₃]
        radius := le_nullSphereRadius (by positivity) (by linarith only [hαL, hαε₁, e₂]) one_pos
          (by linarith only [hαL, hαε₁, e₂, hα])
        ε_pos := hε₀
        ε_le := hε₁.le
        one_le_C := hC
        one_le_Λ := hΛ
        c_pos := hc
        width := (mul_le_mul_of_nonneg_right hαε₁ (one_pos.trans_le hΛ).le).trans
          (by linarith only [e₃])
        two_le := hK₂
        le_K := le_rfl
        small := by
          have h₁ := hP 6 (by norm_num)
          have h₂ : (5 * C) ^ 6 * ε ^ 21 ≤ (5 * C) ^ 6 * ε := by gcongr
          linarith only [h₁, h₂, e₄]
        sign := by
          have h₁ := mul_le_mul_of_nonneg_left (hP 7 (by norm_num))
            (by positivity : 0 ≤ 1600 * C ^ 3)
          have h₂ : 1600 * C ^ 3 * ((5 * C) ^ 7 * ε ^ 21) ≤
              1600 * C ^ 3 * ((5 * C) ^ 7 * (ε * ε ^ 2)) := by gcongr
          have h₃ := mul_le_mul_of_nonneg_right e₅ (sq_nonneg ε)
          linarith only [h₁, h₂, h₃] }
  · have h₁ := mul_le_mul_of_nonneg_left (hP 7 (by norm_num)) (by positivity : 0 ≤ 3200 * C ^ 3)
    have h₂ : 3200 * C ^ 3 * ((5 * C) ^ 7 * ε ^ 21) ≤ 3200 * C ^ 3 * ((5 * C) ^ 7 * ε) := by
      gcongr
    linarith only [h₁, h₂, e₆]
  · have hP₁ : 1 ≤ 5 * C * K := by
      have := mul_le_mul hC hK₂ zero_le_two hC₀.le
      linarith only [this]
    have hB₀ : 0 ≤ raySlopeConst V C K := by
      have := rayOuterConst_le_raySlopeConst hV hC hK₂
      exact (one_pos.trans_le (one_le_rayOuterConst hC hK₂)).le.trans this
    have hB : raySlopeConst V C K * ε ≤ D := by
      calc raySlopeConst V C K * ε ≤
            400 * (3 + 3 * V + (1300 ^ 2 + (1 + V) * 1300)) * (5 * C * K) ^ 23 * ε := by
              gcongr
              exact raySlopeConst_le hV hP₁
        _ = D * (K ^ 23 * ε) := by dsimp only [D]; ring
        _ ≤ D * 1 := by gcongr; exact hKn 23 (by norm_num)
        _ = D := mul_one D
    have hs : √α ≤ ε ^ 11 := by
      refine (Real.sqrt_le_sqrt hαε).trans_eq ?_
      rw [show ε ^ 22 = (ε ^ 11) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    calc 6 * (14 * (1 + V) * raySlopeConst V C K ^ 4) ^ 2 * √α ≤
          6 * (14 * (1 + V) * raySlopeConst V C K ^ 4) ^ 2 * ε ^ 11 := by gcongr
      _ = 6 * (14 * (1 + V) * (raySlopeConst V C K * ε) ^ 4) ^ 2 * ε ^ 3 := by ring
      _ ≤ 6 * (14 * (1 + V) * D ^ 4) ^ 2 * ε ^ 3 := by gcongr
      _ ≤ 6 * (14 * (1 + V) * D ^ 4) ^ 2 * ε := by
        gcongr
        exact pow_le_of_le_one hε₀.le hε₁.le (by norm_num)
      _ ≤ _ := e₇

end NLW
