module

public import NLW.Acoustic.OuterChartBootClose

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The closed bootstrap for the outgoing chart system

Section 4.4, the bounds of Proposition 4.6. For a solution of (4.19) on the shrinking disks up to a
time `s ≤ 3 / 2`, with the initial bounds (4.24), the bounds (4.26) hold with a factor one half on
the whole interval. No bound at later times is assumed. The parameters are chosen in the order:
numerical and angular constants, `j`, then `R₀`, then the constant of the second bound in (4.24),
then `ε`.
-/

public section

namespace NLW

open MeasureTheory Set Multiset Filter
open scoped Topology

namespace ChartSystem

variable {S : ChartSystem} {ε c κ C R₀ r s t : ℝ} {o : ℝ × ℝ} {k : Fin 2 → Fin 2 → ℝ} {j : ℕ}

/-- The bounds (4.24) at the points of the initial disk, for all words with at most `j` letters. The
constant `c₁` of the undifferentiated gradient may depend on `R₀`. -/
@[expose] def IsInitialPointwise (S : ChartSystem) (ε C R₀ r : ℝ) (o : ℝ × ℝ) (j : ℕ)
    (c₀ c₁ : ℝ) : Prop :=
  ∀ z, card z ≤ j → ∀ x ∈ bootSlabDisk C ε R₀ r o (ε ^ 2 * R₀),
    (chartRadial z = 0 → |S.w z (ε ^ 2 * R₀) x| ≤ c₀ * (ε ^ 2 * layerLog R₀) ∧
      ∀ v, |S.p v z (ε ^ 2 * R₀) x| ≤ c₁ * ε ^ 4) ∧
    (1 ≤ chartRadial z → |S.w z (ε ^ 2 * R₀) x| ≤ c₀ * (ε ^ 2 / R₀) ∧
      ∀ v, |S.p v z (ε ^ 2 * R₀) x| ≤ c₀ * (ε ^ 3 * layerLog R₀))

/-- The initial norms from (4.24). -/
theorem IsInitialPointwise.data (hS : S.IsBootSolution ε c κ C R₀ r s o k j) {c₀ c₁ : ℝ}
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hsmall : ε * c₁ ≤ 1)
    (h : S.IsInitialPointwise ε C R₀ r o j c₀ c₁) :
    S.IsInitialData ε C R₀ r o j (4 * (c₀ + 1)) := by
  have hε := hS.pos
  have hR := hS.layer
  have hRp : 0 < R₀ := zero_lt_one.trans_le hR
  have hs₀ := hS.initial_pos
  have hm₀ : ε ^ 2 * R₀ ∈ Icc (ε ^ 2 * R₀) s := left_mem_Icc.mpr hS.start.le
  have hΛ := one_le_layerLog hR
  have hΛ₀ := zero_le_one.trans hΛ
  have hV := isChartSet_slab C ε R₀ r o (ε ^ 2 * R₀)
  have hw {z : Multiset ChartMixed} (hz : card z ≤ j) : Continuous (S.w z (ε ^ 2 * R₀)) :=
    continuous_time_slice (hS.system.jet_w.cont z (by omega)) hm₀
  have hp {z : Multiset ChartMixed} (hz : card z ≤ j) (v : Fin 2) :
      Continuous (S.p v z (ε ^ 2 * R₀)) :=
    continuous_time_slice ((hS.system.jet_p v).cont z (by omega)) hm₀
  have hεs : ε ≤ √(ε ^ 2 * R₀) := Real.le_sqrt_of_sq_le (le_mul_of_one_le_right (sq_nonneg ε) hR)
  have hsR : √(ε ^ 2 * R₀) ≤ ε * R₀ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hR two_ne_zero) (sq_nonneg ε)
  have hst := Real.sqrt_nonneg (ε ^ 2 * R₀)
  constructor
  · intro l hl y z hz₀ hzl
    have hz : card z ≤ j := by
      have := chartRadial_add_spatial z
      omega
    simp only [chartSize_eq_slab]
    constructor
    · refine mul_le_mul_of_nonneg_left ?_ hst
      refine (chartNorm_const_le hV y (hw hz) (by positivity) fun x hx ↦
        ((h z hz x hx).1 hz₀).1).trans ?_
      have : 0 ≤ ε ^ 2 * layerLog R₀ := by positivity
      linarith only [this]
    · intro v
      refine (chartNorm_const_le hV y (hp hz v) (by positivity) fun x hx ↦
        ((h z hz x hx).1 hz₀).2 v).trans ?_
      have h₁ : c₁ * ε ^ 4 ≤ ε ^ 3 := by
        have := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ ε ^ 3)
        linarith only [this]
      have h₂ : ε ^ 3 ≤ √(ε ^ 2 * R₀) * (ε ^ 2 * layerLog R₀) := by
        have h₃ := mul_le_mul hεs (le_mul_of_one_le_right (sq_nonneg ε) hΛ) (sq_nonneg ε) hst
        linarith only [h₃]
      have h₄ : 0 ≤ √(ε ^ 2 * R₀) * (ε ^ 2 * layerLog R₀) := by positivity
      have h₅ := mul_nonneg hc₀ h₄
      linarith only [h₁, h₂, h₄, h₅]
  · intro m l hm hml y z hzm hzl
    have hz : card z ≤ j := by
      have := chartRadial_add_spatial z
      omega
    have hz₁ : 1 ≤ chartRadial z := by omega
    have hpos : 0 ≤ ε ^ 3 * layerLog R₀ := by positivity
    simp only [chartSize_eq_slab]
    constructor
    · have h₁ := chartNorm_const_le hV y (hw hz) (by positivity) fun x hx ↦
        ((h z hz x hx).2 hz₁).1
      have h₂ := mul_le_mul hsR h₁ (chartNorm_nonneg _ _ _) (by positivity)
      have e : ε * R₀ * (4 * (c₀ * (ε ^ 2 / R₀))) = 4 * (c₀ * ε ^ 3) := by field_simp
      have h₃ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right
        (by positivity : 0 ≤ ε ^ 3) hΛ) hc₀
      rw [e] at h₂
      linarith only [h₂, h₃, hpos]
    · intro v
      refine (chartNorm_const_le hV y (hp hz v) (by positivity) fun x hx ↦
        ((h z hz x hx).2 hz₁).2 v).trans ?_
      linarith only [hpos]

theorem outgoingLog_initial (hs₀ : 0 < ε ^ 2 * R₀) :
    outgoingBootstrapLog ε R₀ (ε ^ 2 * R₀) = 1 := by
  rw [outgoingBootstrapLog, div_self hs₀.ne', Real.log_one, add_zero]

/-- The initial bounds are bounds of the refined form at the initial time. -/
theorem IsInitialData.refined {c₀ : ℝ} (hε : 0 < ε) (hR : 1 ≤ R₀) (hc₀ : 0 ≤ c₀)
    (h : S.IsInitialData ε C R₀ r o j c₀) :
    S.IsLowBound ε C R₀ r o j (j + 1) c₀ (ε ^ 2 * R₀) ∧
      S.IsHighBound ε C R₀ r o j (j + 1) c₀ (ε ^ 2 * R₀) := by
  have hs₀ : 0 < ε ^ 2 * R₀ := mul_pos (sq_pos_of_pos hε) (zero_lt_one.trans_le hR)
  have hss := Real.sqrt_pos.mpr hs₀
  have hΛ := one_le_layerLog hR
  constructor
  · intro y z hz hz₀ _
    have hzl : chartSpatial z ≤ j := by
      have := chartRadial_add_spatial z
      omega
    obtain ⟨h₁, h₂⟩ := h.1 _ hzl y z hz₀ rfl
    rw [outgoingLog_initial hs₀, one_pow, mul_one]
    exact ⟨le_of_mul_le_mul_left h₁ hss, h₂⟩
  · intro y z hz hz₁ _
    have hcard := chartRadial_add_spatial z
    obtain ⟨h₁, h₂⟩ := h.2 _ _ hz₁ (by omega) y z rfl rfl
    have hle : ε ^ 3 * (c₀ * layerLog R₀) ≤ ε ^ 3 * highSize ε R₀ c₀ j (j + 1) (ε ^ 2 * R₀) := by
      unfold highSize
      rw [outgoingLog_initial hs₀, one_pow, one_pow, mul_one]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (le_self_pow₀ hΛ (by omega)) hc₀) (by positivity)
    refine ⟨h₁.trans hle, fun v ↦ (h₂ v).trans hle, ?_⟩
    rw [intervalIntegral.integral_same]
    exact sq_nonneg _

/-- Section 4.4, the closed bootstrap for (4.26). A solution on the shrinking disks up to `s ≤ 3 /
2` with the initial bounds (4.24) satisfies one half of the bounds (4.26) on the whole interval, and
there also the common bounds at `j + 1`, with `A` independent of `R₀` and `ε`: for words without
radial derivatives, `ε² A (1 + log R₀) L_s^(j + 1)`; for words with radial derivatives, `ε³ A (1 +
log R₀)^(j + 2) L_s^((j + 1)^2)` (with `√s` as in `IsLowBound` and `IsHighBound`). The sharper
order-specific rates of (4.32) are not exported. -/
theorem exists_bootstrap (j : ℕ) (hj : 8 ≤ j) (hc : 1 ≤ c) (hC : 4 ≤ C) (hCκ : 3 * κ ≤ C)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    ∃ A ≥ (1 : ℝ), ∃ Rmin ≥ (1 : ℝ), ∃ ε₁ > (0 : ℝ), ∀ {ε R₀ r s : ℝ} {S : ChartSystem} {o : ℝ × ℝ}
      {k : Fin 2 → Fin 2 → ℝ}, ε ≤ ε₁ → Rmin ≤ R₀ → S.IsBootSolution ε c κ C R₀ r s o k j →
      S.IsInitialData ε C R₀ r o j c₀ → ∀ t ∈ Icc (ε ^ 2 * R₀) s,
        S.IsHalfBound ε C R₀ r o j t ∧ S.IsLowBound ε C R₀ r o j (j + 1) A t ∧
          S.IsHighBound ε C R₀ r o j (j + 1) A t := by
  obtain ⟨B, hB, R₁, hR₁, ε₁, hε₁, href⟩ := exists_refined_bounds j hj hc hC hCκ hc₀
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  obtain ⟨R₂, hR₂, ε₂, hε₂, hhalf⟩ := exists_half_threshold (C := C) j (add_nonneg hB₀ hc₀)
  refine ⟨B + c₀, hB.trans (le_add_of_nonneg_right hc₀), max R₁ R₂, le_max_of_le_left hR₁,
    min ε₁ ε₂, by positivity, ?_⟩
  intro ε R₀ r s S o k hε hR hS hinit
  have hεp := hS.pos
  have hRp : 0 < R₀ := zero_lt_one.trans_le hS.layer
  have hεa := hε.trans (min_le_left _ _)
  have hεb := hε.trans (min_le_right _ _)
  have hRa := (le_max_left _ _).trans hR
  have hRb := (le_max_right _ _).trans hR
  have hΛ := zero_le_one.trans (one_le_layerLog hS.layer)
  have hstart : ε ^ 2 * R₀ ≤ s := hS.start.le
  have mono {A A' t : ℝ} (hA : 0 ≤ A) (hAA : A ≤ A') (ht : ε ^ 2 * R₀ ≤ t)
      (h : S.IsLowBound ε C R₀ r o j (j + 1) A t ∧ S.IsHighBound ε C R₀ r o j (j + 1) A t) :
      S.IsLowBound ε C R₀ r o j (j + 1) A' t ∧ S.IsHighBound ε C R₀ r o j (j + 1) A' t := by
    have hL := zero_le_one.trans (one_le_outgoingLog hεp hRp ht)
    constructor
    · intro y z hz h₀ hl
      obtain ⟨h₁, h₂⟩ := h.1 y z hz h₀ hl
      have hle : ε ^ 2 * (A * layerLog R₀ * outgoingBootstrapLog ε R₀ t ^ (j + 1)) ≤
          ε ^ 2 * (A' * layerLog R₀ * outgoingBootstrapLog ε R₀ t ^ (j + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          hAA hΛ) (pow_nonneg hL _)) (sq_nonneg ε)
      exact ⟨h₁.trans hle, fun v ↦ (h₂ v).trans
        (mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _))⟩
    · intro y z hz h₀ hl
      obtain ⟨h₁, h₂, h₃⟩ := h.2 y z hz h₀ hl
      have hle : ε ^ 3 * highSize ε R₀ A j (j + 1) t ≤ ε ^ 3 * highSize ε R₀ A' j (j + 1) t := by
        unfold highSize
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAA (by positivity))
          (by positivity)
      have h₄ : 0 ≤ ε ^ 3 * highSize ε R₀ A j (j + 1) t := by unfold highSize; positivity
      exact ⟨h₁.trans hle, fun v ↦ (h₂ v).trans hle, h₃.trans (pow_le_pow_left₀ h₄ hle 2)⟩
  have hinit' := mono hc₀ (le_add_of_nonneg_left hB₀) le_rfl
    (hinit.refined hεp hS.layer hc₀)
  -- The improvement at the end of a prefix.
  have hclose : ∀ t ∈ Ioc (ε ^ 2 * R₀) s, (∀ τ ∈ Ioo (ε ^ 2 * R₀) t,
      S.IsBootBound ε C R₀ r o j τ) →
      S.IsLowBound ε C R₀ r o j (j + 1) (B + c₀) t ∧
        S.IsHighBound ε C R₀ r o j (j + 1) (B + c₀) t := fun t ht hp ↦
    mono hB₀ (le_add_of_nonneg_right hc₀) ht.1.le
      (href hεa hRa (hS.restrict ht.1 ht.2) hp hinit t ⟨ht.1, le_rfl⟩)
  have hmain := forall_of_prefix
    (P := fun t ↦ S.IsHalfBound ε C R₀ r o j t) (Q := fun t ↦ S.IsBootBound ε C R₀ r o j t)
    (hhalf hεp hεb hRb le_rfl (hstart.trans hS.stop) hinit'.1 hinit'.2)
    (fun t ht h ↦ h.bound hεp hRp ht.1)
    (fun t ht hp ↦ hhalf hεp hεb hRb ht.1.le (ht.2.trans hS.stop) (hclose t ht hp).1
      (hclose t ht hp).2)
    fun t ht h ↦ h.eventually hS ⟨ht.1, ht.2.le⟩
  intro t ht
  refine ⟨hmain t ht, ?_⟩
  rcases ht.1.eq_or_lt with h | h
  · exact h ▸ hinit'
  · exact hclose t ⟨h, ht.2⟩ fun τ hτ ↦
      (hmain τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩).bound hεp hRp hτ.1.le

end ChartSystem

end NLW
