module

public import NLW.Acoustic.VanishCloseRayGeomExitCurve

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The rates of a ray near a direction copy

Lemma 7.5 for class (ii) with small `k`: on `-1/4 ≤ κ ≤ A` and for controls `v = -1 + O(α)`, the
magnitude has the logarithmic rate `O(1/α)`, the cosine satisfies `n' ≥ -Q (1 + n)² / α - Q / √α`,
and `κ' ≤ -(1 + n) / (Q α) + Q / √α`. The constant `Q` depends on `V`, `C` and `A` only.

* `RayGeomPhaseData.exit_rates`: the three rates along a curve with the velocity of (7.2).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "Base" => TorusPhase × Space
local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

/-- The constant of the rates near a direction copy. -/
@[expose] def rayExitConst (V C A : ℝ) : ℝ := 11 * rayRateConst V C A ^ 3

theorem one_le_rayExitConst {V C A : ℝ} (hV : 0 ≤ V) (hC : 1 ≤ C) (hA : 2 ≤ A) :
    1 ≤ rayExitConst V C A := by
  have h := one_le_pow₀ (n := 3) (rayRateConst_bounds hV hC hA).2.1
  rw [rayExitConst]
  linarith only [h]

/-- The rate of `κ` for controls close to `-1`, from the rate of `r`. -/
private theorem kappaRate_le {α P v b n κ' ρ : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (hP : 1 ≤ P)
    (hρ : 1 / P ≤ ρ) (hρP : ρ ≤ P) (hb : |b - 1| ≤ P * α) (hb₀ : 0 ≤ b) (hb₂ : b ≤ 3 / 2)
    (hn : |n| ≤ 1) (hv : |v + 1| ≤ P * α)
    (h : |κ' + ((2 - b) * n - v * b) / (α * ρ)| ≤ 4 * P ^ 3 / √α) :
    κ' ≤ -((1 + n) / (P * α)) + 8 * P ^ 3 / √α := by
  have hP₀ := one_pos.trans_le hP
  have hρ₀ : 0 < ρ := (one_div_pos.mpr hP₀).trans_le hρ
  have ha : 0 < √α := Real.sqrt_pos.mpr hα
  have ha₁ : √α ≤ 1 := Real.sqrt_le_one.mpr hα₁
  have hPα : 0 ≤ P * α := by positivity
  have hn₁ := (abs_le.mp hn).1
  have h₁ : (1 + n) - 4 * (P * α) ≤ (2 - b) * n - v * b := by
    have e : (2 - b) * n - v * b = (1 + n) + ((b - 1) - (b - 1) * n - (v + 1) * b) := by ring
    have g₁ : |(b - 1) * n| ≤ P * α := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hn).trans hb
    have g₂ : |(v + 1) * b| ≤ P * α * (3 / 2) := by
      rw [abs_mul, abs_of_nonneg hb₀]
      exact mul_le_mul hv hb₂ hb₀ hPα
    rw [abs_le] at g₁ g₂ hb
    linarith only [e, g₁.2, g₂.2, hb.1, hPα]
  have h₂ : (1 + n) / (P * α) - 4 * P ^ 2 ≤ ((2 - b) * n - v * b) / (α * ρ) := by
    have g₁ : ((1 + n) - 4 * (P * α)) / (α * ρ) ≤ ((2 - b) * n - v * b) / (α * ρ) := by gcongr
    have g₂ : (1 + n) / (P * α) ≤ (1 + n) / (α * ρ) := by
      refine div_le_div_of_nonneg_left (by linarith only [hn₁]) (by positivity) ?_
      rw [mul_comm P α]
      gcongr
    have g₃ : 4 * (P * α) / (α * ρ) ≤ 4 * P ^ 2 := by
      have g : 1 ≤ P * ρ := by
        have := mul_le_mul_of_nonneg_left hρ hP₀.le
        rwa [mul_one_div, div_self hP₀.ne'] at this
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ 4 * (P * α))
      linarith only [this]
    have e : ((1 + n) - 4 * (P * α)) / (α * ρ) = (1 + n) / (α * ρ) - 4 * (P * α) / (α * ρ) :=
      sub_div _ _ _
    linarith only [g₁, g₂, g₃, e]
  have h₃ : 4 * P ^ 2 ≤ 4 * P ^ 3 / √α := by
    refine le_trans ?_ (le_div_self (by positivity) ha ha₁)
    gcongr
    norm_num
  have e : 8 * P ^ 3 / √α = 4 * P ^ 3 / √α + 4 * P ^ 3 / √α := by ring
  linarith only [(abs_le.mp h).2, h₂, h₃, e]

variable {R : ℝ} {ι : Type*} {S : GraphJoinPlateauLimitSymbols R} {f : Base → ℝ}
  {q α L K ε Λ d C c δ V v A : ℝ} {rate : Angles}
  {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))} {Gc : Seed → ℝ}

/-- The rates of `k`, `n` and `κ` at a state of a curve with the velocity of (7.2), for a control
`v` with `|v + 1| ≤ V α`. -/
theorem RayGeomPhaseData.exit_rates
    (hd : RayGeomPhaseData S f q α L K ε Λ d C c rate center Gc)
    (h : RayGeomRange α L K ε Λ C c A) (hδ : |δ| ≤ 1) (hv : |v| ≤ V) (hv₁ : |v + 1| ≤ V * α)
    {Γ : ℝ → RayT} (hΓp : ∀ t, (Γ t).1 ∈ torusPhaseSet)
    (dΓ : HasDerivAt Γ (torusRayVelocity S.k S.mom S.Ω δ (Γ 0) v) 0)
    (hx : (Γ 0).2.1 ∈ closedBall (0 : Space) R)
    (hκ : rayGeomKappa α L (Γ 0).2.1 ≤ A) (hk : 0 < S.k (Γ 0)) :
    let Q := rayExitConst V C A
    let n := S.pathCosine (pathOuterCoordinate f)
    |n (Γ 0)| ≤ 1 ∧ ∃ k' n' κ' : ℝ,
      HasDerivAt (fun t ↦ S.k (Γ t)) k' 0 ∧ |k'| ≤ Q / α * S.k (Γ 0) ∧
      HasDerivAt (fun t ↦ n (Γ t)) n' 0 ∧
      -(Q / α * (1 + n (Γ 0)) ^ 2) - Q / √α ≤ n' ∧
      HasDerivAt (fun t ↦ rayGeomKappa α L (Γ t).2.1) κ' 0 ∧
      κ' ≤ -((1 + n (Γ 0)) / (Q * α)) + Q / √α := by
  intro Q n
  have hα := h.α_pos
  have hα₁ := h.α_lt.le
  have hV : 0 ≤ V := (abs_nonneg v).trans hv
  obtain ⟨-, hP, hVP, -, -⟩ := rayRateConst_bounds hV h.one_le_C h.two_le
  obtain ⟨b, Cf, τ, s, N, Cr, b', S', N', x, e, κ', ρ, hr, hk₀, hn₀, dκ, hρ, hρP, hκ'⟩ :=
    hd.curve_rates h hδ hv hΓp dΓ hx hκ hk
  change |κ' + ((2 - b 0) * n (Γ 0) - v * b 0) / (α * ρ)| ≤ _ at hκ'
  change (fun t ↦ n (Γ t)) =ᶠ[𝓝 0] _ at hn₀
  set P := rayRateConst V C A
  have hP₀ := one_pos.trans_le hP
  have hv₁' : |v + 1| ≤ P * α := hv₁.trans (mul_le_mul_of_nonneg_right hVP hα.le)
  obtain ⟨D, hD, hDle⟩ := outer_magnitude_deriv_le hα hα₁ hP (hv.trans hVP) hr
  obtain ⟨D₁, hD₁, hDle₁⟩ := outer_cosine_deriv_ge hα hα₁ hP hv₁' hr
  have hkt := hk₀.eq_of_nhds
  have hnt := hn₀.eq_of_nhds
  beta_reduce at hkt hnt hDle₁
  rw [← hkt] at hDle
  rw [← hnt] at hDle₁
  have hn₁ : |n (Γ 0)| ≤ 1 := by
    rw [hnt]
    exact (hr.cosine_bounds hP).2.2.1
  have hQ : Q = 11 * P ^ 3 := rfl
  have hPQ : P ≤ Q := by
    have h₁ : P ≤ P ^ 3 := le_self_pow₀ hP (by norm_num)
    have h₂ : 0 ≤ P ^ 3 := by positivity
    linarith only [hQ, h₁, h₂]
  have hPQ₂ : P ^ 2 ≤ Q := by
    have h₁ : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP (by norm_num)
    have h₂ : 0 ≤ P ^ 3 := by positivity
    linarith only [hQ, h₁, h₂]
  have hPQ₃ : 8 * P ^ 3 ≤ Q := by
    have h₂ : 0 ≤ P ^ 3 := by positivity
    linarith only [hQ, h₂]
  have ha₀ : 0 ≤ √α := Real.sqrt_nonneg α
  refine ⟨hn₁, D, D₁, κ', hD.congr_of_eventuallyEq hk₀, hDle, hD₁.congr_of_eventuallyEq hn₀, ?_,
    dκ, ?_⟩
  · refine le_trans ?_ hDle₁
    have h₁ : P ^ 2 / α * (1 + n (Γ 0)) ^ 2 ≤ Q / α * (1 + n (Γ 0)) ^ 2 := by gcongr
    have h₂ : 8 * P ^ 3 / √α ≤ Q / √α := by gcongr
    linarith only [h₁, h₂]
  · refine (kappaRate_le hα hα₁ hP hρ hρP hr.b_sub hr.b_nonneg hr.b_le hn₁ hv₁' hκ').trans ?_
    have h₁ : (1 + n (Γ 0)) / (Q * α) ≤ (1 + n (Γ 0)) / (P * α) := by
      refine div_le_div_of_nonneg_left ?_ (by positivity) (by gcongr)
      linarith only [(abs_le.mp hn₁).1]
    have h₂ : 8 * P ^ 3 / √α ≤ Q / √α := by gcongr
    linarith only [h₁, h₂]

end NLW
