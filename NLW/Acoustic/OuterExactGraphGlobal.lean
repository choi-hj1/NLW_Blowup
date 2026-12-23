module

public import NLW.Acoustic.OuterExactExtend
import all NLW.Acoustic.OuterExactGraph
import all NLW.Acoustic.BaseFamilyOuterGraphBackground
import NLW.Scalar.SmoothRamp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A height for the graphs from `r₁` to the end

Section 4.1, (4.8). The graphs with a further correction for `r < 0`, for the graph parameter in
`[sₗ, sᵤ]` with `sₗ ≤ 0`, are the levels of one smooth periodic height on the lifted section whose
derivative along the graph parameter is at most `-1 / 2` everywhere. This is the form in which
`OuterExactComparison` and `SeedTiltedTime` use the graphs.

The results summarized here hold under the hypotheses of `exists_outerExactGraph_height`.
-/

public section

noncomputable section

open Set
open scoped ContDiff

namespace NLW

local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ

/-- Section 4.1, (4.8), with a further correction for `r < 0`. For every bound `M` of the profiles
there is `ε₀ > 0` with the following property. The graph data satisfy their bounds on `[sₗ - ε², sᵤ
+ ε²]`, where `sₗ ≤ 0` and `3 / 2 ≤ sᵤ`, and the bound `K` of the correction satisfies `ε K ≤ 1`.
Then for `ε ≤ ε₀` there is a smooth periodic height, equal to the corrected height on the graphs
with parameter in `[sₗ, sᵤ]`, whose derivative along the parameter lies in `[-3 / 2, -1 / 2]` on the
whole lifted section. The graphs lie within `ε² (2 M + 1)` of `1 - s + ε² c₀`, for negative
parameters as well, and the graph `s = 3 / 2` lies below `-1 / 4`. -/
theorem exists_outerExactGraph_height (M : ℝ) (hM : 0 ≤ M) :
    ∃ ε₀ > (0 : ℝ), ∀ {ε K c₀ sₗ sᵤ : ℝ} {Q : Phys → ℝ} {H : Angles × Space → ℝ} {e : Phys → ℝ},
      0 < ε → ε ≤ ε₀ → ε * K ≤ 1 → sₗ ≤ 0 → 3 / 2 ≤ sᵤ →
      OuterExactGraphData M K ε c₀ (sₗ - ε ^ 2) (sᵤ + ε ^ 2) Q H e →
      ∃ height : Phys → ℝ, ContDiff ℝ ∞ height ∧ AcousticPhysicalPeriodic height ∧
        (∀ x, fderiv ℝ height x (1, (0, 0), 0) ∈ Icc (-(3 / 2) : ℝ) (-(1 / 2))) ∧
        (∀ t ∈ Icc sₗ sᵤ, ∀ (θ : Angles) (y : UnitSphere),
          height (t, θ, (y : Space)) = outerExactGraphHeight ε c₀ Q H e (t, θ, (y : Space))) ∧
        (∀ t ∈ Icc sₗ sᵤ, TiltedGraphBound height ε c₀ (2 * M + 1) t) ∧
        ∀ (θ : Angles) (y : UnitSphere), height (3 / 2, θ, (y : Space)) < -(1 / 4 : ℝ) := by
  obtain ⟨D', hD', hext⟩ := exists_outerExact_extension
  obtain ⟨D, hD₀, hD⟩ := exists_abs_deriv_smoothTransition_le
  obtain ⟨ε₁, hε₁, hthr⟩ := exists_outerExactGraph_threshold M hM
  let S := D' * M + (D + 1) * D' + 1
  have hS : 1 ≤ S := by
    have h₁ : 0 ≤ D' * M := mul_nonneg (by linarith only [hD']) hM
    have h₂ : 0 ≤ (D + 1) * D' := mul_nonneg (by linarith only [hD₀]) (by linarith only [hD'])
    simp only [S]
    linarith only [h₁, h₂]
  refine ⟨min ε₁ (1 / (2 * S)), lt_min hε₁ (by positivity), ?_⟩
  intro ε K c₀ sₗ sᵤ Q H e hε hle hεK hsₗ hsᵤ h
  have hε₂ : 0 < ε ^ 2 := pow_pos hε 2
  have hεS : ε * S ≤ 1 / 2 := by
    have h₁ := mul_le_mul_of_nonneg_right (hle.trans (min_le_right _ _))
      (by linarith only [hS] : (0 : ℝ) ≤ S)
    have h₂ : 1 / (2 * S) * S = 1 / 2 := by field_simp
    linarith only [h₁, h₂]
  obtain ⟨Q', hQs, hQp, hQe, hQb, hQt⟩ := hext (A := sₗ) (B := sᵤ) (δ := ε ^ 2) hε₂
    (by linarith only [hsₗ, hsᵤ]) h.Q_smooth h.Q_periodic
  obtain ⟨e', hes, hep, hee, heb, het⟩ := hext (A := sₗ) (B := 0) (δ := ε ^ 2) hε₂ hsₗ
    h.e_smooth h.e_periodic
  have hQb' := hQb M h.Q_bound
  have hQt' (x : Phys) : |ε * fderiv ℝ Q' x (1, (0, 0), 0)| ≤ D' * M := by
    have h₁ := hQt (M / ε) (fun s hs θ y ↦ by
      have h₂ := h.Q_time s hs θ y
      rw [abs_mul, abs_of_pos hε] at h₂
      exact (le_div_iff₀' hε).mpr h₂) x
    rw [abs_mul, abs_of_pos hε]
    refine (mul_le_mul_of_nonneg_left h₁ hε.le).trans_eq ?_
    field_simp
  have hsub {s : ℝ} (hs : s ∈ Icc (sₗ - ε ^ 2) (0 + ε ^ 2)) :
      s ∈ Icc (sₗ - ε ^ 2) (sᵤ + ε ^ 2) ∧ s ≤ ε ^ 2 :=
    ⟨⟨hs.1, by linarith only [hs.2, hsᵤ]⟩, by linarith only [hs.2]⟩
  have heb' := heb K fun s hs θ y ↦ h.e_bound s (hsub hs).1 (hsub hs).2 θ y
  have het' (x : Phys) : |ε ^ 2 * fderiv ℝ e' x (1, (0, 0), 0)| ≤ D' * K := by
    have h₁ := het (K / ε ^ 2) (fun s hs θ y ↦ by
      have h₂ := h.e_time s (hsub hs).1 (hsub hs).2 θ y
      rw [abs_mul, abs_of_pos hε₂] at h₂
      exact (le_div_iff₀' hε₂).mpr h₂) x
    rw [abs_mul, abs_of_pos hε₂]
    refine (mul_le_mul_of_nonneg_left h₁ hε₂.le).trans_eq ?_
    field_simp
  have hval (t : ℝ) (ht : t ∈ Icc sₗ sᵤ) (θ : Angles) (y : UnitSphere) :
      outerExactGraphHeight ε c₀ Q' H e' (t, θ, (y : Space)) =
        outerExactGraphHeight ε c₀ Q H e (t, θ, (y : Space)) := by
    have h₁ : baseFamilyOuterHeight ε c₀ Q' H (t, θ, (y : Space)) =
        baseFamilyOuterHeight ε c₀ Q H (t, θ, (y : Space)) := by
      simp only [baseFamilyOuterHeight, hQe t ht θ y]
    rcases le_or_gt 0 t with h₀ | h₀
    · rw [outerExactGraphHeight_eq h₀, outerExactGraphHeight_eq h₀, h₁]
    · simp only [outerExactGraphHeight, h₁, hee t ⟨ht.1, h₀.le⟩ θ y]
  have hsub' {t : ℝ} (ht : t ∈ Icc sₗ sᵤ) : t ∈ Icc (sₗ - ε ^ 2) (sᵤ + ε ^ 2) :=
    ⟨by linarith only [ht.1, hε₂], by linarith only [ht.2, hε₂]⟩
  have h32 : (3 / 2 : ℝ) ∈ Icc sₗ sᵤ := ⟨by linarith only [hsₗ], hsᵤ⟩
  obtain ⟨-, -, -, hbd, hstop⟩ := hthr hε (hle.trans (min_le_left _ _)) hεK (hsub' h32) h
  refine ⟨outerExactGraphHeight ε c₀ Q' H e', ?_, ?_, fun x ↦ ?_, hval, fun t ht θ y ↦ ?_,
    fun θ y ↦ ?_⟩
  · exact (contDiff_baseFamilyOuterHeight ε c₀ hQs h.H_smooth).sub
      (contDiff_const.mul (((contDiff_outerExactGraphCutoff ε).comp contDiff_fst).mul hes))
  · intro i x
    have h₁ : (x + acousticPhysicalAnglePeriod i).1 = x.1 := by simp [acousticPhysicalAnglePeriod]
    have h₂ := acousticPhysicalPeriodic_baseFamilyOuterHeight ε c₀ hQp h.H_periodic i x
    simp only [outerExactGraphHeight, h₁, h₂, hep i x]
  · have hK : K ≤ D' * K := le_mul_of_one_le_left h.size_nonneg hD'
    have h₁ := abs_outerExactGraphHeight_time_le (c₀ := c₀) hQs h.H_smooth hes hε
      (h.size_nonneg.trans hK) hD x (hQt' x) (fun _ ↦ (heb' x).trans hK) fun _ ↦ het' x
    have h₂ : ε ^ 2 * ((D + 1) * (D' * K)) = ε * ((D + 1) * D') * (ε * K) := by ring
    have h₃ : ε * ((D + 1) * D') * (ε * K) ≤ ε * ((D + 1) * D') * 1 :=
      mul_le_mul_of_nonneg_left hεK (mul_nonneg hε.le
        (mul_nonneg (by linarith only [hD₀]) (by linarith only [hD'])))
    have h₄ : ε * (D' * M) + ε * ((D + 1) * D') ≤ ε * S := by
      simp only [S]
      linarith only [hε]
    have h₅ := abs_le.mp (h₁.trans (show _ ≤ 1 / 2 by linarith only [h₂, h₃, h₄, hεS]))
    exact ⟨by linarith only [h₅.1], by linarith only [h₅.2]⟩
  · rw [hval t ht θ y]
    exact hbd t (hsub' ht) θ y
  · rw [hval _ h32 θ y]
    exact hstop θ y

end NLW
