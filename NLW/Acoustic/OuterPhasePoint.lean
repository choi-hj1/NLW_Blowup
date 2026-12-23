module

public import NLW.Acoustic.OuterPhaseWave
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The bounds of the phase at one point

Theorem 2 (Section 6.4). If the first two derivatives of the profile are those of a radial function
and of at most `4 M` waves of the sizes `OuterPhaseWaveSize`, up to an error `η`, this file bounds
the first and second derivatives of the profile at the point in terms of `c`, `Λ`, `δ` and `η`. The
inequalities of (2.7), (2.8) and (2.9) are derived from these bounds in `OuterPhaseBounds`.
-/

public section

noncomputable section

open Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space

variable {ι : Type*} {J ε η g₁ g₂ c Λ M δ κ : ℝ} {s : Finset ι} {w : ι → OuterPhaseWave}
  {G : Profile → ℝ} {n : UnitSphere}

namespace OuterPhaseLeading

/-- The first derivatives in `a` and on the sphere. -/
theorem slow_le (h : OuterPhaseLeading J ε η g₁ g₂ s w G κ n) (hw : OuterPhaseWaveSize c Λ M δ s w)
    (hc : 0 ≤ c) (hΛ : 1 ≤ Λ) (hM : 0 < M) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    |fderiv ℝ G (0, κ, (n : Space)) (1, 0, 0)| ≤ ε * (4 * (c ^ 2 * δ / Λ ^ (7 / 2 : ℝ)) + η) ∧
      ‖phaseGraphAngularGradient J G 0 κ n‖ ≤ ε * (4 * (c ^ 2 * δ / Λ ^ (5 / 2 : ℝ)) + η) := by
  have hΛ₀ : 0 < Λ := one_pos.trans_le hΛ
  have hn₀ : ⟪(n : Space), (0 : Space)⟫_ℝ = 0 := inner_zero_right _
  constructor
  · have h₁ := h.slow_first 1 0 hn₀
    have h₂ := (hw.first_le hc hΛ hM hδ 0).1
    simp only [smul_zero, abs_one, norm_zero, add_zero, mul_one] at h₁
    set S := ∑ i ∈ s, (w i).first * (w i).phase 1 0 0
    have h₃ := abs_sub_abs_le_abs_sub (fderiv ℝ G (0, κ, (n : Space)) (1, 0, 0)) (ε * S)
    have h₄ : |ε * S| ≤ ε * (4 * (c ^ 2 * δ / Λ ^ (7 / 2 : ℝ))) := by
      rw [abs_mul, abs_of_nonneg hε]
      exact mul_le_mul_of_nonneg_left h₂ hε
    rw [mul_add]
    linarith only [h₁, h₃, h₄]
  · refine norm_phaseGraphAngularGradient_le_of_tangent (by positivity)
      (h.regular.differentiableAt (by norm_num)) fun v hv ↦ ?_
    have h₁ := h.slow_first 0 v hv
    have h₂ := (hw.first_le hc hΛ hM hδ v).2
    simp only [abs_zero, zero_add] at h₁
    set S := ∑ i ∈ s, (w i).first * (w i).phase 0 0 v
    have h₃ := abs_sub_abs_le_abs_sub (fderiv ℝ G (0, κ, (n : Space)) (0, 0, J⁻¹ • v)) (ε * S)
    have h₄ : |ε * S| ≤ ε * (4 * (c ^ 2 * δ / Λ ^ (5 / 2 : ℝ) * ‖v‖)) := by
      rw [abs_mul, abs_of_nonneg hε]
      exact mul_le_mul_of_nonneg_left h₂ hε
    calc _ ≤ ε * (4 * (c ^ 2 * δ / Λ ^ (5 / 2 : ℝ) * ‖v‖)) + ε * η * ‖v‖ := by
          linarith only [h₁, h₃, h₄]
      _ = _ := by ring

/-- The second derivatives in `a` and on the sphere. -/
theorem slow_second_le (h : OuterPhaseLeading J ε η g₁ g₂ s w G κ n)
    (hw : OuterPhaseWaveSize c Λ M δ s w) (hc : 0 ≤ c) (hΛ : 1 ≤ Λ) (hM : 0 < M) (hδ : 0 ≤ δ)
    (hη : 0 ≤ η) :
    let Ga := fun q ↦ fderiv ℝ G q (1, 0, 0)
    |fderiv ℝ Ga (0, κ, (n : Space)) (1, 0, 0)| ≤ 4 * (c ^ 3 * δ / Λ ^ (7 / 2 : ℝ)) + η ∧
      ‖phaseGraphAngularGradient J Ga 0 κ n‖ ≤ 4 * (c ^ 3 * δ / Λ ^ (5 / 2 : ℝ)) + η ∧
      ∀ Y e : Space, ⟪(n : Space), Y⟫_ℝ = 0 → ⟪(n : Space), e⟫_ℝ = 0 →
        |⟪rayGeomHess J G 0 κ n Y, e⟫_ℝ| ≤
          (4 * (c ^ 3 * δ / Λ ^ (3 / 2 : ℝ)) + 2 * η) * ‖Y‖ * ‖e‖ := by
  intro Ga
  have hΛ₀ : 0 < Λ := one_pos.trans_le hΛ
  have hn₀ : ⟪(n : Space), (0 : Space)⟫_ℝ = 0 := inner_zero_right _
  refine ⟨?_, ?_, fun Y e hY he ↦ ?_⟩
  · have h₁ := h.second 1 0 1 0 0 hn₀
    have h₂ := (hw.second_le hc hΛ hM hδ 0 0).1
    simp only [smul_zero, abs_one, abs_zero, norm_zero, add_zero, zero_add, mul_one, mul_zero] at h₁
    rw [fderiv_outerPhase_first h.regular]
    have h₃ := abs_sub_abs_le_abs_sub (outerPhaseSecond G (0, κ, (n : Space)) (1, 0, 0) (1, 0, 0))
      (∑ i ∈ s, (w i).second * ((w i).phase 1 0 0 * (w i).phase 1 0 0))
    linarith only [h₁, h₂, h₃]
  · refine norm_outerPhase_gradient_slow_le (by positivity) h.regular fun v hv ↦ ?_
    have h₁ := h.second 0 0 1 0 v hv
    have h₂ := (hw.second_le hc hΛ hM hδ v 0).2.1
    simp only [abs_one, abs_zero, add_zero, zero_add, mul_one, mul_zero] at h₁
    have h₃ := abs_sub_abs_le_abs_sub
      (outerPhaseSecond G (0, κ, (n : Space)) (0, 0, J⁻¹ • v) (1, 0, 0))
      (∑ i ∈ s, (w i).second * ((w i).phase 0 0 v * (w i).phase 1 0 0))
    calc _ ≤ 4 * (c ^ 3 * δ / Λ ^ (5 / 2 : ℝ) * ‖v‖) + η * ‖v‖ := by linarith only [h₁, h₂, h₃]
      _ = _ := by ring
  · have h₁ := h.hessian Y e hY he
    have h₂ := (hw.second_le hc hΛ hM hδ Y e).2.2
    have h₃ := abs_sub_abs_le_abs_sub ⟪rayGeomHess J G 0 κ n Y, e⟫_ℝ
      (∑ i ∈ s, (w i).second * ((w i).phase 0 0 Y * (w i).phase 0 0 e))
    have h₄ : 0 ≤ η * (‖Y‖ * ‖e‖) := by positivity
    calc _ ≤ 4 * (c ^ 3 * δ / Λ ^ (3 / 2 : ℝ) * (‖Y‖ * ‖e‖)) + 2 * η * (‖Y‖ * ‖e‖) := by
          linarith only [h₁, h₂, h₃, h₄]
      _ = _ := by ring

/-- The velocity and its derivatives. -/
theorem radial_le (h : OuterPhaseLeading J ε η g₁ g₂ s w G κ n) (hw : OuterPhaseWaveSize c Λ M δ s w)
    (hc : 0 ≤ c) (hΛ : 1 ≤ Λ) (hM : 0 < M) (hδ : 0 ≤ δ) (hη : 0 ≤ η) :
    let R := phaseGraphRadial G
    let q : Profile := (0, κ, (n : Space))
    |R q - 2 * g₁| ≤ 2 * η ∧ |fderiv ℝ R q (0, 1, 0) - 2 * g₂| ≤ 8 * (c ^ 2 * δ) + 2 * η ∧
      |fderiv ℝ R q (1, 0, 0)| ≤ 8 * (c ^ 2 * δ / Λ ^ 2) + 2 * η ∧
      ‖phaseGraphAngularGradient J R 0 κ n‖ ≤ 8 * (c ^ 2 * δ / Λ) + 2 * η := by
  intro R q
  have hΛ₀ : 0 < Λ := one_pos.trans_le hΛ
  have hn₀ : ⟪(n : Space), (0 : Space)⟫_ℝ = 0 := inner_zero_right _
  obtain ⟨w₁, w₂, -⟩ := hw.radial_le hc hΛ hM hδ 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h₁ := h.radial_first
    change |2 * fderiv ℝ G q (0, 1, 0) - 2 * g₁| ≤ _
    rw [← mul_sub, abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left h₁ zero_le_two
  · have h₁ := h.second 0 1 0 1 0 hn₀
    simp only [smul_zero, abs_one, abs_zero, norm_zero, add_zero, zero_add, mul_one] at h₁
    rw [fderiv_outerPhase_radial h.regular, ← mul_sub, abs_mul, abs_two]
    have h₃ := abs_add_le (outerPhaseSecond G q (0, 1, 0) (0, 1, 0) -
      (g₂ + ∑ i ∈ s, (w i).second * ((w i).phase 0 1 0 * (w i).phase 0 1 0)))
      (∑ i ∈ s, (w i).second * ((w i).phase 0 1 0 * (w i).phase 0 1 0))
    rw [show ∀ a b d : ℝ, a - (b + d) + d = a - b from fun a b d ↦ by ring] at h₃
    linarith only [h₁, h₃, w₁]
  · have h₁ := h.second 1 0 0 1 0 hn₀
    simp only [smul_zero, abs_one, abs_zero, norm_zero, add_zero, zero_add, mul_one, mul_zero] at h₁
    rw [fderiv_outerPhase_radial h.regular, abs_mul, abs_two]
    have h₃ := abs_sub_abs_le_abs_sub (outerPhaseSecond G q (1, 0, 0) (0, 1, 0))
      (∑ i ∈ s, (w i).second * ((w i).phase 1 0 0 * (w i).phase 0 1 0))
    linarith only [h₁, h₃, w₂]
  · refine norm_outerPhase_gradient_radial_le (by positivity) h.regular fun v hv ↦ ?_
    have h₁ := h.second 0 0 0 1 v hv
    have w₃ := (hw.radial_le hc hΛ hM hδ v).2.2
    simp only [abs_one, abs_zero, add_zero, zero_add, mul_one, mul_zero] at h₁
    have h₃ := abs_sub_abs_le_abs_sub (outerPhaseSecond G q (0, 0, J⁻¹ • v) (0, 1, 0))
      (∑ i ∈ s, (w i).second * ((w i).phase 0 0 v * (w i).phase 0 1 0))
    rw [abs_mul, abs_two]
    calc _ ≤ 2 * (4 * (c ^ 2 * δ / Λ * ‖v‖) + η * ‖v‖) := by linarith only [h₁, h₃, w₃]
      _ = _ := by ring

end OuterPhaseLeading

end NLW
