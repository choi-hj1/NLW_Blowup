module

public import NLW.Radial.PrincipalSmallDensity
public import NLW.Radial.PrincipalSmallRotation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Density ratios and weight multipliers for the full average

Lemma B.1(iii). The average `Π_τ` is used on fields multiplied by `√ρ_c`. This file prepares the
conjugation. Let `ρ` be smooth and positive with logarithmic gradient on the sphere at most `Λ`, and
`3 Λ |τ| ≤ 1`. Then the two ratios of `√ρ` at a point and at its image under a rotation with vector
`τ v / S`, `|v| ≤ 1`, differ from one by at most `6 Λ |τ|`. The file also defines multiplication by
`√ρ` and by `1 / √ρ` on `L²` and proves that they cancel. The full average is constructed and
estimated in `NLW.Radial.PrincipalSmallFullAverage`.
-/

public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NLW

variable {S : ℝ} {ρ : Space → ℝ} {Λ : ℝ}

section Ratio

private theorem exp_change {f f' : ℝ → ℝ} {L τ : ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hb : ∀ t, |f' t| ≤ L) (hL : L * |τ| ≤ 1) :
    |Real.exp (f 0 - f τ) - 1| ≤ 2 * L * |τ| ∧ |Real.exp (f τ - f 0) - 1| ≤ 2 * L * |τ| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
    (fun s _ => (hf s).hasDerivWithinAt) (fun s _ => hb s) convex_univ (mem_univ 0) (mem_univ τ)
  rw [sub_zero] at h
  have h₁ : |f τ - f 0| ≤ L * |τ| := h
  have h₂ : |f 0 - f τ| ≤ L * |τ| := by rwa [abs_sub_comm]
  constructor
  · exact (Real.abs_exp_sub_one_le (h₂.trans hL)).trans (by linarith only [h₂])
  · exact (Real.abs_exp_sub_one_le (h₁.trans hL)).trans (by linarith only [h₁])

private theorem sqrt_eq_exp {a : ℝ} (ha : 0 < a) : Real.sqrt a = Real.exp (Real.log a / 2) := by
  rw [Real.exp_half, Real.exp_log ha]

/-- The relative change of the density `√ρ` under a rotation with vector `τ v / S`, `|v| ≤ 1`, when the
logarithmic gradient of `ρ` on the sphere is at most `Λ` and `3 Λ |τ| ≤ 1`. -/
theorem abs_smallDensity_ratio_sub_le (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ y, 0 < ρ y)
    (hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient S ρ y‖ ≤ Λ) {τ : ℝ} (hτ : 3 * Λ * |τ| ≤ 1)
    (v : SmallVector) (y : UnitSphere) :
    |Real.sqrt (ρ y) * (Real.sqrt (ρ ((smallExpFlow S v).map τ y)))⁻¹ - 1| ≤ 6 * Λ * |τ| ∧
      |(Real.sqrt (ρ y))⁻¹ * Real.sqrt (ρ ((smallExpFlow S v).map τ y)) - 1| ≤ 6 * Λ * |τ| := by
  let φ := fun t => (smallExpFlow S v).map t y
  let f : ℝ → ℝ := fun t => Real.log (ρ (φ t)) / 2
  let w := fun (k : Fin 3) (t : ℝ) =>
    (2 * ρ (φ t))⁻¹ * scaledAngularWord S [(k, k + 1)] ρ (φ t)
  have hw (k : Fin 3) (t : ℝ) : |w k t| ≤ Λ :=
    ((smallOuterGeometry S 0 hρ hpos hΛ).bounded (some (some k))).bound (0, 0, φ t)
  have hv (k : Fin 3) : |(v : Space) k| ≤ 1 :=
    (PiLp.norm_apply_le (v : Space) k).trans (mem_closedBall_zero_iff.1 v.2)
  have hf (t : ℝ) : HasDerivAt f (∑ k : Fin 3, (v : Space) (k + 2) * w k t) t := by
    refine (((hasDerivAt_smallExpFlow S hρ v y t).log (hpos _).ne').div_const 2).congr_deriv ?_
    rw [Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := (hpos (φ t)).ne'
    change (v : Space) (k + 2) * scaledAngularWord S [(k, k + 1)] ρ (φ t) / ρ (φ t) / 2 =
      (v : Space) (k + 2) * ((2 * ρ (φ t))⁻¹ * scaledAngularWord S [(k, k + 1)] ρ (φ t))
    field_simp
  have hb (t : ℝ) : |∑ k : Fin 3, (v : Space) (k + 2) * w k t| ≤ 3 * Λ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ Λ
      fun k _ => ?_).trans_eq ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hv _)).trans (hw k t)
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
  have h := exp_change hf hb hτ
  have h₀ : f 0 = Real.log (ρ y) / 2 := by
    change Real.log (ρ ((smallExpFlow S v).map 0 y)) / 2 = _
    rw [(smallExpFlow S v).map_zero]
  rw [Real.exp_sub, Real.exp_sub, h₀, ← sqrt_eq_exp (hpos _), ← sqrt_eq_exp (hpos _)] at h
  rw [← div_eq_mul_inv, inv_mul_eq_div]
  exact ⟨h.1.trans_eq (by ring), h.2.trans_eq (by ring)⟩

end Ratio

section Weight

private theorem exists_bounds (hρ : Continuous ρ) (hpos : ∀ y, 0 < ρ y) : ∃ C,
    SmallBounded (fun z : SmallLine => Real.sqrt (ρ z.2.2)) C ∧
      SmallBounded (fun z : SmallLine => (Real.sqrt (ρ z.2.2))⁻¹) C := by
  have h₁ : Continuous fun y : UnitSphere => Real.sqrt (ρ y) :=
    Real.continuous_sqrt.comp (hρ.comp continuous_subtypeVal)
  have h₂ : Continuous fun y : UnitSphere => (Real.sqrt (ρ y))⁻¹ :=
    h₁.inv₀ fun y => (Real.sqrt_pos.2 (hpos _)).ne'
  obtain ⟨C₁, hC₁⟩ := isCompact_univ.exists_bound_of_continuousOn h₁.continuousOn
  obtain ⟨C₂, hC₂⟩ := isCompact_univ.exists_bound_of_continuousOn h₂.continuousOn
  have hy : Continuous fun z : SmallLine => z.2.2 := continuous_snd.comp continuous_snd
  exact ⟨max C₁ C₂, ⟨(h₁.comp hy).measurable, fun z =>
    (hC₁ z.2.2 (mem_univ _)).trans (le_max_left _ _)⟩, ⟨(h₂.comp hy).measurable, fun z =>
      (hC₂ z.2.2 (mem_univ _)).trans (le_max_right _ _)⟩⟩

/-- Multiplication by `√ρ` on the extended outer interval. -/
noncomputable def smallWeightMul (S : ℝ) (hρ : Continuous ρ) (hpos : ∀ y, 0 < ρ y) :
    Lp ℝ 2 (smallLineMeasure S) →L[ℝ] Lp ℝ 2 (smallLineMeasure S) :=
  smallMul _ (exists_bounds hρ hpos).choose_spec.1

/-- Multiplication by `1 / √ρ` on the extended outer interval. -/
noncomputable def smallWeightInv (S : ℝ) (hρ : Continuous ρ) (hpos : ∀ y, 0 < ρ y) :
    Lp ℝ 2 (smallLineMeasure S) →L[ℝ] Lp ℝ 2 (smallLineMeasure S) :=
  smallMul _ (exists_bounds hρ hpos).choose_spec.2

variable (hρ : Continuous ρ) (hpos : ∀ y, 0 < ρ y)

theorem smallWeightMul_ae (u : Lp ℝ 2 (smallLineMeasure S)) : smallWeightMul S hρ hpos u
    =ᵐ[smallLineMeasure S] fun z => Real.sqrt (ρ z.2.2) * u z := by
  unfold smallWeightMul
  exact smallMul_ae _ u

theorem smallWeightInv_ae (u : Lp ℝ 2 (smallLineMeasure S)) : smallWeightInv S hρ hpos u
    =ᵐ[smallLineMeasure S] fun z => (Real.sqrt (ρ z.2.2))⁻¹ * u z := by
  unfold smallWeightInv
  exact smallMul_ae _ u

/-- The two multiplications are inverse to each other. -/
theorem smallWeightMul_inv (u : Lp ℝ 2 (smallLineMeasure S)) :
    smallWeightMul S hρ hpos (smallWeightInv S hρ hpos u) = u := by
  apply Lp.ext
  filter_upwards [smallWeightMul_ae hρ hpos (smallWeightInv S hρ hpos u),
    smallWeightInv_ae hρ hpos u] with z h₁ h₂
  rw [h₁, h₂, mul_inv_cancel_left₀ (Real.sqrt_pos.2 (hpos _)).ne']

private theorem weight_flow (φ : SmallPointFlow SmallLine (smallLineMeasure S))
    (h : ∀ t z, (φ.map t z).2.2 = z.2.2) (t : ℝ) (u : Lp ℝ 2 (smallLineMeasure S)) :
    φ.lpFlow.act t (smallWeightMul S hρ hpos u) = smallWeightMul S hρ hpos (φ.lpFlow.act t u) ∧
      φ.lpFlow.act t (smallWeightInv S hρ hpos u) =
        smallWeightInv S hρ hpos (φ.lpFlow.act t u) := by
  unfold smallWeightMul smallWeightInv
  exact ⟨smallMul_lpFlow_comm φ _ (fun t z => by rw [h]) t u,
    smallMul_lpFlow_comm φ _ (fun t z => by rw [h]) t u⟩

end Weight

end NLW
