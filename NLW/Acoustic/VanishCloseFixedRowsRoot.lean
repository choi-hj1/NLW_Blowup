module

public import NLW.Acoustic.VanishCloseFixedRowsJets
public import NLW.Acoustic.VanishCloseFixedRowsUniform
public import NLW.Scalar.GraphMetricGradientSaturation

import NLW.Acoustic.VanishCloseFixedRowsMetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The root of a metric relative to the bracket

Appendix B.4. The symbol `(1 + (2 π)² ⟨A ξ, ξ⟩) ^ (1 / 2)` of the metric root is the bracket `Λ`
times `⟨A d, d⟩ ^ (1 / 2)` in the direction `d = 2 π ξ / Λ`, corrected for `|d| < 1`. The second
factor has order zero. Its Fourier coefficients in the position decay rapidly, and their dependence
on the frequency gains one power of the bracket.

* `fixedRowsDirection`: the direction, with its elementary estimates.
* `fixedRowsRootShift`, `exists_fixedRowsRootShift_bounds`: the Fourier coefficients.
* `graphMetricRoot_eq_fixedRows`: the factorization of the symbol.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace

namespace NLW

local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)

section Direction

/-- The direction `2 π ξ / Λ`, of norm less than one. -/
@[expose] def fixedRowsDirection (ξ : Space) : Space := (2 * Real.pi / Λ ξ) • ξ

theorem norm_fixedRowsDirection_sq (ξ : Space) :
    ‖fixedRowsDirection ξ‖ ^ 2 = 1 - (Λ ξ)⁻¹ ^ 2 := by
  have h₁ := fixedRows_bracket_pos ξ
  have h₂ := fixedRows_bracket_sq ξ
  rw [fixedRowsDirection, norm_smul, Real.norm_of_nonneg (div_nonneg Real.two_pi_pos.le h₁.le)]
  field_simp
  linear_combination -h₂

theorem norm_fixedRowsDirection_le (ξ : Space) : ‖fixedRowsDirection ξ‖ ≤ 1 := by
  have h := norm_fixedRowsDirection_sq ξ
  have h₁ := sq_nonneg (Λ ξ)⁻¹
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp (by linarith)

/-- The direction depends on the frequency with a gain of one power of the bracket at either of the two
frequencies. -/
theorem norm_fixedRowsDirection_sub_le (ξ η : Space) :
    ‖fixedRowsDirection ξ - fixedRowsDirection η‖ ≤ 4 * Real.pi * ‖ξ - η‖ * (Λ η)⁻¹ := by
  have h₁ := fixedRows_bracket_pos ξ
  have h₂ := fixedRows_bracket_pos η
  have hπ := Real.pi_pos
  have e : fixedRowsDirection ξ - fixedRowsDirection η =
      (2 * Real.pi / Λ η) • (ξ - η) + ((Λ η - Λ ξ) / Λ η) • fixedRowsDirection ξ := by
    have h₃ : 2 * Real.pi / Λ ξ = 2 * Real.pi / Λ η + (Λ η - Λ ξ) / Λ η * (2 * Real.pi / Λ ξ) := by
      field_simp
      ring
    rw [fixedRowsDirection, fixedRowsDirection, smul_smul, smul_sub]
    nth_rewrite 1 [h₃]
    rw [add_smul]
    abel
  have h₄ := abs_fixedRows_bracket_sub_le η ξ
  rw [norm_sub_rev] at h₄
  have hn := norm_nonneg (ξ - η)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_div,
    abs_of_pos h₂]
  calc
    _ ≤ 2 * Real.pi / Λ η * ‖ξ - η‖ + 2 * Real.pi * ‖ξ - η‖ / Λ η * 1 := by
      refine add_le_add le_rfl (mul_le_mul (div_le_div_of_nonneg_right h₄ h₂.le)
        (norm_fixedRowsDirection_le ξ) (norm_nonneg _) (by positivity))
    _ = _ := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring

/-- The direction is close to the unit vector at high frequency. -/
theorem norm_fixedRowsDirection_sub_unit_le {ξ : Space} (hξ : ξ ≠ 0) :
    ‖fixedRowsDirection ξ - ‖ξ‖⁻¹ • ξ‖ ≤ (Λ ξ)⁻¹ ^ 2 := by
  have h₁ := fixedRows_bracket_pos ξ
  have hn := norm_pos_iff.mpr hξ
  have h₂ := norm_fixedRowsDirection_sq ξ
  have h₃ := norm_fixedRowsDirection_le ξ
  have h₄ : ‖fixedRowsDirection ξ‖ = 2 * Real.pi / Λ ξ * ‖ξ‖ := by
    rw [fixedRowsDirection, norm_smul, Real.norm_of_nonneg (div_nonneg Real.two_pi_pos.le h₁.le)]
  have e : fixedRowsDirection ξ - ‖ξ‖⁻¹ • ξ = (2 * Real.pi / Λ ξ * ‖ξ‖ - 1) • (‖ξ‖⁻¹ • ξ) := by
    rw [smul_smul, sub_mul, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one, one_mul, sub_smul,
      fixedRowsDirection]
  rw [e, norm_smul, fixedRows_direction_norm hξ, mul_one, ← h₄, Real.norm_eq_abs,
    abs_of_nonpos (by linarith)]
  nlinarith [norm_nonneg (fixedRowsDirection ξ)]

end Direction

section Root

variable {κ : ℝ} {A : Space → Space →L[ℝ] Space}

/-- For the identity the root is one. -/
theorem fixedRowsRoot_eq_one (hκ : 0 < κ) (hκ₁ : κ ≤ 1) {y : Space} (d : Space)
    (hA : A y = ContinuousLinearMap.id ℝ Space) : fixedRowsRoot κ A d y = 1 := by
  have h : vanishCloseQuad (A y) d = 1 := by
    rw [vanishCloseQuad, hA, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
    ring
  rw [fixedRowsRoot, h, fixedRowsFloor_eq hκ (by linarith), Real.sqrt_one]

theorem contDiff_fixedRowsRoot (hκ : 0 < κ) {n : ℕ∞} (hA : ContDiff ℝ n A) (d : Space) :
    ContDiff ℝ n (fixedRowsRoot κ A d) :=
  (((contDiff_fixedRowsFloor κ).of_le (by exact_mod_cast le_top)).comp
    (((hA.clm_apply contDiff_const).inner ℝ contDiff_const).add contDiff_const)).sqrt
      fun _ ↦ (fixedRowsFloor_pos hκ _).ne'

/-- The Fourier coefficients in the position of the root in the direction of the frequency, minus one. -/
@[expose] def fixedRowsRootShift (κ : ℝ) (A : Space → Space →L[ℝ] Space) (z ξ : Space) : ℂ :=
  𝓕 (fun y ↦ ((fixedRowsRoot κ A (fixedRowsDirection ξ) y - 1 : ℝ) : ℂ)) z

theorem continuous_fixedRowsDirection : Continuous fixedRowsDirection := by
  have h : Continuous Λ := by
    unfold scalarBracketFrequency
    fun_prop
  exact (continuous_const.div h fun ξ ↦ (fixedRows_bracket_pos ξ).ne').smul continuous_id

theorem measurable_fixedRowsRootShift (hA : Continuous A) :
    Measurable (uncurry (fixedRowsRootShift κ A)) := by
  have hq : Continuous fun w : (Space × Space) × Space ↦
      vanishCloseQuad (A w.2) (fixedRowsDirection w.1.2) := by
    have hd : Continuous fun w : (Space × Space) × Space ↦ fixedRowsDirection w.1.2 :=
      continuous_fixedRowsDirection.comp continuous_fst.snd
    exact (((hA.comp continuous_snd).clm_apply hd).inner hd).add
      (continuous_const.sub (hd.norm.pow 2))
  have hr : Continuous fun w : (Space × Space) × Space ↦
      ((fixedRowsRoot κ A (fixedRowsDirection w.1.2) w.2 - 1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      ((((contDiff_fixedRowsFloor κ).continuous.comp hq).sqrt).sub continuous_const)
  have hc : Continuous fun w : (Space × Space) × Space ↦
      (Real.fourierChar (-⟪w.2, w.1.1⟫_ℝ) : ℂ) *
        ((fixedRowsRoot κ A (fixedRowsDirection w.1.2) w.2 - 1 : ℝ) : ℂ) :=
    (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
      (continuous_snd.inner continuous_fst.fst).neg)).mul hr
  have h := (hc.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Space))).measurable
  have e : uncurry (fixedRowsRootShift κ A) = fun w : Space × Space ↦ ∫ y,
      (Real.fourierChar (-⟪y, w.1⟫_ℝ) : ℂ) *
        ((fixedRowsRoot κ A (fixedRowsDirection w.2) y - 1 : ℝ) : ℂ) := funext fun w ↦
    Real.fourier_eq (fun y ↦ ((fixedRowsRoot κ A (fixedRowsDirection w.2) y - 1 : ℝ) : ℂ)) w.1
  rw [e]
  exact h

end Root

/-- Appendix B.4: the Fourier coefficients of the root decay rapidly, with a gain of one power of
the bracket for differences in the frequency. The constant depends only on `κ`, the radius `r` and
the bound `L` of the metric. -/
theorem exists_fixedRowsRootShift_bounds {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (r L : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ A : Space → Space →L[ℝ] Space, FixedRowsJets L A →
      (∀ y, r ≤ ‖y‖ → A y = ContinuousLinearMap.id ℝ Space) →
      (∀ y v, κ / 2 * ‖v‖ ^ 2 ≤ ⟪A y v, v⟫_ℝ) →
        FixedRowsAmp C (fixedRowsRootShift κ A) ∧
          ∀ z ξ η, ‖fixedRowsRootShift κ A z ξ - fixedRowsRootShift κ A z η‖ ≤
            C * (‖ξ - η‖ * (Λ η)⁻¹) * (J z ^ (8 : ℕ))⁻¹ := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_fixedRowsRoot_jets hκ L (Θ := id) fun t _ ↦ contDiffAt_id
  obtain ⟨C₂, hC₂, h₂⟩ := exists_fixedRowsRoot_sub_jets hκ L
  obtain ⟨C₃, hC₃, h₃⟩ := exists_fixedRows_fourier_decay r
  have hofR : ‖Complex.ofRealCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [Complex.ofRealCLM_apply, Complex.norm_real, one_mul]
  refine ⟨C₃ * (C₁ + 1) + C₃ * (C₂ * (4 * Real.pi)), by positivity, fun A hA hAr hAκ ↦ ?_⟩
  have hq (ξ y : Space) : κ / 2 ≤ vanishCloseQuad (A y) (fixedRowsDirection ξ) :=
    le_vanishCloseQuad_of_le (by linarith) (norm_fixedRowsDirection_le ξ) (hAκ y _)
  have hR (ξ : Space) : FixedRowsJets (C₁ + 1) fun y ↦
      ((fixedRowsRoot κ A (fixedRowsDirection ξ) y - 1 : ℝ) : ℂ) := by
    have h := ((h₁ A hA _ (norm_fixedRowsDirection_le ξ)).sub (.const 1)).clm Complex.ofRealCLM hofR
    rw [one_mul, norm_one] at h
    exact h
  have hRs (ξ y : Space) (hy : r ≤ ‖y‖) :
      ((fixedRowsRoot κ A (fixedRowsDirection ξ) y - 1 : ℝ) : ℂ) = 0 := by
    rw [fixedRowsRoot_eq_one hκ hκ₁ _ (hAr y hy), sub_self, Complex.ofReal_zero]
  refine ⟨⟨measurable_fixedRowsRootShift hA.smooth.continuous, fun z ξ ↦ ?_⟩, fun z ξ η ↦ ?_⟩
  · refine (h₃ _ _ (hR ξ).smooth (hRs ξ) (hR ξ).bound z).trans
      (mul_le_mul_of_nonneg_right ?_ (fixedRows_inv_nonneg z 8))
    exact le_add_of_nonneg_right (by positivity)
  · have hAA : FixedRowsJets 0 fun y ↦ A y - A y := by
      have h := FixedRowsJets.const (0 : Space →L[ℝ] Space)
      rw [norm_zero] at h
      simpa only [sub_self] using h
    have hd := (h₂ A A hA hA 0 hAA (fixedRowsDirection ξ) (fixedRowsDirection η)
      (norm_fixedRowsDirection_le ξ) (norm_fixedRowsDirection_le η) (hq ξ) (hq η)).clm
        Complex.ofRealCLM hofR
    rw [one_mul, zero_add] at hd
    have hi (ξ : Space) := (Real.fourierIntegral_convergent_iff z).2
      ((hR ξ).smooth.continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_fixedRows (hRs ξ)) (μ := volume))
    have e : fixedRowsRootShift κ A z ξ - fixedRowsRootShift κ A z η =
        𝓕 (fun y ↦ Complex.ofRealCLM (fixedRowsRoot κ A (fixedRowsDirection ξ) y -
          fixedRowsRoot κ A (fixedRowsDirection η) y)) z := by
      rw [fixedRowsRootShift, fixedRowsRootShift, Real.fourier_eq, Real.fourier_eq, Real.fourier_eq,
        ← integral_sub (hi ξ) (hi η)]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [← smul_sub, Complex.ofRealCLM_apply]
      congr 1
      push_cast
      ring
    rw [e]
    have h := h₃ _ _ hd.smooth (fun y hy ↦ by
      rw [fixedRowsRoot_eq_one hκ hκ₁ _ (hAr y hy), fixedRowsRoot_eq_one hκ hκ₁ _ (hAr y hy), sub_self,
        map_zero]) hd.bound z
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (fixedRows_inv_nonneg z 8))
    have h₄ := mul_le_mul_of_nonneg_left (norm_fixedRowsDirection_sub_le ξ η) (mul_nonneg hC₃ hC₂)
    have h₅ : 0 ≤ ‖ξ - η‖ * (Λ η)⁻¹ :=
      mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (fixedRows_bracket_pos η).le)
    calc
      _ = C₃ * C₂ * ‖fixedRowsDirection ξ - fixedRowsDirection η‖ := by ring
      _ ≤ _ := h₄
      _ = C₃ * (C₂ * (4 * Real.pi)) * (‖ξ - η‖ * (Λ η)⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) h₅

section Factorization

variable {κ : ℝ} {A : Space → Space →L[ℝ] Space} {b : Fin 3 → Fin 3 → Space → ℝ}

theorem graphMetricExteriorRoot_eq_bracket (ξ : Space) : graphMetricExteriorRoot ξ = Λ ξ := by
  rw [graphMetricExteriorRoot, scalarBracketFrequency, EuclideanSpace.real_norm_sq_eq]

/-- The symbol of the metric root is the bracket times the root in the direction of the frequency. -/
theorem graphMetricRoot_eq_fixedRows (hκ : 0 < κ) (hκ₁ : κ ≤ 1) {y : Space}
    (hb : ∀ i j, b i j y = A y (EuclideanSpace.single j 1) i)
    (hA : ∀ v, κ / 2 * ‖v‖ ^ 2 ≤ ⟪A y v, v⟫_ℝ) (ξ : Space) :
    graphMetricRoot b y ξ = Λ ξ * fixedRowsRoot κ A (fixedRowsDirection ξ) y := by
  have h₁ := fixedRows_bracket_pos ξ
  have h₂ : ∑ i, ∑ j, b i j y * (ξ i * ξ j) = ⟪A y ξ, ξ⟫_ℝ := by
    have hn : ‖ξ‖ ^ 2 = ∑ i, ξ i * ξ i := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ sq _
    rw [fixedRows_inner_eq, hn]
    simp only [fixedRowsEntry, hb, Fin.sum_univ_three]
    simp
    ring
  have h₃ : vanishCloseQuad (A y) (fixedRowsDirection ξ) =
      (Λ ξ)⁻¹ ^ 2 * (1 + (2 * Real.pi) ^ 2 * ⟪A y ξ, ξ⟫_ℝ) := by
    rw [vanishCloseQuad, norm_fixedRowsDirection_sq, fixedRowsDirection, map_smul,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have h₄ := le_vanishCloseQuad_of_le (by linarith : κ / 2 ≤ 1) (norm_fixedRowsDirection_le ξ)
    (hA (fixedRowsDirection ξ))
  rw [graphMetricRoot, graphMetricQuadratic, h₂, fixedRowsRoot, fixedRowsFloor_eq hκ h₄, h₃,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr h₁.le), ← mul_assoc,
    mul_inv_cancel₀ h₁.ne', one_mul]

end Factorization

end NLW
