module

public import NLW.Acoustic.VanishCloseFixedRowsAmplitude

import NLW.Scalar.LevelAdjointNormComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The bracket and the quadratic form at a point of phase space

Lemma 8.8. At a point `(ξ, y)` with `⟨ξ⟩ ∼ 1 / H` the bracket `H Λ` and the quadratic form `H (2 π)²
⟨b ξ, ξ⟩ / Λ` are functions of the slow variables and of `H`. They differ from the principal symbols
by `H²` times a smooth symbol.

* `fixedRowsEntry`: the entries of a metric perturbation.
* `fixedRowsPoint_length`: the bracket in the slow variables.
* `fixedRowsPoint_quadratic`: the quadratic form in the slow variables.
* `fixedRowsAmplitude_linear`: linear relations between symbols pass to their amplitudes.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace

namespace NLW

local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)

/-- The entries of `A - 1`. -/
@[expose] def fixedRowsEntry (A : Space →L[ℝ] Space) (i j : Fin 3) : ℝ :=
  A (EuclideanSpace.single j 1) i - if i = j then 1 else 0

theorem fixedRows_inner_eq (A : Space →L[ℝ] Space) (ξ : Space) :
    ⟪A ξ, ξ⟫_ℝ = ‖ξ‖ ^ 2 + ∑ i, ∑ j, fixedRowsEntry A i j * (ξ i * ξ j) := by
  have hξ : ξ = ∑ j, ξ j • (EuclideanSpace.single j 1 : Space) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hA (i : Fin 3) : A ξ i = ∑ j, ξ j * A (EuclideanSpace.single j 1) i := by
    conv_lhs => rw [hξ]
    simp [map_sum, map_smul]
  have hn : ‖ξ‖ ^ 2 = ∑ i, ξ i * ξ i := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ sq _
  rw [hn, PiLp.inner_apply]
  simp only [hA, fixedRowsEntry, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  simp
  ring

section Point

variable {B b : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ c H : ℝ} {p : WeylPhaseAmbient}
  {ξ y : Space}

theorem fixedRows_direction_norm (hξ : ξ ≠ 0) : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]

/-- The square of the metric ratio at a point of phase space. -/
theorem fixedRowsPoint_ratio_sq (hκ : 0 < κ) (hξ : ξ ≠ 0)
    (hb : ∀ v, κ / 2 * ‖v‖ ^ 2 ≤ ⟪b (p, y) v, v⟫_ℝ) :
    ‖ξ‖ ^ 2 * fixedRowsRatio κ b (fixedRowsPoint B p H ξ y) ^ 2 = ⟪b (p, y) ξ, ξ⟫_ℝ := by
  have hd := fixedRows_direction_norm hξ
  have hn := norm_ne_zero_iff.mpr hξ
  have h₁ : κ / 2 ≤ vanishCloseQuad (b (p, y)) (‖ξ‖⁻¹ • ξ) := by
    rw [vanishCloseQuad_of_unit _ hd]
    have := hb (‖ξ‖⁻¹ • ξ)
    rwa [hd, one_pow, mul_one] at this
  change ‖ξ‖ ^ 2 * Real.sqrt (fixedRowsFloor κ (vanishCloseQuad (b (p, y)) (‖ξ‖⁻¹ • ξ))) ^ 2 = _
  rw [Real.sq_sqrt (fixedRowsFloor_pos hκ _).le, fixedRowsFloor_eq hκ h₁,
    vanishCloseQuad_of_unit _ hd, map_smul, real_inner_smul_left, real_inner_smul_right]
  field_simp

/-- The principal bracket at a point of phase space. -/
theorem fixedRowsPoint_base_sq (hκ : 0 < κ) (hH : 0 ≤ H) (hξ : ξ ≠ 0)
    (hB : ∀ v, κ * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ) :
    fixedRowsBase κ B (fixedRowsPoint B p H ξ y) ^ 2 +
      H ^ 2 * (1 - (2 * Real.pi) ^ 2 / fixedRowsRatio κ B (fixedRowsPoint B p H ξ y) ^ 2) =
      (H * Λ ξ) ^ 2 := by
  have h₁ := fixedRowsPoint_ratio_sq (B := B) (H := H) hκ hξ fun v ↦ by
    rw [real_inner_comm]
    exact (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans (hB v)
  have h₂ := (fixedRowsRatio_pos hκ B (fixedRowsPoint B p H ξ y)).ne'
  have h₃ : 0 ≤ ⟪ξ, B (p, y) ξ⟫_ℝ := (mul_nonneg hκ.le (sq_nonneg _)).trans (hB ξ)
  have h₄ : graphJoinCompactMagnitude (fixedRowsPoint B p H ξ y) ^ 2 =
      H ^ 2 * (1 + ‖ξ‖ ^ 2 * fixedRowsRatio κ B (fixedRowsPoint B p H ξ y) ^ 2) := by
    rw [fixedRowsPoint_magnitude hH, mul_pow, Real.sq_sqrt (by linarith), h₁, real_inner_comm]
  rw [fixedRowsBase, div_pow, mul_pow, h₄, mul_pow H, fixedRows_bracket_sq]
  field_simp
  ring

/-- Lemma 8.8: the bracket of the operators in the slow variables. -/
theorem fixedRowsPoint_length (hκ : 0 < κ) (hc : 0 < c) (hH : 0 ≤ H) (hξ : ξ ≠ 0)
    (hB : ∀ v, κ * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ) (hcξ : c ≤ H * J ξ) :
    fixedRowsLength κ c B (H, fixedRowsPoint B p H ξ y) = H * Λ ξ := by
  have h₁ : c ≤ H * Λ ξ := hcξ.trans
    (mul_le_mul_of_nonneg_left (japaneseBracket_le_scalarBracketFrequency ξ) hH)
  rw [fixedRowsLength, fixedRowsPoint_base_sq hκ hH hξ hB, fixedRowsFloor_eq (by positivity) ?_,
    Real.sqrt_sq (hc.le.trans h₁)]
  nlinarith

/-- The difference of the two brackets. -/
theorem fixedRowsPoint_gap (hκ : 0 < κ) (hc : 0 < c) (hH : 0 ≤ H) (hξ : ξ ≠ 0)
    (hB : ∀ v, κ * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ) (hcξ : c ≤ H * J ξ)
    (hbase : 0 < fixedRowsBase κ B (fixedRowsPoint B p H ξ y)) :
    H * Λ ξ - fixedRowsBase κ B (fixedRowsPoint B p H ξ y) =
      H ^ 2 * fixedRowsGap κ c B (H, fixedRowsPoint B p H ξ y) := by
  have h₁ := fixedRowsPoint_base_sq (p := p) (y := y) hκ hH hξ hB
  have h₂ := fixedRowsPoint_length (p := p) (y := y) hκ hc hH hξ hB hcξ
  have h₃ := fixedRowsLength_pos hc κ B (H, fixedRowsPoint B p H ξ y)
  rw [fixedRowsGap, h₂, ← mul_div_assoc, eq_div_iff (by linarith)]
  linear_combination -h₁

/-- Lemma 8.8: the quadratic form of the smooth metric in the slow variables. -/
theorem fixedRowsPoint_quadratic (hκ : 0 < κ) (hH : 0 < H) (hξ : ξ ≠ 0)
    (hb : ∀ v, κ / 2 * ‖v‖ ^ 2 ≤ ⟪b (p, y) v, v⟫_ℝ) :
    H * (2 * Real.pi) ^ 2 * ⟪b (p, y) ξ, ξ⟫_ℝ / Λ ξ =
      fixedRowsRatio κ b (fixedRowsPoint B p H ξ y) ^ 2 * (H * Λ ξ - H ^ 2 * (H * Λ ξ)⁻¹) := by
  have h₁ := fixedRows_bracket_pos ξ
  have h₂ := fixedRows_bracket_sq ξ
  rw [← fixedRowsPoint_ratio_sq (B := B) (H := H) hκ hξ hb]
  field_simp
  linear_combination -(fixedRowsRatio κ b (fixedRowsPoint B p H ξ y) ^ 2) * h₂

end Point

section Linear

variable {outer : ℝ} (ho : 0 < outer) {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}

/-- The evaluated symbols are tests of the covariance calculus. -/
theorem slotCovTest_fixedRowsTest (hκ : 0 < κ) (hB : ContDiff ℝ ∞ B) {p : WeylPhaseAmbient}
    (hEll : ∀ y v, κ * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ) {F : WeylTestAmbient → ℝ} (hF : ContDiff ℝ ∞ F)
    {H : ℝ} (hH : 0 ≤ H) : SlotCovTest (fixedRowsTest ho B F p H) :=
  slotCovTest_compactWeylTestWithDirection hκ hEll hB (contDiff_fixedRowsCutoff ho)
    ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (tsupport_fixedRowsCutoff ho))
    (Complex.ofRealCLM.contDiff.comp hF) contDiff_fixedRowsLow (zero_lt_one : (0 : ℝ) < 1)
    (fun ξ hξ ↦ by
      have h := fixedRowsLow_eq_zero hξ
      rw [fixedRowsLow] at h
      rw [h, Complex.ofReal_zero, zero_pow two_ne_zero])
    (R := 2) (fun ξ hξ ↦ by
      have h := fixedRowsLow_eq_one hξ
      rw [fixedRowsLow] at h
      rw [h, Complex.ofReal_one, one_pow]) hH (zero_lt_one.trans_le (le_max_left 1 _))

/-- A linear relation between symbols, with coefficients which depend on the frequency, holds for their
amplitudes. -/
theorem fixedRowsAmplitude_linear (hκ : 0 < κ) (hB : ContDiff ℝ ∞ B) {p : WeylPhaseAmbient}
    (hEll : ∀ y v, κ * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ) {ι : Type*} [Fintype ι]
    {F : ι → WeylTestAmbient → ℝ} (hF : ∀ i, ContDiff ℝ ∞ (F i)) {F₀ : WeylTestAmbient → ℝ}
    {H : ℝ} (hH : 0 ≤ H) {ξ : Space} {c : ι → ℝ} {c₀ : ℝ}
    (h : fixedRowsLow ξ ≠ 0 → ∀ y ∈ closedBall (0 : Space) (outer + 1),
      ∑ i, c i * F i (fixedRowsPoint B p H ξ y) = c₀ * F₀ (fixedRowsPoint B p H ξ y)) (z : Space) :
    ∑ i, (c i : ℂ) * fixedRowsAmplitude ho B (F i) p H z ξ =
      (c₀ : ℂ) * fixedRowsAmplitude ho B F₀ p H z ξ := by
  have hint (i : ι) := (Real.fourierIntegral_convergent_iff z).2
    (((slotCovTest_fixedRowsTest ho hκ hB hEll (hF i) hH).contDiff ξ).continuous.integrable_of_hasCompactSupport
      ((slotCovTest_fixedRowsTest ho hκ hB hEll (hF i) hH).hasCompactSupport ξ) (μ := volume))
  simp only [fixedRowsAmplitude, Real.fourier_eq, ← integral_const_mul]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ (hint i).const_mul _]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have e : ∑ i, (c i : ℂ) * fixedRowsTest ho B (F i) p H ξ y =
      (c₀ : ℂ) * fixedRowsTest ho B F₀ p H ξ y := by
    simp only [fixedRowsTest_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    congr 1
    by_cases h₁ : fixedRowsLow ξ = 0
    · simp only [h₁, zero_pow two_ne_zero, zero_mul, mul_zero, Finset.sum_const_zero]
    by_cases h₂ : graphSourceCutoff ho (lt_add_one outer) y = 0
    · simp only [h₂, zero_mul, mul_zero, Finset.sum_const_zero]
    have hy : y ∈ closedBall (0 : Space) (outer + 1) :=
      tsupport_fixedRowsCutoff ho (subset_tsupport _ (Complex.ofReal_ne_zero.mpr h₂))
    have h₃ := h h₁ y hy
    calc
      _ = fixedRowsLow ξ ^ 2 * graphSourceCutoff ho (lt_add_one outer) y *
          ∑ i, c i * F i (fixedRowsPoint B p H ξ y) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = _ := by
        rw [h₃]
        ring
  dsimp only
  simp only [Circle.smul_def, smul_eq_mul]
  calc
    _ = _ * ∑ i, (c i : ℂ) * fixedRowsTest ho B (F i) p H ξ y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
    _ = _ := by
      rw [e]
      exact mul_left_comm _ _ _

end Linear

end NLW
