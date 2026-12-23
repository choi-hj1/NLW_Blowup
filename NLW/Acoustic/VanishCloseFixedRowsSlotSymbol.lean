module

public import NLW.Acoustic.VanishCloseFixedRowsRepresentation
public import NLW.Acoustic.VanishCloseFixedRowsTwist

import all NLW.Acoustic.VanishCloseGapExtractionWeak
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slot symbol as a sum of scalar symbols

Lemma 8.9. For arbitrary smooth frequency factor `g` and normalization `s` the entries of the slot
symbol are sums of three real symbols of the slow variables, `φ s ^ n`, `φ s ^ n k` and `φ s ^ n /
k` with `k = g m`, with coefficients depending on the fast angle only. Division of the normalization
by the metric ratio `ρ` multiplies the symbols by powers of `ρ⁻¹`.

* `fixedRowsSlotFactor`, `fixedRowsSlotCoeff`: the symbols and the coefficients.
* `vanishCloseGapSymbol_eq_slots`: the decomposition.
-/

public section

noncomputable section

open Function MeasureTheory Set
open scoped ContDiff

namespace NLW

local notation "CMat" => Matrix (Fin 2) (Fin 2) ℂ

/-- The three powers of the frequency in the slot symbol. -/
@[expose] def fixedRowsSlotPower (l : Fin 3) (k : ℝ) : ℝ := if l = 0 then 1 else if l = 1 then k else k⁻¹

/-- The scalar symbols of the slot symbol. -/
@[expose] def fixedRowsSlotFactor (φ g s : WeylTestAmbient → ℝ) (l : Fin 3) (n : ℕ)
    (x : WeylTestAmbient) : ℝ :=
  φ x * (s x ^ n * fixedRowsSlotPower l (g x * graphJoinCompactMagnitude x))

/-- The coefficients of the slot symbol. -/
@[expose] def fixedRowsSlotCoeff (M M' : CMat) (v : ℝ) (l : Fin 3) (i j : Fin 2) : ℂ :=
  if l = 0 then M' i j else if l = 1 then fixedRowsRowK M i j + fixedRowsColK M i j else
    fixedRowsRowI M v i j + fixedRowsColI M v i j

/-- The coefficients are bounded with the profiles. -/
theorem norm_fixedRowsSlotCoeff_le {M M' : CMat} {v m w : ℝ} (hM : ∀ i j, ‖M i j‖ ≤ m)
    (hM' : ∀ i j, ‖M' i j‖ ≤ m) (hv : |v| ≤ w) (l : Fin 3) (i j : Fin 2) :
    ‖fixedRowsSlotCoeff M M' v l i j‖ ≤ 2 * m * (1 + w) := by
  have hm : 0 ≤ m := (norm_nonneg _).trans (hM 0 0)
  have hw : 0 ≤ w := (abs_nonneg _).trans hv
  have hmw : 0 ≤ m * w := mul_nonneg hm hw
  have hvm (i j : Fin 2) : ‖M i j * (v : ℂ)‖ ≤ m * w := by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (hM i j) hv (norm_nonneg _) hm
  have h₁ : ‖fixedRowsRowK M i j‖ ≤ m := by
    unfold fixedRowsRowK
    split
    · exact hM _ _
    · rw [norm_neg]
      exact hM _ _
  have h₂ : ‖fixedRowsColK M i j‖ ≤ m := by
    unfold fixedRowsColK
    split
    · exact hM _ _
    · rw [norm_neg]
      exact hM _ _
  have h₃ : ‖fixedRowsRowI M v i j‖ ≤ m * w := by
    unfold fixedRowsRowI
    split
    · rw [norm_zero]
      exact hmw
    · rw [norm_neg]
      exact hvm _ _
  have h₄ : ‖fixedRowsColI M v i j‖ ≤ m * w := by
    unfold fixedRowsColI
    split
    · rw [norm_zero]
      exact hmw
    · rw [norm_neg]
      exact hvm _ _
  unfold fixedRowsSlotCoeff
  split
  · have := hM' i j
    linarith
  · split
    · have := norm_add_le (fixedRowsRowK M i j) (fixedRowsColK M i j)
      linarith
    · have := norm_add_le (fixedRowsRowI M v i j) (fixedRowsColI M v i j)
      linarith

/-- The coefficients are measurable along measurable profiles. -/
theorem measurable_fixedRowsSlotCoeff {M M' : ℝ → CMat} {v : ℝ → ℝ}
    (hM : ∀ i j, Measurable fun t ↦ M t i j) (hM' : ∀ i j, Measurable fun t ↦ M' t i j)
    (hv : Measurable v) (l : Fin 3) (i j : Fin 2) :
    Measurable fun t ↦ fixedRowsSlotCoeff (M t) (M' t) (v t) l i j := by
  have hMv (i j : Fin 2) : Measurable fun t ↦ -(M t i j * (v t : ℂ)) :=
    ((hM i j).mul (Complex.measurable_ofReal.comp hv)).neg
  unfold fixedRowsSlotCoeff
  split
  · exact hM' i j
  · split
    · refine Measurable.add ?_ ?_
      · unfold fixedRowsRowK
        split
        · exact hM _ _
        · exact (hM _ _).neg
      · unfold fixedRowsColK
        split
        · exact hM _ _
        · exact (hM _ _).neg
    · refine Measurable.add ?_ ?_
      · unfold fixedRowsRowI
        split
        · exact measurable_const
        · exact hMv _ _
      · unfold fixedRowsColI
        split
        · exact measurable_const
        · exact hMv _ _

/-- Lemma 8.9: the entries of the slot symbol. -/
theorem vanishCloseGapSymbol_eq_slots (V : C(ℝ, ℝ)) (g s φ : WeylTestAmbient → ℝ) (R : ℝ → CMat)
    (z : Circle) (x : WeylTestAmbient) (i j : Fin 2) :
    vanishCloseGapSymbol V g s φ R (z, x) i j =
      ∑ l, fixedRowsSlotCoeff (R (Complex.arg z)) (deriv R (Complex.arg z)) (V (Complex.arg z)) l i j *
        (fixedRowsSlotFactor φ g s l (fixedRowsPower i + fixedRowsPower j) x : ℂ) := by
  simp only [vanishCloseGapSymbol, vanishCloseGapMatrix, covarianceOperator, Fin.sum_univ_three]
  generalize deriv R (Complex.arg z) = R'
  generalize R (Complex.arg z) = M
  generalize V (Complex.arg z) = v
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [vanishCloseGapRoot, complexScaledHillGenerator, scaledHillGenerator, fixedRowsSlotCoeff,
      fixedRowsSlotFactor, fixedRowsSlotPower, fixedRowsPower, fixedRowsRowK, fixedRowsRowI,
      fixedRowsColK, fixedRowsColI] <;> ring

variable {φ g s : WeylTestAmbient → ℝ} {a b : ℝ}

theorem fixedRowsSlotFactor_ne_zero {l : Fin 3} {n : ℕ} {x : WeylTestAmbient}
    (h : fixedRowsSlotFactor φ g s l n x ≠ 0) : φ x ≠ 0 := left_ne_zero_of_mul h

/-- The scalar symbols are smooth. -/
theorem contDiff_fixedRowsSlotFactor (hg : ContDiff ℝ ∞ g) (hg₀ : ∀ x, 0 < g x) (hs : ContDiff ℝ ∞ s)
    (hφ : ContDiff ℝ ∞ φ) (ha : 0 < a) (hb : b < 1) (hφs : ∀ x, φ x ≠ 0 → x ∈ fixedRowsSlots a b)
    (l : Fin 3) (n : ℕ) : ContDiff ℝ ∞ (fixedRowsSlotFactor φ g s l n) := by
  have h := fixedRows_contDiff_mul (a := a) (b := b) hφ hφs
    (G := fun w ↦ s w.2 ^ n * fixedRowsSlotPower l (g w.2 * graphJoinCompactMagnitude w.2))
    fun w hw ↦ by
      have hk : ContDiffAt ℝ ∞ (fun w : ℝ × WeylTestAmbient ↦
          g w.2 * graphJoinCompactMagnitude w.2) w :=
        (hg.comp contDiff_snd).contDiffAt.mul ((contDiffAt_fixedRowsMagnitude hb hw).comp w contDiffAt_snd)
      refine ((hs.comp contDiff_snd).pow n).contDiffAt.mul ?_
      unfold fixedRowsSlotPower
      split
      · exact contDiffAt_const
      · split
        · exact hk
        · exact hk.inv (mul_pos (hg₀ _) (fixedRowsMagnitude_pos ha hb hw)).ne'
  exact h.comp (contDiff_const (c := (0 : ℝ)) |>.prodMk contDiff_id)

/-- Division of the normalization by the metric ratio. -/
theorem fixedRowsSlotFactor_div {κ : ℝ} (b : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (l : Fin 3)
    (n : ℕ) : fixedRowsSlotFactor φ g (fun x ↦ s x / fixedRowsRatio κ b x) l n =
      fixedRowsTwist κ b (fixedRowsSlotFactor φ g s l n) fun t ↦ t⁻¹ ^ n := by
  funext x
  rw [fixedRowsTwist, fixedRowsSlotFactor, fixedRowsSlotFactor, div_eq_mul_inv, mul_pow]
  ring

end NLW
