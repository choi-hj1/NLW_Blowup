module

public import NLW.Acoustic.VanishCloseFixedRowsEvaluate
public import NLW.Acoustic.VanishCloseFixedRowsSignedLimit

import all NLW.Scalar.AdjointCoercivity
import NLW.Acoustic.VanishCloseFixedRowsBounded
import NLW.Acoustic.VanishCloseFixedRowsSpaceTime
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # The pairing of the failure pair for one test

Lemma 8.9. For one test, the extraction pairing of the pair `(root (χ v̂), χ (D v)^)` with the slot
symbol whose normalization is divided by the metric ratio is, in absolute value, at most that of the
basic pair with the original slot symbol plus an error. The bounds on the symbols, the metric and
the fields are hypotheses.

* `fixedRows_signed_pairing_le`: the comparison.
-/

public section

noncomputable section

open Function MeasureTheory Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "CMat" => Matrix (Fin 2) (Fin 2) ℂ

variable {outer κ β r L a₀ a b₁ η C C' ε : ℝ} {B b : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {φ g₀ s₀ : WeylTestAmbient → ℝ}

theorem contDiff_fixedRowsSlotTwist (hκ : 0 < κ) (hb : ContDiff ℝ ∞ b) (hg : ContDiff ℝ ∞ g₀)
    (hg₀ : ∀ x, 0 < g₀ x) (hs : ContDiff ℝ ∞ s₀) (hφ : ContDiff ℝ ∞ φ) (ha : 0 < a) (hb₁ : b₁ < 1)
    (hφs : ∀ x, φ x ≠ 0 → x ∈ fixedRowsSlots a b₁) (l : Fin 3) (n m : ℕ) :
    ContDiff ℝ ∞ (fixedRowsSlotTwist κ b φ g₀ s₀ l n m) :=
  contDiff_fixedRowsTwist hκ hb (contDiff_fixedRowsSlotFactor hg hg₀ hs hφ ha hb₁ hφs l n)
    (contDiffAt_fixedRows_inv_pow m)

/-- Lemma 8.9: the pairing of the failure pair is bounded by the pairing of the basic pair and the
norm of the error of the comparison. -/
theorem fixedRows_signed_pairing_le {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi))
    (hB : FixedRowsFrame outer κ β B) (hb : ContDiff ℝ ∞ b) (hg₁ : ContDiff ℝ ∞ g₀)
    (hg₀ : ∀ x, 0 < g₀ x) (hs₁ : ContDiff ℝ ∞ s₀) (ha : 0 < a) (hb₁ : b₁ < 1) (hφ : ContDiff ℝ ∞ φ)
    (hφs : ∀ x, φ x ≠ 0 → x ∈ fixedRowsSlots a b₁) {R : ℝ → CMat} (hR : ContDiff ℝ ∞ R)
    (hper : Periodic R (2 * Real.pi)) (hherm : ∀ t, (R t).IsHermitian) (hη : 0 < η) (hη₁ : η ≤ 1 / 2)
    (hC : 0 ≤ C) (hC' : 0 ≤ C') (hε : 0 ≤ ε)
    (hamp : ∀ l, ∀ n ≤ 2, ∀ m ≤ 2, ∀ H ∈ Ioc (0 : ℝ) 1, ∀ p ∈ weylPhaseTorus, FixedRowsAmp C
      (fixedRowsAmplitude hB.outer_pos B (fixedRowsSlotTwist κ b φ g₀ s₀ l n m) p H))
    (hT : FixedRowsTransferBound hB.outer_pos B κ r L (a₀ / Real.sqrt β) η C C' b
      (fixedRowsSlotTwist κ b φ g₀ s₀)) {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hh₁ : h ≤ 1) {c₀ : ℝ}
    (hc₀ : ∀ l i j, Measurable (fixedRowsSlotCurve V R δ h l i j) ∧
      ∀ t, ‖fixedRowsSlotCurve V R δ h l i j t‖ ≤ c₀)
    {phase : ℝ → WeylPhaseAmbient} (hpm : Measurable phase) (hp : ∀ t, phase t ∈ weylPhaseTorus)
    {D : Fin 3 → CT → ℝ} (hD : ∀ i, ContDiff ℝ ∞ (D i)) {g : Fin 3 → Fin 3 → CT → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) {v : CT → ℂ} {U : Set (Fin 3 → ℝ)} (hv : IsAdjointTest U v)
    (hgood : ∀ t, 0 ≤ t → (∀ y : Fin 3 → ℝ, (t, y) ∉ tsupport v) ∨
      FixedRowsGoodSlice κ r L ε b (phase t) g t) {K e : ℝ}
    (hroot : Measurable (fixedRowsSignedRoot (carrierScale h δ) g v) ∧
      (∀ t, MemLp (fun x ↦ fixedRowsSignedRoot (carrierScale h δ) g v (t, x)) 2 volume) ∧
      MemLp (fixedRowsSignedRoot (carrierScale h δ) g v) 2 MST ∧
        lpNorm (fixedRowsSignedRoot (carrierScale h δ) g v) 2 MST ≤ K)
    (hK₁ : adjointBracketNorm v ≤ K) (hK₂ : scalarL2Norm (scalarTransport D v) ≤ K)
    (he : C * (scalarL2Norm v + 2 * adjointLowNorm (carrierScale h δ) v +
        lpNorm (fixedRowsGateVelocity (a₀ / Real.sqrt β / 4) (carrierScale h δ) D v) 2 MST) +
      (C * ε + C' * h) * adjointBracketNorm v + C * h * scalarL2Norm (scalarTransport D v) ≤ e) :
    let P (s : WeylTestAmbient → ℝ) (Z Y : ST → ℂ) := evaluatedFastWeylMatrixPairing
      (volume : Measure ℝ) B (graphSourceCutoff hB.outer_pos (lt_add_one outer))
      (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) (vanishCloseGapSymbol V g₀ s φ R)
      (vanishCloseGapAngle δ h) phase (carrierScale h δ)
      (fun a ↦ max 1 (Real.log (1 / carrierScale h δ a))) Z Y
    |P (fun x ↦ s₀ x / fixedRowsRatio κ b x) (fixedRowsSignedRoot (carrierScale h δ) g v)
        (fixedRowsSignedVelocity (carrierScale h δ) D v)| ≤
      |P s₀ (rowsBracketField v) (vanishClosePositiveTransport η (carrierScale h δ) D v)| +
        24 * c₀ * K * e := by
  intro P
  have hκ := hB.pos
  let H := carrierScale h δ
  have hHm : Measurable H := (scale_continuous h δ).measurable
  obtain ⟨-, ⟨Xm, X₂, Xn⟩, -, ⟨Tm, T₂, Tn⟩, -, W₁, W₂, Wn⟩ :=
    memLp_fixedRows_signed_fields (δ := δ) hh hD hv.1 hv.2.1 1
  have hbasic := memLp_fixedRows_basic (δ := δ) hη hη₁ hh hD hv.1 hv.2.1
  have hslices := memLp_fixedRows_signed_slices hD hv.1 hv.2.1
  have hYs (t : ℝ) : MemLp (fun x ↦ vanishClosePositiveTransport η H D v (t, x)) 2 volume :=
    memLp_fixedRows_smul_slice (hslices t).2.2.2 (measurable_fixedRows_cutoff (H t) η)
      fun x ↦ fixedRows_cutoff_mem (H t) η x
  have hWs (t : ℝ) : MemLp (fun x ↦ fixedRowsSignedVelocity H D v (t, x)) 2 volume :=
    memLp_fixedRows_smul_slice (hslices t).2.2.2 (measurable_graphJoinSignedCutoff (H t))
      (graphJoinSignedCutoff_mem_Icc (H t))
  have hYn : lpNorm (vanishClosePositiveTransport η H D v) 2 MST ≤ scalarL2Norm (scalarTransport D v) := by
    rw [← Tn, ← lpNorm_norm T₂.aestronglyMeasurable]
    refine lpNorm_mono_real T₂.norm fun z ↦ ?_
    have hz := fixedRows_cutoff_mem (H z.1) η z.2
    rw [vanishClosePositiveTransport, norm_smul, Real.norm_of_nonneg hz.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hz.2
  -- the slices at negative times
  have hneg (t : ℝ) (ht : t < 0) (y : Fin 3 → ℝ) : (t, y) ∉ tsupport v :=
    fun hy ↦ not_lt_of_gt ht (hv.2.2 _ hy).1
  have hz (t : ℝ) (ht : t < 0) (x : Space) := fixedRowsSigned_eq_zero (H := H) (g := g) (D := D)
    (hneg t ht) x
  have hsym (l : Fin 3) (n : ℕ) : fixedRowsSlotFactor φ g₀ (fun x ↦ s₀ x / fixedRowsRatio κ b x) l n =
      fixedRowsSlotTwist κ b φ g₀ s₀ l n n := fixedRowsSlotFactor_div b l n
  have hs₂ : ContDiff ℝ ∞ fun x ↦ s₀ x / fixedRowsRatio κ b x :=
    hs₁.div (contDiff_fixedRowsRatio hκ hb) fun x ↦ (fixedRowsRatio_pos hκ b x).ne'
  have e₁ := evaluatedPairing_eq_fixedRows hV hB hg₁ hg₀ hs₂ ha hb₁ hφ hφs hR hper hherm hδ hh hh₁ hpm
    hp (C := C) (fun l n hn H hH p hp ↦ by rw [hsym]; exact hamp l n hn n hn H hH p hp)
    hroot.1 W₁ hroot.2.2.1 W₂ hroot.2.1 hWs fun t ht x ↦ (hz t ht x).2.2
  have e₂ := evaluatedPairing_eq_fixedRows hV hB hg₁ hg₀ hs₁ ha hb₁ hφ hφs hR hper hherm hδ hh hh₁ hpm
    hp (C := C) (fun l n hn H hH p hp ↦ by
      rw [← fixedRowsSlotTwist_zero κ b]
      exact hamp l n hn 0 (Nat.zero_le _) H hH p hp)
    hbasic.1.1 hbasic.2.1 hbasic.1.2 hbasic.2.2 (fun t ↦ (hslices t).2.1) hYs fun t ht x ↦ by
      have h₁ := (hz t ht x).1
      have h₂ := (hz t ht x).2.1
      exact ⟨by rw [rowsBracketField, h₁, smul_zero], by
        rw [vanishClosePositiveTransport, h₂, smul_zero]⟩
  have hE := memLp_fixedRowsSignedError (δ := δ) hh hD hv.1 hv.2.1 hC hC' hε (a₀ / Real.sqrt β / 4)
  have hmain := fixedRows_fields_compare hB (F := fixedRowsSlotTwist κ b φ g₀ s₀)
    (fun l n m ↦ (contDiff_fixedRowsSlotTwist hκ hb hg₁ hg₀ hs₁ hφ ha hb₁ hφs l n m).continuous)
    hpm hp hHm (fun t ht ↦ ⟨scale_pos hh δ t, (carrierScale_mem_Icc hh.le hδ.le ht).2.trans hh₁⟩) hamp
    (f := ![rowsBracketField v, vanishClosePositiveTransport η H D v])
    (f' := ![fixedRowsSignedRoot H g v, fixedRowsSignedVelocity H D v]) (K := K)
    (fun j ↦ by
      fin_cases j
      · exact ⟨hbasic.1.1, hbasic.1.2, Xn.trans_le hK₁⟩
      · exact ⟨hbasic.2.1, hbasic.2.2, hYn.trans hK₂⟩)
    (fun j ↦ by
      fin_cases j
      · exact ⟨hroot.1, hroot.2.2⟩
      · exact ⟨W₁, W₂, Wn.trans hK₂⟩)
    (fun j t ↦ by
      fin_cases j
      · exact (hslices t).2.1
      · exact hYs t)
    (fun j t ↦ by
      fin_cases j
      · exact hroot.2.1 t
      · exact hWs t)
    (fun l i j ↦ (hc₀ l i j).1) (fun l i j ↦ (hc₀ l i j).2) hE.1 (hE.2.trans he)
    fun t ht l n hn m hm j ↦ fixedRows_signed_slice_le hT hC hC' hε hh hh₁ hδ.le (hp t) hD hg hv.1
      hv.2.1 ht (hroot.2.1 t) (hgood t ht) l n hn m hm j
  simp only [hsym] at e₁
  simp only [← fixedRowsSlotTwist_zero κ b] at e₂
  change |P _ _ _| ≤ |P _ _ _| + _
  simp only [P]
  rw [e₁, e₂]
  have h₁ := (Complex.abs_re_le_norm _).trans hmain
  rw [Complex.sub_re] at h₁
  have h₂ := abs_sub_abs_le_abs_sub
    (∫ t in Ici (0 : ℝ), inner ℂ (rowsPair (fixedRowsSignedRoot H g v) (fixedRowsSignedVelocity H D v) t)
      (slotCovMatrixOp (fun i j ↦ ∑ l, fixedRowsSlotCurve V R δ h l i j t • fixedRowsOperator
        (fixedRowsAmplitude hB.outer_pos B (fixedRowsSlotTwist κ b φ g₀ s₀ l
          (fixedRowsPower i + fixedRowsPower j) (fixedRowsPower i + fixedRowsPower j)) (phase t) (H t)))
            (rowsPair (fixedRowsSignedRoot H g v) (fixedRowsSignedVelocity H D v) t))).re
    (∫ t in Ici (0 : ℝ), inner ℂ (rowsPair (rowsBracketField v) (vanishClosePositiveTransport η H D v) t)
      (slotCovMatrixOp (fun i j ↦ ∑ l, fixedRowsSlotCurve V R δ h l i j t • fixedRowsOperator
        (fixedRowsAmplitude hB.outer_pos B (fixedRowsSlotTwist κ b φ g₀ s₀ l
          (fixedRowsPower i + fixedRowsPower j) 0) (phase t) (H t)))
            (rowsPair (rowsBracketField v) (vanishClosePositiveTransport η H D v) t))).re
  linarith [h₂.trans h₁]

end NLW
