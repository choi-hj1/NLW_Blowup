module

public import NLW.Acoustic.VanishCloseFixedRowsCompare
public import NLW.Acoustic.VanishCloseFixedRowsCurves

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # The quadratic forms of two pairs of fields

Lemma 8.9. The comparison of the quadratic forms of two pairs of fields in space and time, from an
estimate of the operators on each slice at positive times.

* `fixedRows_fields_compare`: the comparison.
-/

public section

noncomputable section

open Function MeasureTheory Set

namespace NLW

local notation "ST" => ℝ × Space
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "L²" => Lp ℂ 2 (volume : Measure Space)

/-- The norm on a set of times is at most the norm on all times. -/
theorem fixedRows_lpNorm_le_restrict {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : MemLp f 2 volume) (s : Set ℝ) :
    lpNorm f 2 (volume.restrict s) ≤ lpNorm f 2 volume := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f Measure.restrict_le_self)

variable {outer κ β C : ℝ} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}

/-- Lemma 8.9: two pairs of fields whose operators are close on each slice at positive times have
close quadratic forms. -/
theorem fixedRows_fields_compare (hB : FixedRowsFrame outer κ β B)
    {F : Fin 3 → ℕ → ℕ → WeylTestAmbient → ℝ} (hF : ∀ l n m, Continuous (F l n m))
    {phase : ℝ → WeylPhaseAmbient} (hpm : Measurable phase) (hp : ∀ t, phase t ∈ weylPhaseTorus)
    {H : ℝ → ℝ} (hHm : Measurable H) (hH : ∀ t ∈ Ici (0 : ℝ), H t ∈ Ioc (0 : ℝ) 1)
    (hC : ∀ l, ∀ n ≤ 2, ∀ m ≤ 2, ∀ H ∈ Ioc (0 : ℝ) 1, ∀ p ∈ weylPhaseTorus,
      FixedRowsAmp C (fixedRowsAmplitude hB.outer_pos B (F l n m) p H))
    {f f' : Fin 2 → ST → ℂ} {K : ℝ}
    (hf : ∀ j, Measurable (f j) ∧ MemLp (f j) 2 MST ∧ lpNorm (f j) 2 MST ≤ K)
    (hf' : ∀ j, Measurable (f' j) ∧ MemLp (f' j) 2 MST ∧ lpNorm (f' j) 2 MST ≤ K)
    (hfs : ∀ j t, MemLp (fun x ↦ f j (t, x)) 2 volume)
    (hfs' : ∀ j t, MemLp (fun x ↦ f' j (t, x)) 2 volume)
    {c : Fin 3 → Fin 2 → Fin 2 → ℝ → ℂ} {c₀ : ℝ} (hc : ∀ l i j, Measurable (c l i j))
    (hcb : ∀ l i j t, ‖c l i j t‖ ≤ c₀) {E : ℝ → ℝ} {e : ℝ} (hE : MemLp E 2 volume)
    (hEe : lpNorm E 2 volume ≤ e)
    (hd : ∀ t ∈ Ici (0 : ℝ), ∀ l, ∀ n ≤ 2, ∀ m ≤ 1, ∀ j,
      ‖fixedRowsOperator (fixedRowsAmplitude hB.outer_pos B (F l n (m + fixedRowsPower j)) (phase t)
          (H t)) (rowsSlice (f' j) t) -
        fixedRowsOperator (fixedRowsAmplitude hB.outer_pos B (F l n m) (phase t) (H t))
          (rowsSlice (f j) t)‖ ≤ E t) :
    ‖(∫ t in Ici (0 : ℝ), inner ℂ (rowsPair (f' 0) (f' 1) t) (slotCovMatrixOp (fun i j ↦ ∑ l,
        c l i j t • fixedRowsOperator (fixedRowsAmplitude hB.outer_pos B
          (F l (fixedRowsPower i + fixedRowsPower j) (fixedRowsPower i + fixedRowsPower j)) (phase t)
            (H t))) (rowsPair (f' 0) (f' 1) t))) -
      ∫ t in Ici (0 : ℝ), inner ℂ (rowsPair (f 0) (f 1) t) (slotCovMatrixOp (fun i j ↦ ∑ l,
        c l i j t • fixedRowsOperator (fixedRowsAmplitude hB.outer_pos B
          (F l (fixedRowsPower i + fixedRowsPower j) 0) (phase t) (H t)))
            (rowsPair (f 0) (f 1) t))‖ ≤ 24 * c₀ * K * e := by
  let A (l : Fin 3) (n m : ℕ) (t : ℝ) : L² →L[ℂ] L² :=
    fixedRowsOperator (fixedRowsAmplitude hB.outer_pos B (F l (min n 2) (min m 2)) (phase t) (H t))
  have hpj (f : Fin 2 → ST → ℂ) (j : Fin 2) (t : ℝ) : rowsPair (f 0) (f 1) t j = rowsSlice (f j) t := by
    fin_cases j
    · exact rowsPair_zero _ _ t
    · exact rowsPair_one _ _ t
  have hU {f : Fin 2 → ST → ℂ}
      (hf : ∀ j, Measurable (f j) ∧ MemLp (f j) 2 MST ∧ lpNorm (f j) 2 MST ≤ K) (j : Fin 2) :
      MemLp (fun t ↦ rowsPair (f 0) (f 1) t j) 2 (volume.restrict (Ici 0)) ∧
        lpNorm (fun t ↦ rowsPair (f 0) (f 1) t j) 2 (volume.restrict (Ici 0)) ≤ K := by
    simp only [hpj]
    obtain ⟨h₁, h₂⟩ := memLp_rowsSlice (hf j).1 (hf j).2.1
    exact ⟨h₁.restrict _, (fixedRows_lpNorm_le_restrict h₁ _).trans (h₂.trans_le (hf j).2.2)⟩
  have hAC (l : Fin 3) (n m : ℕ) (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) := hC l (min n 2) (min_le_right _ _)
    (min m 2) (min_le_right _ _) (H t) (hH t ht) (phase t) (hp t)
  have hAU {f : Fin 2 → ST → ℂ}
      (hf : ∀ j, Measurable (f j) ∧ MemLp (f j) 2 MST ∧ lpNorm (f j) 2 MST ≤ K)
      (hfs : ∀ j t, MemLp (fun x ↦ f j (t, x)) 2 volume) (l : Fin 3) (n m : ℕ) (j : Fin 2) :
      MemLp (fun t ↦ A l n m t (rowsPair (f 0) (f 1) t j)) 2 (volume.restrict (Ici 0)) :=
    memLp_fixedRowsOperator_curve
      (measurable_fixedRowsAmplitude_curve hB.outer_pos hB.smooth.continuous (hF _ _ _) hpm hHm)
      measurableSet_Ici (hAC l n m) (hf j).1 (fun t ↦ by
        rw [hpj]
        exact rowsSlice_ae (hfs j t)) (hU hf j).1
  have h := fixedRows_pairing_compare (A := A) (U := rowsPair (f 0) (f 1)) (U' := rowsPair (f' 0) (f' 1))
    measurableSet_Ici hc hcb (fun l n m t ht u v ↦ inner_fixedRowsOperator (hAC l n m t ht)
      (conj_fixedRowsAmplitude _ _ _ _) u v) (hU hf) (hU hf')
    (fun l n m j _ _ ↦ ⟨hAU hf hfs l n m j, hAU hf' hfs' l n m j⟩) (e := e) fun l n m j hn hm ↦ ?_
  · have hp₂ (i j : Fin 2) : min (fixedRowsPower i + fixedRowsPower j) 2 =
        fixedRowsPower i + fixedRowsPower j := min_eq_left (fixedRowsPower_add_le i j)
    have h₀ : min 0 2 = 0 := rfl
    simp only [A, hp₂, h₀] at h
    exact h
  · have h₁ := (lpNorm_mono_real (μ := volume.restrict (Ici (0 : ℝ))) (p := 2)
      (f := (Ici (0 : ℝ)).indicator fun t ↦ A l n (m + fixedRowsPower j) t (rowsPair (f' 0) (f' 1) t j) -
        A l n m t (rowsPair (f 0) (f 1) t j)) (hE.norm.restrict _) fun t ↦ by
        by_cases ht : t ∈ Ici (0 : ℝ)
        · rw [indicator_of_mem ht, hpj, hpj]
          have hm' : min (m + fixedRowsPower j) 2 = m + fixedRowsPower j :=
            min_eq_left (by have := fixedRowsPower_le j; omega)
          simp only [A, hm', min_eq_left hn, min_eq_left (hm.trans one_le_two)]
          exact (hd t ht l n hn m hm j).trans (le_abs_self _)
        · rw [indicator_of_notMem ht, norm_zero]
          exact norm_nonneg _)
    have h₂ : lpNorm ((Ici (0 : ℝ)).indicator fun t ↦
        A l n (m + fixedRowsPower j) t (rowsPair (f' 0) (f' 1) t j) -
          A l n m t (rowsPair (f 0) (f 1) t j)) 2 (volume.restrict (Ici 0)) =
        lpNorm (fun t ↦ A l n (m + fixedRowsPower j) t (rowsPair (f' 0) (f' 1) t j) -
          A l n m t (rowsPair (f 0) (f 1) t j)) 2 (volume.restrict (Ici 0)) := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      refine congrArg ENNReal.toReal (eLpNorm_congr_ae ((ae_restrict_mem measurableSet_Ici).mono
        fun t ht ↦ indicator_of_mem ht _))
    rw [h₂] at h₁
    exact h₁.trans ((fixedRows_lpNorm_le_restrict hE.norm _).trans
      ((lpNorm_norm hE.aestronglyMeasurable 2).trans_le hEe))

end NLW
