module

public import NLW.Acoustic.VanishCloseFixedRowsSlices

import all NLW.Acoustic.VanishCloseRowsEvolution
import all NLW.Scalar.AdjointCarrierBounds
import NLW.Scalar.FieldIntegrability
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The pair and its rate on time slices

Lemma 8.8. At every time the curves of the pair `(⟨ξ⟩ ŵ, Π₁ (D w)^)` and of its rate are represented
by the fields of the pairing estimate at one time. The saturated carrier norm of the slices of `(D
w)^` is square integrable in time.

* `rowsPair_ae_slices`, `fixedRowsPairField_eq`: the two representations.
* `fixedRowsSaturated`: the saturated norm of a slice.
* `memLp_fixedRowsSaturated`: its square integrability.
-/

public section

noncomputable section

open Function MeasureTheory Set
open scoped ContDiff

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)

variable {η δ h : ℝ} {D : Fin 3 → CT → ℝ} {g : Fin 3 → Fin 3 → CT → ℝ} {v : CT → ℂ}

/-- The two components of the pair. -/
@[expose] def fixedRowsPairField (η δ h : ℝ) (D : Fin 3 → CT → ℝ) (v : CT → ℂ) (i : Fin 2) : ST → ℂ :=
  if i = 0 then rowsBracketField v else vanishClosePositiveTransport η (carrierScale h δ) D v

/-- The two components of the rate. -/
@[expose] def fixedRowsRateField (η δ h : ℝ) (D : Fin 3 → CT → ℝ) (g : Fin 3 → Fin 3 → CT → ℝ)
    (V₀ : ℝ → ℝ) (v : CT → ℂ) (i : Fin 2) : ST → ℂ :=
  if i = 0 then rowsFirstRate δ h v else rowsSecondRate η δ h D g V₀ v

/-- The pair and its rate are measurable fields, which represent the two curves at every time. -/
theorem rowsPair_ae_slices (hη : 0 < η) (hη₁ : η ≤ 1 / 2) (hh : 0 < h)
    (hD : ∀ i, ContDiff ℝ ∞ (D i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) {V₀ : ℝ → ℝ}
    (hV : Continuous V₀) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (i : Fin 2) :
    Measurable (fixedRowsPairField η δ h D v i) ∧ Measurable (fixedRowsRateField η δ h D g V₀ v i) ∧
      ∀ t, rowsPair (rowsBracketField v) (vanishClosePositiveTransport η (carrierScale h δ) D v) t i
          =ᵐ[volume] (fun x ↦ fixedRowsPairField η δ h D v i (t, x)) ∧
        rowsPair (rowsFirstRate δ h v) (rowsSecondRate η δ h D g V₀ v) t i =ᵐ[volume]
          fun x ↦ fixedRowsRateField η δ h D g V₀ v i (t, x) := by
  obtain ⟨K, -, hKb⟩ := exists_rowsCutoff_bounds hη hη₁ δ
  obtain ⟨hb, hm⟩ := hKb hh
  have hT : IsTest (scalarTransport D v) := isTest_transport hD ⟨hv, hc⟩
  have hP := isTest_rowsPrincipal hD hg hv hc
  have hvt : IsTest (scalarTimeDeriv v) := IsTest.direction ⟨hv, hc⟩ (1, 0)
  have hHc : Continuous (carrierScale h δ) := continuous_scale h δ
  have hH₀ (t : ℝ) : 0 < carrierScale h δ t := scale_positive hh δ t
  have hmP : Measurable fun z : ST ↦ rowsCutoff η δ h z.1 z.2 := hm.measurable
  have h₁ := memLp_time_mul_scalarSpatialFourier hT.1.continuous hT.2 (k := fun _ ↦ 1)
    continuous_const hmP fun z ↦ (hb z.1 z.2).1
  simp only [one_mul] at h₁
  have hmm : Measurable (uncurry fun (t : ℝ) (x : Space) ↦ carrierScale h δ t * Λ x) :=
    (hHc.measurable.comp measurable_fst).mul rowsMultiplier_bracket.measurable
  have r₁ := memLp_time_mul_scalarSpatialFourier hP.1.continuous hP.2 hHc hmP
    fun z ↦ (hb z.1 z.2).1
  have r₂ := memLp_time_mul_scalarSpatialFourier hv.continuous hc
    ((hHc.inv₀ fun t ↦ (hH₀ t).ne').mul hV) hmP fun z ↦ (hb z.1 z.2).1
  fin_cases i
  · refine ⟨measurable_rowsWeighted rowsMultiplier_bracket.measurable hv hc,
      measurable_rowsWeighted hmm hvt.1 hvt.2, fun t ↦ ?_⟩
    change rowsPair _ _ t 0 =ᵐ[volume] _ ∧ rowsPair _ _ t 0 =ᵐ[volume] _
    rw [rowsPair_zero, rowsPair_zero]
    have hmem : t ∈ Icc (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
    obtain ⟨C, hC⟩ := rowsMultiplier_bracket.bound t
    refine ⟨rowsSlice_ae (memLp_rowsWeighted_slice (t := t) rowsMultiplier_bracket.measurable
      (fun x ↦ (hC t hmem x).1) hv hc), rowsSlice_ae (memLp_rowsWeighted_slice (t := t)
        (C := carrierScale h δ t * C) hmm (fun x ↦ ?_) hvt.1 hvt.2)⟩
    rw [abs_mul, abs_of_pos (hH₀ t), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC t hmem x).1 (hH₀ t).le
  · refine ⟨h₁.1, r₁.1.sub r₂.1, fun t ↦ ?_⟩
    change rowsPair _ _ t 1 =ᵐ[volume] _ ∧ rowsPair _ _ t 1 =ᵐ[volume] _
    rw [rowsPair_one, rowsPair_one]
    exact ⟨rowsSlice_ae (h₁.2.1 t), rowsSlice_ae ((r₁.2.1 t).sub (r₂.2.1 t))⟩

/-- Lemma 8.8: the pair and its rate in the variables of one time slice. -/
theorem fixedRowsPairField_eq (hD : ∀ i, ContDiff ℝ ∞ (D i))
    (hDc : ∀ i a, HasCompactSupport (D i ∘ scalarSliceMap a)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hgc : ∀ i j a, HasCompactSupport ((fun x ↦ g i j x - if i = j then 1 else 0) ∘ scalarSliceMap a))
    (V₀ : ℝ → ℝ) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (t : ℝ) (i : Fin 2) (x : Space) :
    let u := fun x ↦ scalarSpatialFourier v (t, x)
    let Y := fun x ↦ scalarSpatialFourier (scalarTransport D v) (t, x)
    fixedRowsPairField η δ h D v i (t, x) = fixedRowsField (carrierScale h δ t) η u Y i x ∧
      fixedRowsRateField η δ h D g V₀ v i (t, x) =
        fixedRowsRate (carrierScale h δ t) η (V₀ t) (fixedRowsSliceDrift D t)
          (fixedRowsSlicePotential g t) u Y i x := by
  have e := rowsField_eq_fixedRows η δ h D v t x
  fin_cases i
  · exact ⟨e.1, rowsFirstRate_eq_fixedRows hD hDc hv hc η δ h (V₀ t) _ t x⟩
  · exact ⟨e.2, rowsSecondRate_eq_fixedRows hD hDc hg hgc hv hc η δ h V₀ t x⟩

/-- The saturated carrier norm of the slice at time `t`. -/
@[expose] def fixedRowsSaturated (H : ℝ → ℝ) (T : CT → ℂ) (t : ℝ) : ℝ :=
  lpNorm (fun x : Space ↦ (carrierR (H t) (adjointAngularFrequency x) : ℂ) *
    scalarSpatialFourier T (t, x)) 2 volume

/-- Every slice of a test has a finite saturated norm, which is square integrable in time. -/
theorem memLp_fixedRowsSaturated {H : ℝ → ℝ} (hH : Measurable H) (hH₀ : ∀ t, 0 < H t) {T : CT → ℂ}
    (hT : ContDiff ℝ ∞ T) (hc : HasCompactSupport T) :
    (∀ t, FixedRowsLe (fun x : Space ↦ (carrierR (H t) (adjointAngularFrequency x) : ℂ) *
      scalarSpatialFourier T (t, x)) (fixedRowsSaturated H T t)) ∧
    MemLp (fixedRowsSaturated H T) 2 volume ∧
    lpNorm (fixedRowsSaturated H T) 2 volume =
      lpNorm (fun z : ST ↦ carrierR (H z.1) (adjointAngularFrequency z.2) • scalarSpatialFourier T z)
        2 MST := by
  let m (z : ST) : ℝ := carrierR (H z.1) (adjointAngularFrequency z.2)
  have hm₀ : Measurable fun z : ST ↦ carrierR (H z.1) z.2 := measurable_carrierR hH
  have hm : Measurable m := hm₀.comp
    (measurable_fst.prodMk (adjointAngularFrequency.measurable.comp measurable_snd))
  have hb (z : ST) : |m z| ≤ 1 := by
    have h := carrierR_nonneg_le_one (hH₀ z.1).le (adjointAngularFrequency z.2)
    exact (abs_of_nonneg h.1).trans_le h.2
  have h := memLp_time_mul_scalarSpatialFourier hT.continuous hc (k := fun _ ↦ 1) continuous_const hm hb
  simp only [one_mul] at h
  obtain ⟨-, h₂, h₃⟩ := memLp_slice_two_and_lpNorm_eq_of_prod h.1 h.2.2
  exact ⟨fun t ↦ ⟨h.2.1 t, le_rfl⟩, h₂, h₃⟩

/-- A test field and its transform have rapidly decaying measurable slices. -/
theorem exists_fixedRows_slice_decay {T : CT → ℂ} (hT : ContDiff ℝ ∞ T) (hc : HasCompactSupport T) :
    (∀ t, Measurable fun x ↦ scalarSpatialFourier T (t, x)) ∧
      ∃ A : ℝ, ∀ t x, J x ^ 4 * ‖scalarSpatialFourier T (t, x)‖ ≤ A ∧
        J x ^ 4 * ‖(Λ x : ℂ) * scalarSpatialFourier T (t, x)‖ ≤ A := by
  obtain ⟨hcont, A, hA, h₄⟩ := exists_bracket_pow_norm_scalarSpatialFourier_le hT hc 4
  obtain ⟨-, A', hA', h₅⟩ := exists_bracket_pow_norm_scalarSpatialFourier_le hT hc 5
  obtain ⟨C, hC⟩ := rowsMultiplier_bracket.bound 0
  refine ⟨fun t ↦ hcont.measurable.comp measurable_prodMk_left, A + |C| * A', fun t x ↦
    ⟨(h₄ t x).trans (le_add_of_nonneg_right (by positivity)), ?_⟩⟩
  have hx := (japaneseBracket_pos x).le
  have hL : ‖(Λ x : ℂ)‖ ≤ |C| * J x := by
    rw [Complex.norm_real]
    exact (hC 0 ⟨by norm_num, by norm_num⟩ x).1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hx)
  calc
    _ ≤ J x ^ 4 * (|C| * J x * ‖scalarSpatialFourier T (t, x)‖) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL (norm_nonneg _)) (by positivity)
    _ = |C| * (J x ^ 5 * ‖scalarSpatialFourier T (t, x)‖) := by ring
    _ ≤ |C| * A' := mul_le_mul_of_nonneg_left (h₅ t x) (abs_nonneg _)
    _ ≤ A + |C| * A' := le_add_of_nonneg_left hA

end NLW
