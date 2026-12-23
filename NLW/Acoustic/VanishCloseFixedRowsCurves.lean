module

public import NLW.Acoustic.VanishCloseFixedRowsGenerator
public import NLW.Acoustic.VanishCloseGapExtractionFast

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The operators of the covariance along the evolution

Lemma 8.9. The operators at each time act on square integrable curves. Suppose `⟨Q U, W⟩ = ⟨U, P⟩`
and `|Re ⟨U, G⟩ + Re ⟨U, P⟩| ≤ e ‖U‖`. Then there is a square integrable field `w` with `Re ⟨Q U, W⟩
= Re ⟨w, U⟩` such that the `L²` norm of `w + G` in time is at most that of `e`.

* `periodic_vanishCloseGapAngle`: periodic functions of the fast angle.
* `measurable_fixedRowsAmplitude_curve`: measurability in time.
* `memLp_fixedRows_entries`: square integrability of the curves.
* `exists_fixedRows_correction`: the field `w`.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace

namespace NLW

local notation "ST" => ℝ × Space
local notation "CMat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Pair" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))
local notation "Op" => L² →L[ℂ] L²
local notation "PairOp" => Pair →L[ℂ] Pair

/-- A periodic function of the argument of the fast angle is the function of its lift. -/
theorem periodic_vanishCloseGapAngle {E : Type*} {G : ℝ → E} (hG : Periodic G (2 * Real.pi))
    (δ h t : ℝ) :
    G (Complex.arg (vanishCloseGapAngle δ h t)) = G (1 / (δ * carrierScale h δ t)) := by
  have h₁ : hG.lift ((Complex.arg (vanishCloseGapAngle δ h t) : ℝ) : AddCircle (2 * Real.pi)) =
      hG.lift ((1 / (δ * carrierScale h δ t) : ℝ) : AddCircle (2 * Real.pi)) :=
    congrArg hG.lift (Real.Angle.arg_toCircle ((1 / (δ * carrierScale h δ t) : ℝ) : Real.Angle))
  rwa [Periodic.lift_coe, Periodic.lift_coe] at h₁

section Correction

/-- Lemma 8.9: the correction from a bound of the real pairing. -/
theorem exists_fixedRows_correction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {τ : ℝ} {U W G P : ℝ → E} {Q : ℝ → E →L[ℂ] E}
    (hU : MemLp U 2 (volume.restrict (Ioc 0 τ))) (hG : MemLp G 2 (volume.restrict (Ioc 0 τ)))
    (hP : MemLp P 2 (volume.restrict (Ioc 0 τ)))
    (hQ : ∀ t ∈ Icc 0 τ, inner ℂ (Q t (U t)) (W t) = inner ℂ (U t) (P t))
    {e : ℝ → ℝ} (he : MemLp e 2 (volume.restrict (Ioc 0 τ)))
    (hq : ∀ t ∈ Ioc 0 τ, |(inner ℂ (U t) (G t)).re + (inner ℂ (U t) (P t)).re| ≤ e t * ‖U t‖) :
    ∃ w : ℝ → E, MemLp w 2 (volume.restrict (Ioc 0 τ)) ∧
      (∀ t ∈ Icc 0 τ, (inner ℂ (Q t (U t)) (W t)).re = (inner ℂ (w t) (U t)).re) ∧
      MemLp (fun t ↦ w t + G t) 2 (volume.restrict (Ioc 0 τ)) ∧
      lpNorm (fun t ↦ w t + G t) 2 (volume.restrict (Ioc 0 τ)) ≤
        lpNorm e 2 (volume.restrict (Ioc 0 τ)) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 τ)
  let q (t : ℝ) : ℝ := (inner ℂ (U t) (G t)).re + (inner ℂ (U t) (P t)).re
  let c (t : ℝ) : ℂ := ((q t * (‖U t‖ ^ 2)⁻¹ : ℝ) : ℂ)
  let E₁ (t : ℝ) : E := c t • U t
  have hqm : AEStronglyMeasurable q μ :=
    (Complex.continuous_re.comp_aestronglyMeasurable
      (hU.aestronglyMeasurable.inner hG.aestronglyMeasurable)).add
    (Complex.continuous_re.comp_aestronglyMeasurable
      (hU.aestronglyMeasurable.inner hP.aestronglyMeasurable))
  have hE₁m : AEStronglyMeasurable E₁ μ := by
    refine AEStronglyMeasurable.smul (Complex.continuous_ofReal.comp_aestronglyMeasurable ?_)
      hU.aestronglyMeasurable
    exact hqm.mul ((hU.aestronglyMeasurable.norm.aemeasurable.pow_const 2).inv.aestronglyMeasurable)
  have hE₁b (t : ℝ) (ht : t ∈ Ioc 0 τ) : ‖E₁ t‖ ≤ ‖e t‖ := by
    by_cases h₀ : ‖U t‖ = 0
    · simp only [E₁, norm_smul, h₀, mul_zero, norm_nonneg]
    · have hn : 0 < ‖U t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h₀)
      have h₁ : ‖E₁ t‖ = |q t| / ‖U t‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr
          (pow_pos hn 2))]
        field_simp
      rw [h₁, div_le_iff₀ hn]
      exact (hq t ht).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hn.le)
  have hbae : ∀ᵐ t ∂μ, ‖E₁ t‖ ≤ ‖e t‖ := (ae_restrict_mem measurableSet_Ioc).mono hE₁b
  have hE₁ : MemLp E₁ 2 μ := he.mono hE₁m hbae
  have hsum (t : ℝ) : E₁ t - G t + G t = E₁ t := sub_add_cancel _ _
  refine ⟨fun t ↦ E₁ t - G t, hE₁.sub hG, fun t ht ↦ ?_, ?_, ?_⟩
  · have h₁ : (inner ℂ (E₁ t) (U t)).re = q t := by
      rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
        show (inner ℂ (U t) (U t)).re = ‖U t‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) (U t)]
      by_cases h₀ : U t = 0
      · simp only [q, h₀, inner_zero_left, Complex.zero_re, add_zero, zero_mul]
      · rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h₀)), mul_one]
    have h₂ : (inner ℂ (G t) (U t)).re = (inner ℂ (U t) (G t)).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    rw [inner_sub_left, Complex.sub_re, h₁, h₂, hQ t ht]
    exact (add_sub_cancel_left _ _).symm
  · simp only [hsum]
    exact hE₁
  · simp only [hsum]
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono he.eLpNorm_ne_top (eLpNorm_mono_ae hE₁m hbae)

end Correction

section Curves

variable {outer κ β C : ℝ} {B b : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {φ : WeylTestAmbient → ℝ} {phase : ℝ → WeylPhaseAmbient} {H : ℝ → ℝ}

/-- The amplitude along measurable phases and scales is jointly measurable. -/
theorem measurable_fixedRowsAmplitude_curve (ho : 0 < outer) (hB : Continuous B)
    {F : WeylTestAmbient → ℝ} (hF : Continuous F) (hp : Measurable phase) (hH : Measurable H) :
    Measurable fun w : ℝ × Space × Space ↦
      fixedRowsAmplitude ho B F (phase w.1) (H w.1) w.2.1 w.2.2 := by
  have hy : Measurable fun w : (ℝ × Space × Space) × Space ↦ (phase w.1.1, w.2) :=
    (hp.comp measurable_fst.fst).prodMk measurable_snd
  have hξ : Measurable fun w : (ℝ × Space × Space) × Space ↦ w.1.2.2 := measurable_fst.snd.snd
  have hBξ : Measurable fun w : (ℝ × Space × Space) × Space ↦ B (phase w.1.1, w.2) w.1.2.2 := by
    have hc : Continuous fun x : (Space →L[ℝ] Space) × Space ↦ x.1 x.2 := by fun_prop
    exact hc.measurable.comp ((hB.measurable.comp hy).prodMk hξ)
  have hin : Measurable fun w : (ℝ × Space × Space) × Space ↦
      ⟪w.1.2.2, B (phase w.1.1, w.2) w.1.2.2⟫_ℝ := by
    have hc : Continuous fun x : Space × Space ↦ ⟪x.1, x.2⟫_ℝ := continuous_inner
    exact hc.measurable.comp (hξ.prodMk hBξ)
  have hm : Measurable fun w : (ℝ × Space × Space) × Space ↦
      H w.1.1 * Real.sqrt (1 + ⟪w.1.2.2, B (phase w.1.1, w.2) w.1.2.2⟫_ℝ) :=
    (hH.comp measurable_fst.fst).mul ((hin.const_add 1).sqrt)
  have hN : Measurable fun w : (ℝ × Space × Space) × Space ↦ max 1 (Real.log (1 / H w.1.1)) :=
    measurable_const.max ((measurable_const.div (hH.comp measurable_fst.fst)).log)
  have hpt : Measurable fun w : (ℝ × Space × Space) × Space ↦
      fixedRowsPoint B (phase w.1.1) (H w.1.1) w.1.2.2 w.2 :=
    (hp.comp measurable_fst.fst).prodMk (measurable_snd.prodMk
      ((hξ.norm.inv.smul hξ).prodMk ((hm.div (hm.const_add 1)).prodMk
        ((hm.div hN).div ((hm.div hN).const_add 1)))))
  have hlow : Continuous (fixedRowsLow) :=
    continuous_const.sub (graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two).1.continuous
  have hcut : Continuous (graphSourceCutoff ho (lt_add_one outer)) :=
    (graph_source_cutoff_spec ho (lt_add_one outer)).1.continuous
  have ht : Measurable fun w : (ℝ × Space × Space) × Space ↦
      fixedRowsTest ho B F (phase w.1.1) (H w.1.1) w.1.2.2 w.2 := by
    simp only [fixedRowsTest_apply]
    exact Complex.measurable_ofReal.comp (((hlow.measurable.comp hξ).pow_const 2).mul
      ((hcut.measurable.comp measurable_snd).mul (hF.measurable.comp hpt)))
  have he : Measurable fun w : (ℝ × Space × Space) × Space ↦
      Complex.exp ((↑(-2 * Real.pi * ⟪w.2, w.1.2.1⟫_ℝ) : ℂ) * Complex.I) := by
    have hc : Continuous fun w : (ℝ × Space × Space) × Space ↦
        Complex.exp ((↑(-2 * Real.pi * ⟪w.2, w.1.2.1⟫_ℝ) : ℂ) * Complex.I) := by fun_prop
    exact hc.measurable
  simp only [fixedRowsAmplitude, Real.fourier_eq']
  exact ((he.smul ht).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure Space))).measurable

/-- A curve of matrices of operators with measurable bounded coefficients maps square integrable
curves of pairs to square integrable curves. -/
theorem memLp_fixedRows_matrixOp {s : Set ℝ} {A : ℝ → Fin 2 → Fin 2 → Op} {u : ℝ → Pair}
    (h : ∀ i j, MemLp (fun t ↦ A t i j (u t j)) 2 (volume.restrict s)) :
    MemLp (fun t ↦ slotCovMatrixOp (A t) (u t)) 2 (volume.restrict s) := by
  refine memLp_fixedRows_pair fun i ↦ ?_
  simp only [slotCovMatrixOp_apply, Fin.sum_univ_two]
  exact (h i 0).add (h i 1)

/-- The curves `Q W`, `T U`, `P U` and `P^* U`. -/
theorem memLp_fixedRows_entries {s : Set ℝ} (hs : MeasurableSet s) {ho : 0 < outer} (hBc : Continuous B)
    (hsm : FixedRowsSmooth κ B b φ) (hp : Measurable phase) (hH : Measurable H)
    (hC : ∀ t ∈ s, FixedRowsBounded ho C κ B b φ (phase t) (H t)) {M : ℝ → CMat}
    (hM : ∀ i j, Measurable fun t ↦ M t i j) {M₀ : ℝ} (hM₀ : ∀ t i j, ‖M t i j‖ ≤ M₀) {V : ℝ → ℝ}
    (hV : Measurable V) {V₁ : ℝ} (hV₁ : ∀ t, |V t| ≤ V₁) {f : Fin 2 → ST → ℂ}
    (hf : ∀ i, Measurable (f i)) {u : ℝ → Pair} (hu : ∀ t i, u t i =ᵐ[volume] fun x ↦ f i (t, x))
    (hu₂ : MemLp u 2 (volume.restrict s)) :
    MemLp (fun t ↦ slotCovMatrixOp (fixedRowsWeightEntry ho κ B b φ (phase t) (H t) (M t)) (u t)) 2
        (volume.restrict s) ∧
      MemLp (fun t ↦ slotCovMatrixOp (fixedRowsRowEntry ho κ B b φ (phase t) (H t) (M t) (V t)) (u t))
        2 (volume.restrict s) ∧
      MemLp (fun t ↦ slotCovMatrixOp (fixedRowsColEntry ho κ B b φ (phase t) (H t) (M t) (V t)) (u t))
        2 (volume.restrict s) := by
  have hM₀' : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 0 0)
  have hV₁' : 0 ≤ V₁ := (abs_nonneg _).trans (hV₁ 0)
  have hui (j : Fin 2) : MemLp (fun t ↦ u t j) 2 (volume.restrict s) :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 2 ↦ L²) j).comp_memLp' hu₂
  have hop {F : WeylTestAmbient → ℝ} (hF : ContDiff ℝ ∞ F)
      (hFC : ∀ t ∈ s, FixedRowsAmp C (fixedRowsAmplitude ho B F (phase t) (H t))) (j : Fin 2)
      {c : ℝ → ℂ} (hc : Measurable c) {m : ℝ} (hm : ∀ t, ‖c t‖ ≤ m) :
      MemLp (fun t ↦ (c t • fixedRowsSymbolOp ho B (phase t) (H t) F) (u t j)) 2 (volume.restrict s) :=
    memLp_fixedRows_smul hc hm (memLp_fixedRowsOperator_curve
      (measurable_fixedRowsAmplitude_curve ho hBc hF.continuous hp hH) hs hFC (hf j)
      (fun t ↦ hu t j) (hui j))
  have hMV (i j : Fin 2) : Measurable (fun t ↦ -(M t i j * (V t : ℂ))) ∧
      ∀ t, ‖-(M t i j * (V t : ℂ))‖ ≤ M₀ * V₁ :=
    ⟨((hM i j).mul (Complex.measurable_ofReal.comp hV)).neg, fun t ↦ by
      rw [norm_neg, norm_mul, Complex.norm_real]
      exact mul_le_mul (hM₀ t i j) (hV₁ t) (norm_nonneg _) hM₀'⟩
  have hz : (0 : ℝ) ≤ M₀ * V₁ := mul_nonneg hM₀' hV₁'
  refine ⟨memLp_fixedRows_matrixOp fun i j ↦ ?_, memLp_fixedRows_matrixOp fun i j ↦ ?_,
    memLp_fixedRows_matrixOp fun i j ↦ ?_⟩
  · exact hop (hsm.ratio _) (fun t ht ↦ (hC t ht).ratio _ (fixedRowsPower_add_le i j)) j (hM i j)
      (fun t ↦ hM₀ t i j)
  · have h₁ : Measurable (fun t ↦ fixedRowsRowK (M t) i j) ∧ ∀ t, ‖fixedRowsRowK (M t) i j‖ ≤ M₀ := by
      unfold fixedRowsRowK
      split
      · exact ⟨hM i 0, fun t ↦ hM₀ t i 0⟩
      · exact ⟨(hM i 1).neg, fun t ↦ (norm_neg _).trans_le (hM₀ t i 1)⟩
    have h₂ : Measurable (fun t ↦ fixedRowsRowI (M t) (V t) i j) ∧
        ∀ t, ‖fixedRowsRowI (M t) (V t) i j‖ ≤ M₀ * V₁ := by
      unfold fixedRowsRowI
      split
      · exact ⟨measurable_const, fun t ↦ norm_zero.trans_le hz⟩
      · exact hMV i 1
    exact (hop (hsm.freq _) (fun t ht ↦ (hC t ht).freq _ (fixedRowsRowIndex_le i j)) j h₁.1 h₁.2).add
      (hop (hsm.inverse _) (fun t ht ↦ (hC t ht).inverse _ (fixedRowsPower_le i)) j h₂.1 h₂.2)
  · have h₁ : Measurable (fun t ↦ fixedRowsColK (M t) i j) ∧ ∀ t, ‖fixedRowsColK (M t) i j‖ ≤ M₀ := by
      unfold fixedRowsColK
      split
      · exact ⟨hM 0 j, fun t ↦ hM₀ t 0 j⟩
      · exact ⟨(hM 1 j).neg, fun t ↦ (norm_neg _).trans_le (hM₀ t 1 j)⟩
    have h₂ : Measurable (fun t ↦ fixedRowsColI (M t) (V t) i j) ∧
        ∀ t, ‖fixedRowsColI (M t) (V t) i j‖ ≤ M₀ * V₁ := by
      unfold fixedRowsColI
      split
      · exact ⟨measurable_const, fun t ↦ norm_zero.trans_le hz⟩
      · exact hMV 1 j
    exact (hop (hsm.freq _) (fun t ht ↦ (hC t ht).freq _ (fixedRowsRowIndex_le j i)) j h₁.1 h₁.2).add
      (hop (hsm.inverse _) (fun t ht ↦ (hC t ht).inverse _ (fixedRowsPower_le j)) j h₂.1 h₂.2)

end Curves

end NLW
