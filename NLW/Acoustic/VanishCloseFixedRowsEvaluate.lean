module

public import NLW.Acoustic.VanishCloseFixedRowsCurves
public import NLW.Acoustic.VanishCloseFixedRowsLimit
public import NLW.Acoustic.VanishCloseFixedRowsSlotSymbol
public import NLW.Acoustic.VanishCloseRowsPhase

import all NLW.Acoustic.VanishCloseGapExtraction
import all NLW.Acoustic.VanishCloseGapExtractionWeak
import all NLW.Acoustic.VanishCloseSlotCovAssembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The pairing with a slot symbol as a time integral

Lemma 8.9. The extraction pairing of the slot symbol with two fields which vanish at negative times
is the time integral of the quadratic form of the operators of the scalar slot symbols, with
coefficients evaluated along the rapid angle.

* `fixedRowsSlotCurve`: the coefficients along the rapid angle.
* `evaluatedPairing_eq_fixedRows`: the identity.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace NLW

local notation "ST" => ℝ × Space
local notation "CMat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Pair" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))
local notation "Op" => L² →L[ℂ] L²
local notation "PairOp" => Pair →L[ℂ] Pair

/-- The coefficients of the slot symbol along the rapid angle. -/
@[expose] def fixedRowsSlotCurve (V : C(ℝ, ℝ)) (R : ℝ → CMat) (δ h : ℝ) (l : Fin 3) (i j : Fin 2)
    (t : ℝ) : ℂ :=
  fixedRowsSlotCoeff (R (1 / (δ * carrierScale h δ t))) (deriv R (1 / (δ * carrierScale h δ t)))
    (V (1 / (δ * carrierScale h δ t))) l i j

/-- The coefficients along the rapid angle are measurable, with a bound which does not depend on the
scale. -/
theorem exists_fixedRowsSlotCurve_bound {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi)) {R : ℝ → CMat}
    (hR : ContDiff ℝ ∞ R) (hper : Periodic R (2 * Real.pi)) : ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ δ h l i j,
      Measurable (fixedRowsSlotCurve V R δ h l i j) ∧ ∀ t, ‖fixedRowsSlotCurve V R δ h l i j t‖ ≤ c₀ := by
  have hper' : Periodic (deriv R) (2 * Real.pi) := fun t ↦ by
    refine (deriv_comp_add_const (f := R) (2 * Real.pi) t).symm.trans ?_
    exact congrArg (fun f : ℝ → CMat ↦ deriv f t) (funext hper)
  have hR' : Continuous (deriv R) := hR.continuous_deriv (by simp)
  obtain ⟨M₀, hM₀, hM⟩ := exists_fixedRows_profile_bound hR.continuous hper
  obtain ⟨M₁, hM₁, hM'⟩ := exists_fixedRows_profile_bound hR' hper'
  obtain ⟨V₁, hV₁⟩ := (hV.isBounded_of_continuous Real.two_pi_pos.ne' V.continuous).exists_norm_le
  have hV₁' (t : ℝ) : |V t| ≤ V₁ := hV₁ _ (mem_range_self t)
  have hV₁₀ : 0 ≤ V₁ := (abs_nonneg _).trans (hV₁' 0)
  refine ⟨2 * (M₀ + M₁) * (1 + V₁), by positivity, fun δ h l i j ↦ ⟨?_, fun t ↦ ?_⟩⟩
  · have hθ : Measurable fun t ↦ 1 / (δ * carrierScale h δ t) :=
      measurable_const.div ((scale_continuous h δ).measurable.const_mul δ)
    have hent {M : ℝ → CMat} (hM : Continuous M) (i j : Fin 2) : Measurable fun t ↦
        M (1 / (δ * carrierScale h δ t)) i j :=
      ((continuous_apply j).comp ((continuous_apply i).comp hM)).measurable.comp hθ
    exact measurable_fixedRowsSlotCoeff (hent hR.continuous) (hent hR') (V.continuous.measurable.comp hθ)
      l i j
  · exact norm_fixedRowsSlotCoeff_le (fun i j ↦ (hM _ i j).trans (le_add_of_nonneg_right hM₁))
      (fun i j ↦ (hM' _ i j).trans (le_add_of_nonneg_left hM₀)) (hV₁' _) l i j

variable {outer κ β C : ℝ} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {φ g s : WeylTestAmbient → ℝ}

/-- Lemma 8.9: the operator of the slot symbol. -/
theorem represents_fixedRows_slots (hB : FixedRowsFrame outer κ β B) {p : WeylPhaseAmbient}
    (hp : p ∈ weylPhaseTorus) {H : ℝ} (hH : 0 ≤ H)
    (hF : ∀ l n, ContDiff ℝ ∞ (fixedRowsSlotFactor φ g s l n))
    (hC : ∀ l, ∀ n ≤ 2, FixedRowsAmp C (fixedRowsAmplitude hB.outer_pos B
      (fixedRowsSlotFactor φ g s l n) p H)) (V : C(ℝ, ℝ)) (R : ℝ → CMat) (z : Circle) :
    SlotCovRepresents (slotCovEval B
      (fun y ↦ (graphSourceCutoff hB.outer_pos (lt_add_one outer) y : ℂ))
      (fun ξ ↦ ((1 - graphSourceCutoff zero_lt_one one_lt_two ξ : ℝ) : ℂ) ^ 2)
      (fun x ↦ vanishCloseGapSymbol V g s φ R (z, x)) p H (max 1 (Real.log (1 / H))))
      (slotCovMatrixOp fun i j ↦ ∑ l, fixedRowsSlotCoeff (R (Complex.arg z)) (deriv R (Complex.arg z))
        (V (Complex.arg z)) l i j • fixedRowsOperator (fixedRowsAmplitude hB.outer_pos B
          (fixedRowsSlotFactor φ g s l (fixedRowsPower i + fixedRowsPower j)) p H)) :=
  slotCovRepresents_matrixOp fun i j u ↦ fixedRows_symbolOp_sum hB hp hH (fun l ↦ hF l _)
    (fun l ↦ hC l _ (fixedRowsPower_add_le i j)) _
    (G := fun x ↦ vanishCloseGapSymbol V g s φ R (z, x) i j)
    (fun x ↦ vanishCloseGapSymbol_eq_slots V g s φ R z x i j) u

/-- Lemma 8.9: the extraction pairing as a time integral over the operators of the scalar slot
symbols. -/
theorem evaluatedPairing_eq_fixedRows {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi))
    (hB : FixedRowsFrame outer κ β B) (hg : ContDiff ℝ ∞ g) (hg₀ : ∀ x, 0 < g x) (hs : ContDiff ℝ ∞ s)
    {a b₁ : ℝ} (ha : 0 < a) (hb₁ : b₁ < 1) (hφ : ContDiff ℝ ∞ φ)
    (hφs : ∀ x, φ x ≠ 0 → x ∈ fixedRowsSlots a b₁) {R : ℝ → CMat} (hR : ContDiff ℝ ∞ R)
    (hper : Periodic R (2 * Real.pi)) (hherm : ∀ t, (R t).IsHermitian) {δ h : ℝ} (hδ : 0 < δ)
    (hh : 0 < h) (hh₁ : h ≤ 1) {phase : ℝ → WeylPhaseAmbient} (hpm : Measurable phase)
    (hp : ∀ t, phase t ∈ weylPhaseTorus)
    (hC : ∀ l, ∀ n ≤ 2, ∀ H ∈ Ioc (0 : ℝ) 1, ∀ p ∈ weylPhaseTorus, FixedRowsAmp C
      (fixedRowsAmplitude hB.outer_pos B (fixedRowsSlotFactor φ g s l n) p H)) {Z Y : ST → ℂ}
    (hZ : Measurable Z) (hY : Measurable Y) (hZ₂ : MemLp Z 2 MST) (hY₂ : MemLp Y 2 MST)
    (hZs : ∀ t, MemLp (fun x ↦ Z (t, x)) 2 volume) (hYs : ∀ t, MemLp (fun x ↦ Y (t, x)) 2 volume)
    (h₀ : ∀ t < 0, ∀ x, Z (t, x) = 0 ∧ Y (t, x) = 0) :
    evaluatedFastWeylMatrixPairing (volume : Measure ℝ) B
        (graphSourceCutoff hB.outer_pos (lt_add_one outer))
        (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) (vanishCloseGapSymbol V g s φ R)
        (vanishCloseGapAngle δ h) phase (carrierScale h δ)
        (fun a ↦ max 1 (Real.log (1 / carrierScale h δ a))) Z Y =
      (∫ t in Ici (0 : ℝ), inner ℂ (rowsPair Z Y t) (slotCovMatrixOp (fun i j ↦ ∑ l,
        fixedRowsSlotCurve V R δ h l i j t • fixedRowsOperator (fixedRowsAmplitude hB.outer_pos B
          (fixedRowsSlotFactor φ g s l (fixedRowsPower i + fixedRowsPower j)) (phase t)
            (carrierScale h δ t))) (rowsPair Z Y t))).re := by
  have hφs' (x : WeylTestAmbient) (hx : φ x ≠ 0) : x.2.2.2.1 ∈ Icc a b₁ := hφs x hx
  have hF (l : Fin 3) (n : ℕ) := contDiff_fixedRowsSlotFactor hg hg₀ hs hφ ha hb₁ hφs l n
  have hEll := hB.lower
  let H := carrierScale h δ
  let N (t : ℝ) := max 1 (Real.log (1 / H t))
  have hH (t : ℝ) : 0 < H t := scale_pos hh δ t
  have hHc : Continuous H := scale_continuous h δ
  have hN (t : ℝ) : 0 < N t := zero_lt_one.trans_le (le_max_left 1 _)
  have hNm : Measurable N := measurable_const.max ((measurable_const.div hHc.measurable).log)
  -- the cutoffs
  obtain ⟨hχs, -, hχK, -, -⟩ := graph_source_cutoff_spec hB.outer_pos (lt_add_one outer)
  obtain ⟨hρs, -, hρK, hρb, hρ₁⟩ :=
    graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  let χ₁ : Space → ℂ := fun y ↦ (graphSourceCutoff hB.outer_pos (lt_add_one outer) y : ℂ)
  let ρ : Space → ℝ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x
  let ρ₂ : Space → ℂ := fun ξ ↦ (ρ ξ : ℂ) ^ 2
  have hχ₁s : ContDiff ℝ ∞ χ₁ := Complex.ofRealCLM.contDiff.comp hχs
  have hχ₁c : HasCompactSupport χ₁ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (outer + 1))
      fun y hy ↦ ?_
    by_contra h
    refine hy ?_
    change (graphSourceCutoff hB.outer_pos (lt_add_one outer) y : ℂ) = 0
    rw [image_eq_zero_of_notMem_tsupport fun h' ↦ h (ball_subset_closedBall (hχK h')),
      Complex.ofReal_zero]
  have hρs' : ContDiff ℝ ∞ ρ := contDiff_const.sub hρs
  have hρ₂s : ContDiff ℝ ∞ ρ₂ := (Complex.ofRealCLM.contDiff.comp hρs').pow 2
  have hρb' (x : Space) : |ρ x| ≤ 1 := by
    have hx := hρb x
    change |1 - graphSourceCutoff zero_lt_one one_lt_two x| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
    exact sub_le_self 1 hx.1
  have hlo (x : Space) (hx : ‖x‖ < 1) : ρ₂ x = 0 := by
    change ((1 - graphSourceCutoff zero_lt_one one_lt_two x : ℝ) : ℂ) ^ 2 = 0
    rw [hρ₁ x (mem_closedBall_zero_iff.mpr hx.le), sub_self, Complex.ofReal_zero, zero_pow two_ne_zero]
  have hhi (x : Space) (hx : 2 ≤ ‖x‖) : ρ₂ x = 1 := by
    change ((1 - graphSourceCutoff zero_lt_one one_lt_two x : ℝ) : ℂ) ^ 2 = 1
    have hx' : x ∉ tsupport (graphSourceCutoff zero_lt_one one_lt_two) :=
      fun hy ↦ (not_lt_of_ge hx) (mem_ball_zero_iff.mp (hρK hy))
    rw [image_eq_zero_of_notMem_tsupport hx', sub_zero, Complex.ofReal_one, one_pow]
  -- the operators at all times
  have hent (z : Circle) (i j : Fin 2) :
      ContDiff ℝ ∞ fun x ↦ vanishCloseGapSymbol V g s φ R (z, x) i j := by
    simp only [vanishCloseGapSymbol_eq_slots]
    exact ContDiff.sum fun l _ ↦ contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hF l _))
  have hLex (t : ℝ) : ∃ L : PairOp, SlotCovRepresents (slotCovEval B χ₁ ρ₂
      (fun x ↦ vanishCloseGapSymbol V g s φ R (vanishCloseGapAngle δ h t, x)) (phase t) (H t) (N t)) L := by
    choose G hG using fun i j ↦ (slotCovTest_compactWeylTestWithDirection (p := phase t) hB.pos
      (hEll _ (hp t)) hB.smooth hχ₁s hχ₁c (hent (vanishCloseGapAngle δ h t) i j) hρ₂s zero_lt_one hlo hhi
      (hH t).le (hN t)).exists_op
    exact ⟨slotCovMatrixOp G, slotCovRepresents_matrixOp hG⟩
  choose L hL using hLex
  have hprobe := vanishCloseGapSymbol_probe hV hg hg₀ hs ha hb₁ hφ hφs' hR hper
  have hpair := evaluatedFastWeylMatrixPairing_eq_integral_inner hB.pos hEll hB.smooth hχs
    (hχK.trans ball_subset_closedBall) hρs'.continuous.measurable hρb'
    (vanishCloseGapSymbol_isHermitian V g s φ hR hherm) (fun k ↦ (hprobe k).1.measurable)
    (fun k ↦ (hprobe k).2.1) (fun k j _ ↦ ((hprobe k).2.2 j).continuousOn)
    (measurable_vanishCloseGapAngle δ h) hpm hp hHc.measurable (fun t ↦ (hH t).le) hNm hN hZ hY hZ₂ hY₂
    (U := rowsPair Z Y) (fun t ↦ ⟨by rw [rowsPair_zero]; exact rowsSlice_ae (hZs t), by
      rw [rowsPair_one]; exact rowsSlice_ae (hYs t)⟩) hL
  refine hpair.trans (congrArg Complex.re ?_)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici (0 : ℝ)) fun t ht ↦ ?_]
  · refine setIntegral_congr_fun measurableSet_Ici fun t ht ↦ ?_
    have hHt : H t ∈ Ioc (0 : ℝ) 1 := ⟨hH t, ((carrierScale_mem_Icc hh.le hδ.le ht).2).trans hh₁⟩
    have hR'p : Periodic (deriv R) (2 * Real.pi) := fun t ↦ by
      refine (deriv_comp_add_const (f := R) (2 * Real.pi) t).symm.trans ?_
      exact congrArg (fun f : ℝ → CMat ↦ deriv f t) (funext hper)
    have h₁ := (hL t).unique (represents_fixedRows_slots hB (hp t) (hH t).le hF
      (fun l n hn ↦ hC l n hn (H t) hHt _ (hp t)) V R (vanishCloseGapAngle δ h t))
    rw [h₁, periodic_vanishCloseGapAngle hper, periodic_vanishCloseGapAngle hR'p,
      periodic_vanishCloseGapAngle hV]
    rfl
  · have ht' : t < 0 := not_le.mp ht
    rw [rowsPair, rowsSlice_eq_zero fun x ↦ (h₀ t ht' x).1, rowsSlice_eq_zero fun x ↦ (h₀ t ht' x).2,
      map_zero, map_zero, add_zero, inner_zero_left]

end NLW
