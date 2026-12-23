module

public import NLW.Acoustic.VanishCloseMeasureTransportWeight
public import NLW.Acoustic.VanishCloseMeasureTransportSlot
public import NLW.Acoustic.VanishCloseGapExtraction

import all NLW.Acoustic.VanishCloseAssembleFaceIntegrated
import NLW.Acoustic.VanishCloseFixedRowsPairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The pairings of the extraction as time integrals

(8.8), and Lemma 8.10. The pairing of the extraction with the symbol of a test is the time integral
of the pairing with the operator of this test. The four polarizations of two fields give the pairing
of the two fields with each other.

* `MeasureTransportField`: square integrable fields which vanish at negative times.
* `measureTransportForm`: the pairing on a time slice.
* `evaluatedWeylPairing_eq_form`: the pairing of the extraction.
* `form_polarization`: the imaginary part of the pairing of two fields, on a time slice.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "PS" => ℝ × WeylPhaseAmbient × Space
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

/-- A square integrable field in time and frequency with square integrable slices which vanishes at negative
times. -/
structure MeasureTransportField (u : ST → ℂ) : Prop where
  measurable : Measurable u
  memLp : MemLp u 2 MST
  slice : ∀ t, MemLp (fun x ↦ u (t, x)) 2 volume
  forward : ∀ t < 0, ∀ x, u (t, x) = 0

namespace MeasureTransportField

variable {u w : ST → ℂ}

theorem add_smul (hu : MeasureTransportField u) (hw : MeasureTransportField w) (c : ℂ) :
    MeasureTransportField (u + c • w) :=
  ⟨hu.measurable.add (hw.measurable.const_smul c), hu.memLp.add (hw.memLp.const_smul c),
    fun t ↦ (hu.slice t).add ((hw.slice t).const_smul c), fun t ht x ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, hu.forward t ht x, hw.forward t ht x, smul_zero, add_zero]⟩

theorem slice_le (hu : MeasureTransportField u) (t : ℝ) :
    FixedRowsLe (fun x ↦ u (t, x)) (lpNorm (fun x ↦ u (t, x)) 2 volume) := ⟨hu.slice t, le_rfl⟩

theorem slice_measurable (hu : MeasureTransportField u) (t : ℝ) : Measurable fun x ↦ u (t, x) :=
  hu.measurable.comp (measurable_const.prodMk measurable_id)

theorem integrable_sq (hu : MeasureTransportField u) :
    Integrable (fun t ↦ lpNorm (fun x ↦ u (t, x)) 2 volume ^ 2) ∧
      ∫ t, lpNorm (fun x ↦ u (t, x)) 2 volume ^ 2 = lpNorm u 2 MST ^ 2 :=
  memLp_slice_norm hu.measurable hu.memLp

end MeasureTransportField

variable {G : PS × Space → ℝ} {H : ℝ → ℝ} {θ : ℝ → WeylPhaseAmbient} {u w : ST → ℂ}

/-- The pairing of two fields with the operator of a test on a time slice. -/
@[expose] def measureTransportForm (G : PS × Space → ℝ) (H : ℝ → ℝ) (θ : ℝ → WeylPhaseAmbient)
    (u w : ST → ℂ) (t : ℝ) : ℂ :=
  ∫ x, assembleOp G (H t) (θ t) (fun ξ ↦ u (t, ξ)) x * conj (w (t, x))

/-- The operators of a test on the time slices of a field are jointly measurable. -/
theorem measurable_assembleOp_time (hG : AssembleSmooth G) (hH : Measurable H) (hθ : Measurable θ)
    (hu : Measurable u) :
    Measurable fun z : ST ↦ assembleOp G (H z.1) (θ z.1) (fun ξ ↦ u (z.1, ξ)) z.2 := by
  have h₁ : Measurable fun w : ℝ × Space × Space ↦ (((H w.1, θ w.1, H w.1 • w.2.2), w.2.1) : PS × Space) :=
    ((hH.comp measurable_fst).prodMk ((hθ.comp measurable_fst).prodMk
      ((hH.comp measurable_fst).smul measurable_snd.snd))).prodMk measurable_snd.fst
  have hq : Measurable fun w : ℝ × Space × Space ↦
      assembleFourier G (H w.1, θ w.1, H w.1 • w.2.2) w.2.1 := by
    have h := (continuous_assembleFourier hG).measurable.comp h₁
    simp only [comp_def] at h
    exact h
  have h := measurable_timeWeylShiftIntegral (ν := (volume : Measure Space)) hq hu
  unfold timeWeylShiftIntegral weylShiftIntegral at h
  unfold assembleOp weylFourierOp assembleAmp
  exact h

theorem stronglyMeasurable_form (hG : AssembleSmooth G) (hH : Measurable H) (hθ : Measurable θ)
    (hu : Measurable u) (hw : Measurable w) : StronglyMeasurable (measureTransportForm G H θ u w) :=
  ((measurable_assembleOp_time hG hH hθ hu).mul
    (Complex.continuous_conj.measurable.comp hw)).stronglyMeasurable.integral_prod_right'

/-- The pairing on a slice is bounded by the norms of the two slices, also with absolute values inside. -/
theorem exists_form_le (hG : AssembleSmooth G) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : ℝ → ℝ) (θ : ℝ → WeylPhaseAmbient)
    {u w : ST → ℂ}, MeasureTransportField u → MeasureTransportField w → ∀ t,
      Integrable (fun x ↦ assembleOp G (H t) (θ t) (fun ξ ↦ u (t, ξ)) x * conj (w (t, x))) ∧
      ‖measureTransportForm G H θ u w t‖ ≤
        C * lpNorm (fun x ↦ u (t, x)) 2 volume * lpNorm (fun x ↦ w (t, x)) 2 volume ∧
      ∫ x, ‖assembleOp G (H t) (θ t) (fun ξ ↦ u (t, ξ)) x * conj (w (t, x))‖ ≤
        C * lpNorm (fun x ↦ u (t, x)) 2 volume * lpNorm (fun x ↦ w (t, x)) 2 volume := by
  obtain ⟨C, hC, h⟩ := exists_assembleAmp_le hG
  refine ⟨fixedRowsMass * C, mul_nonneg fixedRowsMass_nonneg hC, fun H θ {u w} hu hw t ↦ ?_⟩
  have h₁ := ((h (H t) (θ t)).op_le (hu.slice_measurable t) (hu.slice_le t)).2
  have h₂ := hw.slice_le t
  refine ⟨fixedRows_integrable_mul_conj h₁ h₂, fixedRows_norm_integral_mul_conj_le h₁ h₂, ?_⟩
  -- the same bound for the absolute values
  have habs {f : Space → ℂ} {a : ℝ} (hf : FixedRowsLe f a) : FixedRowsLe (fun x ↦ ((‖f x‖ : ℝ) : ℂ)) a := by
    have h := hf.of_norm_le (g := fun x ↦ ((‖f x‖ : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.1.aestronglyMeasurable.norm) zero_le_one
      fun x ↦ by rw [one_mul, Complex.norm_real, norm_norm]
    rwa [one_mul] at h
  have h₃ := fixedRows_norm_integral_mul_conj_le (habs h₁) (habs h₂)
  refine le_trans (le_of_eq ?_) h₃
  have e : (∫ x, ((‖weylFourierOp volume (assembleAmp G (H t) (θ t)) (fun ξ ↦ u (t, ξ)) x‖ : ℝ) : ℂ) *
      conj ((‖w (t, x)‖ : ℝ) : ℂ)) =
        ((∫ x, ‖assembleOp G (H t) (θ t) (fun ξ ↦ u (t, ξ)) x * conj (w (t, x))‖ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [norm_mul, RCLike.norm_conj, Complex.conj_ofReal]
    exact (Complex.ofReal_mul _ _).symm
  rw [e, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]

/-- The pairings are integrable in time. -/
theorem integrable_form (hG : AssembleSmooth G) (hH : Measurable H) (hθ : Measurable θ)
    (hu : MeasureTransportField u) (hw : MeasureTransportField w) :
    Integrable (measureTransportForm G H θ u w) ∧
    Integrable (fun z : ST ↦ assembleOp G (H z.1) (θ z.1) (fun ξ ↦ u (z.1, ξ)) z.2 * conj (w z)) MST := by
  obtain ⟨C, hC, h⟩ := exists_form_le hG
  have hdom : Integrable fun t ↦ C * (lpNorm (fun x ↦ u (t, x)) 2 volume ^ 2 +
      lpNorm (fun x ↦ w (t, x)) 2 volume ^ 2) := (hu.integrable_sq.1.add hw.integrable_sq.1).const_mul C
  have hle (t : ℝ) : C * lpNorm (fun x ↦ u (t, x)) 2 volume * lpNorm (fun x ↦ w (t, x)) 2 volume ≤
      C * (lpNorm (fun x ↦ u (t, x)) 2 volume ^ 2 + lpNorm (fun x ↦ w (t, x)) 2 volume ^ 2) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    nlinarith only [sq_nonneg (lpNorm (fun x ↦ u (t, x)) 2 volume - lpNorm (fun x ↦ w (t, x)) 2 volume),
      sq_nonneg (lpNorm (fun x ↦ u (t, x)) 2 volume), sq_nonneg (lpNorm (fun x ↦ w (t, x)) 2 volume)]
  have hm : Measurable fun z : ST ↦ assembleOp G (H z.1) (θ z.1) (fun ξ ↦ u (z.1, ξ)) z.2 * conj (w z) :=
    (measurable_assembleOp_time hG hH hθ hu.measurable).mul (Complex.continuous_conj.measurable.comp hw.measurable)
  refine ⟨hdom.mono' (stronglyMeasurable_form hG hH hθ hu.measurable hw.measurable).aestronglyMeasurable
    (.of_forall fun t ↦ ((h H θ hu hw t).2.1).trans (hle t)), ?_⟩
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨.of_forall fun t ↦ (h H θ hu hw t).1, ?_⟩
  refine hdom.mono' hm.aestronglyMeasurable.norm.integral_prod_right' (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact ((h H θ hu hw t).2.2).trans (hle t)

/-- (8.8): the pairing of the extraction with the symbol of a test is the time integral of the
pairings on the slices, if the symbol is a test at the scales of the field.
-/
theorem evaluatedWeylPairing_eq_form {outer : ℝ} (ho : 0 < outer)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {q : WeylTestAmbient → ℝ} (hG : AssembleSmooth G)
    (hH : Measurable H) (hθ : Measurable θ) (hu : MeasureTransportField u)
    (hq : ∀ t, 0 ≤ t → ∀ ξ y : Space,
      fixedRowsTest ho B q (θ t) (H t) ξ y = ((G ((H t, θ t, H t • ξ), y) : ℝ) : ℂ)) :
    evaluatedWeylPairing (volume : Measure ℝ) B (graphSourceCutoff ho (lt_add_one outer))
      (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q θ H
      (fun a ↦ max 1 (Real.log (1 / H a))) u = ∫ t, (measureTransportForm G H θ u u t).re := by
  obtain ⟨i₁, i₂⟩ := integrable_form hG hH hθ hu hu
  have hpt (z : ST) : timeWeylShiftIntegral volume (fun q' : ℝ × Space × Space ↦
      𝓕 (compactWeylTestWithDirection B (fun y ↦ (graphSourceCutoff ho (lt_add_one outer) y : ℂ))
        (fun ξ ↦ ((1 - graphSourceCutoff zero_lt_one one_lt_two ξ : ℝ) : ℂ) ^ 2) (fun r ↦ (q r : ℂ)) (θ q'.1)
          (H q'.1) (max 1 (Real.log (1 / H q'.1))) q'.2.2) q'.2.1) u z * conj (u z) =
      assembleOp G (H z.1) (θ z.1) (fun ξ ↦ u (z.1, ξ)) z.2 * conj (u z) := by
    rcases lt_or_ge z.1 0 with ht | ht
    · have h : u z = 0 := hu.forward z.1 ht z.2
      rw [h, map_zero, mul_zero, mul_zero]
    · congr 1
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      change 𝓕 (fixedRowsTest ho B q (θ z.1) (H z.1) (z.2 - (1 / 2 : ℝ) • y)) y * u (z.1, z.2 - y) = _
      rw [show fixedRowsTest ho B q (θ z.1) (H z.1) (z.2 - (1 / 2 : ℝ) • y) = _ from
        funext (hq z.1 ht (z.2 - (1 / 2 : ℝ) • y))]
      rfl
  unfold evaluatedWeylPairing
  rw [integral_congr_ae (.of_forall hpt), integral_prod _ i₂]
  exact (integral_re i₁).symm

/-- The operators of tests are symmetric. -/
theorem form_symm (hG : AssembleSmooth G) (hu : MeasureTransportField u) (hw : MeasureTransportField w) (t : ℝ) :
    measureTransportForm G H θ w u t = conj (measureTransportForm G H θ u w t) := by
  obtain ⟨C, -, h⟩ := exists_assembleAmp_le hG
  refine ((h (H t) (θ t)).pairing (conj_assembleAmp G (H t) (θ t)) (hw.slice_measurable t)
    (hu.slice_measurable t) (hw.slice_le t) (hu.slice_le t)).trans ?_
  unfold measureTransportForm
  rw [← integral_conj]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [map_mul, Complex.conj_conj]
  exact mul_comm _ _

/-- The polarization of the two fields with coefficient `-i` gives the imaginary part of their pairing. -/
theorem form_polarization (hG : AssembleSmooth G) (hu : MeasureTransportField u)
    (hw : MeasureTransportField w) (t : ℝ) :
    (measureTransportForm G H θ (u + (-Complex.I) • w) (u + (-Complex.I) • w) t).re =
      (measureTransportForm G H θ u u t).re + (measureTransportForm G H θ w w t).re -
        2 * (measureTransportForm G H θ u w t).im := by
  obtain ⟨C, hC, h⟩ := exists_form_le hG
  obtain ⟨C', -, h'⟩ := exists_assembleAmp_le hG
  let A (f : ST → ℂ) (x : Space) : ℂ := assembleOp G (H t) (θ t) (fun ξ ↦ f (t, ξ)) x
  have hlin : ∀ᵐ x, A (u + (-Complex.I) • w) x = A u x + (-Complex.I) * A w x := by
    have h₁ := ((h' (H t) (θ t)).op_le (hu.slice_measurable t) (hu.slice_le t)).1
    have h₂ := ((h' (H t) (θ t)).op_le (hw.slice_measurable t) (hw.slice_le t)).1
    filter_upwards [h₁, h₂] with x hx₁ hx₂
    simp only [A, assembleOp, weylFourierOp]
    rw [← integral_const_mul, ← integral_add hx₁ (hx₂.const_mul _)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have i₁ := (h H θ hu hu t).1
  have i₂ := (h H θ hu hw t).1
  have i₃ := (h H θ hw hu t).1
  have i₄ := (h H θ hw hw t).1
  have e : measureTransportForm G H θ (u + (-Complex.I) • w) (u + (-Complex.I) • w) t =
      (measureTransportForm G H θ u u t + Complex.I * measureTransportForm G H θ u w t) +
        ((-Complex.I) * measureTransportForm G H θ w u t + measureTransportForm G H θ w w t) := by
    unfold measureTransportForm
    have e₁ := integral_add i₁ (i₂.const_mul Complex.I)
    have e₂ := integral_add (i₃.const_mul (-Complex.I)) i₄
    have e₃ := integral_add (i₁.add (i₂.const_mul Complex.I)) ((i₃.const_mul (-Complex.I)).add i₄)
    rw [← integral_const_mul, ← integral_const_mul]
    refine Eq.trans ?_ (e₃.trans (congrArg₂ (· + ·) e₁ e₂))
    refine integral_congr_ae (hlin.mono fun x hx ↦ ?_)
    change A (u + (-Complex.I) • w) x * conj (u (t, x) + (-Complex.I) * w (t, x)) = _
    rw [hx, map_add, map_mul, map_neg, Complex.conj_I]
    change _ = (A u x * conj (u (t, x)) + Complex.I * (A u x * conj (w (t, x)))) +
      ((-Complex.I) * (A w x * conj (u (t, x))) + A w x * conj (w (t, x)))
    linear_combination (-(A w x * conj (w (t, x)))) * Complex.I_mul_I
  rw [e, form_symm hG hu hw]
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im]
  ring

end NLW
