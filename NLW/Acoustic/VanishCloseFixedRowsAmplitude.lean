module

public import NLW.Acoustic.VanishCloseFixedRowsSymbols
public import NLW.Acoustic.VanishCloseFixedRowsCommutator
public import NLW.Acoustic.VanishCloseSlotCovIdentification
public import NLW.Acoustic.GraphSourceCutoffs

import all NLW.Scalar.AdjointCoercivity
import NLW.Scalar.WeylPolynomialTests
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Localized amplitudes of evaluated symbols

Appendix B.4, (B.19). A smooth real symbol of the slow variables, supported in a compact part `[a,
b]` of the carrier slots, is evaluated at one phase and one scale `H`. Its Fourier amplitude decays
rapidly in the shift, is localized at frequencies `⟨ξ⟩ ∼ 1 / H`, and is Lipschitz in the frequency
with a constant of size `H`. The bounds are uniform for phases on the torus and scales in `(0, 1]`,
also if the symbol depends smoothly on the scale.

* `fixedRowsTest`, `fixedRowsAmplitude`: the evaluated symbol and its Fourier amplitude.
* `exists_fixedRowsAmplitude_bounds`: decay and derivative bounds, with uniform constants.
* `fixedRowsPoint`: the slow variables at a point of phase space, with their basic properties.
* `exists_fixedRowsSym`: the localized amplitudes.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace

namespace NLW

local notation "J" => japaneseBracket

/-- The low-frequency cutoff of the evaluated tests. -/
@[expose] def fixedRowsLow (ξ : Space) : ℝ := 1 - graphSourceCutoff zero_lt_one one_lt_two ξ

/-- The slow variables at one point `(ξ, y)` of phase space, at the scale `H`. -/
@[expose] def fixedRowsPoint (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
    (p : WeylPhaseAmbient) (H : ℝ) (ξ y : Space) : WeylTestAmbient :=
  (p, y, ‖ξ‖⁻¹ • ξ, twoScaleCoordinates (H * Real.sqrt (1 + ⟪ξ, B (p, y) ξ⟫_ℝ))
    (max 1 (Real.log (1 / H))))

/-- A real symbol evaluated at one phase and one scale. -/
@[expose] def fixedRowsTest {outer : ℝ} (ho : 0 < outer)
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (F : WeylTestAmbient → ℝ)
    (p : WeylPhaseAmbient) (H : ℝ) : Space → Space → ℂ :=
  compactWeylTestWithDirection B (fun y ↦ (graphSourceCutoff ho (lt_add_one outer) y : ℂ))
    (fun ξ ↦ ((1 - graphSourceCutoff zero_lt_one one_lt_two ξ : ℝ) : ℂ) ^ 2) (fun x ↦ (F x : ℂ))
    p H (max 1 (Real.log (1 / H)))

/-- The Fourier amplitude of an evaluated symbol. -/
@[expose] def fixedRowsAmplitude {outer : ℝ} (ho : 0 < outer)
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (F : WeylTestAmbient → ℝ)
    (p : WeylPhaseAmbient) (H : ℝ) (z ξ : Space) : ℂ :=
  𝓕 (fixedRowsTest ho B F p H ξ) z

theorem fixedRowsTest_apply {outer : ℝ} (ho : 0 < outer)
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (F : WeylTestAmbient → ℝ)
    (p : WeylPhaseAmbient) (H : ℝ) (ξ y : Space) : fixedRowsTest ho B F p H ξ y =
      ((fixedRowsLow ξ ^ 2 * (graphSourceCutoff ho (lt_add_one outer) y *
        F (fixedRowsPoint B p H ξ y)) : ℝ) : ℂ) := by
  change ((1 - graphSourceCutoff zero_lt_one one_lt_two ξ : ℝ) : ℂ) ^ 2 *
    ((graphSourceCutoff ho (lt_add_one outer) y : ℂ) * (F (fixedRowsPoint B p H ξ y) : ℂ)) = _
  rw [fixedRowsLow]
  push_cast
  ring

section Cutoffs

theorem contDiff_fixedRowsLow : ContDiff ℝ ∞ fun ξ : Space ↦
    ((1 - graphSourceCutoff zero_lt_one one_lt_two ξ : ℝ) : ℂ) ^ 2 :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub
    (graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two).1)).pow 2

theorem fixedRowsLow_eq_zero {ξ : Space} (hξ : ‖ξ‖ < 1) : fixedRowsLow ξ = 0 := by
  obtain ⟨-, -, -, -, h⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  rw [fixedRowsLow, h ξ (mem_closedBall_zero_iff.mpr hξ.le), sub_self]

theorem fixedRowsLow_eq_one {ξ : Space} (hξ : 2 ≤ ‖ξ‖) : fixedRowsLow ξ = 1 := by
  obtain ⟨-, -, h, -, -⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  have hx : ξ ∉ tsupport (graphSourceCutoff zero_lt_one one_lt_two) :=
    fun hy ↦ (not_lt_of_ge hξ) (mem_ball_zero_iff.mp (h hy))
  rw [fixedRowsLow, image_eq_zero_of_notMem_tsupport hx, sub_zero]

theorem contDiff_fixedRowsCutoff {outer : ℝ} (ho : 0 < outer) :
    ContDiff ℝ ∞ fun y ↦ (graphSourceCutoff ho (lt_add_one outer) y : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (graph_source_cutoff_spec ho (lt_add_one outer)).1

theorem tsupport_fixedRowsCutoff {outer : ℝ} (ho : 0 < outer) :
    tsupport (fun y ↦ (graphSourceCutoff ho (lt_add_one outer) y : ℂ)) ⊆
      closedBall (0 : Space) (outer + 1) := by
  obtain ⟨-, -, h, -, -⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  have hs : support (fun y ↦ (graphSourceCutoff ho (lt_add_one outer) y : ℂ)) ⊆
      support (graphSourceCutoff ho (lt_add_one outer)) := fun y hy hz ↦ hy (by
    dsimp only
    rw [hz, Complex.ofReal_zero])
  exact (closure_mono hs).trans (h.trans ball_subset_closedBall)

end Cutoffs

variable {outer : ℝ} (ho : 0 < outer) {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}

/-- Appendix B.4, (B.19): the amplitude of a symbol which depends smoothly on the scale. -/
theorem exists_fixedRowsAmplitude_bounds (hκ : 0 < κ) (hB : ContDiff ℝ ∞ B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, κ * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    {F : ℝ × WeylTestAmbient → ℝ} (hF : ContDiff ℝ ∞ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H ∈ Ioc (0 : ℝ) 1, ∀ p ∈ weylPhaseTorus,
      FixedRowsAmp C (fixedRowsAmplitude ho B (fun x ↦ F (H, x)) p H) ∧
      ∀ z, Differentiable ℝ (fixedRowsAmplitude ho B (fun x ↦ F (H, x)) p H z) ∧
        ∀ ξ, ‖fderiv ℝ (fixedRowsAmplitude ho B (fun x ↦ F (H, x)) p H z) ξ‖ ≤
          C * (J ξ)⁻¹ * (J z ^ (8 : ℕ))⁻¹ := by
  let B' (w : (WeylPhaseAmbient × ℝ) × Space) : Space →L[ℝ] Space := B (w.1.1, w.2)
  let Q (w : (WeylPhaseAmbient × ℝ) × Space × Space × (ℝ × ℝ)) : ℂ :=
    (F (w.1.2, (w.1.1, w.2)) : ℂ)
  have hB' : ContDiff ℝ ∞ B' := hB.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hQ : ContDiff ℝ ∞ Q := Complex.ofRealCLM.contDiff.comp
    (hF.comp (contDiff_fst.snd.prodMk (contDiff_fst.fst.prodMk contDiff_snd)))
  obtain ⟨C, hC, h⟩ := exists_slotCov_test_amplitude_bounds
    (A := weylPhaseTorus ×ˢ Icc (0 : ℝ) 1) (K := closedBall (0 : Space) (outer + 1))
    (isCompact_weylPhaseTorus.prod isCompact_Icc) (isCompact_closedBall _ _) hκ
    (fun w hw ↦ hEll w.1 hw.1) hB' (contDiff_fixedRowsCutoff ho) (tsupport_fixedRowsCutoff ho) hQ
    contDiff_fixedRowsLow (zero_lt_one : (0 : ℝ) < 1)
    (fun ξ hξ ↦ by
      have h := fixedRowsLow_eq_zero hξ
      rw [fixedRowsLow] at h
      rw [h, Complex.ofReal_zero, zero_pow two_ne_zero])
    (R := 2) (fun ξ hξ ↦ by
      have h := fixedRowsLow_eq_one hξ
      rw [fixedRowsLow] at h
      rw [h, Complex.ofReal_one, one_pow])
  refine ⟨C, hC, fun H hH p hp ↦ ?_⟩
  obtain ⟨b, h₀, h₁, -⟩ := h (p, H) ⟨hp, hH.1.le, hH.2⟩ H hH.1.le (max 1 (Real.log (1 / H)))
    (zero_lt_one.trans_le (le_max_left 1 _))
  let a := fixedRowsTest ho B (fun x ↦ F (H, x)) p H
  have he (z : Space) : fixedRowsAmplitude ho B (fun x ↦ F (H, x)) p H z =
      fun ξ ↦ slotCovWeight z • slotCovAmplitude a z ξ :=
    funext fun ξ ↦ (smul_inv_smul₀ (slotCovWeight_pos z).ne' _).symm
  have hw (z : Space) : slotCovWeight z ≤ (J z ^ (8 : ℕ))⁻¹ :=
    inv_anti₀ (pow_pos (japaneseBracket_pos z) _)
      (pow_le_pow_right₀ (one_le_japaneseBracket z) (by norm_num))
  have hd (z : Space) : Differentiable ℝ (slotCovAmplitude a z) :=
    (b.contDiff z).differentiable two_ne_zero
  refine ⟨⟨?_, fun z ξ ↦ ?_⟩, fun z ↦ ⟨?_, fun ξ ↦ ?_⟩⟩
  · have e : uncurry (fixedRowsAmplitude ho B (fun x ↦ F (H, x)) p H) =
        fun w ↦ slotCovWeight w.1 • uncurry (slotCovAmplitude a) w :=
      funext fun w ↦ congrFun (he w.1) w.2
    rw [e]
    exact (measurable_slotCovWeight.comp measurable_fst).smul b.measurable
  · have h₂ := b.norm_le z ξ
    rw [h₀, Real.rpow_zero, mul_one] at h₂
    rw [he, norm_smul, Real.norm_of_nonneg (slotCovWeight_pos z).le, mul_comm]
    exact mul_le_mul h₂ (hw z) (slotCovWeight_pos z).le hC
  · rw [he]
    exact (hd z).const_smul (slotCovWeight z)
  · have h₂ := b.norm_fderiv_le z ξ
    rw [h₁, zero_sub, Real.rpow_neg_one] at h₂
    rw [he, fderiv_fun_const_smul (hd z ξ), norm_smul, Real.norm_of_nonneg (slotCovWeight_pos z).le,
      mul_comm]
    exact mul_le_mul h₂ (hw z) (slotCovWeight_pos z).le
      (mul_nonneg hC (inv_nonneg.mpr (japaneseBracket_pos ξ).le))

/-- The amplitude of a real symbol is Hermitian. -/
theorem conj_fixedRowsAmplitude (F : WeylTestAmbient → ℝ) (p : WeylPhaseAmbient) (H : ℝ)
    (z ξ : Space) : conj (fixedRowsAmplitude ho B F p H (-z) ξ) = fixedRowsAmplitude ho B F p H z ξ := by
  simp only [fixedRowsAmplitude, Real.fourier_eq', ← integral_conj]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [fixedRowsTest_apply, smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
    map_mul, Complex.conj_ofReal, Complex.conj_I, inner_neg_right, mul_neg, mul_neg,
    Complex.ofReal_neg, neg_mul, neg_neg]

section Point

/-- The magnitude of the slot at a point of phase space. -/
theorem fixedRowsPoint_magnitude {p : WeylPhaseAmbient} {H : ℝ} (hH : 0 ≤ H) (ξ y : Space) :
    graphJoinCompactMagnitude (fixedRowsPoint B p H ξ y) =
      H * Real.sqrt (1 + ⟪ξ, B (p, y) ξ⟫_ℝ) := by
  have h : 0 ≤ H * Real.sqrt (1 + ⟪ξ, B (p, y) ξ⟫_ℝ) := mul_nonneg hH (Real.sqrt_nonneg _)
  change H * Real.sqrt (1 + ⟪ξ, B (p, y) ξ⟫_ℝ) / (1 + H * Real.sqrt (1 + ⟪ξ, B (p, y) ξ⟫_ℝ)) /
    (1 - H * Real.sqrt (1 + ⟪ξ, B (p, y) ξ⟫_ℝ) / (1 + H * Real.sqrt (1 + ⟪ξ, B (p, y) ξ⟫_ℝ))) = _
  generalize H * Real.sqrt (1 + ⟪ξ, B (p, y) ξ⟫_ℝ) = m at *
  have h₁ : 1 + m ≠ 0 := by positivity
  have h₂ : 1 - m / (1 + m) = 1 / (1 + m) := by
    field_simp
    ring
  rw [h₂]
  field_simp

/-- The square of the bracket, from the square of the magnitude. -/
theorem fixedRows_bracket_sq (x : Space) :
    scalarBracketFrequency x ^ 2 = 1 + (2 * Real.pi) ^ 2 * ‖x‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- On the support of the slots the frequency is of size `1 / H`. -/
theorem fixedRowsPoint_frequency (hκ : 0 < κ) (hκ₁ : κ ≤ 1) {β : ℝ} (hβ : 1 ≤ β)
    {p : WeylPhaseAmbient} {y : Space} (hlow : ∀ v, κ * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hup : ∀ v, ⟪v, B (p, y) v⟫_ℝ ≤ β * ‖v‖ ^ 2) {H a₀ a b : ℝ} (hH : 0 ≤ H) (ha₀ : a₀ ≤ a)
    (ha : 0 < a) (hb : b < 1) {ξ : Space} (h : fixedRowsPoint B p H ξ y ∈ fixedRowsSlots a b) :
    a₀ / Real.sqrt β ≤ H * J ξ ∧ H * J ξ ≤ b / (1 - b) / Real.sqrt κ := by
  let m := H * Real.sqrt (1 + ⟪ξ, B (p, y) ξ⟫_ℝ)
  have hm : 0 ≤ m := mul_nonneg hH (Real.sqrt_nonneg _)
  have hq : 0 ≤ ⟪ξ, B (p, y) ξ⟫_ℝ := (mul_nonneg hκ.le (sq_nonneg _)).trans (hlow ξ)
  have hu : m / (1 + m) ∈ Icc a b := h
  have hm₁ : 0 < 1 + m := by positivity
  have h₁ : a ≤ m := by
    have := (le_div_iff₀ hm₁).mp hu.1
    nlinarith
  have h₂ : m ≤ b / (1 - b) := by
    rw [le_div_iff₀ (by linarith)]
    have := (div_le_iff₀ hm₁).mp hu.2
    linarith
  have hJ : J ξ = Real.sqrt (1 + ‖ξ‖ ^ 2) := rfl
  constructor
  · rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]
    refine (ha₀.trans h₁).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hH
    rw [hJ, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have := hup ξ
    nlinarith
  · rw [le_div_iff₀ (Real.sqrt_pos.mpr hκ)]
    refine le_trans ?_ h₂
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hH
    rw [hJ, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have := hlow ξ
    nlinarith

end Point

/-- If the amplitude does not vanish, the point is in the support for some position. -/
theorem fixedRowsAmplitude_ne_zero {F : WeylTestAmbient → ℝ} {p : WeylPhaseAmbient} {H : ℝ}
    {z ξ : Space} (h : fixedRowsAmplitude ho B F p H z ξ ≠ 0) :
    fixedRowsLow ξ ≠ 0 ∧ ∃ y ∈ closedBall (0 : Space) (outer + 1),
      F (fixedRowsPoint B p H ξ y) ≠ 0 := by
  by_contra hcon
  have hz : fixedRowsTest ho B F p H ξ = fun _ ↦ 0 := by
    funext y
    rw [fixedRowsTest_apply]
    by_cases h₁ : fixedRowsLow ξ = 0
    · rw [h₁, zero_pow two_ne_zero, zero_mul, Complex.ofReal_zero]
    by_cases h₂ : graphSourceCutoff ho (lt_add_one outer) y = 0
    · rw [h₂, zero_mul, mul_zero, Complex.ofReal_zero]
    by_cases h₃ : F (fixedRowsPoint B p H ξ y) = 0
    · rw [h₃, mul_zero, mul_zero, Complex.ofReal_zero]
    · refine absurd ⟨h₁, y, tsupport_fixedRowsCutoff ho (subset_tsupport _ ?_), h₃⟩ hcon
      exact Complex.ofReal_ne_zero.mpr h₂
  refine h ?_
  rw [fixedRowsAmplitude, hz, Real.fourier_eq]
  simp only [smul_zero, integral_zero]

/-- Appendix B.4, (B.19): a symbol supported in a compact part of the slots has a localized
amplitude, Lipschitz in the frequency with constant of size `H`. -/
theorem exists_fixedRowsSym (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hB : ContDiff ℝ ∞ B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, κ * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hup : ∀ p ∈ weylPhaseTorus, ∀ y ∈ closedBall (0 : Space) (outer + 1), ∀ v,
      ⟪v, B (p, y) v⟫_ℝ ≤ β * ‖v‖ ^ 2) {a₀ a b : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (hb : b < 1)
    {F : ℝ × WeylTestAmbient → ℝ} (hF : ContDiff ℝ ∞ F)
    (hFs : ∀ w, F w ≠ 0 → w.2 ∈ fixedRowsSlots a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H ∈ Ioc (0 : ℝ) 1, ∀ p ∈ weylPhaseTorus,
      FixedRowsSym C H (a₀ / Real.sqrt β) (b / (1 - b) / Real.sqrt κ)
        (fixedRowsAmplitude ho B (fun x ↦ F (H, x)) p H) := by
  obtain ⟨C, hC, h⟩ := exists_fixedRowsAmplitude_bounds ho hκ hB hEll hF
  have hc₁ : 0 < a₀ / Real.sqrt β := div_pos ha₀ (Real.sqrt_pos.mpr (by linarith))
  refine ⟨C + C / (a₀ / Real.sqrt β), by positivity, fun H hH p hp ↦ ?_⟩
  obtain ⟨hamp, hder⟩ := h H hH p hp
  let q := fixedRowsAmplitude ho B (fun x ↦ F (H, x)) p H
  have hsupp (z ξ : Space) (hq : q z ξ ≠ 0) :
      a₀ / Real.sqrt β ≤ H * J ξ ∧ H * J ξ ≤ b / (1 - b) / Real.sqrt κ := by
    obtain ⟨-, y, hy, hx⟩ := fixedRowsAmplitude_ne_zero ho hq
    exact fixedRowsPoint_frequency hκ hκ₁ hβ (hEll p hp y) (hup p hp y hy) hH.1.le ha
      (ha₀.trans_le ha) hb (hFs _ hx)
  refine ⟨hamp.mono (le_add_of_nonneg_right (by positivity)), fun z ξ η ↦ ?_, hsupp⟩
  -- the derivative vanishes off the closure of the support
  have hJc : Continuous (J : Space → ℝ) := lipschitzWith_japaneseBracket.continuous
  have hbound (x : Space) : ‖fderiv ℝ (q z) x‖ ≤
      C / (a₀ / Real.sqrt β) * H * (J z ^ (8 : ℕ))⁻¹ := by
    have hw := fixedRows_inv_nonneg z 8
    by_cases hx : a₀ / Real.sqrt β ≤ H * J x
    · refine ((hder z).2 x).trans (mul_le_mul_of_nonneg_right ?_ hw)
      rw [div_mul_eq_mul_div, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC
      rw [inv_le_comm₀ (japaneseBracket_pos x) (div_pos hH.1 hc₁), inv_div, div_le_iff₀ hH.1,
        mul_comm]
      exact hx
    · have hz : q z =ᶠ[nhds x] fun _ ↦ 0 := by
        have ho' : {v : Space | H * J v < a₀ / Real.sqrt β} ∈ nhds x :=
          (isOpen_lt (continuous_const.mul hJc) continuous_const).mem_nhds (not_le.mp hx)
        filter_upwards [ho'] with v hv
        by_contra hq
        exact absurd (hsupp z v hq).1 (not_le.mpr hv)
      rw [hz.fderiv_eq, (hasFDerivAt_const (0 : ℂ) x).fderiv, norm_zero]
      exact mul_nonneg (mul_nonneg (div_nonneg hC hc₁.le) hH.1.le) hw
  have hl := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := q z) (s := univ)
    (fun x _ ↦ (hder z).1 x) (fun x _ ↦ hbound x) convex_univ (mem_univ η) (mem_univ ξ)
  refine hl.trans ?_
  have hn := norm_nonneg (ξ - η)
  have hw := fixedRows_inv_nonneg z 8
  have hH₀ := hH.1.le
  calc
    _ = C / (a₀ / Real.sqrt β) * H * ‖ξ - η‖ * (J z ^ (8 : ℕ))⁻¹ := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
        hH₀) hn) hw
      exact le_add_of_nonneg_left hC

end NLW
