module

public import NLW.Acoustic.VanishCloseLowActualWeight
public import NLW.Scalar.HighSignedReconstruction

import all NLW.Scalar.HighSignedReconstruction
import all NLW.Scalar.HighCrossEvolution
import all NLW.Scalar.WeylPairOrder
import all NLW.Scalar.WeylBound
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Products of Weyl operators in weighted norms

Lemma 8.7, with the Weyl calculus of Appendix B.4. The product of two Weyl operators of orders `j`
and `k` is the operator of the product of the symbols, up to an error of order `j + k - 1` in the
weighted norms of `L²(dt dξ)`. This file prepares that theorem, `VanishCloseLowActualLe.comp`, which
is proved in `VanishCloseLowActualProduct`.

* `vanishCloseLowActualOp`: the operator of a family of amplitudes over the common shift measure.
* `ae_lowActual_op_eq`: operators with equal symbols agree on bounded fields of compact support.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "ν₀" => highSignedShiftMeasure

/-- The Weyl operator of a family of amplitudes over the common shift measure. -/
@[expose] def vanishCloseLowActualOp (q : ℝ → Space → Space → ℂ) (u : FT → ℂ) (x : FT) : ℂ :=
  weylFourierOp ν₀ (q x.1) (fun ξ ↦ u (x.1, ξ)) x.2

/-- A field whose time slices are bounded and vanish outside a ball. -/
@[expose] def VanishCloseLowActualSlices (u : FT → ℂ) : Prop :=
  ∀ t, ∃ R B : ℝ, ∀ ξ, ‖u (t, ξ)‖ ≤ B ∧ (R < ‖ξ‖ → u (t, ξ) = 0)

theorem integrable_lowActual_bracket_pow_eight :
    Integrable (fun z : Space ↦ (2 * J z) ^ (8 : ℕ)) ν₀ := by
  unfold highSignedShiftMeasure
  refine (integrable_dirac eNorm_lt_top).add_measure ?_
  apply (integrable_withDensity_iff_integrable_smul measurable_signedShiftWeight).2
  have h₀ : Integrable (fun z : Space ↦ (1 + ‖z‖ ^ 2) ^ (-(4 : ℝ) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (by rw [finrank_euclideanSpace_fin]; norm_num)
  have hi : Integrable (fun z : Space ↦ (2 : ℝ) ^ 8 * (1 + ‖z‖ ^ 2) ^ (-(4 : ℝ) / 2))
      radianShiftMeasure := by
    unfold radianShiftMeasure
    apply measurableEmbedding_radianShift.integrable_map_iff.mpr
    exact (integrable_comp_smul_iff volume _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)).2
      (h₀.const_mul _)
  refine hi.congr (.of_forall fun z ↦ ?_)
  change _ = (J z ^ (12 : ℕ))⁻¹ * (2 * J z) ^ (8 : ℕ)
  have hJ : (0 : ℝ) < J z ^ (4 : ℕ) := pow_pos (japaneseBracket_pos z) 4
  have h₁ : (1 + ‖z‖ ^ 2 : ℝ) ^ (-(4 : ℝ) / 2) = (J z ^ (4 : ℕ))⁻¹ := by
    have h₂ : (1 + ‖z‖ ^ 2 : ℝ) = J z ^ (2 : ℕ) := (Real.sq_sqrt (by positivity)).symm
    rw [h₂, show (-(4 : ℝ) / 2) = -(2 : ℕ) by norm_num, Real.rpow_neg (sq_nonneg _),
      Real.rpow_natCast, ← pow_mul]
  change (2 : ℝ) ^ 8 * (1 + ‖z‖ ^ 2 : ℝ) ^ (-(4 : ℝ) / 2) = _
  rw [h₁, mul_pow, show J z ^ (12 : ℕ) = J z ^ (4 : ℕ) * J z ^ (8 : ℕ) by ring]
  have h₃ : J z ^ (8 : ℕ) ≠ 0 := (pow_pos (japaneseBracket_pos z) 8).ne'
  field_simp

section Equal

variable {Z Z' : Type*} [MeasurableSpace Z] [MeasurableSpace Z'] {μ : Measure Z} {ν : Measure Z'}

private def lowActualTruncate (q : Z → Space → ℂ) (n : ℕ) (z : Z) (ξ : Space) : ℂ :=
  {ξ | J ξ ≤ n}.indicator (q z) ξ

private theorem lowActualTruncate_spec {q : Z → Space → ℂ} (hq : Measurable (Function.uncurry q))
    {A m : ℝ} (hA : 0 ≤ A) (hb : ∀ z ξ, ‖q z ξ‖ ≤ A * J ξ ^ m) (n : ℕ) :
    Measurable (Function.uncurry (lowActualTruncate q n)) ∧
      ∀ z ξ, ‖lowActualTruncate q n z ξ‖ ≤ A * (n : ℝ) ^ |m| := by
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  constructor
  · have hs : MeasurableSet {p : Z × Space | J p.2 ≤ n} :=
      measurableSet_le (hJ.comp measurable_snd) measurable_const
    exact hq.indicator hs
  · intro z ξ
    rw [lowActualTruncate]
    by_cases h : J ξ ≤ n
    · rw [indicator_of_mem h]
      refine (hb z ξ).trans (mul_le_mul_of_nonneg_left ?_ hA)
      exact (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket ξ) (le_abs_self m)).trans
        (Real.rpow_le_rpow (japaneseBracket_pos ξ).le h (abs_nonneg m))
    · rw [indicator_of_notMem h, norm_zero]
      positivity

private theorem lowActualTruncate_op {s : Z → Space} {q : Z → Space → ℂ} {u : Space → ℂ} {R : ℝ}
    (hu : ∀ ξ, R < ‖ξ‖ → u ξ = 0) {x : Space} {n : ℕ} (hn : 1 + ‖x‖ + R ≤ n) :
    lowMeasuredWeylOp μ s (lowActualTruncate q n) u x = lowMeasuredWeylOp μ s q u x := by
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  by_cases h : R < ‖x - s z‖
  · simp only [hu _ h, mul_zero]
  · have he : x - (1 / 2 : ℝ) • s z = (1 / 2 : ℝ) • (x + (x - s z)) := by module
    have h₁ : ‖x - (1 / 2 : ℝ) • s z‖ ≤ ‖x‖ + R := by
      rw [he, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith only [norm_add_le x (x - s z), not_lt.1 h, norm_nonneg x, norm_nonneg (x - s z)]
    have h₂ : x - (1 / 2 : ℝ) • s z ∈ {ξ : Space | J ξ ≤ n} := by
      refine le_trans ?_ hn
      have h₃ : J (x - (1 / 2 : ℝ) • s z) ≤ 1 + ‖x - (1 / 2 : ℝ) • s z‖ :=
        Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith only [norm_nonneg (x - (1 / 2 : ℝ) • s z)]⟩
      linarith only [h₁, h₃]
    simp only [lowActualTruncate, indicator_of_mem h₂]

private theorem memLp_of_lowActual_slice {u : Space → ℂ} (hu : Measurable u) {R B : ℝ}
    (hB : ∀ ξ, ‖u ξ‖ ≤ B ∧ (R < ‖ξ‖ → u ξ = 0)) : MemLp u 2 volume := by
  have he : u = (Metric.closedBall (0 : Space) R).indicator u := by
    funext ξ
    by_cases h : ξ ∈ Metric.closedBall (0 : Space) R
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, (hB ξ).2 (by simpa using h)]
  have : IsFiniteMeasure ((volume : Measure Space).restrict (Metric.closedBall (0 : Space) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hS : MeasurableSet (Metric.closedBall (0 : Space) R) :=
    Metric.isClosed_closedBall.measurableSet
  rw [he, memLp_indicator_iff_restrict hS.nullMeasurableSet]
  exact MemLp.of_bound hu.aestronglyMeasurable B (.of_forall fun ξ ↦ (hB ξ).1)

/-- Operators of polynomial growth with equal symbols agree on bounded inputs of compact support. -/
theorem ae_lowActual_op_eq [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s : Z → Space} {r : Z' → Space}
    {q : Z → Space → ℂ} {f : Z' → Space → ℂ} (hs : Measurable s) (hr : Measurable r)
    (hq : Measurable (Function.uncurry q)) (hf : Measurable (Function.uncurry f)) {A B m l : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hqA : ∀ z ξ, ‖q z ξ‖ ≤ A * J ξ ^ m)
    (hfB : ∀ z ξ, ‖f z ξ‖ ≤ B * J ξ ^ l)
    (he : ∀ ξ y, (∫ z, radianPhase y (s z) * q z ξ ∂μ) = ∫ z, radianPhase y (r z) * f z ξ ∂ν)
    {u : Space → ℂ} (hu : Measurable u) {R D : ℝ}
    (huR : ∀ ξ, ‖u ξ‖ ≤ D ∧ (R < ‖ξ‖ → u ξ = 0)) :
    lowMeasuredWeylOp μ s q u =ᵐ[volume] lowMeasuredWeylOp ν r f u := by
  have h (n : ℕ) : lowMeasuredWeylOp μ s (lowActualTruncate q n) u =ᵐ[volume]
      lowMeasuredWeylOp ν r (lowActualTruncate f n) u := by
    obtain ⟨hqm, hqn⟩ := lowActualTruncate_spec hq hA hqA n
    obtain ⟨hfm, hfn⟩ := lowActualTruncate_spec hf hB hfB n
    refine ae_lowMeasuredWeylOp_eq_of_symbol_eq hs hr hqm hfm measurable_const (integrable_const _)
      hqn measurable_const (integrable_const _) hfn (fun ξ y ↦ ?_) hu (memLp_of_lowActual_slice hu huR)
    by_cases hξ : ξ ∈ {ξ : Space | J ξ ≤ n}
    · simpa only [lowActualTruncate, indicator_of_mem hξ] using he ξ y
    · simp only [lowActualTruncate, indicator_of_notMem hξ, mul_zero, integral_zero]
  filter_upwards [ae_all_iff.2 h] with x hx
  obtain ⟨n, hn⟩ := exists_nat_ge (1 + ‖x‖ + R)
  rw [← lowActualTruncate_op (fun ξ ↦ (huR ξ).2) hn, hx n,
    lowActualTruncate_op (fun ξ ↦ (huR ξ).2) hn]

end Equal

/-- Amplitudes of order `j` with bounds uniform in the time. -/
structure VanishCloseLowActualFamily (q : ℝ → Space → Space → ℂ) (j C : ℝ) : Prop where
  measurable : Measurable fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2
  bound : ∀ t, ∃ W : WeylAmplitudeBounds (q t) j, W.C₀ ≤ C ∧ W.C₁ ≤ C ∧ W.C₂ ≤ C

namespace VanishCloseLowActualFamily

variable {q : ℝ → Space → Space → ℂ} {j C : ℝ}

theorem nonneg (h : VanishCloseLowActualFamily q j C) : 0 ≤ C := by
  obtain ⟨W, hW, -⟩ := h.bound 0
  exact (nonneg_of_le_bracket (W.norm_le 0 0) (norm_nonneg _)).trans hW

theorem norm_le (h : VanishCloseLowActualFamily q j C) (t : ℝ) (z ξ : Space) :
    ‖q t z ξ‖ ≤ C * J ξ ^ j := by
  obtain ⟨W, hW, -⟩ := h.bound t
  exact (W.norm_le z ξ).trans
    (mul_le_mul_of_nonneg_right hW (Real.rpow_nonneg (japaneseBracket_pos ξ).le _))

theorem slice (h : VanishCloseLowActualFamily q j C) (t : ℝ) :
    Measurable (Function.uncurry (q t)) :=
  h.measurable.comp measurable_prodMk_left

/-- The growth of the amplitude in the form used for the pointwise product. -/
private theorem growth (h : VanishCloseLowActualFamily q j C) (hj : j ≤ 3) (t : ℝ) (z ξ : Space) :
    ‖q t z ξ‖ ≤ C * (1 + ‖z‖ + ‖ξ‖) ^ (3 : ℕ) := by
  refine (h.norm_le t z ξ).trans (mul_le_mul_of_nonneg_left ?_ h.nonneg)
  have h₁ : J ξ ≤ 1 + ‖z‖ + ‖ξ‖ :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith only [norm_nonneg ξ, norm_nonneg z]⟩
  calc J ξ ^ j ≤ J ξ ^ ((3 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket ξ) (by exact_mod_cast hj)
    _ = J ξ ^ (3 : ℕ) := Real.rpow_natCast _ _
    _ ≤ _ := pow_le_pow_left₀ (japaneseBracket_pos ξ).le h₁ _

end VanishCloseLowActualFamily

/-- The composition of orders `j` and `k` minus the product at the midpoint has order
`j + k - 1`. -/
private theorem norm_lowActual_error_le {q F : Space → Space → ℂ} {j k A D : ℝ}
    (hj : j ∈ Icc (-2 : ℝ) 3) (hk : k ∈ Icc (-2 : ℝ) 3)
    (hq : WeylAmplitudeBounds q j) (hF : WeylAmplitudeBounds F k)
    (hqA : hq.C₀ ≤ A ∧ hq.C₁ ≤ A ∧ hq.C₂ ≤ A) (hFD : hF.C₀ ≤ D ∧ hF.C₁ ≤ D ∧ hF.C₂ ≤ D)
    (z : Space × Space) (x : Space) :
    ‖highCrossCompositionError false q F z x‖ ≤
      ((2 * (A * D)) * ((2 * J z.1) ^ (6 : ℕ) * (2 * J z.2) ^ (6 : ℕ))) * J x ^ (j + k - 1) := by
  have hx := japaneseBracket_pos x
  have hA : 0 ≤ A := (nonneg_of_le_bracket (hq.norm_le 0 0) (norm_nonneg _)).trans hqA.1
  have f₀ := nonneg_of_le_bracket (hF.norm_le 0 0) (norm_nonneg _)
  have hD : 0 ≤ D := f₀.trans hFD.1
  have f₁ := nonneg_of_le_bracket (hF.norm_fderiv_le 0 0) (norm_nonneg _)
  have f₂ := nonneg_of_le_bracket (hF.norm_second_fderiv_le 0 0)
    (norm_nonneg (fderiv ℝ (fderiv ℝ (F 0)) 0))
  have hAD := mul_nonneg hA hD
  have hc : (hq.C₂ * hF.C₀ + hq.C₀ * hF.C₂) / 8 + hq.C₁ * hF.C₁ / 4 ≤ A * D := by
    linarith only [mul_le_mul hqA.2.2 hFD.1 f₀ hA, mul_le_mul hqA.1 hFD.2.2 f₂ hA,
      mul_le_mul hqA.2.1 hFD.2.1 f₁ hA, hAD]
  let W := (2 * J z.1) ^ (6 : ℕ) * (2 * J z.2) ^ (6 : ℕ)
  have a₁ : 1 ≤ 2 * J z.1 := by linarith only [one_le_japaneseBracket z.1]
  have a₂ : 1 ≤ 2 * J z.2 := by linarith only [one_le_japaneseBracket z.2]
  have b₁ : 2 * J z.1 ≤ W := (le_self_pow₀ a₁ (by decide)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ a₂))
  have b₂ : 2 * J z.2 ≤ W := (le_self_pow₀ a₂ (by decide)).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ a₁))
  have w₁ : ‖z.1‖ ≤ W := (norm_le_japaneseBracket z.1).trans
    ((by linarith only [japaneseBracket_pos z.1] : J z.1 ≤ 2 * J z.1).trans b₁)
  have w₂ : ‖z.2‖ ≤ W := (norm_le_japaneseBracket z.2).trans
    ((by linarith only [japaneseBracket_pos z.2] : J z.2 ≤ 2 * J z.2).trans b₂)
  have hW : 0 ≤ W := (norm_nonneg _).trans w₁
  let E := J x ^ (j + k - 1)
  have hE : 0 ≤ E := Real.rpow_nonneg hx.le _
  have hr : ‖weylPairRemainderAmplitude q F z x‖ ≤ (A * D * W) * E := by
    refine (norm_weyl_pair_remainder_amplitude_le hq hF hj hk z x).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right hc hW)
      (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket x) (by linarith only))
      (Real.rpow_nonneg hx.le _) (mul_nonneg hAD hW)
  have q₀ : ‖q z.1 x‖ ≤ A * J x ^ j :=
    (hq.norm_le z.1 x).trans (mul_le_mul_of_nonneg_right hqA.1 (Real.rpow_nonneg hx.le _))
  have q₁ : ‖fderiv ℝ (q z.1) x‖ ≤ A * J x ^ (j - 1) := (hq.norm_fderiv_le z.1 x).trans
    (mul_le_mul_of_nonneg_right hqA.2.1 (Real.rpow_nonneg hx.le _))
  have g₀ : ‖F z.2 x‖ ≤ D * J x ^ k := (hF.norm_le z.2 x).trans
    (mul_le_mul_of_nonneg_right hFD.1 (Real.rpow_nonneg hx.le _))
  have g₁ : ‖fderiv ℝ (F z.2) x‖ ≤ D * J x ^ (k - 1) := (hF.norm_fderiv_le z.2 x).trans
    (mul_le_mul_of_nonneg_right hFD.2.1 (Real.rpow_nonneg hx.le _))
  have hJ : J x ^ j * J x ^ (k - 1) = E := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have hJ' : J x ^ (j - 1) * J x ^ k = E := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have t₁ : ‖fderiv ℝ (q z.1) x z.2 * F z.2 x‖ ≤ (A * D * W) * E := by
    rw [norm_mul]
    have hj' : 0 ≤ A * J x ^ (j - 1) := mul_nonneg hA (Real.rpow_nonneg hx.le _)
    refine (mul_le_mul (((fderiv ℝ (q z.1) x).le_opNorm z.2).trans
      (mul_le_mul q₁ w₂ (norm_nonneg _) hj')) g₀ (norm_nonneg _)
        (mul_nonneg hj' hW)).trans_eq ?_
    rw [← hJ']
    ring
  have t₂ : ‖q z.1 x * fderiv ℝ (F z.2) x z.1‖ ≤ (A * D * W) * E := by
    rw [norm_mul]
    have hj' : 0 ≤ D * J x ^ (k - 1) := mul_nonneg hD (Real.rpow_nonneg hx.le _)
    refine (mul_le_mul q₀ (((fderiv ℝ (F z.2) x).le_opNorm z.1).trans
      (mul_le_mul g₁ w₁ (norm_nonneg _) hj')) (norm_nonneg _)
        (mul_nonneg hA (Real.rpow_nonneg hx.le _))).trans_eq ?_
    rw [← hJ]
    ring
  have hcorr : ‖weylShiftCorrection (q z.1) (F z.2) x z.1 z.2‖ ≤ (A * D * W) * E := by
    rw [weylShiftCorrection, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith only [norm_sub_le (fderiv ℝ (q z.1) x z.2 * F z.2 x)
      (q z.1 x * fderiv ℝ (F z.2) x z.1), t₁, t₂]
  have he : highCrossCompositionError false q F z x =
      weylPairRemainderAmplitude q F z x + weylShiftCorrection (q z.1) (F z.2) x z.1 z.2 := by
    simp only [highCrossCompositionError, weylPairRemainderAmplitude, weylPairTaylorAmplitude,
      Bool.false_eq_true, ite_false]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add hr hcorr).trans_eq ?_)
  ring

section Product

variable {a b c : ℝ → Space → Space → ℂ} {j k l r r' Ca Cb Cc C : ℝ} {u : FT → ℂ}

private theorem lowActual_moment {n : ℕ} (hn : n ≤ 8) :
    Integrable (fun z : Space ↦ (1 + ‖z‖) ^ n) ν₀ := by
  refine integrable_lowActual_bracket_pow_eight.mono'
    ((measurable_const.add measurable_norm).pow_const n).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  have h₁ : 1 + ‖z‖ ≤ 2 * J z := by
    linarith only [one_le_japaneseBracket z, norm_le_japaneseBracket z]
  rw [Real.norm_of_nonneg (by positivity)]
  exact (pow_le_pow_left₀ (by positivity) h₁ _).trans
    (pow_le_pow_right₀ (by linarith only [one_le_japaneseBracket z]) hn)

/-- The pointwise expansion of a product of two operators. -/
private theorem lowActual_comp_eq (ha : VanishCloseLowActualFamily a j Ca)
    (hb : VanishCloseLowActualFamily b k Cb) (hj : j ≤ 3) (hk : k ≤ 3) (hu : Measurable u)
    (hus : VanishCloseLowActualSlices u) (x : FT) :
    vanishCloseLowActualOp a (vanishCloseLowActualOp b u) x =
      lowMeasuredWeylOp (Measure.prod ν₀ ν₀) (fun p ↦ p.1 + p.2)
        (fun p ξ ↦ a x.1 p.1 ξ * b x.1 p.2 ξ) (fun ξ ↦ u (x.1, ξ)) x.2 +
      lowMeasuredWeylOp (Measure.prod ν₀ ν₀) (fun p ↦ p.1 + p.2)
        (highCrossCompositionError false (a x.1) (b x.1)) (fun ξ ↦ u (x.1, ξ)) x.2 := by
  have := isFiniteMeasure_highSignedShiftMeasure
  obtain ⟨R, B, hB⟩ := hus x.1
  have hv : Measurable fun ξ ↦ u (x.1, ξ) := hu.comp measurable_prodMk_left
  have hc := integrable_weyl_compose_integrand (μ := ν₀) (ν := ν₀) (ha.slice x.1) (hb.slice x.1) hv
    ha.nonneg hb.nonneg (ha.growth hj x.1) (hb.growth hk x.1) (fun ξ ↦ (hB ξ).1)
    (lowActual_moment (by norm_num)) (lowActual_moment (by norm_num)) x.2
  have hp : Integrable (fun p : Space × Space ↦ (a x.1 p.1 (x.2 - (1 / 2 : ℝ) • (p.1 + p.2)) *
      b x.1 p.2 (x.2 - (1 / 2 : ℝ) • (p.1 + p.2))) * u (x.1, x.2 - (p.1 + p.2)))
        (Measure.prod ν₀ ν₀) := by
    have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0).1
    let N := (1 + ‖x.2‖ + |R|)
    have hN : 1 ≤ N := by dsimp only [N]; linarith only [norm_nonneg x.2, abs_nonneg R]
    refine Integrable.mono' (integrable_const ((Ca * N ^ |j|) * (Cb * N ^ |k|) * B)) ?_
      (.of_forall fun p ↦ ?_)
    · have h₁ : Measurable fun p : Space × Space ↦ (p.1, x.2 - (1 / 2 : ℝ) • (p.1 + p.2)) := by
        fun_prop
      have h₂ : Measurable fun p : Space × Space ↦ (p.2, x.2 - (1 / 2 : ℝ) • (p.1 + p.2)) := by
        fun_prop
      have h₃ : Measurable fun p : Space × Space ↦ x.2 - (p.1 + p.2) := by fun_prop
      exact ((((ha.slice x.1).comp h₁).mul ((hb.slice x.1).comp h₂)).mul
        (hv.comp h₃)).aestronglyMeasurable
    · have hCa := ha.nonneg
      have hCb := hb.nonneg
      have hN₀ : 0 ≤ N := zero_le_one.trans hN
      by_cases h : R < ‖x.2 - (p.1 + p.2)‖
      · rw [(hB _).2 h, mul_zero, norm_zero]
        positivity
      · let m := x.2 - (1 / 2 : ℝ) • (p.1 + p.2)
        have he : m = (1 / 2 : ℝ) • (x.2 + (x.2 - (p.1 + p.2))) := by dsimp only [m]; module
        have h₁ : ‖m‖ ≤ ‖x.2‖ + |R| := by
          rw [he, norm_smul, Real.norm_of_nonneg (by norm_num)]
          linarith only [norm_add_le x.2 (x.2 - (p.1 + p.2)), not_lt.1 h, le_abs_self R,
            norm_nonneg x.2, norm_nonneg (x.2 - (p.1 + p.2))]
        have h₂ : J m ≤ N := by
          have h₃ : J m ≤ 1 + ‖m‖ :=
            Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith only [norm_nonneg m]⟩
          dsimp only [N]
          linarith only [h₁, h₃]
        have h₄ (e : ℝ) : J m ^ e ≤ N ^ |e| :=
          (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket m) (le_abs_self e)).trans
            (Real.rpow_le_rpow (japaneseBracket_pos m).le h₂ (abs_nonneg e))
        rw [norm_mul, norm_mul]
        refine mul_le_mul (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)) (hB _).1
          (norm_nonneg _) (by positivity)
        · exact (ha.norm_le _ _ _).trans (mul_le_mul_of_nonneg_left (h₄ j) hCa)
        · exact (hb.norm_le _ _ _).trans (mul_le_mul_of_nonneg_left (h₄ k) hCb)
  have he := weyl_fourier_op_comp (μ := ν₀) (ν := ν₀) (ha.slice x.1) (hb.slice x.1) hv
    ha.nonneg hb.nonneg (ha.growth hj x.1) (hb.growth hk x.1) (fun ξ ↦ (hB ξ).1)
    (lowActual_moment (by norm_num)) (lowActual_moment (by norm_num)) x.2
  refine he.trans ?_
  have hd := hc.sub hp
  rw [lowMeasuredWeylOp, lowMeasuredWeylOp, ← integral_add hp]
  · refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [highCrossCompositionError, Bool.false_eq_true, ite_false]
    ring
  · refine hd.congr (.of_forall fun p ↦ ?_)
    simp only [highCrossCompositionError, Bool.false_eq_true, ite_false, Pi.sub_apply]
    ring

/-- The operator of the product of two symbols, over the pair of shifts. -/
private theorem ae_lowActual_product_eq (ha : VanishCloseLowActualFamily a j Ca)
    (hb : VanishCloseLowActualFamily b k Cb) (hc : VanishCloseLowActualFamily c l Cc)
    (hsym : ∀ t y ξ, weylShiftSymbol ν₀ (a t) y ξ * weylShiftSymbol ν₀ (b t) y ξ =
      weylShiftSymbol ν₀ (c t) y ξ) (hu : Measurable u) (hus : VanishCloseLowActualSlices u) :
    (fun x : FT ↦ lowMeasuredWeylOp (Measure.prod ν₀ ν₀) (fun p ↦ p.1 + p.2)
      (fun p ξ ↦ a x.1 p.1 ξ * b x.1 p.2 ξ) (fun ξ ↦ u (x.1, ξ)) x.2) =ᵐ[MFT]
        vanishCloseLowActualOp c u := by
  have := isFiniteMeasure_highSignedShiftMeasure
  have hs : Measurable fun p : Space × Space ↦ p.1 + p.2 := measurable_fst.add measurable_snd
  have hab := (measurable_cross_compose ha.measurable hb.measurable).2
  have h₁ : Measurable fun x : FT ↦ lowMeasuredWeylOp (Measure.prod ν₀ ν₀) (fun p ↦ p.1 + p.2)
      (fun p ξ ↦ a x.1 p.1 ξ * b x.1 p.2 ξ) (fun ξ ↦ u (x.1, ξ)) x.2 :=
    measurable_lowMeasuredWeylOp (q := fun t p ξ ↦ a t p.1 ξ * b t p.2 ξ) hs hab hu
  have h₂ : Measurable (vanishCloseLowActualOp c u) :=
    measurable_lowMeasuredWeylOp (μ := ν₀) measurable_id hc.measurable hu
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun h₁ h₂)).2 (.of_forall fun t ↦ ?_)
  obtain ⟨R, B, hB⟩ := hus t
  refine ae_lowActual_op_eq (s := fun p : Space × Space ↦ p.1 + p.2) (r := fun z : Space ↦ z)
    (q := fun p ξ ↦ a t p.1 ξ * b t p.2 ξ) (f := c t) (m := j + k) (l := l)
    (μ := Measure.prod ν₀ ν₀) (ν := ν₀) hs measurable_id (hab.comp measurable_prodMk_left)
    (hc.slice t) (mul_nonneg ha.nonneg hb.nonneg) hc.nonneg (fun p ξ ↦ ?_) (hc.norm_le t)
    (fun ξ y ↦ ?_) (hu.comp measurable_prodMk_left) hB
  · rw [norm_mul, Real.rpow_add (japaneseBracket_pos ξ)]
    refine (mul_le_mul (ha.norm_le t p.1 ξ) (hb.norm_le t p.2 ξ) (norm_nonneg _)
      (mul_nonneg ha.nonneg (Real.rpow_nonneg (japaneseBracket_pos ξ).le _))).trans_eq ?_
    ring
  · refine Eq.trans ?_ (hsym t y ξ)
    rw [weylShiftSymbol, weylShiftSymbol, ← integral_prod_mul]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [radianPhase_add]
    ring

end Product

end NLW
