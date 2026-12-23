module

public import NLW.Acoustic.VanishCloseLowActualProduct

import NLW.Acoustic.GraphJoinSignedMixedRows
import all NLW.Acoustic.VanishCloseLowActualCompose
import all NLW.Acoustic.VanishCloseLowActualProduct
import all NLW.Scalar.HighSignedReconstruction
import all NLW.Scalar.HighCrossEvolution
import all NLW.Scalar.WeylPairOrder
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The second term of the product of two Weyl operators

Lemma 8.7, with the Weyl calculus of Appendix B.4. The product of two Weyl operators of orders `j`
and `k` is the operator of the product of the symbols, plus the operator of `(i / 2) {b, a}`, up to
an error of order `j + k - 2` in the weighted norms of `L²(dt dξ)`.

* `lowActual_synthesis_jets`: the derivatives of a symbol, for orders at most three.
* `lowActual_correction_symbol`: the first correction of the product is the synthesis of
  `(i / 2) {b, a}`.

The product of two families of operators with this term is
`VanishCloseLowActualLe.comp_second` in `VanishCloseLowActualSecond`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "ν₀" => highSignedShiftMeasure

section Jets

variable {a : Space → Space → ℂ} {P : Space × Space → ℂ} {j : ℝ}

/-- The derivatives of a symbol of order at most three are the syntheses of the derivatives of the
modes. -/
theorem lowActual_synthesis_jets (ha : WeylAmplitudeBounds a j) (hj : j ≤ 3)
    (hP : Differentiable ℝ P) (hrec : ∀ y ξ, weylShiftSymbol ν₀ a y ξ = P (y, ξ)) (y ξ e : Space) :
    Integrable (signedFrequencyJet a y ξ e) ν₀ ∧ Integrable (signedSpaceJet a y ξ e) ν₀ ∧
      fderiv ℝ P (y, ξ) (0, e) = (∫ z, signedFrequencyJet a y ξ e z ∂ν₀) ∧
      fderiv ℝ P (y, ξ) (e, 0) = ∫ z, signedSpaceJet a y ξ e z ∂ν₀ := by
  have := isFiniteMeasure_highSignedShiftMeasure
  have hd (z : Space) := (ha.contDiff z).differentiable (by norm_num)
  have hp : Measurable (radianPhase y) := by unfold radianPhase; fun_prop
  have hmeas (x : Space) : Measurable (fun z ↦ a z x) :=
    ha.measurable.comp (measurable_id.prodMk measurable_const)
  have hm' : Measurable (fun z ↦ fderiv ℝ (a z) ξ e) :=
    measurable_weyl_fderiv_apply ha.measurable hd measurable_id measurable_const measurable_const
  have hC : 0 ≤ ha.C₁ := nonneg_of_le_bracket (ha.norm_fderiv_le 0 0) (norm_nonneg _)
  let N : ℝ := 1 + ‖ξ‖ + ‖e‖
  have hN : 1 ≤ N := by dsimp only [N]; linarith only [norm_nonneg ξ, norm_nonneg e]
  have hb (z : Space) {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) 1) :
      ‖fderiv ℝ (a z) (ξ + t • e) e‖ ≤ ha.C₁ * N ^ (2 : ℕ) * ‖e‖ := by
    refine ((fderiv ℝ (a z) _).le_opNorm e).trans
      (mul_le_mul_of_nonneg_right ((ha.norm_fderiv_le z _).trans ?_) (norm_nonneg _))
    refine mul_le_mul_of_nonneg_left ?_ hC
    have ht' : |t| ≤ 1 := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      exact ht.le
    have h₁ : ‖ξ + t • e‖ ≤ ‖ξ‖ + ‖e‖ := (norm_add_le _ _).trans (add_le_add_right (by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) ht') _)
    have h₂ : J (ξ + t • e) ≤ N := by
      have h₃ : J (ξ + t • e) ≤ 1 + ‖ξ + t • e‖ :=
        Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith only [norm_nonneg (ξ + t • e)]⟩
      dsimp only [N]
      linarith only [h₁, h₃]
    calc J (ξ + t • e) ^ (j - 1) ≤ J (ξ + t • e) ^ ((2 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket _) (by push_cast; linarith only [hj])
      _ = J (ξ + t • e) ^ (2 : ℕ) := Real.rpow_natCast _ _
      _ ≤ N ^ (2 : ℕ) := pow_le_pow_left₀ (japaneseBracket_pos _).le h₂ _
  have h₀ (z : Space) : ‖fderiv ℝ (a z) ξ e‖ ≤ ha.C₁ * N ^ (2 : ℕ) * ‖e‖ := by
    simpa only [zero_smul, add_zero] using hb z (Metric.mem_ball_self one_pos)
  have hi : Integrable (fun z ↦ a z ξ) ν₀ :=
    (integrable_const _).mono' (hmeas ξ).aestronglyMeasurable (.of_forall fun z ↦ ha.norm_le z ξ)
  have hz : Integrable (fun z ↦ ‖z‖ * ‖a z ξ‖) ν₀ :=
    ((integrable_signed_shift_norm integrable_highSignedShiftMeasure_moment).mul_const
      (ha.C₀ * J ξ ^ j)).mono' (continuous_norm.aestronglyMeasurable.mul
        (hmeas ξ).aestronglyMeasurable.norm) (.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_left (ha.norm_le z ξ) (norm_nonneg _))
  have hfreq := hasDerivAt_weylShiftSymbol_frequency (μ := ν₀) (q := a) (ξ := ξ) (e := e) (y := y)
    (s := Metric.ball 0 1) (bound := fun _ ↦ ha.C₁ * N ^ (2 : ℕ) * ‖e‖)
    (Metric.ball_mem_nhds _ one_pos)
    (.of_forall fun t ↦ (hmeas (ξ + t • e)).aestronglyMeasurable) hi hm'.aestronglyMeasurable
    (.of_forall fun z t ht ↦ hb z ht) (integrable_const _) (.of_forall fun z t _ ↦ hd z _)
  have hspace := hasDerivAt_weylShiftSymbol_space y ξ e hi hz
  simp_rw [hrec] at hfreq hspace
  have hline (x : Space) : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x)
  have hfreqP := (hP (y, ξ + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) y) (hline ξ))
  have hspaceP := (hP (y + (0 : ℝ) • e, ξ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (HasDerivAt.prodMk (hline y) (hasDerivAt_const (0 : ℝ) ξ))
  simp only [zero_smul, add_zero, Function.comp_def] at hfreqP hspaceP
  refine ⟨?_, ?_, hfreqP.unique hfreq, hspaceP.unique hspace⟩
  · unfold signedFrequencyJet
    refine (integrable_const (ha.C₁ * N ^ (2 : ℕ) * ‖e‖)).mono'
      (hp.aestronglyMeasurable.mul hm'.aestronglyMeasurable) (.of_forall fun z ↦ ?_)
    simpa only [norm_mul, norm_radianPhase, one_mul] using h₀ z
  · unfold signedSpaceJet
    have hinner : Measurable (fun z : Space ↦ Complex.I * (inner ℝ e z : ℂ)) := by fun_prop
    refine (hz.const_mul ‖e‖).mono' (hp.aestronglyMeasurable.mul
      (hinner.aestronglyMeasurable.mul (hmeas ξ).aestronglyMeasurable)) (.of_forall fun z ↦ ?_)
    simp only [norm_mul, norm_radianPhase, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right (abs_real_inner_le_norm e z) (norm_nonneg (a z ξ))

/-- The first correction of the product of two amplitudes is the synthesis of `(i / 2) {b, a}`. -/
theorem lowActual_correction_symbol {b : Space → Space → ℂ} {Q : Space × Space → ℂ} {k : ℝ}
    (ha : WeylAmplitudeBounds a j) (hb : WeylAmplitudeBounds b k) (hj : j ≤ 3) (hk : k ≤ 3)
    (hP : Differentiable ℝ P) (hQ : Differentiable ℝ Q)
    (haP : ∀ y ξ, weylShiftSymbol ν₀ a y ξ = P (y, ξ))
    (hbQ : ∀ y ξ, weylShiftSymbol ν₀ b y ξ = Q (y, ξ)) (y ξ : Space) :
    ∫ p : Space × Space, radianPhase y (p.1 + p.2) *
      weylShiftCorrection (a p.1) (b p.2) ξ p.1 p.2 ∂(Measure.prod ν₀ ν₀) =
        Complex.I / 2 * highSignedHamilton Q P (y, ξ) := by
  have hja e := lowActual_synthesis_jets ha hj hP haP y ξ e
  have hjb e := lowActual_synthesis_jets hb hk hQ hbQ y ξ e
  have := isFiniteMeasure_highSignedShiftMeasure
  have h := weyl_pair_poisson_eq_neg_highSignedHamilton (Q := P) (F := Q) y ξ
    (fun e ↦ (hja e).1) (fun e ↦ (hja e).2.1) (fun e ↦ (hjb e).1) (fun e ↦ (hjb e).2.1)
    (fun e ↦ (hja e).2.2.1) (fun e ↦ (hja e).2.2.2)
    (fun e ↦ (hjb e).2.2.1) (fun e ↦ (hjb e).2.2.2)
  have hc (p : Space × Space) : weylShiftCorrection (a p.1) (b p.2) ξ p.1 p.2 =
      -Complex.I / 2 * weylPairPoissonAmplitude a b p ξ := by
    have h₁ := weyl_pair_taylor_sub_swap a b p ξ
    have h₂ := h₁.1.symm.trans h₁.2
    rw [Complex.div_I] at h₂
    linear_combination (1 / 2 : ℂ) * h₂
  have he : (fun p : Space × Space ↦ radianPhase y (p.1 + p.2) *
      weylShiftCorrection (a p.1) (b p.2) ξ p.1 p.2) = fun p ↦ -Complex.I / 2 *
        (radianPhase y (p.1 + p.2) * weylPairPoissonAmplitude a b p ξ) := by
    funext p
    rw [hc]
    ring
  rw [he, integral_const_mul]
  rw [weylPairShiftSymbol] at h
  rw [h]
  ring

end Jets

end NLW
