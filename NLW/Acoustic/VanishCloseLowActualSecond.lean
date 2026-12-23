module

public import NLW.Acoustic.VanishCloseLowActualBracket
public import NLW.Acoustic.VanishCloseLowActualSystem

import NLW.Acoustic.GraphJoinSignedComposition
import all NLW.Acoustic.VanishCloseLowActualCompose
import all NLW.Acoustic.VanishCloseLowActualProduct
import all NLW.Scalar.HighCrossEvolution
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Products of two Weyl operators to second order

Lemma 8.7, with the Weyl calculus of Appendix B.4. The product of two Weyl operators of orders `j`
and `k` is the operator of the product of the symbols, plus the operator of `(i / 2) {b, a}`, up to
an error of order `j + k - 2` in the weighted norms of `L²(dt dξ)`.

* `VanishCloseLowActualLe.comp_second`: the statement for families of amplitudes.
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
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Op" => vanishCloseLowActualSymbolOp

/-- The weight of the two shifts in the error terms. -/
private def pairWeight (p : Space × Space) : ℝ := (2 * J p.1) ^ (6 : ℕ) * (2 * J p.2) ^ (6 : ℕ)

private theorem one_le_pairWeight (p : Space × Space) : 1 ≤ pairWeight p :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_two_bracket _))
    (one_le_pow₀ (one_le_two_bracket _))

private theorem measurable_pairWeight : Measurable pairWeight :=
  ((measurable_lowActual_two_bracket.comp measurable_fst).pow_const _).mul
    ((measurable_lowActual_two_bracket.comp measurable_snd).pow_const _)

private theorem integrable_pairWeight : Integrable pairWeight (Measure.prod ν₀ ν₀) := by
  have := isFiniteMeasure_highSignedShiftMeasure
  have h : Integrable (fun z : Space ↦ (2 * J z) ^ (6 : ℕ)) ν₀ :=
    integrable_lowActual_bracket_pow_eight.mono'
      (measurable_lowActual_two_bracket.pow_const _).aestronglyMeasurable (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans (one_le_two_bracket z)) _)]
        exact pow_le_pow_right₀ (one_le_two_bracket z) (by norm_num))
  exact h.mul_prod h

/-- The first correction, as an amplitude over the pair of shifts. -/
private def pairCorrection (a b : Space → Space → ℂ) (p : Space × Space) (ξ : Space) : ℂ :=
  weylShiftCorrection (a p.1) (b p.2) ξ p.1 p.2

private theorem pairCorrection_eq (a b : Space → Space → ℂ) (p : Space × Space) (ξ : Space) :
    highCrossCompositionError false a b p ξ =
      weylPairRemainderAmplitude a b p ξ + pairCorrection a b p ξ := by
  simp only [highCrossCompositionError, weylPairRemainderAmplitude, weylPairTaylorAmplitude,
    pairCorrection, Bool.false_eq_true, ite_false]
  ring

section Bounds

variable {q F : Space → Space → ℂ} {j k A D : ℝ}

private theorem norm_remainder_le (hj : j ∈ Icc (-2 : ℝ) 3) (hk : k ∈ Icc (-2 : ℝ) 3)
    (hq : WeylAmplitudeBounds q j) (hF : WeylAmplitudeBounds F k)
    (hqA : hq.C₀ ≤ A ∧ hq.C₁ ≤ A ∧ hq.C₂ ≤ A) (hFD : hF.C₀ ≤ D ∧ hF.C₁ ≤ D ∧ hF.C₂ ≤ D)
    (z : Space × Space) (x : Space) :
    ‖weylPairRemainderAmplitude q F z x‖ ≤ (A * D * pairWeight z) * J x ^ (j + k - 2) := by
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
  exact (norm_weyl_pair_remainder_amplitude_le hq hF hj hk z x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (zero_le_one.trans (one_le_pairWeight z)))
      (Real.rpow_nonneg (japaneseBracket_pos x).le _))

private theorem norm_correction_le (hj : j ∈ Icc (-2 : ℝ) 3) (hk : k ∈ Icc (-2 : ℝ) 3)
    (hq : WeylAmplitudeBounds q j) (hF : WeylAmplitudeBounds F k)
    (hqA : hq.C₀ ≤ A ∧ hq.C₁ ≤ A ∧ hq.C₂ ≤ A) (hFD : hF.C₀ ≤ D ∧ hF.C₁ ≤ D ∧ hF.C₂ ≤ D)
    (z : Space × Space) (x : Space) :
    ‖pairCorrection q F z x‖ ≤ (3 * (A * D) * pairWeight z) * J x ^ (j + k - 1) := by
  have hA : 0 ≤ A := (nonneg_of_le_bracket (hq.norm_le 0 0) (norm_nonneg _)).trans hqA.1
  have hD : 0 ≤ D := (nonneg_of_le_bracket (hF.norm_le 0 0) (norm_nonneg _)).trans hFD.1
  have h₁ := norm_lowActual_error_le hj hk hq hF hqA hFD z x
  have h₂ := norm_remainder_le hj hk hq hF hqA hFD z x
  have hJ : J x ^ (j + k - 2) ≤ J x ^ (j + k - 1) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket x) (by linarith only)
  have hW : 0 ≤ A * D * pairWeight z :=
    mul_nonneg (mul_nonneg hA hD) (zero_le_one.trans (one_le_pairWeight z))
  have h₃ : pairCorrection q F z x =
      highCrossCompositionError false q F z x - weylPairRemainderAmplitude q F z x := by
    rw [pairCorrection_eq, add_sub_cancel_left]
  rw [h₃]
  refine (norm_sub_le _ _).trans ((add_le_add h₁ (h₂.trans
    (mul_le_mul_of_nonneg_left hJ hW))).trans_eq ?_)
  rw [pairWeight]
  ring

end Bounds

section Kernels

/-- Amplitudes with a weight in the shifts give integrable kernels on bounded fields with bounded
support. -/
private theorem integrable_pair_kernel {q : Space × Space → Space → ℂ}
    (hq : Measurable (uncurry q)) {A m : ℝ} (hA : 0 ≤ A)
    (hb : ∀ p ξ, ‖q p ξ‖ ≤ (A * pairWeight p) * J ξ ^ m) {u : Space → ℂ} (hu : Measurable u)
    {R B : ℝ} (hB : ∀ ξ, ‖u ξ‖ ≤ B ∧ (R < ‖ξ‖ → u ξ = 0)) (x : Space) :
    Integrable (fun p : Space × Space ↦ q p (x - (1 / 2 : ℝ) • (p.1 + p.2)) * u (x - (p.1 + p.2)))
      (Measure.prod ν₀ ν₀) := by
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0).1
  let N := (1 + ‖x‖ + |R|)
  have hN : 1 ≤ N := by dsimp only [N]; linarith only [norm_nonneg x, abs_nonneg R]
  refine Integrable.mono' (integrable_pairWeight.const_mul (A * N ^ |m| * B)) ?_
    (.of_forall fun p ↦ ?_)
  · have h₁ : Measurable fun p : Space × Space ↦ (p, x - (1 / 2 : ℝ) • (p.1 + p.2)) := by fun_prop
    have h₃ : Measurable fun p : Space × Space ↦ x - (p.1 + p.2) := by fun_prop
    exact ((hq.comp h₁).mul (hu.comp h₃)).aestronglyMeasurable
  · have hN₀ : 0 ≤ N := zero_le_one.trans hN
    have hw := zero_le_one.trans (one_le_pairWeight p)
    by_cases h : R < ‖x - (p.1 + p.2)‖
    · rw [(hB _).2 h, mul_zero, norm_zero]
      positivity
    · let n := x - (1 / 2 : ℝ) • (p.1 + p.2)
      have he : n = (1 / 2 : ℝ) • (x + (x - (p.1 + p.2))) := by dsimp only [n]; module
      have h₁ : ‖n‖ ≤ ‖x‖ + |R| := by
        rw [he, norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith only [norm_add_le x (x - (p.1 + p.2)), not_lt.1 h, le_abs_self R,
          norm_nonneg x, norm_nonneg (x - (p.1 + p.2))]
      have h₂ : J n ≤ N := by
        have h₃ : J n ≤ 1 + ‖n‖ :=
          Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith only [norm_nonneg n]⟩
        dsimp only [N]
        linarith only [h₁, h₃]
      have h₄ : J n ^ m ≤ N ^ |m| :=
        (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket n) (le_abs_self m)).trans
          (Real.rpow_le_rpow (japaneseBracket_pos n).le h₂ (abs_nonneg m))
      rw [norm_mul]
      calc ‖q p n‖ * ‖u (x - (p.1 + p.2))‖ ≤ ((A * pairWeight p) * N ^ |m|) * B :=
            mul_le_mul ((hb _ _).trans (mul_le_mul_of_nonneg_left h₄ (mul_nonneg hA hw))) (hB _).1
              (norm_nonneg _) (by positivity)
        _ = _ := by ring

/-- Operators with equal symbols agree, also when the amplitude on the left grows in the shifts. -/
private theorem ae_pair_op_eq {q : Space × Space → Space → ℂ} (hq : Measurable (uncurry q))
    {f : Space → Space → ℂ} (hf : Measurable (uncurry f)) {A B m l : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hqA : ∀ p ξ, ‖q p ξ‖ ≤ (A * pairWeight p) * J ξ ^ m) (hfB : ∀ z ξ, ‖f z ξ‖ ≤ B * J ξ ^ l)
    (he : ∀ ξ y, (∫ p : Space × Space, radianPhase y (p.1 + p.2) * q p ξ ∂(Measure.prod ν₀ ν₀)) =
      ∫ z, radianPhase y z * f z ξ ∂ν₀) {u : Space → ℂ} (hu : Measurable u) {R D : ℝ}
    (huR : ∀ ξ, ‖u ξ‖ ≤ D ∧ (R < ‖ξ‖ → u ξ = 0)) :
    lowMeasuredWeylOp (Measure.prod ν₀ ν₀) (fun p ↦ p.1 + p.2) q u =ᵐ[volume]
      lowMeasuredWeylOp ν₀ (fun z ↦ z) f u := by
  have := isFiniteMeasure_highSignedShiftMeasure
  let w (p : Space × Space) : ℝ≥0 := (pairWeight p).toNNReal
  have hw : Measurable w := measurable_pairWeight.real_toNNReal
  let M := (Measure.prod ν₀ ν₀).withDensity fun p ↦ (w p : ℝ≥0∞)
  have hfin : IsFiniteMeasure M := by
    refine isFiniteMeasure_withDensity ?_
    have h := (integrable_pairWeight.hasFiniteIntegral)
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun p ↦ ?_) h)
    rw [Real.eNorm_of_nonneg (zero_le_one.trans (one_le_pairWeight p)), ENNReal.ofReal]
  let q' (p : Space × Space) (ξ : Space) : ℂ := (pairWeight p)⁻¹ • q p ξ
  have hq' : Measurable (uncurry q') :=
    ((measurable_pairWeight.comp measurable_fst).inv).smul hq
  have hcancel (p : Space × Space) (z : ℂ) : (w p : ℝ≥0) • ((pairWeight p)⁻¹ • z) = z := by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (zero_le_one.trans (one_le_pairWeight p)), smul_smul, mul_inv_cancel₀ (zero_lt_one.trans_le (one_le_pairWeight p)).ne', one_smul]
  have hint (g : Space × Space → ℂ) :
      ∫ p, (pairWeight p)⁻¹ • g p ∂M = ∫ p, g p ∂(Measure.prod ν₀ ν₀) := by
    rw [integral_withDensity_eq_integral_smul hw]
    simp only [hcancel]
  have h₁ : lowMeasuredWeylOp M (fun p : Space × Space ↦ p.1 + p.2) q' u =
      lowMeasuredWeylOp (Measure.prod ν₀ ν₀) (fun p ↦ p.1 + p.2) q u := by
    funext x
    rw [lowMeasuredWeylOp, lowMeasuredWeylOp, ← hint]
    exact integral_congr_ae (.of_forall fun p ↦ by simp only [q', smul_mul_assoc])
  rw [← h₁]
  refine ae_lowActual_op_eq (m := m) (measurable_fst.add measurable_snd) measurable_id hq' hf hA hB
    (fun p ξ ↦ ?_) hfB (fun ξ y ↦ ?_) hu huR
  · have hp := zero_lt_one.trans_le (one_le_pairWeight p)
    simp only [q']
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hp.le), inv_mul_le_iff₀ hp]
    exact (hqA p ξ).trans_eq (by ring)
  · refine Eq.trans ?_ (he ξ y)
    rw [← hint]
    exact integral_congr_ae (.of_forall fun p ↦ by simp only [q', mul_smul_comm, Pi.add_apply])

end Kernels

section Families

variable {a b c d : ℝ → Space → Space → ℂ} {P Q : ℝ → Space × Space → ℂ}
  {j k l m r r' Ca Cb Cc Cd C : ℝ} {u : FT → ℂ}

private theorem measurable_family_remainder (ha : VanishCloseLowActualFamily a j Ca)
    (hb : VanishCloseLowActualFamily b k Cb) :
    Measurable (fun p : ℝ × (Space × Space) × Space ↦
      weylPairRemainderAmplitude (a p.1) (b p.1) p.2.1 p.2.2) := by
  let ρ (w : (ℝ × Space) × Space) : ℝ × Space × Space := (w.1.1, w.1.2, w.2)
  have hρ : Measurable ρ := by fun_prop
  refine measurable_graph_join_weyl_pair_remainder (ha.measurable.comp hρ) (hb.measurable.comp hρ)
    (fun t z ↦ ?_) (fun t z ↦ ?_)
  · obtain ⟨W, -⟩ := ha.bound t
    exact (W.contDiff z).differentiable (by norm_num)
  · obtain ⟨W, -⟩ := hb.bound t
    exact (W.contDiff z).differentiable (by norm_num)

private theorem measurable_family_correction (ha : VanishCloseLowActualFamily a j Ca)
    (hb : VanishCloseLowActualFamily b k Cb) :
    Measurable (fun p : ℝ × (Space × Space) × Space ↦ pairCorrection (a p.1) (b p.1) p.2.1 p.2.2) := by
  have h := (high_cross_comp_error_measurable false ha.measurable hb.measurable).sub
    (measurable_family_remainder ha hb)
  refine (congrArg Measurable (funext fun p ↦ ?_)).mp h
  rw [Pi.sub_apply, pairCorrection_eq, add_sub_cancel_left]

/-- The operator of the remainder of second order. -/
private theorem remainder_le (ha : VanishCloseLowActualFamily a j Ca)
    (hb : VanishCloseLowActualFamily b k Cb) (hj : j ∈ Icc (-2 : ℝ) 3) (hk : k ∈ Icc (-2 : ℝ) 3)
    (hr : r' = r + (j + k - 2)) (hrr : |r| + |r'| ≤ 2) (hu : VanishCloseLowActualLe r' u C) :
    VanishCloseLowActualLe r (fun x : FT ↦ lowMeasuredWeylOp (Measure.prod ν₀ ν₀)
      (fun p ↦ p.1 + p.2) (weylPairRemainderAmplitude (a x.1) (b x.1))
        (fun ξ ↦ u (x.1, ξ)) x.2)
      (vanishCloseLowActualMoment ^ 2 * (Ca * Cb) * C) := by
  have := isFiniteMeasure_highSignedShiftMeasure
  have hs : Measurable fun p : Space × Space ↦ p.1 + p.2 := measurable_fst.add measurable_snd
  have hAB := mul_nonneg ha.nonneg hb.nonneg
  let A (p : Space × Space) : ℝ := (Ca * Cb) * pairWeight p
  have hA : Measurable A := measurable_const.mul measurable_pairWeight
  have hA₀ (p : Space × Space) : 0 ≤ A p :=
    mul_nonneg hAB (zero_le_one.trans (one_le_pairWeight p))
  have hle (p : Space × Space) : A p * (2 * J (p.1 + p.2)) ^ (|r| + |r'|) ≤
      (Ca * Cb) * ((2 * J p.1) ^ (8 : ℕ) * (2 * J p.2) ^ (8 : ℕ)) := by
    have h₁ := one_le_two_bracket p.1
    have h₂ := one_le_two_bracket p.2
    have h₃ : (2 * J (p.1 + p.2)) ^ (|r| + |r'|) ≤ ((2 * J p.1) * (2 * J p.2)) ^ (2 : ℕ) := by
      calc (2 * J (p.1 + p.2)) ^ (|r| + |r'|) ≤ (2 * J (p.1 + p.2)) ^ ((2 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (one_le_two_bracket _) (by exact_mod_cast hrr)
        _ = (2 * J (p.1 + p.2)) ^ (2 : ℕ) := Real.rpow_natCast _ _
        _ ≤ _ := pow_le_pow_left₀ (zero_le_one.trans (one_le_two_bracket _))
            (by linarith only [japaneseBracket_add_le_mul p.1 p.2]) _
    calc A p * (2 * J (p.1 + p.2)) ^ (|r| + |r'|) ≤ A p * ((2 * J p.1) * (2 * J p.2)) ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_left h₃ (hA₀ p)
      _ = _ := by dsimp only [A, pairWeight]; ring
  have hmaj : Integrable (fun p : Space × Space ↦
      (Ca * Cb) * ((2 * J p.1) ^ (8 : ℕ) * (2 * J p.2) ^ (8 : ℕ))) (Measure.prod ν₀ ν₀) :=
    (integrable_lowActual_bracket_pow_eight.mul_prod
      integrable_lowActual_bracket_pow_eight).const_mul _
  have h₀ (p : Space × Space) : 0 ≤ A p * (2 * J (p.1 + p.2)) ^ (|r| + |r'|) :=
    mul_nonneg (hA₀ p) (Real.rpow_nonneg (zero_le_one.trans (one_le_two_bracket _)) _)
  have hi : Integrable (fun p : Space × Space ↦ A p * (2 * J (p.1 + p.2)) ^ (|r| + |r'|))
      (Measure.prod ν₀ ν₀) := by
    refine hmaj.mono' (hA.mul ((measurable_lowActual_two_bracket.comp hs).pow_const
      _)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (h₀ p)]
    exact hle p
  have h := VanishCloseLowActualLe.op (μ := Measure.prod ν₀ ν₀) (s := fun p ↦ p.1 + p.2) (A := A)
    (q := fun t ↦ weylPairRemainderAmplitude (a t) (b t)) hs
    (measurable_family_remainder ha hb) hA hA₀ hi (r := r)
    (fun t p ξ ↦ by
      obtain ⟨W, hW⟩ := ha.bound t
      obtain ⟨V, hV⟩ := hb.bound t
      rw [hr, add_sub_cancel_left]
      exact norm_remainder_le hj hk W V hW hV p ξ) hu
  refine h.mono (mul_le_mul_of_nonneg_right ?_ hu.nonneg)
  refine (integral_mono_of_nonneg (.of_forall h₀) hmaj (.of_forall hle)).trans_eq ?_
  rw [integral_const_mul, integral_prod_mul (fun z : Space ↦ (2 * J z) ^ (8 : ℕ))
    (fun z : Space ↦ (2 * J z) ^ (8 : ℕ)), ← vanishCloseLowActualMoment]
  ring

/-- The operator of the first correction is the operator of `(i / 2) {b, a}`. -/
private theorem ae_correction_eq (ha : VanishCloseLowActualFamily a j Ca)
    (hb : VanishCloseLowActualFamily b k Cb) (hd : VanishCloseLowActualFamily d m Cd)
    (hj : j ∈ Icc (-2 : ℝ) 3) (hk : k ∈ Icc (-2 : ℝ) 3)
    (hP : ∀ t, Differentiable ℝ (P t)) (hQ : ∀ t, Differentiable ℝ (Q t))
    (haP : ∀ t y ξ, weylShiftSymbol ν₀ (a t) y ξ = P t (y, ξ))
    (hbQ : ∀ t y ξ, weylShiftSymbol ν₀ (b t) y ξ = Q t (y, ξ))
    (hdb : ∀ t y ξ, weylShiftSymbol ν₀ (d t) y ξ =
      Complex.I / 2 * highSignedHamilton (Q t) (P t) (y, ξ))
    (hu : Measurable u) (hus : VanishCloseLowActualSlices u) :
    (fun x : FT ↦ lowMeasuredWeylOp (Measure.prod ν₀ ν₀) (fun p ↦ p.1 + p.2)
      (pairCorrection (a x.1) (b x.1)) (fun ξ ↦ u (x.1, ξ)) x.2) =ᵐ[MFT]
        vanishCloseLowActualOp d u := by
  have := isFiniteMeasure_highSignedShiftMeasure
  have hs : Measurable fun p : Space × Space ↦ p.1 + p.2 := measurable_fst.add measurable_snd
  have hm := measurable_family_correction ha hb
  have h₁ : Measurable fun x : FT ↦ lowMeasuredWeylOp (Measure.prod ν₀ ν₀) (fun p ↦ p.1 + p.2)
      (pairCorrection (a x.1) (b x.1)) (fun ξ ↦ u (x.1, ξ)) x.2 :=
    measurable_lowMeasuredWeylOp (q := fun t ↦ pairCorrection (a t) (b t)) hs hm hu
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun h₁
    (measurable_vanishCloseLowActualOp hd.measurable hu))).2 (.of_forall fun t ↦ ?_)
  obtain ⟨R, B, hB⟩ := hus t
  obtain ⟨W, hW⟩ := ha.bound t
  obtain ⟨V, hV⟩ := hb.bound t
  refine ae_pair_op_eq (q := pairCorrection (a t) (b t)) (f := d t) (A := 3 * (Ca * Cb))
    (m := j + k - 1) (l := m) (hm.comp measurable_prodMk_left) (hd.slice t)
    (mul_nonneg (by norm_num) (mul_nonneg ha.nonneg hb.nonneg)) hd.nonneg
    (fun p ξ ↦ norm_correction_le hj hk W V hW hV p ξ) (hd.norm_le t) (fun ξ y ↦ ?_)
    (hu.comp measurable_prodMk_left) hB
  exact (lowActual_correction_symbol W V hj.2 hk.2 (hP t) (hQ t) (haP t) (hbQ t) y ξ).trans
    (hdb t y ξ).symm

/-- The product of two operators is the operator of the product of the symbols, plus the operator
of `(i / 2) {b, a}`, up to an error of two orders less. -/
theorem VanishCloseLowActualLe.comp_second (ha : VanishCloseLowActualFamily a j Ca)
    (hb : VanishCloseLowActualFamily b k Cb) (hc : VanishCloseLowActualFamily c l Cc)
    (hd : VanishCloseLowActualFamily d m Cd) (hj : j ∈ Icc (-2 : ℝ) 3) (hk : k ∈ Icc (-2 : ℝ) 3)
    (hsym : ∀ t y ξ, weylShiftSymbol ν₀ (a t) y ξ * weylShiftSymbol ν₀ (b t) y ξ =
      weylShiftSymbol ν₀ (c t) y ξ)
    (hP : ∀ t, Differentiable ℝ (P t)) (hQ : ∀ t, Differentiable ℝ (Q t))
    (haP : ∀ t y ξ, weylShiftSymbol ν₀ (a t) y ξ = P t (y, ξ))
    (hbQ : ∀ t y ξ, weylShiftSymbol ν₀ (b t) y ξ = Q t (y, ξ))
    (hdb : ∀ t y ξ, weylShiftSymbol ν₀ (d t) y ξ =
      Complex.I / 2 * highSignedHamilton (Q t) (P t) (y, ξ))
    (hus : VanishCloseLowActualSlices u) (hr : r' = r + (j + k - 2)) (hrr : |r| + |r'| ≤ 2)
    (hu : VanishCloseLowActualLe r' u C) :
    VanishCloseLowActualLe r (fun x ↦ vanishCloseLowActualOp a (vanishCloseLowActualOp b u) x -
      vanishCloseLowActualOp c u x - vanishCloseLowActualOp d u x)
      (vanishCloseLowActualMoment ^ 2 * (Ca * Cb) * C) := by
  have := isFiniteMeasure_highSignedShiftMeasure
  have hop {q : ℝ → Space → Space → ℂ} {v : FT → ℂ}
      (hq : Measurable fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2) (hv : Measurable v) :
      Measurable (vanishCloseLowActualOp q v) := measurable_vanishCloseLowActualOp hq hv
  refine (remainder_le ha hb hj hk hr hrr hu).congr (((hop ha.measurable (hop hb.measurable
    hu.measurable)).sub (hop hc.measurable hu.measurable)).sub (hop hd.measurable hu.measurable)) ?_
  filter_upwards [ae_lowActual_product_eq ha hb hc hsym hu.measurable hus,
    ae_correction_eq ha hb hd hj hk hP hQ haP hbQ hdb hu.measurable hus] with x hx hy
  obtain ⟨R, B, hB⟩ := hus x.1
  obtain ⟨W, hW⟩ := ha.bound x.1
  obtain ⟨V, hV⟩ := hb.bound x.1
  have hv : Measurable fun ξ ↦ u (x.1, ξ) := hu.measurable.comp measurable_prodMk_left
  have hAB := mul_nonneg ha.nonneg hb.nonneg
  have i₁ := integrable_pair_kernel (q := weylPairRemainderAmplitude (a x.1) (b x.1))
    (m := j + k - 2) ((measurable_family_remainder ha hb).comp measurable_prodMk_left) hAB
    (fun p ξ ↦ norm_remainder_le hj hk W V hW hV p ξ) hv hB x.2
  have i₂ := integrable_pair_kernel (q := pairCorrection (a x.1) (b x.1)) (m := j + k - 1)
    ((measurable_family_correction ha hb).comp measurable_prodMk_left)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hAB)
    (fun p ξ ↦ norm_correction_le hj hk W V hW hV p ξ) hv hB x.2
  have hsum : lowMeasuredWeylOp (Measure.prod ν₀ ν₀) (fun p ↦ p.1 + p.2)
      (highCrossCompositionError false (a x.1) (b x.1)) (fun ξ ↦ u (x.1, ξ)) x.2 =
      lowMeasuredWeylOp (Measure.prod ν₀ ν₀) (fun p ↦ p.1 + p.2)
        (weylPairRemainderAmplitude (a x.1) (b x.1)) (fun ξ ↦ u (x.1, ξ)) x.2 +
      lowMeasuredWeylOp (Measure.prod ν₀ ν₀) (fun p ↦ p.1 + p.2)
        (pairCorrection (a x.1) (b x.1)) (fun ξ ↦ u (x.1, ξ)) x.2 := by
    rw [lowMeasuredWeylOp, lowMeasuredWeylOp, lowMeasuredWeylOp, ← integral_add i₁ i₂]
    exact integral_congr_ae (.of_forall fun p ↦ by simp only [pairCorrection_eq, add_mul])
  rw [lowActual_comp_eq ha hb hj.2 hk.2 hu.measurable hus x, hsum, hx, hy]
  ring

end Families

end NLW
