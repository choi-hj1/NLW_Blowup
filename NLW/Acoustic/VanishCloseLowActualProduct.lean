module

public import NLW.Acoustic.VanishCloseLowActualCompose

import all NLW.Acoustic.VanishCloseLowActualCompose
import all NLW.Scalar.HighCrossEvolution
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The calculus of the low operators in weighted norms

Lemma 8.7, with the Weyl calculus of Appendix B.4.

* `VanishCloseLowActualLe.op_family`: an operator of order `j` maps the weight `r + j` to `r`.
* `VanishCloseLowActualLe.comp`: the product of operators of orders `j` and `k` minus the operator
  of the product of the symbols maps the weight `r + j + k - 1` to `r`.
* `ae_vanishCloseLowActualOp_eq`: operators with equal symbols and different shift measures.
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

/-- The moment of the common shift measure in the bounds of the operators. -/
@[expose] def vanishCloseLowActualMoment : ℝ := ∫ z : Space, (2 * J z) ^ (8 : ℕ) ∂ν₀

theorem vanishCloseLowActualMoment_nonneg : 0 ≤ vanishCloseLowActualMoment :=
  integral_nonneg fun z ↦ by positivity [japaneseBracket_pos z]

private theorem one_le_two_bracket (z : Space) : 1 ≤ 2 * J z := by
  linarith only [one_le_japaneseBracket z]

private theorem measurable_lowActual_two_bracket : Measurable fun z : Space ↦ 2 * J z :=
  (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.const_mul 2

namespace VanishCloseLowActualLe

variable {a b c : ℝ → Space → Space → ℂ} {j k l r r' Ca Cb Cc C : ℝ} {u : FT → ℂ}

/-- A Weyl operator of order `j` maps the weight `r + j` to the weight `r`. -/
theorem op_family (ha : VanishCloseLowActualFamily a j Ca) (hr : r' = r + j)
    (hrr : |r| + |r'| ≤ 8) (hu : VanishCloseLowActualLe r' u C) :
    VanishCloseLowActualLe r (vanishCloseLowActualOp a u)
      (vanishCloseLowActualMoment * Ca * C) := by
  have := isFiniteMeasure_highSignedShiftMeasure
  have hle (z : Space) : (2 * J z) ^ (|r| + |r'|) ≤ (2 * J z) ^ (8 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_two_bracket z) (by exact_mod_cast hrr)
  have hi : Integrable (fun z : Space ↦ Ca * (2 * J z) ^ (|r| + |r'|)) ν₀ := by
    refine (integrable_lowActual_bracket_pow_eight.const_mul Ca).mono'
      ((measurable_lowActual_two_bracket.pow_const _).const_mul Ca).aestronglyMeasurable
        (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg ha.nonneg (Real.rpow_nonneg
      (zero_le_one.trans (one_le_two_bracket z)) _))]
    exact mul_le_mul_of_nonneg_left (hle z) ha.nonneg
  have h := VanishCloseLowActualLe.op (μ := ν₀) (s := fun z : Space ↦ z) (A := fun _ ↦ Ca)
    measurable_id ha.measurable measurable_const (fun _ ↦ ha.nonneg) hi (r := r)
    (fun t z ξ ↦ by rw [hr, add_sub_cancel_left]; exact ha.norm_le t z ξ) hu
  refine h.mono (mul_le_mul_of_nonneg_right ?_ hu.nonneg)
  rw [integral_const_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right (integral_mono_of_nonneg (.of_forall fun z ↦ Real.rpow_nonneg
    (zero_le_one.trans (one_le_two_bracket z)) _) integrable_lowActual_bracket_pow_eight
      (.of_forall hle)) ha.nonneg

/-- The operator of the midpoint error. -/
private theorem error (ha : VanishCloseLowActualFamily a j Ca)
    (hb : VanishCloseLowActualFamily b k Cb) (hj : j ∈ Icc (-2 : ℝ) 3) (hk : k ∈ Icc (-2 : ℝ) 3)
    (hr : r' = r + (j + k - 1)) (hrr : |r| + |r'| ≤ 2) (hu : VanishCloseLowActualLe r' u C) :
    VanishCloseLowActualLe r (fun x : FT ↦ lowMeasuredWeylOp (Measure.prod ν₀ ν₀)
      (fun p ↦ p.1 + p.2) (highCrossCompositionError false (a x.1) (b x.1))
        (fun ξ ↦ u (x.1, ξ)) x.2)
      (2 * vanishCloseLowActualMoment ^ 2 * (Ca * Cb) * C) := by
  have := isFiniteMeasure_highSignedShiftMeasure
  have hs : Measurable fun p : Space × Space ↦ p.1 + p.2 := measurable_fst.add measurable_snd
  have hAB := mul_nonneg ha.nonneg hb.nonneg
  let A (p : Space × Space) : ℝ :=
    (2 * (Ca * Cb)) * ((2 * J p.1) ^ (6 : ℕ) * (2 * J p.2) ^ (6 : ℕ))
  have hA : Measurable A := measurable_const.mul
    (((measurable_lowActual_two_bracket.comp measurable_fst).pow_const _).mul
      ((measurable_lowActual_two_bracket.comp measurable_snd).pow_const _))
  have hA₀ (p : Space × Space) : 0 ≤ A p :=
    mul_nonneg (mul_nonneg two_pos.le hAB)
      (by positivity [japaneseBracket_pos p.1, japaneseBracket_pos p.2])
  have hle (p : Space × Space) : A p * (2 * J (p.1 + p.2)) ^ (|r| + |r'|) ≤
      (2 * (Ca * Cb)) * ((2 * J p.1) ^ (8 : ℕ) * (2 * J p.2) ^ (8 : ℕ)) := by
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
      _ = _ := by dsimp only [A]; ring
  have hmaj : Integrable (fun p : Space × Space ↦
      (2 * (Ca * Cb)) * ((2 * J p.1) ^ (8 : ℕ) * (2 * J p.2) ^ (8 : ℕ))) (Measure.prod ν₀ ν₀) :=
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
    (q := fun t ↦ highCrossCompositionError false (a t) (b t)) hs
    (high_cross_comp_error_measurable false ha.measurable hb.measurable) hA hA₀ hi (r := r)
    (fun t p ξ ↦ by
      obtain ⟨W, hW⟩ := ha.bound t
      obtain ⟨V, hV⟩ := hb.bound t
      rw [hr, add_sub_cancel_left]
      exact norm_lowActual_error_le hj hk W V hW hV p ξ) hu
  refine h.mono (mul_le_mul_of_nonneg_right ?_ hu.nonneg)
  refine (integral_mono_of_nonneg (.of_forall h₀) hmaj (.of_forall hle)).trans_eq ?_
  rw [integral_const_mul, integral_prod_mul (fun z : Space ↦ (2 * J z) ^ (8 : ℕ))
    (fun z : Space ↦ (2 * J z) ^ (8 : ℕ)), ← vanishCloseLowActualMoment]
  ring

/-- The product of two operators is the operator of the product of the symbols, up to an error of
one order less. -/
theorem comp (ha : VanishCloseLowActualFamily a j Ca) (hb : VanishCloseLowActualFamily b k Cb)
    (hc : VanishCloseLowActualFamily c l Cc) (hj : j ∈ Icc (-2 : ℝ) 3) (hk : k ∈ Icc (-2 : ℝ) 3)
    (hsym : ∀ t y ξ, weylShiftSymbol ν₀ (a t) y ξ * weylShiftSymbol ν₀ (b t) y ξ =
      weylShiftSymbol ν₀ (c t) y ξ)
    (hus : VanishCloseLowActualSlices u) (hr : r' = r + (j + k - 1)) (hrr : |r| + |r'| ≤ 2)
    (hu : VanishCloseLowActualLe r' u C) :
    VanishCloseLowActualLe r (fun x ↦ vanishCloseLowActualOp a (vanishCloseLowActualOp b u) x -
      vanishCloseLowActualOp c u x) (2 * vanishCloseLowActualMoment ^ 2 * (Ca * Cb) * C) := by
  have := isFiniteMeasure_highSignedShiftMeasure
  have hop {q : ℝ → Space → Space → ℂ} {v : FT → ℂ}
      (hq : Measurable fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2) (hv : Measurable v) :
      Measurable (vanishCloseLowActualOp q v) :=
    measurable_lowMeasuredWeylOp (μ := ν₀) measurable_id hq hv
  refine (error ha hb hj hk hr hrr hu).congr ((hop ha.measurable (hop hb.measurable
    hu.measurable)).sub (hop hc.measurable hu.measurable)) ?_
  filter_upwards [ae_lowActual_product_eq ha hb hc hsym hu.measurable hus] with x hx
  rw [lowActual_comp_eq ha hb hj.2 hk.2 hu.measurable hus x, hx, add_sub_cancel_left]

end VanishCloseLowActualLe

theorem measurable_vanishCloseLowActualOp {q : ℝ → Space → Space → ℂ} {u : FT → ℂ}
    (hq : Measurable fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2) (hu : Measurable u) :
    Measurable (vanishCloseLowActualOp q u) := by
  have := isFiniteMeasure_highSignedShiftMeasure
  exact measurable_lowMeasuredWeylOp (μ := ν₀) measurable_id hq hu

/-- Operators with equal symbols and different shift measures agree. -/
theorem ae_vanishCloseLowActualOp_eq {σ : Measure Space} [IsFiniteMeasure σ]
    {q f : ℝ → Space → Space → ℂ} {m l A C : ℝ} (hA : 0 ≤ A)
    (hqm : Measurable fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2)
    (hq : ∀ t z ξ, ‖q t z ξ‖ ≤ A * J ξ ^ m) (hf : VanishCloseLowActualFamily f l C)
    (hsym : ∀ t y ξ, weylShiftSymbol σ (q t) y ξ = weylShiftSymbol ν₀ (f t) y ξ) {u : FT → ℂ}
    (hu : Measurable u) (hus : VanishCloseLowActualSlices u) :
    (fun x : FT ↦ weylFourierOp σ (q x.1) (fun ξ ↦ u (x.1, ξ)) x.2) =ᵐ[MFT]
      vanishCloseLowActualOp f u := by
  have := isFiniteMeasure_highSignedShiftMeasure
  have h₁ : Measurable fun x : FT ↦ weylFourierOp σ (q x.1) (fun ξ ↦ u (x.1, ξ)) x.2 :=
    measurable_lowMeasuredWeylOp (μ := σ) measurable_id hqm hu
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun h₁
    (measurable_vanishCloseLowActualOp hf.measurable hu))).2 (.of_forall fun t ↦ ?_)
  obtain ⟨R, B, hB⟩ := hus t
  exact ae_lowActual_op_eq (s := fun z : Space ↦ z) (r := fun z : Space ↦ z) (q := q t) (f := f t)
    (μ := σ) (ν := ν₀) measurable_id measurable_id (hqm.comp measurable_prodMk_left) (hf.slice t)
    hA hf.nonneg (hq t) (hf.norm_le t) (fun ξ y ↦ hsym t y ξ) (hu.comp measurable_prodMk_left) hB

end NLW
