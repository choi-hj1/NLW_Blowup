module

public import NLW.Acoustic.VanishCloseBandSumCalculus

import all NLW.Acoustic.VanishCloseTransportBand
import all NLW.Acoustic.VanishCloseTransportBounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The size of a pairing in terms of the size of the symbol

Lemma B.8, (B.22): the norm of an operator with a small loss in the jets is at most the supremum of
the symbol, up to a vanishing error. Here this is proved with the factor two, which is enough for
the applications, along sequences of states one of which leaves every bounded set of frequencies.
For a real symbol with `|f| ≤ A` the function `b = 2 A - √(4 A² - f²)` satisfies `f² + b² = 4 A b`,
and the product rule for the two squares gives the bound.

* `eventually_norm_bandSumPairing_le`: the pairing is at most `2 A B² + ε` for states of norm at
  most `B`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ComplexConjugate Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "νs" => highSignedShiftMeasure
local notation "Amp" => vanishCloseBandSumAmp
local notation "Pair" => vanishCloseBandSumPairing

/-- The squared norm of the operator on the states is at most `4 A² B²`, up to a small error. -/
private theorem eventually_apply_sq_le {f : ℕ → PT → ℝ} {u : ℕ → FT → ℂ} {K : Set Space}
    (hK : IsCompact K) {s : ℝ} (hf : VanishCloseBandSumSymbol K s f) (hs : 0 ≤ s) (hs₁ : 28 * s < 1)
    (hum : ∀ n, Measurable (u n)) (hu : free_of_bounded_frequencies MFT u) {A B ε : ℝ} (hA : 0 < A)
    (hfA : ∀ n p, |f n p| ≤ A) (hB : ∀ n, lpNorm (u n) 2 MFT ≤ B) (hε : 0 < ε) :
    ∀ᶠ n in atTop, lpNorm (graphJoinPhysicalApplyRow (Amp (f n)) (u n)) 2 MFT ^ 2 ≤
      4 * A ^ 2 * B ^ 2 + ε := by
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ ∉ K := by
    by_contra h
    push Not at h
    exact noncompact_univ Space ((eq_univ_of_forall h) ▸ hK)
  obtain ⟨C, hC, hj⟩ := hf.jets
  have hfs := hf.smooth
  have hfc := hf.compact
  obtain ⟨φ, hφ, hφc, hφ₀, hφs⟩ := exists_square_completion hA
  obtain ⟨C', hC', hj'⟩ := exists_comp_dilated_jet_le hφ hφc hfs hs hC hj
  let b (n : ℕ) (p : PT) : ℝ := φ (f n p)
  have hb (n : ℕ) : ContDiff ℝ ∞ (b n) := hφ.comp (hfs n)
  have hbc (n : ℕ) : HasCompactSupport (b n) := (hfc n).comp_left hφ₀
  have h₁ := tendsto_norm_sq_sub_pairing_sq hK hy₀ hfs hfc hf.exterior hs hC hj hum hu
    (by linarith only [hs, hs₁])
  have h₂ := tendsto_norm_sq_sub_pairing_sq hK hy₀ hb hbc
    (fun n t y ξ hy ↦ (congrArg φ (hf.exterior n t y ξ hy)).trans hφ₀) (s := 14 * s)
    (by linarith only [hs]) hC' hj' hum hu (by linarith only [hs₁])
  have h₃ := h₁.add h₂
  rw [add_zero] at h₃
  filter_upwards [h₃.eventually (gt_mem_nhds hε)] with n hn
  let I (g : PT → ℝ) : ℂ := Pair g (u n) (u n)
  let T := graphJoinPhysicalApplyRow (Amp (f n)) (u n)
  let S := graphJoinPhysicalApplyRow (Amp (b n)) (u n)
  obtain ⟨hSm, hS, hSI⟩ := compact_symbol_apply_memLp (hb n) (hbc n) (hum n) (hu.1 n)
  have hff : ContDiff ℝ ∞ (fun p ↦ f n p * f n p) := (hfs n).mul (hfs n)
  have hbb : ContDiff ℝ ∞ (fun p ↦ b n p * b n p) := (hb n).mul (hb n)
  have hffc : HasCompactSupport (fun p ↦ f n p * f n p) := (hfc n).mul_left (f := f n)
  have hbbc : HasCompactSupport (fun p ↦ b n p * b n p) := (hbc n).mul_left (f := b n)
  have hadd : I (fun p ↦ b n p * b n p) + I (fun p ↦ f n p * f n p) = (4 * A : ℝ) * I (b n) := by
    have hc : (4 * A : ℝ) * I (b n) = I (fun p ↦ 4 * A * b n p) :=
      (midpoint_pairing_symbol_const_mul (4 * A) (b n) (u n) (u n)).symm
    have he : (fun p ↦ ((4 * A * b n p : ℝ) : ℂ)) =
        (fun p ↦ ((b n p * b n p : ℝ) : ℂ)) + fun p ↦ ((f n p * f n p : ℝ) : ℂ) := by
      funext p
      rw [Pi.add_apply, ← Complex.ofReal_add, hφs (f n p) (hfA n p)]
    have hsa := GraphJoinFailureSequence.symbolAmplitude_add
      (f₁ := fun p ↦ ((b n p * b n p : ℝ) : ℂ)) (f₂ := fun p ↦ ((f n p * f n p : ℝ) : ℂ))
      (Complex.ofRealCLM.contDiff.comp hbb) (hbbc.comp_left Complex.ofReal_zero)
      (Complex.ofRealCLM.contDiff.comp hff) (hffc.comp_left Complex.ofReal_zero)
    have ha : Amp (fun p ↦ 4 * A * b n p) = Amp (fun p ↦ b n p * b n p) +
        Amp (fun p ↦ f n p * f n p) :=
      (congrArg GraphJoinFailureSequence.symbolAmplitude he).trans hsa
    rw [hc]
    unfold I vanishCloseBandSumPairing graphJoinMidpointPairing
    rw [ha, ← integral_add (integrable_vanishCloseBandSum hbb hbbc (hum n) (hum n) (hu.1 n) (hu.1 n))
      (integrable_vanishCloseBandSum hff hffc (hum n) (hum n) (hu.1 n) (hu.1 n))]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [highPhysicalMidpointKernel, Pi.add_apply]
    ring
  have hre := congrArg Complex.re hadd
  rw [Complex.add_re, Complex.re_ofReal_mul] at hre
  have hIb : I (b n) = ∫ p, S p * conj (u n p) ∂MFT :=
    midpoint_pairing_eq_apply (hSI _ (hum n) (hu.1 n)).1
  have hS' : MemLp S 2 MFT := hS
  have hcs := (le_abs_self _).trans (abs_re_integral_mul_conj_le hS' (hu.1 n))
  rw [← hIb] at hcs
  change lpNorm T 2 MFT ^ 2 - (I (fun p ↦ f n p * f n p)).re +
    (lpNorm S 2 MFT ^ 2 - (I (fun p ↦ b n p * b n p)).re) < ε at hn
  change lpNorm T 2 MFT ^ 2 ≤ _
  have hU := pow_le_pow_left₀ lpNorm_nonneg (hB n) 2
  have hU' := mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ 4 * A ^ 2)
  have hcs' := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 4 * A)
  have hsq := sq_nonneg (lpNorm S 2 MFT - 2 * A * lpNorm (u n) 2 MFT)
  linarith only [hn, hre, hU', hcs', hsq]

/-- Lemma B.8, (B.22), along sequences of states and with the factor two: for symbols with a small
loss which are at most `A` in absolute value, the pairings with states of norm at most `B`, the
first leaving every bounded set of frequencies, are eventually at most `2 A B² + ε`. -/
theorem eventually_norm_bandSumPairing_le {f : ℕ → PT → ℝ} {u v : ℕ → FT → ℂ} {K : Set Space}
    (hK : IsCompact K) {s : ℝ} (hf : VanishCloseBandSumSymbol K s f) (hs : 0 ≤ s) (hs₁ : 28 * s < 1)
    (hum : ∀ n, Measurable (u n)) (hu : free_of_bounded_frequencies MFT u)
    (hvm : ∀ n, Measurable (v n)) (hv : ∀ n, MemLp (v n) 2 MFT) {A B ε : ℝ} (hA : 0 < A)
    (hfA : ∀ n p, |f n p| ≤ A) (hB₀ : 0 < B) (hB : ∀ n, lpNorm (u n) 2 MFT ≤ B)
    (hvB : ∀ n, lpNorm (v n) 2 MFT ≤ B) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ‖Pair (f n) (u n) (v n)‖ ≤ 2 * A * B ^ 2 + ε := by
  let ε' := ε / B
  have hε' : 0 < ε' := div_pos hε hB₀
  filter_upwards [eventually_apply_sq_le hK hf hs hs₁ hum hu hA hfA hB (pow_pos hε' 2)] with n hn
  obtain ⟨hTm, hT, hI⟩ := compact_symbol_apply_memLp (hf.smooth n) (hf.compact n) (hum n) (hu.1 n)
  let T := graphJoinPhysicalApplyRow (Amp (f n)) (u n)
  have h₁ : lpNorm T 2 MFT ≤ 2 * A * B + ε' := by
    refine le_of_sq_le_sq (hn.trans ?_) (by positivity)
    have : 0 ≤ 2 * (2 * A * B) * ε' := by positivity
    linarith only [this]
  have h₂ : Pair (f n) (u n) (v n) = ∫ p, T p * conj (v n p) ∂MFT :=
    midpoint_pairing_eq_apply (hI _ (hvm n) (hv n)).1
  have hT' : MemLp T 2 MFT := hT
  let z := Pair (f n) (u n) (v n)
  -- rotate the pairing to the positive real axis
  let c : ℂ := if z = 0 then 1 else z / ‖z‖
  have hc : ‖c‖ = 1 ∧ conj c * z = (‖z‖ : ℂ) := by
    by_cases hz : z = 0
    · simp only [c, hz, ite_true, norm_one, map_one, mul_zero, norm_zero, Complex.ofReal_zero,
        and_self]
    · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have hn' : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
      simp only [c, hz, ite_false]
      refine ⟨by rw [norm_div, Complex.norm_real, norm_norm, div_self hn], ?_⟩
      rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hn', sq]
  have h₃ : (∫ p, T p * conj ((c • v n) p) ∂MFT) = (‖z‖ : ℂ) := by
    rw [← hc.2]
    change _ = conj c * Pair (f n) (u n) (v n)
    rw [h₂, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    ring
  have h₄ := (le_abs_self _).trans (abs_re_integral_mul_conj_le hT' ((hv n).const_smul c))
  rw [h₃, Complex.ofReal_re, lpNorm_const_smul, coe_nnNorm, hc.1, one_mul] at h₄
  refine h₄.trans ((mul_le_mul h₁ (hvB n) lpNorm_nonneg (by positivity)).trans_eq ?_)
  have h₅ : ε' * B = ε := div_mul_cancel₀ ε hB₀.ne'
  linear_combination h₅

end NLW
