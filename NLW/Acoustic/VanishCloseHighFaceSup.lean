module

public import NLW.Acoustic.VanishCloseTransportBounded

import all NLW.Acoustic.VanishCloseTransportBand
import all NLW.Acoustic.VanishCloseTransportBounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pairings with uniformly small symbols

Appendix B.4, (B.19): replacing a symbol by one which is uniformly close to it changes the pairings
with the states by a small amount, although only the values of the difference are small. Its dilated
jets are merely bounded. The estimate is the square completion of `exists_symbol_operator_bound`,
with its constant kept.

* `eventually_lpNorm_symbol_apply_le`: along states with norm at most `B` which leave every bounded set
  of frequencies, the operator of a real symbol bounded by `A` has norm at most `2 A B` in the limit.
* `tendsto_symbol_pairing_of_small`: pairings with symbols tending uniformly to zero tend to zero.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ComplexConjugate Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "νs" => highSignedShiftMeasure

variable {f : ℕ → PT → ℝ} {u : ℕ → FT → ℂ}
  {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K)
  (hf : ∀ n, ContDiff ℝ ∞ (f n)) (hfc : ∀ n, HasCompactSupport (f n))
  (hfK : ∀ n t y ξ, y ∉ K → f n (t, y, ξ) = 0)
  {C : ℝ} (hC : 0 ≤ C)
  (hj : ∀ n t m, m ≤ 14 → ∀ y ξ, ‖iteratedFDeriv ℝ m
    (fun x : Space × Space ↦ f n (t, x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ)‖ ≤ C)
  (hum : ∀ n, Measurable (u n)) (hu : free_of_bounded_frequencies MFT u)
  {B : ℝ} (hB : ∀ n, lpNorm (u n) 2 MFT ≤ B)

include hK hy₀ hf hfc hfK hC hj hum hu hB

/-- Appendix B.4: for real symbols of order zero whose values are eventually at most `A`, the
operators on states of norm at most `B` leaving every bounded set of frequencies have norm
eventually at most any number above `2 A B`. -/
theorem eventually_lpNorm_symbol_apply_le {A : ℝ} (hA : 0 < A)
    (hfA : ∀ᶠ n in atTop, ∀ p, |f n p| ≤ A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, lpNorm (graphJoinPhysicalApplyRow (fun t ↦ highSignedShiftAmplitude 0
      (fun y ξ ↦ (f n (t, y, ξ) : ℂ))) (u n)) 2 MFT ≤ √(ε + (2 * A * B) ^ 2) := by
  have hj₀ : ∀ n t m, m ≤ 14 → ∀ y ξ, ‖iteratedFDeriv ℝ m
      (fun x : Space × Space ↦ f n (t, x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ)‖ ≤ C * J ξ ^ (0 : ℝ) :=
    fun n t m hm y ξ ↦ by rw [Real.rpow_zero, mul_one]; exact hj n t m hm y ξ
  have hB₀ : 0 ≤ B := lpNorm_nonneg.trans (hB 0)
  obtain ⟨φ, hφ, hφc, hφ₀, hφs⟩ := exists_square_completion hA
  obtain ⟨C', hC', hj'⟩ := exists_comp_dilated_jet_le hφ hφc hf le_rfl hC hj₀
  let b (n : ℕ) (p : PT) : ℝ := φ (f n p)
  have hb (n : ℕ) : ContDiff ℝ ∞ (b n) := hφ.comp (hf n)
  have hbc (n : ℕ) : HasCompactSupport (b n) := (hfc n).comp_left hφ₀
  have h₁ := tendsto_norm_sq_sub_pairing_sq hK hy₀ hf hfc hfK le_rfl hC hj₀ hum hu (by norm_num)
  have h₂ := tendsto_norm_sq_sub_pairing_sq hK hy₀ hb hbc
    (fun n t y ξ hy ↦ (congrArg φ (hfK n t y ξ hy)).trans hφ₀) (s := 14 * 0)
    (by norm_num) hC' hj' hum hu (by norm_num)
  have h₃ := h₁.add h₂
  rw [add_zero] at h₃
  filter_upwards [h₃.eventually (gt_mem_nhds hε), hfA] with n hn hA'
  apply Real.le_sqrt_of_sq_le
  let I (g : PT → ℝ) := graphJoinMidpointPairing νs
    (GraphJoinFailureSequence.symbolAmplitude (fun p ↦ (g p : ℂ))) (u n) (u n)
  let T := graphJoinPhysicalApplyRow (fun t ↦ highSignedShiftAmplitude 0
    (fun y ξ ↦ (f n (t, y, ξ) : ℂ))) (u n)
  let S := graphJoinPhysicalApplyRow (fun t ↦ highSignedShiftAmplitude 0
    (fun y ξ ↦ (b n (t, y, ξ) : ℂ))) (u n)
  obtain ⟨hSm, hS, hSI⟩ := compact_symbol_apply_memLp (hb n) (hbc n) (hum n) (hu.1 n)
  have hff : ContDiff ℝ ∞ (fun p ↦ f n p * f n p) := (hf n).mul (hf n)
  have hbb : ContDiff ℝ ∞ (fun p ↦ b n p * b n p) := (hb n).mul (hb n)
  have hffc : HasCompactSupport (fun p ↦ f n p * f n p) := (hfc n).mul_left (f := f n)
  have hbbc : HasCompactSupport (fun p ↦ b n p * b n p) := (hbc n).mul_left (f := b n)
  have hadd : I (fun p ↦ b n p * b n p) + I (fun p ↦ f n p * f n p) = (4 * A : ℝ) * I (b n) := by
    rw [← midpoint_pairing_symbol_const_mul (4 * A) (b n)]
    have he : (fun p ↦ ((4 * A * b n p : ℝ) : ℂ)) =
        (fun p ↦ ((b n p * b n p : ℝ) : ℂ)) + fun p ↦ ((f n p * f n p : ℝ) : ℂ) := by
      funext p
      rw [Pi.add_apply, ← Complex.ofReal_add, hφs (f n p) (hA' p)]
    have hsa := GraphJoinFailureSequence.symbolAmplitude_add
      (f₁ := fun p ↦ ((b n p * b n p : ℝ) : ℂ)) (f₂ := fun p ↦ ((f n p * f n p : ℝ) : ℂ))
      (Complex.ofRealCLM.contDiff.comp hbb) (hbbc.comp_left Complex.ofReal_zero)
      (Complex.ofRealCLM.contDiff.comp hff) (hffc.comp_left Complex.ofReal_zero)
    rw [he, hsa]
    unfold I graphJoinMidpointPairing
    refine (integral_add ((compact_symbol_apply_memLp hbb hbbc (hum n) (hu.1 n)).2.2 _ (hum n)
      (hu.1 n)).1 ((compact_symbol_apply_memLp hff hffc (hum n) (hu.1 n)).2.2 _ (hum n)
      (hu.1 n)).1).symm.trans ?_
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [highPhysicalMidpointKernel, Pi.add_apply]
    rw [add_mul, add_mul]
    rfl
  have hre := congrArg Complex.re hadd
  rw [Complex.add_re, Complex.re_ofReal_mul] at hre
  have hIb : I (b n) = ∫ p, S p * conj (u n p) ∂MFT :=
    midpoint_pairing_eq_apply (hSI _ (hum n) (hu.1 n)).1
  have hcs := (le_abs_self _).trans (abs_re_integral_mul_conj_le hS (hu.1 n))
  rw [← hIb] at hcs
  change lpNorm T 2 MFT ^ 2 - (I (fun p ↦ f n p * f n p)).re +
    (lpNorm S 2 MFT ^ 2 - (I (fun p ↦ b n p * b n p)).re) < ε at hn
  change lpNorm T 2 MFT ^ 2 ≤ _
  have hU := pow_le_pow_left₀ lpNorm_nonneg (hB n) 2
  have hU' := mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ 4 * A ^ 2)
  have hcs' := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 4 * A)
  have hsq := sq_nonneg (lpNorm S 2 MFT - 2 * A * lpNorm (u n) 2 MFT)
  linarith only [hn, hre, hU', hcs', hsq]

/-- Appendix B.4: real symbols of order zero with uniformly bounded dilated jets, whose values tend
uniformly to zero, have pairings tending to zero with bounded states, one of which leaves every
bounded set of frequencies. -/
theorem tendsto_symbol_pairing_of_small
    (hsmall : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ p, |f n p| ≤ ε) {v : ℕ → FT → ℂ}
    (hvm : ∀ n, Measurable (v n)) (hv : ∀ n, MemLp (v n) 2 MFT)
    (hvB : ∀ n, lpNorm (v n) 2 MFT ≤ B) :
    Tendsto (fun n ↦ (graphJoinMidpointPairing νs (fun t ↦ highSignedShiftAmplitude 0
      (fun y ξ ↦ (f n (t, y, ξ) : ℂ))) (u n) (v n)).re) atTop (𝓝 0) := by
  have hB₀ : 0 ≤ B := lpNorm_nonneg.trans (hB 0)
  refine Metric.tendsto_atTop'.mpr fun ε hε ↦ ?_
  let A := ε / (4 * (B + 1) ^ 2)
  have hA : 0 < A := by positivity
  let ε' := (ε / (4 * (B + 1))) ^ 2
  have hε' : 0 < ε' := by positivity
  have h := eventually_lpNorm_symbol_apply_le hK hy₀ hf hfc hfK hC hj hum hu hB hA (hsmall A hA) hε'
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hTm, hT, hI⟩ := compact_symbol_apply_memLp (hf n) (hfc n) (hum n) (hu.1 n)
  rw [Real.dist_eq, sub_zero, midpoint_pairing_eq_apply (hI (v n) (hvm n) (hv n)).1]
  refine (abs_re_integral_mul_conj_le hT (hv n)).trans_lt ?_
  have hb₁ := (hN n hn.le).trans (Real.sqrt_le_iff.mpr
    ⟨(by positivity : 0 ≤ ε / (4 * (B + 1)) + 2 * A * B), by
      have h : 0 ≤ 2 * (ε / (4 * (B + 1))) * (2 * A * B) := by positivity
      have h' : (ε / (4 * (B + 1)) + 2 * A * B) ^ 2 =
          ε' + (2 * A * B) ^ 2 + 2 * (ε / (4 * (B + 1))) * (2 * A * B) := by
        simp only [ε']
        ring
      rw [h']
      exact le_add_of_nonneg_right h⟩)
  have h₂ : ε / (4 * (B + 1)) + 2 * A * B ≤ 3 * ε / (4 * (B + 1)) := by
    have : 2 * A * B ≤ 2 * A * (B + 1) := by
      refine mul_le_mul_of_nonneg_left (by linarith only []) (by positivity)
    have he : 2 * A * (B + 1) = 2 * ε / (4 * (B + 1)) := by
      simp only [A]
      field_simp
    rw [he] at this
    calc _ ≤ ε / (4 * (B + 1)) + 2 * ε / (4 * (B + 1)) := by linarith only [this]
      _ = _ := by ring
  calc _ ≤ 3 * ε / (4 * (B + 1)) * B :=
        mul_le_mul (hb₁.trans h₂) (hvB n) lpNorm_nonneg (by positivity)
    _ ≤ 3 * ε / (4 * (B + 1)) * (B + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only []) (by positivity)
    _ = 3 / 4 * ε := by field_simp
    _ < ε := by linarith only [hε]

end NLW
