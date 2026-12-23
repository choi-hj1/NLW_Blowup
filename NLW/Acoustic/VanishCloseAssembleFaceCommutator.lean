module

public import NLW.Acoustic.VanishCloseAssembleFaceAmp
public import NLW.Acoustic.VanishCloseAssembleFacePair

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A test and a multiplication operator

Appendix B.4, (B.19), and Lemmas 8.9 and 8.10. This file proves the weighted estimates for localized
amplitudes on which the commutator of a test at the scale `H` with the multiplication by a
coefficient rests. They carry the weight `1 + (H ⟨ξ⟩)⁻¹` on the input and on the output, and use
only the decay of the Fourier coefficients of the coefficient.

* `assemble_localized`, `assemble_localized_single`: the weighted estimates.

The commutator and product estimates themselves are `exists_assemble_commutator` in
`VanishCloseAssembleFacePotential`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "PS" => ℝ × WeylPhaseAmbient × Space

private theorem bracket_sq (z : Space) : J z ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)

private theorem half_bracket_le (z : Space) (t : ℝ) (ht : |t| ≤ 1) : J (t • z) ≤ J z := by
  have h : ‖t • z‖ ≤ ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ht
  exact Real.sqrt_le_sqrt (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) h 2))

private theorem shift_bracket_le {z w v : Space} (hv : ‖v‖ ≤ ‖w‖) (t : ℝ) (ht : |t| ≤ 1 / 2) :
    J (t • (z + w) - v) ≤ 4 * (J z * J w) := by
  have h₁ : J (t • w - v) ≤ 2 * J w := by
    have hn : ‖t • w - v‖ ≤ 2 * ‖w‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith only [mul_le_mul_of_nonneg_right ht (norm_nonneg w), hv, norm_nonneg w]
    have hw := japaneseBracket_pos w
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hs := bracket_sq w
    have h := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith only [h, hs, norm_nonneg w]
  calc J (t • (z + w) - v) = J (t • z + (t • w - v)) := by congr 1; module
    _ ≤ 2 * J (t • z) * J (t • w - v) := assemble_bracket_add_le _ _
    _ ≤ 2 * J z * (2 * J w) := mul_le_mul (mul_le_mul_of_nonneg_left
        (half_bracket_le z t (ht.trans (by norm_num))) two_pos.le) h₁ (japaneseBracket_pos _).le
          (by have := japaneseBracket_pos z; positivity)
    _ = _ := by ring

/-- The weighted estimate for an amplitude of two shifts which lives at frequencies `H ‖ξ‖ ≥ c`, up to the
second shift, and has decay of order eight and six. -/
theorem assemble_localized {a : Space × Space → Space → ℂ} (hm : Measurable (uncurry a)) {M c H : ℝ}
    (hM : 0 ≤ M) (hc : 0 < c) (hH : 0 < H)
    (hb : ∀ s ξ, ‖a s ξ‖ ≤ M * ((J s.1 ^ (8 : ℕ))⁻¹ * (J s.2 ^ (6 : ℕ))⁻¹))
    (hs : ∀ s ξ, a s ξ ≠ 0 → ∃ v, ‖v‖ ≤ ‖s.2‖ ∧ c ≤ H * ‖ξ + v‖) :
    AssemblePairAmp M a ∧ ∀ {ψ f : Space → ℂ}, Measurable ψ → Measurable f → ∀ {B : ℝ},
      (∀ x, ‖ψ x‖ ≤ B) → (∀ x, ‖f x‖ ≤ B) → (∀ x, ‖ψ x‖ ≤ assembleWeight H x * ‖f x‖) → ∀ {e : ℝ},
      FixedRowsLe f e →
      FixedRowsLe (fun x ↦ (assembleWeight H x : ℂ) * weylPairIntegral volume volume a ψ x)
        (fixedRowsMass * (16 * (1 + 2 / c) ^ 2 * M) * (fixedRowsMass * e)) := by
  have hpow (z : Space) {m n : ℕ} (h : m ≤ n) : (J z ^ n)⁻¹ ≤ (J z ^ m)⁻¹ :=
    inv_anti₀ (pow_pos (japaneseBracket_pos z) m) (pow_le_pow_right₀ (one_le_japaneseBracket z) h)
  have hamp : AssemblePairAmp M a := ⟨hm, fun s ξ ↦ (hb s ξ).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (hpow _ (by norm_num)) (hpow _ (by norm_num)) (fixedRows_inv_nonneg _ 6)
      (fixedRows_inv_nonneg _ 4)) hM)⟩
  refine ⟨hamp, fun hψ hf _ hB hB' hψf _ he ↦ hamp.weighted_le hH (by positivity) (fun s x ↦ ?_) hψ hf hB hB'
    hψf he⟩
  have hz := japaneseBracket_pos s.1
  have hw := japaneseBracket_pos s.2
  by_cases h₀ : a s (x - (1 / 2 : ℝ) • (s.1 + s.2)) = 0
  · rw [h₀, norm_zero, mul_zero, zero_mul]
    positivity
  obtain ⟨v, hv, hξ⟩ := hs _ _ h₀
  let ξ := x - (1 / 2 : ℝ) • (s.1 + s.2) + v
  have h₁ : assembleWeight H x ≤ (1 + 2 / c) * (4 * (J s.1 * J s.2)) := by
    have e : x = ξ + ((1 / 2 : ℝ) • (s.1 + s.2) - v) := by simp only [ξ]; module
    rw [e]
    exact (assembleWeight_le hH hc hξ _).trans (mul_le_mul_of_nonneg_left
      (shift_bracket_le hv _ (by norm_num)) (by positivity))
  have h₂ : assembleWeight H (x - (s.1 + s.2)) ≤ (1 + 2 / c) * (4 * (J s.1 * J s.2)) := by
    have e : x - (s.1 + s.2) = ξ + ((-(1 / 2) : ℝ) • (s.1 + s.2) - v) := by simp only [ξ]; module
    rw [e]
    exact (assembleWeight_le hH hc hξ _).trans (mul_le_mul_of_nonneg_left
      (shift_bracket_le hv _ (by norm_num)) (by positivity))
  have hw₂ : 0 ≤ assembleWeight H (x - (s.1 + s.2)) := zero_le_one.trans (one_le_assembleWeight hH _)
  calc _ ≤ (1 + 2 / c) * (4 * (J s.1 * J s.2)) * (M * ((J s.1 ^ (8 : ℕ))⁻¹ * (J s.2 ^ (6 : ℕ))⁻¹)) *
        ((1 + 2 / c) * (4 * (J s.1 * J s.2))) :=
      mul_le_mul (mul_le_mul h₁ (hb _ _) (norm_nonneg _) (by positivity)) h₂ hw₂ (by positivity)
    _ = 16 * (1 + 2 / c) ^ 2 * M * ((J s.1 ^ 2 * (J s.1 ^ (8 : ℕ))⁻¹) *
        (J s.2 ^ 2 * (J s.2 ^ (6 : ℕ))⁻¹)) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul (fixedRows_weight_le (by norm_num)) (le_of_eq ?_)
        (by positivity) (fixedRows_inv_nonneg _ 4)) (by positivity)
      rw [show J s.2 ^ (6 : ℕ) = J s.2 ^ 2 * J s.2 ^ 4 by ring, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero 2 hw.ne'), one_mul]

/-- The weighted estimate for one operator with an amplitude at frequencies `H ‖ξ‖ ≥ c`. -/
theorem assemble_localized_single {q : Space → Space → ℂ} {C c H : ℝ} (hq : FixedRowsAmp C q) (hc : 0 < c)
    (hH : 0 < H) (hs : ∀ z ξ, q z ξ ≠ 0 → c ≤ H * ‖ξ‖) {ψ f : Space → ℂ} (hψ : Measurable ψ)
    (hψf : ∀ x, ‖ψ x‖ ≤ assembleWeight H x * ‖f x‖) {e : ℝ} (hfe : FixedRowsLe f e) :
    FixedRowsLe (fun x ↦ (assembleWeight H x : ℂ) * weylFourierOp volume q ψ x)
      (fixedRowsMass * ((1 + 2 / c) ^ 2 * C) * e) := by
  have hC := hq.nonneg
  let K (x z : Space) : ℂ := (assembleWeight H x : ℂ) * (q z (x - (1 / 2 : ℝ) • z) * ψ (x - z))
  have hK : Measurable (uncurry K) := (Complex.measurable_ofReal.comp
    ((measurable_assembleWeight H).comp measurable_fst)).mul (hq.measurable_kernel hψ)
  refine (fixedRows_kernel hK hfe (by positivity) fun x z ↦ ?_).2.congr (.of_forall fun x ↦ ?_)
  · simp only [K]
    have hz := japaneseBracket_pos z
    have hw₁ : 0 ≤ assembleWeight H x := zero_le_one.trans (one_le_assembleWeight hH x)
    have hw₂ : 0 ≤ assembleWeight H (x - z) := zero_le_one.trans (one_le_assembleWeight hH _)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw₁]
    by_cases h₀ : q z (x - (1 / 2 : ℝ) • z) = 0
    · rw [h₀, norm_zero, zero_mul, mul_zero]
      positivity
    have hξ := hs _ _ h₀
    have h₁ : assembleWeight H x ≤ (1 + 2 / c) * J z := by
      have e : x = (x - (1 / 2 : ℝ) • z) + (1 / 2 : ℝ) • z := by module
      have h := assembleWeight_le hH hc hξ ((1 / 2 : ℝ) • z)
      rw [← e] at h
      exact h.trans (mul_le_mul_of_nonneg_left (half_bracket_le z _ (by norm_num)) (by positivity))
    have h₂ : assembleWeight H (x - z) ≤ (1 + 2 / c) * J z := by
      have e : x - z = (x - (1 / 2 : ℝ) • z) + (-(1 / 2) : ℝ) • z := by module
      have h := assembleWeight_le hH hc hξ ((-(1 / 2) : ℝ) • z)
      rw [← e] at h
      exact h.trans (mul_le_mul_of_nonneg_left (half_bracket_le z _ (by norm_num)) (by positivity))
    calc _ ≤ (1 + 2 / c) * J z * (C * (J z ^ (8 : ℕ))⁻¹ * ((1 + 2 / c) * J z * ‖f (x - z)‖)) :=
        mul_le_mul h₁ (mul_le_mul (hq.norm_le _ _) ((hψf _).trans (mul_le_mul_of_nonneg_right h₂
          (norm_nonneg _))) (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = (1 + 2 / c) ^ 2 * C * (J z ^ 2 * (J z ^ (8 : ℕ))⁻¹) * ‖f (x - z)‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (fixedRows_weight_le (by norm_num)) (by positivity)) (norm_nonneg _)
  · simp only [K]
    unfold weylFourierOp
    exact integral_const_mul _ _

end NLW
