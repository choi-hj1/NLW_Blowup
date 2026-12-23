module

public import NLW.Acoustic.VanishCloseBasicNullPairing

import all NLW.Scalar.LogBandFixedExtraction
import all NLW.Scalar.WeylJointExtraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Amplitudes of tests near the face at infinite magnitude

(8.8): the magnitude slot is `k / (1 + k)` with `k = H √(1 + ⟨ξ, B ξ⟩)`. A test which is supported
near the slot `1` has an amplitude which vanishes at bounded values of `H ⟨ξ⟩`. The amplitude is
additive in the test.

* `basicNull_amplitude_add`: additivity.
* `basicNull_amplitude_eq_zero`: vanishing at bounded `H ⟨ξ⟩`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace Topology

namespace NLW

variable {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ} {κ : ℝ}

/-- The amplitude is additive in the test. -/
theorem basicNull_amplitude_add (hκ : 0 < κ) (hB : ContDiff ℝ ∞ B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x)) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) {q r : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    {p : ℝ → WeylPhaseAmbient} {H N : ℝ → ℝ} (hp : ∀ t, p t ∈ weylPhaseTorus) (hH : ∀ t, 0 ≤ H t)
    (hN : ∀ t, 0 < N t) (w : ℝ × Space × Space) :
    evaluatedWeylJointAmplitude B χ ρ (fun x ↦ q x + r x) p H N w =
      evaluatedWeylJointAmplitude B χ ρ q p H N w + evaluatedWeylJointAmplitude B χ ρ r p H N w := by
  let χc (y : Space) : ℂ := χ y
  have hχc' : ContDiff ℝ ∞ χc := Complex.ofRealCLM.contDiff.comp hχ
  have hsupp : HasCompactSupport χc := hχc.mono fun x hx hz ↦ hx (by
    change ((χ x : ℝ) : ℂ) = 0
    rw [show χ x = 0 from hz, Complex.ofReal_zero])
  let f (s : WeylTestAmbient → ℝ) : Space → ℂ := compactWeylTestWithDirection B χc (fun ξ ↦ (ρ ξ : ℂ) ^ 2)
    (fun x ↦ (s x : ℂ)) (p w.1) (H w.1) (N w.1) w.2.2
  have hi {s : WeylTestAmbient → ℝ} (hs : ContDiff ℝ ∞ s) : Integrable (f s) := by
    refine (contDiff_evaluated_spatial_slice hB hχc' (Complex.ofRealCLM.contDiff.comp hs) (hH w.1) (hN w.1) w.2.2
      fun y ↦ (mul_nonneg hκ.le (sq_nonneg _)).trans (hEll _ (hp w.1) y w.2.2)).continuous.integrable_of_hasCompactSupport ?_
    exact hsupp.isCompact.of_isClosed_subset isClosed_closure (tsupport_compactWeylTestWithDirection_subset B χc _ _ _ _ _ _)
  have hf : f (fun x ↦ q x + r x) = fun y ↦ f q y + f r y := by
    funext y
    simp only [f, compactWeylTestWithDirection, compactWeylTest, Complex.ofReal_add]
    ring
  change 𝓕 (f fun x ↦ q x + r x) w.2.1 = 𝓕 (f q) w.2.1 + 𝓕 (f r) w.2.1
  rw [hf]
  simp only [Real.fourier_eq, smul_add]
  exact integral_add ((Real.fourierIntegral_convergent_iff w.2.1).2 (hi hq))
    ((Real.fourierIntegral_convergent_iff w.2.1).2 (hi hr))

/-- The amplitude of a test which vanishes at slots at most `k / (1 + k)` vanishes where the magnitude is at most
`k`. -/
theorem basicNull_amplitude_eq_zero {M : ℝ}
    (hM : ∀ p ∈ weylPhaseTorus, ∀ y, χ y ≠ 0 → ‖B (p, y)‖ ≤ M) (hM₁ : 1 ≤ M) {k : ℝ}
    {q : WeylTestAmbient → ℝ} (hq : ∀ x, x.2.2.2.1 ≤ k / (1 + k) → q x = 0)
    {p : ℝ → WeylPhaseAmbient} {H N : ℝ → ℝ} (hp : ∀ t, p t ∈ weylPhaseTorus) (hH : ∀ t, 0 ≤ H t)
    {t : ℝ} {z ξ : Space} (hξ : √M * (H t * japaneseBracket ξ) ≤ k) :
    evaluatedWeylJointAmplitude B χ ρ q p H N (t, z, ξ) = 0 := by
  have hf : compactWeylTestWithDirection B (fun y ↦ (χ y : ℂ)) (fun ξ ↦ (ρ ξ : ℂ) ^ 2) (fun r ↦ (q r : ℂ))
      (p t) (H t) (N t) ξ = fun _ ↦ 0 := by
    funext y
    simp only [compactWeylTestWithDirection, compactWeylTest]
    by_cases hy : χ y = 0
    · rw [hy, Complex.ofReal_zero, zero_mul, mul_zero]
    let l := H t * √(1 + ⟪ξ, B (p t, y) ξ⟫_ℝ)
    have hl₀ : 0 ≤ l := mul_nonneg (hH t) (Real.sqrt_nonneg _)
    have hl : l ≤ k := by
      refine le_trans ?_ hξ
      have h₁ : ⟪ξ, B (p t, y) ξ⟫_ℝ ≤ M * ‖ξ‖ ^ 2 := by
        refine (real_inner_le_norm _ _).trans ?_
        calc _ ≤ ‖ξ‖ * (M * ‖ξ‖) := mul_le_mul_of_nonneg_left (((B (p t, y)).le_opNorm ξ).trans
              (mul_le_mul_of_nonneg_right (hM _ (hp t) y hy) (norm_nonneg _))) (norm_nonneg _)
          _ = _ := by ring
      have h₂ : √(1 + ⟪ξ, B (p t, y) ξ⟫_ℝ) ≤ √M * japaneseBracket ξ := by
        rw [japaneseBracket, ← Real.sqrt_mul (zero_le_one.trans hM₁)]
        exact Real.sqrt_le_sqrt (by linarith only [h₁, hM₁])
      calc l ≤ H t * (√M * japaneseBracket ξ) := mul_le_mul_of_nonneg_left h₂ (hH t)
        _ = _ := by ring
    have hs : l / (1 + l) ≤ k / (1 + k) := by
      rw [div_le_div_iff₀ (by linarith only [hl₀]) (by linarith only [hl₀, hl])]
      linarith only [hl]
    have hz : q (p t, y, ‖ξ‖⁻¹ • ξ, twoScaleCoordinates l (N t)) = 0 := hq _ hs
    rw [show q (p t, y, ‖ξ‖⁻¹ • ξ, twoScaleCoordinates (H t * √(1 + ⟪ξ, B (p t, y) ξ⟫_ℝ)) (N t)) = 0 from hz,
      Complex.ofReal_zero, mul_zero, mul_zero]
  change 𝓕 (compactWeylTestWithDirection B (fun y ↦ (χ y : ℂ)) (fun ξ ↦ (ρ ξ : ℂ) ^ 2) (fun r ↦ (q r : ℂ))
    (p t) (H t) (N t) ξ) z = 0
  rw [hf, Real.fourier_eq]
  simp

end NLW
