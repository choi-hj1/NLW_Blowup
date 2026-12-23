module

public import NLW.Acoustic.VanishCloseAssembleFaceMetricPair

import NLW.Acoustic.VanishCloseFixedRowsPairing
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Tests which vanish at scale zero

Lemma 8.10. The operator of a test which vanishes at scale zero, for the phases of the torus, has
size `H`.

* `exists_assembleAmp_vanish`: the amplitude of such a test.
* `exists_measureTransport_vanish`: the pairings with such a test.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "PS" => ℝ × WeylPhaseAmbient × Space

variable {G : PS × Space → ℝ}

/-- The amplitude of a smooth compactly supported function which vanishes at scale zero over the torus. -/
theorem exists_assembleAmp_vanish (hG : AssembleSmooth G)
    (h₀ : ∀ p ∈ weylPhaseTorus, ∀ ζ y : Space, G ((0, p, ζ), y) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H, 0 ≤ H → ∀ θ ∈ weylPhaseTorus, FixedRowsAmp (C * H) (assembleAmp G H θ) := by
  have hd : AssembleSmooth fun x : PS × Space ↦ fderiv ℝ G x (((1 : ℝ), (0 : WeylPhaseAmbient), (0 : Space)), 0) :=
    hG.deriv contDiff_const
  obtain ⟨C, hC, h⟩ := exists_assembleFourier_le hd
  refine ⟨C, hC, fun H hH θ hθ ↦ ⟨(continuous_assembleAmp hG H θ).measurable, fun z ξ ↦ ?_⟩⟩
  let ζ := H • ξ
  have hder (s : ℝ) : HasDerivAt (fun s : ℝ ↦ assembleFourier G (s, θ, ζ) z)
      (assembleFourier (fun x ↦ fderiv ℝ G x (((1 : ℝ), (0 : WeylPhaseAmbient), (0 : Space)), 0)) (s, θ, ζ) z) s :=
    have hγ : HasDerivAt (fun s : ℝ ↦ ((s, θ, ζ) : PS)) ((1 : ℝ), (0 : WeylPhaseAmbient), (0 : Space)) s :=
      HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s (θ, ζ))
    hasDerivAt_assembleFourier hG hγ z
  have hz : assembleFourier G (0, θ, ζ) z = 0 := by
    unfold assembleFourier
    simp only [h₀ θ hθ, Complex.ofReal_zero]
    rw [Real.fourier_eq]
    simp
  have h₁ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (x := (0 : ℝ)) (y := H)
    (fun s _ ↦ (hder s).hasDerivWithinAt) (fun s _ ↦ h (s, θ, ζ) z) convex_univ (mem_univ _) (mem_univ _)
  rw [hz, sub_zero, sub_zero, Real.norm_of_nonneg hH] at h₁
  change ‖assembleFourier G (H, θ, ζ) z‖ ≤ _
  exact h₁.trans_eq (by ring)

/-- The pairing of two square integrable fields with a test which vanishes at scale zero has size `H`. -/
theorem exists_measureTransport_vanish (hG : AssembleSmooth G)
    (h₀ : ∀ p ∈ weylPhaseTorus, ∀ ζ y : Space, G ((0, p, ζ), y) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H, 0 ≤ H → ∀ θ ∈ weylPhaseTorus, ∀ {f g : Space → ℂ} {a b : ℝ}, Measurable f →
      FixedRowsLe f a → FixedRowsLe g b →
        ‖∫ x, assembleOp G H θ f x * conj (g x)‖ ≤ C * H * a * b := by
  obtain ⟨C, hC, h⟩ := exists_assembleAmp_vanish hG h₀
  refine ⟨fixedRowsMass * C, mul_nonneg fixedRowsMass_nonneg hC, fun H hH θ hθ {f g a b} hfm hf hg ↦ ?_⟩
  exact (fixedRows_norm_integral_mul_conj_le ((h H hH θ hθ).op_le hfm hf).2 hg).trans_eq (by ring)

end NLW
