module

public import NLW.Scalar.FrozenCurrent
public import NLW.Scalar.CompactCurrentControl

/-! # Mass and bounded current of a frozen oscillator covariance

The slow position and trace measures come from the positive matrix tests.
The cutoff estimate gives a single density for the signed current on the
entire closed frequency band beginning at one eighth.
-/

public section

namespace NLW

open Function MeasureTheory Set
open scoped ENNReal Matrix Matrix.Norms.Elementwise

/-- A universal constant bounds the current density of a frozen normalized odd oscillator.
The slow position, trace, and two positive current measures are constructed from the
covariance functional. The frequency symbol pairs with the position measure, and
the same density represents all integrable current tests on the closed band
`1 / 8 ≤ k`, including the endpoint. -/
theorem exists_frozen_current_measures :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X S : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
        [TopologicalSpace S] [CompactSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
        (Λ : C(X, Matrix (Fin 2) (Fin 2) ℂ) →L[ℝ] ℝ)
        (slow : C(X, S)) (θ : C(X, Icc (0 : ℝ) (2 * Real.pi))) (k : C(S, ℝ))
        (hk : ∀ s, 0 < k s) {p : ℕ} {P P' : ℝ → ℝ}
        (hP : ∀ t, HasDerivAt P (P' t) t),
        Odd p → 3 ≤ p → (∀ t, HasDerivAt P' (-(P t ^ p)) t) →
        0 < P 0 → P' 0 = 0 → IsLeast {r : ℝ | 0 < r ∧ Periodic P r} (2 * Real.pi) →
        (∀ A, Λ (star A) = Λ A) →
        (∀ (w : C(X, ℝ)), (∀ x, 0 ≤ w x) → ∀ z : Fin 2 → ℂ,
          0 ≤ Λ (weightedConst w (Matrix.vecMulVec z (star z)))) →
        let V := oscillatorHillPotential p P (continuous_iff_continuousAt.mpr
          (fun t => (hP t).continuousAt))
        IsContinuousFrozenCovariance Λ.toLinearMap slow θ k V hk →
        let B : Set S := {s | 1 / 8 ≤ k s}
        ∃ (μ τ νpos νneg : Measure S) (v : S → ℝ),
          (IsFiniteMeasure μ ∧ μ.Regular) ∧ (IsFiniteMeasure τ ∧ τ.Regular) ∧
          (IsFiniteMeasure νpos ∧ νpos.Regular) ∧ (IsFiniteMeasure νneg ∧ νneg.Regular) ∧
          (∀ f : C(S, ℝ), (∫ s, f s ∂μ) =
            Λ (slowCovarianceTest slow (Matrix.diagonal ![(1 : ℂ), 0]) f)) ∧
          (∀ f : C(S, ℝ), (∫ s, f s ∂τ) = Λ (slowCovarianceTest slow 1 f)) ∧
          (∀ f : C(S, ℝ), (∫ s, f s ∂νpos) - (∫ s, f s ∂νneg) =
            Λ (slowCovarianceTest slow hillCurrentMatrix f)) ∧
          νpos + νneg = (1 / 2 : ℝ≥0∞) • τ ∧
          μ.real univ = Λ (ContinuousMap.const X (Matrix.diagonal ![(1 : ℂ), 0])) ∧
          τ.real univ = Λ (ContinuousMap.const X 1) ∧
          (∀ f : C(S, ℝ), Λ (f.comp slow • continuousHillCurrentFrequencySymbol (k.comp slow)
            (V.comp (covarianceAngle θ)) (fun x => (hk (slow x)).ne')) = ∫ s, f s ∂μ) ∧
          (∀ E : Set S, MeasurableSet E → E ⊆ B →
            |νpos.real E - νneg.real E| ≤ C * μ.real E) ∧
          Measurable v ∧ (∀ s, |v s| ≤ C) ∧
          (∀ f : S → ℝ, Integrable f (μ.restrict B) →
            Integrable f (νpos.restrict B) → Integrable f (νneg.restrict B) →
            (∫ s in B, f s ∂νpos) - (∫ s in B, f s ∂νneg) = ∫ s in B, v s * f s ∂μ) ∧
          (∀ (f : S → ℝ) (M : ℝ), Measurable f → (∀ s ∈ B, |f s| ≤ M) →
            (∫ s in B, f s ∂νpos) - (∫ s in B, f s ∂νneg) = ∫ s in B, v s * f s ∂μ) ∧
          ∀ f : C(S, ℝ), (∀ s ∉ B, f s = 0) →
            Λ (slowCovarianceTest slow hillCurrentMatrix f) = ∫ s in B, v s * f s ∂μ := by
  obtain ⟨C, hC, hbound⟩ := exists_frozen_current_bound
  refine ⟨C, hC, ?_⟩
  intro X S _ _ _ _ _ _ _ _ Λ slow θ k hk p P P' hP hp hp₃ hP' hP₀ hP'₀ hperiod
    hstar hpositive V hweak B
  obtain ⟨μ, τ, νpos, νneg, ⟨hμ, hrμ⟩, ⟨hτ, hrτ⟩, ⟨hpos, hrpos⟩, ⟨hneg, hrneg⟩,
    hposition, htrace, hcurrent, hsum, htotal⟩ :=
    exists_slow_covariance_measures Λ (nonneg_apply_of_nonneg_weighted_outer_products Λ hpositive)
      slow
  have htest (f : C(S, ℝ)) (hf : ∀ s, 0 ≤ f s) (hfzero : ∀ s, k s < 1 / 16 → f s = 0) :
      |(∫ s, f s ∂νpos) - (∫ s, f s ∂νneg)| ≤ C * ∫ s, f s ∂μ := by
    rw [hcurrent f, hposition f]
    exact hbound Λ slow θ k hk hP hp hp₃ hP' hP₀ hP'₀ hperiod hstar hpositive hweak f hf
      (fun x hx => le_of_not_gt (fun h => hx (hfzero (slow x) h)))
  obtain ⟨v, hv, hvbound, hvrep⟩ :=
    exists_bounded_current_density_on_current_band μ νpos νneg k hC.le htest
  have hB : MeasurableSet B := (isClosed_le continuous_const k.continuous).measurableSet
  refine ⟨μ, τ, νpos, νneg, v, ⟨hμ, hrμ⟩, ⟨hτ, hrτ⟩, ⟨hpos, hrpos⟩, ⟨hneg, hrneg⟩,
    hposition, htrace, hcurrent, hsum, ?_, htotal, ?_,
    abs_measureReal_sub_le_on_current_band μ νpos νneg k htest, hv, hvbound, hvrep, ?_, ?_⟩
  · simpa [slowCovarianceTest, integral_const, smul_eq_mul] using hposition 1
  · intro f
    exact (hweak.frequency_virial f).trans (hposition f).symm
  · intro f M hf hfbound
    have hfi (ξ : Measure S) [IsFiniteMeasure ξ] : Integrable f (ξ.restrict B) := by
      refine Measure.integrableOn_of_bounded (M := M) (measure_ne_top ξ B)
        hf.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hB (μ := ξ)] with s hs
      exact (Real.norm_eq_abs (f s)).trans_le (hfbound s hs)
    exact hvrep f (hfi μ) (hfi νpos) (hfi νneg)
  · intro f hf
    have hind : B.indicator f = (f : S → ℝ) := by
      funext s
      by_cases hs : s ∈ B
      · exact indicator_of_mem hs _
      · rw [indicator_of_notMem hs, hf s hs]
    have hrestrict (ξ : Measure S) : (∫ s in B, f s ∂ξ) = ∫ s, f s ∂ξ := by
      rw [← integral_indicator hB, hind]
    have hfi (ξ : Measure S) [IsFiniteMeasure ξ] : Integrable f (ξ.restrict B) :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
    rw [← hcurrent f, ← hrestrict νpos, ← hrestrict νneg]
    exact hvrep f (hfi μ) (hfi νpos) (hfi νneg)

end NLW
