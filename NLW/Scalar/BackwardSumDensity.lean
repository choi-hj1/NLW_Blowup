module

public import NLW.Scalar.BackwardDensity
public import NLW.Scalar.BackwardSmoothWeight

/-! # Density for the sum of the four backward source weights -/

public section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal

namespace NLW

/-- Multiplying smooth compactly supported sources by the sum of the four backward wave
weights gives a dense class in the time-frequency `L²` space after time `a`. The representatives
are weighted by the original sum almost everywhere for `backwardSourceMeasure a`. -/
theorem dense_sum_weighted_backwardSmoothSources {h δ γ a b : ℝ} {A t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (hb : Real.log h / δ < b) (ha : b < a) :
    Dense {u : Lp ℂ 2 (backwardSourceMeasure a) |
      ∃ f : ℝ × Space → ℂ, (u : ℝ × Space → ℂ) =ᵐ[backwardSourceMeasure a]
        (fun z ↦ (∑ p ∈ backwardWavePairs,
          backwardWaveWeight h δ γ A t p.2 z.1 * japaneseBracket z.2 ^ (p.1 - 1)) • f z) ∧
        HasCompactSupport f ∧ ContDiff ℝ ∞ f} := by
  obtain ⟨W, hW, hWpos, hWeq⟩ :=
    exists_contDiff_pos_extension_sum_backwardWaveWeight (γ := γ) hh hδ ht hA hb
  have hstrip : ∀ᵐ z ∂backwardSourceMeasure a, z ∈ Ioi a ×ˢ (univ : Set Space) :=
    ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)
  refine (dense_weighted_backwardSmoothSources a hW hWpos).mono ?_
  rintro u ⟨f, hf, hfcompact, hfsmooth⟩
  refine ⟨f, hf.trans ?_, hfcompact, hfsmooth⟩
  filter_upwards [hstrip] with z hz
  have hzb : z ∈ Ici b ×ˢ (univ : Set Space) := ⟨ha.le.trans hz.1.le, hz.2⟩
  exact congrArg (fun w : ℝ ↦ w • f z) (hWeq hzb)

end NLW

end
