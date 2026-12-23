module

public import NLW.Scalar.LevelGapDriftSlowBound
import NLW.Scalar.JoinTaylor

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "Sc" => 𝓢(Space, ℂ)

theorem exists_levelGapDriftDensity_slices
    {B : Fin 3 → ST → ℝ} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hc : ∀ i t, HasCompactSupport (fun y ↦ B i (t, y))) :
    ∃ bs : ℝ → Fin 3 → Sc,
      (∀ t i y, bs t i y = (B i (t, y) : ℂ)) ∧
      ∀ t, Integrable (fun z ↦ levelGapDriftDensity B t z * (1 + ‖z‖) ^ 2) := by
  let bs : ℝ → Fin 3 → Sc := fun t i ↦
    ((hc i t).comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp ((hB i).comp (contDiff_const.prodMk contDiff_id)))
  have hb (t : ℝ) (i : Fin 3) (y : Space) : bs t i y = (B i (t, y) : ℂ) := rfl
  refine ⟨bs, hb, ?_⟩
  intro t
  rw [levelGapDriftDensity_eq_projectedTransportDensity (bs t) (hb t)]
  have hi (v : Sc) (m : ℕ) :
      Integrable (fun z : Space ↦ ‖(𝓕 v : Sc) z‖ * (1 + ‖z‖) ^ m) := by
    have h₁ : Integrable (fun z : Space ↦ ‖(𝓕 v : Sc) z‖ * japaneseBracket z ^ m) := by
      apply integrable_norm_mul_japaneseBracket_pow (𝓕 v : Sc).integrable
      simpa only [mul_comm] using SchwartzMap.integrable_pow_mul volume (𝓕 v : Sc) m
    refine (h₁.const_mul ((2 : ℝ) ^ m)).mono_nonneg
      (((𝓕 v : Sc).continuous.measurable.norm).mul
        ((measurable_const.add continuous_norm.measurable).pow_const m)).aestronglyMeasurable
      (.of_forall fun z ↦ by positivity) (.of_forall fun z ↦ ?_)
    have hz : 1 + ‖z‖ ≤ 2 * japaneseBracket z := by
      have h := norm_le_japaneseBracket z
      have h' := one_le_japaneseBracket z
      linarith only [h, h']
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz m)
      (norm_nonneg _)).trans_eq (by rw [mul_pow]; ring)
  convert (integrable_finsetSum Finset.univ (fun i _ ↦ hi (bs t i) 2)).const_mul
    (2 * Real.pi) using 1
  funext z
  simp only [projectedTransportDensity, mul_assoc, Finset.sum_mul]

end NLW
