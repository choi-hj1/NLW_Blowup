module

public import NLW.Scalar.LevelGapSeparatedProductTails
import all NLW.Scalar.LevelGapDisplacementEstimate

public section

open Set MeasureTheory FourierTransform
open scoped BigOperators ContDiff FourierTransform Matrix SchwartzMap

namespace NLW

theorem exists_annular_hill_envelope {H : ℝ} (hH : 0 ≤ H) (V : ℝ)
    (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → 𝓢(Space, ℂ)) :
    let K := annularHillMatrixKernel H V g₀ g₁
    ∃ E : Space → ℝ, Measurable E ∧ (∀ z, 0 ≤ E z) ∧
      (∀ m : ℕ, Integrable (fun z ↦ E z * (1 + ‖z‖) ^ m) K.measure) ∧
      ∀ i j z ξ, ‖K.amplitude z ξ i j‖ ≤ E z * (1 + H * ‖ξ‖) ^ 2 := by
  let E : Space → ℝ := fun z ↦
    if z = 0 then 1 + |V| + (2 * Real.pi) ^ 2 * ∑ k, ∑ l, ‖g₀ k l‖
    else (2 * Real.pi) ^ 2 * ∑ k, ∑ l, ‖𝓕 (g₁ k l) z‖
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · have hsum (s : Finset (Fin 3)) (u : Fin 3 → Space → ℝ)
        (hu : ∀ k, Measurable (u k)) :
        Measurable (fun z ↦ ∑ k ∈ s, u k z) := by
      induction s using Finset.induction_on with
      | empty =>
        simpa only [Finset.sum_empty] using
          (measurable_const : Measurable (fun _ : Space ↦ (0 : ℝ)))
      | @insert k s hk ih =>
        simp only [Finset.sum_insert hk]; exact (hu k).add ih
    have hfourier : Measurable (fun z : Space ↦ ∑ k, ∑ l, ‖𝓕 (g₁ k l) z‖) :=
      hsum Finset.univ (fun k z ↦ ∑ l, ‖𝓕 (g₁ k l) z‖) fun k ↦
        hsum Finset.univ (fun l z ↦ ‖𝓕 (g₁ k l) z‖) fun l ↦
          (𝓕 (g₁ k l)).continuous.measurable.norm
    exact Measurable.ite (measurableSet_singleton (0 : Space))
      measurable_const (measurable_const.mul hfourier)
  · intro z
    dsimp only [E]
    split <;> positivity
  · intro m
    let f (k l : Fin 3) (z : Space) : ℝ :=
      ‖if z = 0 then (0 : ℂ) else 𝓕 (g₁ k l) z‖ * (1 + ‖z‖) ^ m
    have hf (k l : Fin 3) : Integrable (f k l) (volume : Measure Space) :=
      (integrable_add_measure.mp
        (integrable_displacement_coefficient_moment (g₁ k l) 0 m)).1
    have hsum : Integrable
        (fun z : Space ↦ (2 * Real.pi) ^ 2 * ∑ k, ∑ l, f k l z)
        (volume : Measure Space) :=
      (integrable_finsetSum _ fun k _ ↦
        integrable_finsetSum _ fun l _ ↦ hf k l).const_mul _
    have hz : ∀ᵐ z ∂(volume : Measure Space), z ≠ 0 := by
      apply ae_iff.mpr
      have he : {z : Space | ¬ z ≠ 0} = {0} := by
        ext z
        simp
      rw [he]
      exact measure_singleton _
    have hvol : Integrable (fun z ↦ E z * (1 + ‖z‖) ^ m)
        (volume : Measure Space) := by
      refine hsum.congr (hz.mono fun z hne ↦ ?_)
      simp only [E, f, ite_eq_right hne, mul_assoc, Finset.sum_mul]
    change Integrable (fun z ↦ E z * (1 + ‖z‖) ^ m)
      ((volume : Measure Space) + Measure.dirac 0)
    exact hvol.add_measure (integrable_dirac eNorm_lt_top)
  · intro i j z ξ
    exact norm_annular_hill_matrix_kernel_le H V hH g₀ g₁ z ξ i j

end NLW
