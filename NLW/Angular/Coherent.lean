module

public import NLW.Angular.Interaction
public import NLW.Angular.Second

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The coherent angular potential and its negative mean contribution -/

public section

open scoped BigOperators ContDiff

namespace NLW

/-- The averaged differential expression for the angular contribution in
equation `(4.4)`. -/
@[expose] noncomputable def angularFunctional (N : ℕ) (Λ : ℝ) (Q : ℝ × ℝ → ℝ) : ℝ :=
  angularMean fun θ =>
    let q := fderiv ℝ Q θ (angularTime N)
    let KQ := (fderiv ℝ Q θ (angularX N Λ), fderiv ℝ Q θ (angularY N Λ))
    let K2Q := angularSecond Q (angularX N Λ) θ + angularSecond Q (angularY N Λ) θ
    (1 / 4) * (planarNormSq KQ + K2Q * (q ^ 2 - (1 / 4) * planarNormSq KQ))

/-- Substituting the potential into the differential expression gives the
quadratic sum and the signed cubic interaction exactly. -/
theorem angularFunctional_angularPotential {N : ℕ} (hN : 1 ≤ N) {Λ : ℝ}
    (hΛ : 0 < Λ) (a : ℝ) :
    angularFunctional N Λ (angularPotential N a) = angularInteraction N Λ a := by
  unfold angularFunctional
  rw [← angularMean_angularIntegrand hN hΛ a]
  congr 1
  funext θ
  dsimp only [angularIntegrand]
  rw [fderiv_angularPotential_time hN, fderiv_angularPotential_planar,
    angularSecond_angularPotential_planar]
  ring

/-- The normalized angular contribution is quadratic minus cubic in the
envelope amplitude, with uniform positive bounds on both coefficients. -/
theorem angularFunctional_angularPotential_normalized {N : ℕ} (hN : 1 ≤ N) {Λ : ℝ}
    (hΛ : 4 ≤ Λ) :
    ∃ c₂ c₃ : ℝ, 1 / 512 ≤ c₂ ∧ c₂ ≤ 10 ∧ 1 / 12288 ≤ c₃ ∧ c₃ ≤ 1 / 2 ∧
      ∀ D η : ℝ, 0 ≤ D → 0 ≤ η →
        angularFunctional N Λ (angularPotential N (D * η / (Λ ^ 2 * (N : ℝ)))) =
          (c₂ * D ^ 2 * η ^ 2 - c₃ * D ^ 3 * η ^ 3) / (Λ ^ 2 * (N : ℝ)) := by
  obtain ⟨c₂, c₃, hc₂lo, hc₂hi, hc₃lo, hc₃hi, heq⟩ := angular_interaction_normalized hN hΛ
  refine ⟨c₂, c₃, hc₂lo, hc₂hi, hc₃lo, hc₃hi, fun D η hD hη => ?_⟩
  rw [angularFunctional_angularPotential hN ((by norm_num : (0 : ℝ) < 4).trans_le hΛ)]
  exact heq D η hD hη

/-- At full envelope, the specified numerical amplitude makes the averaged
differential expression strictly negative. -/
theorem angularFunctional_angularPotential_negative {N : ℕ} (hN : 1 ≤ N) {Λ : ℝ}
    (hΛ : 4 ≤ Λ) :
    angularFunctional N Λ (angularPotential N (245760 / (Λ ^ 2 * (N : ℝ)))) ≤
      -(1 / (Λ ^ 2 * (N : ℝ))) := by
  rw [angularFunctional_angularPotential hN ((by norm_num : (0 : ℝ) < 4).trans_le hΛ)]
  exact angular_interaction_negative hN hΛ

/-- The coherent-triple construction uses `4 * N - 1` pairwise nonparallel
labels. It gives a smooth, zero-mean potential, the prescribed cosine source,
and the normalized mean formula, with small amplitude for each radial mode
and a negative mean at full envelope. -/
theorem angular_coherent_triples {N : ℕ} (hN : 1 ≤ N) {Λ : ℝ} (hΛ : 4 ≤ Λ) :
    let D : ℝ := 245760
    Fintype.card (AngularIndex N) = 4 * N - 1 ∧
    (∀ i j : AngularIndex N, i ≠ j →
      (angularLabel N i).1 * (angularLabel N j).2 -
        (angularLabel N j).1 * (angularLabel N i).2 ≠ 0) ∧
    (∀ i : AngularIndex N, (1 ≤ angularTemporal N i ∧ angularTemporal N i ≤ 8) ∧
      Λ ^ 2 ≤ planarNormSq (angularWaveVector N Λ i) ∧
      planarNormSq (angularWaveVector N Λ i) ≤ 20 * Λ ^ 2) ∧
    ∃ c₂ c₃ : ℝ, 1 / 512 ≤ c₂ ∧ c₂ ≤ 10 ∧ 1 / 12288 ≤ c₃ ∧ c₃ ≤ 1 / 2 ∧
      (∀ η : ℝ, 0 ≤ η → η ≤ 1 →
        let a := D * η / (Λ ^ 2 * (N : ℝ))
        let Q := angularPotential N a
        ContDiff ℝ ∞ Q ∧ angularMean Q = 0 ∧
          (∀ θ, fderiv ℝ Q θ (angularTime N) = ∑ i : AngularIndex N, a * angularCos N i θ) ∧
          angularFunctional N Λ Q =
            (c₂ * D ^ 2 * η ^ 2 - c₃ * D ^ 3 * η ^ 3) / (Λ ^ 2 * (N : ℝ)) ∧
          (∀ i : AngularIndex N, a * angularRadial N Λ i ≤ 5 * D / (N : ℝ))) ∧
      angularFunctional N Λ (angularPotential N (D / (Λ ^ 2 * (N : ℝ)))) ≤
        -(1 / (Λ ^ 2 * (N : ℝ))) := by
  have hΛpos : 0 < Λ := (by norm_num : (0 : ℝ) < 4).trans_le hΛ
  obtain ⟨c₂, c₃, hc₂lo, hc₂hi, hc₃lo, hc₃hi, heq⟩ :=
    angularFunctional_angularPotential_normalized hN hΛ
  have hwave (i : AngularIndex N) :
      planarNormSq (angularWaveVector N Λ i) = Λ ^ 2 * planarNormSq (angularVector N i) := by
    simp only [angularWaveVector, planarNormSq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  refine ⟨card_angular_index hN, fun _ _ hij => angular_label_det_ne_zero hN hij,
    ?_, c₂, c₃, hc₂lo, hc₂hi, hc₃lo, hc₃hi, ?_,
    angularFunctional_angularPotential_negative hN hΛ⟩
  · intro i
    obtain ⟨hlo, hhi⟩ := (angular_vector_bounds hN i).2
    refine ⟨angular_temporal_bounds hN i, ?_, ?_⟩
    · simpa only [hwave, mul_one] using mul_le_mul_of_nonneg_left hlo (sq_nonneg Λ)
    · rw [hwave, mul_comm 20]
      exact mul_le_mul_of_nonneg_left hhi (sq_nonneg Λ)
  · intro η hη hη₁ a Q
    refine ⟨contDiff_angularPotential N a, angularMean_angularPotential hN a, ?_,
      heq 245760 η (by norm_num) hη, fun i => angular_amplitude_mul_radial_le hN hΛpos
        (show 0 ≤ (245760 : ℝ) by norm_num) hη hη₁ i⟩
    exact fun θ => fderiv_angularPotential_time hN a θ

end NLW
