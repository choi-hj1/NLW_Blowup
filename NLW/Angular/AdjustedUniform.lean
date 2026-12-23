module

public import NLW.Angular.AdjustedTime
public import NLW.Angular.HeatTheorem

import NLW.Angular.MixedLaplacian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform short-interval time bounds from source word estimates -/

public section

open Function Set
open scoped ContDiff

namespace NLW

/-- Decay of all angular words gives the qualitative source decay for the
normalized Laplacian of any one word. -/
theorem exists_heatSourceDecay_normalizedLaplace_word
    {J a b : ℝ} {f : ℝ → Space → ℝ}
    (hf : ∀ t, ContDiff ℝ ∞ (f t)) (hJ : 0 < J)
    (hdec : ∀ w, ∃ A, 0 ≤ A ∧ HasHeatSourceDecay A a b
      (fun t => scaledAngularWord J w (f t))) (w : List (Fin 3 × Fin 3)) :
    ∃ A : ℝ, 0 ≤ A ∧ HasHeatSourceDecay A a b (fun t z =>
      (1 / (2 * J)) ^ 2 * sphericalLaplaceAt (scaledAngularWord J w (f t)) z) := by
  have hword (v : List (Fin 3 × Fin 3)) :
      ∃ A : ℝ, 0 ≤ A ∧ ∀ t ≥ a, ∀ y : UnitSphere,
        |scaledAngularWord J v (f t) (y : Space)| ≤ A * ((1 + t / b) ^ 2)⁻¹ := by
    obtain ⟨A, hA, h⟩ := hdec v
    exact ⟨A, hA, fun t ht y => (h t ht y).1⟩
  obtain ⟨B, hB, h₁⟩ := exists_bound_iterate_sphericalLaplaceAt_scaledAngularWord hf hJ hword 1 w
  obtain ⟨D, _, h₇⟩ := exists_bound_iterate_sphericalLaplaceAt_scaledAngularWord hf hJ hword 7 w
  have hLap : HasHeatSourceDecay (max B D) a b
      (fun t => sphericalLaplaceAt (scaledAngularWord J w (f t))) := by
    intro t ht y
    refine ⟨?_, ?_⟩
    · have h := (h₁ t ht y).trans
        (mul_le_mul_of_nonneg_right (le_max_left B D) (by positivity : 0 ≤ ((1 + t / b) ^ 2)⁻¹))
      simpa only [iterate_one] using h
    · have h := (h₇ t ht y).trans
        (mul_le_mul_of_nonneg_right (le_max_right B D) (by positivity : 0 ≤ ((1 + t / b) ^ 2)⁻¹))
      rw [show (7 : ℕ) = 6 + 1 by decide, iterate_succ_apply] at h
      exact h
  refine ⟨|(1 / (2 * J)) ^ 2| * max B D, mul_nonneg (abs_nonneg _) (hB.trans (le_max_left _ _)), ?_⟩
  exact hLap.const_mul (fun t => contDiff_sphericalLaplaceAt (contDiff_scaledAngularWord J w (hf t)))
    ((1 / (2 * J)) ^ 2)

/-- The time derivative of an adjusted word on the short interval is
uniformly controlled by the target word and the source words through two
additional rotations. The constant does not depend on the word or the scales. -/
theorem exists_abs_time_deriv_angularHeatAdjusted_word_le_of_scaledSphereSourceDecay_on_Icc :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {J D₁ a M : ℝ} {f : ℝ → Space → ℝ} {F Uₐ : Space → ℝ},
        ContDiff ℝ ∞ (uncurry f) → ContDiff ℝ ∞ F → ContDiff ℝ ∞ Uₐ →
        0 < J → 0 ≤ a → a ≤ 1 → 1 ≤ D₁ ^ 2 → 0 ≤ M →
        HasScaledSphereSourceDecay J a 1 f →
        (∀ z : UnitSphere, Uₐ (z : Space) =
          angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a z) →
        ∀ w : List (Fin 3 × Fin 3),
          (∀ z : UnitSphere, |scaledAngularWord J w F (z : Space)| ≤ M) →
          (∀ v : List (Fin 3 × Fin 3), v.length ≤ w.length + 2 → ∀ t ≥ a, ∀ z : UnitSphere,
            |scaledAngularWord J v (f t) (z : Space)| ≤ M * ((1 + t) ^ 2)⁻¹) →
          ∀ y : UnitSphere, ∃ d : ℝ → ℝ,
            (∀ x ∈ Icc a 1, HasDerivWithinAt
              (fun t => scaledSphereWord J w (angularHeatAdjusted J D₁ a f F Uₐ t) y)
              (d x) (Icc a 1) x) ∧
            ∀ x ∈ Icc a 1, |d x| ≤ C * M := by
  obtain ⟨C₁, hC₁, hU⟩ := exists_abs_scaledSphereWord_heat_solution_le 0
  obtain ⟨C₂, hC₂, htime⟩ := exists_abs_time_deriv_angularHeatAdjusted_word_le_on_Icc
  let B := 2 + (9 / 2) * C₁
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨C₂ * B, mul_nonneg hC₂ hB, ?_⟩
  intro J D₁ a M f F Uₐ hf hF hUₐ hJ ha ha₁ hb hM hdec hext w hFword hwords y
  have hslice (t : ℝ) : ContDiff ℝ ∞ (f t) := hf.comp (contDiff_const.prodMk contDiff_id)
  have hsource := hdec.exists_heatSourceDecay hf hJ ha zero_lt_one hb
  have hqual := exists_heatSourceDecay_normalizedLaplace_word hslice hJ hsource w
  have hsize (t : ℝ) (ht : a ≤ t) (z : UnitSphere) :
      |scaledAngularWord J w (f t) (z : Space)| ≤ (B * M) * ((1 + t) ^ 2)⁻¹ := by
    have hBM : M ≤ B * M := le_mul_of_one_le_left hM (by dsimp only [B]; linarith)
    exact (hwords w (Nat.le_add_right _ _) t ht z).trans
      (mul_le_mul_of_nonneg_right hBM (by positivity))
  have hsizeLap (t : ℝ) (ht : a ≤ t) (z : UnitSphere) :
      |(1 / (2 * J)) ^ 2 * sphericalLaplaceAt (scaledAngularWord J w (f t)) (z : Space)| ≤
        (B * M) * ((1 + t) ^ 2)⁻¹ := by
    have hcoef : (1 / (2 * J)) ^ 2 = (1 / 4) * (J ^ 2)⁻¹ := by ring
    rw [hcoef, mul_assoc, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    calc
      _ ≤ (1 / 4) * ((9 / 2) * (M * ((1 + t) ^ 2)⁻¹)) :=
        mul_le_mul_of_nonneg_left
          (abs_inv_sq_mul_sphericalLaplaceAt_scaledAngularWord_le hJ (hslice t) w z
            (fun ij => hwords (ij :: ij :: w) (by simp only [List.length_cons]; omega) t ht z)) (by norm_num)
      _ = (9 / 8) * M * ((1 + t) ^ 2)⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith) hM) (by positivity)
  have hUword (ij : Fin 3 × Fin 3) (z : UnitSphere) :
      |scaledAngularWord J (w ++ [ij, ij]) Uₐ (z : Space)| ≤ C₁ * M := by
    let v := w ++ [ij, ij]
    have hsourceWord (t : ℝ) (ht : a ≤ t) (p : UnitSphere) :
        |scaledSphereWord J v (fun z => f t (z : Space)) p| ≤ M * ((1 + t / 1) ^ (0 + 2))⁻¹ := by
      rw [scaledSphereWord_restrict J v (hslice t), div_one, Nat.zero_add]
      exact hwords v (by simp [v]) t ht p
    have h := hU hf hJ ha hb zero_lt_one hb hdec le_rfl v hsourceWord z
    rw [← funext hext, scaledSphereWord_restrict J v hUₐ] at h
    simpa only [pow_zero, inv_one, mul_one] using h
  have hsizeG (z : UnitSphere) :
      |scaledAngularWord J w (fun p => F p - (J ^ 2)⁻¹ * sphericalLaplaceAt Uₐ p) (z : Space)| ≤ B * M :=
    (abs_scaledAngularWord_sub_inv_sq_mul_sphericalLaplaceAt_le hJ hF hUₐ w z
      (fun ij => hUword ij z)).trans
      ((add_le_add (hFword z) le_rfl).trans (by dsimp only [B]; nlinarith only [hM]))
  obtain ⟨d, hd, hbound⟩ := htime hf hF hUₐ hJ ha ha₁ hb (mul_nonneg hB hM) hsource w
    hqual hsize hsizeLap hsizeG y
  refine ⟨d, hd, fun x hx => ?_⟩
  simpa only [mul_assoc] using hbound x hx

end NLW
