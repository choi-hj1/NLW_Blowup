module

public import NLW.Angular.AdjustedUniform

import NLW.Angular.MixedLaplacian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Forward decay of the corrected spherical heat solution -/

public section

open Function Set
open scoped ContDiff

namespace NLW

/-- A word of the corrected heat solution and its first time derivative
decay at the cutoff time scale. The value has a factor `D₁²`, while the
time derivative carries no scale factor and includes the right derivative. -/
theorem exists_angularHeatAdjusted_word_decay (j : ℕ) :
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
            |scaledAngularWord J v (f t) (z : Space)| ≤ M * ((1 + t) ^ (j + 2))⁻¹) →
          ∀ x ≥ a, ∀ y : UnitSphere,
            |scaledSphereWord J w (angularHeatAdjusted J D₁ a f F Uₐ x) y| ≤
              C * (D₁ ^ 2) * M * ((1 + x / (D₁ ^ 2)) ^ j)⁻¹ ∧
            ∃ d : ℝ,
              HasDerivWithinAt (fun t => scaledSphereWord J w (angularHeatAdjusted J D₁ a f F Uₐ t) y)
                d (Ici a) x ∧ |d| ≤ C * M * ((1 + x / (D₁ ^ 2)) ^ j)⁻¹ := by
  obtain ⟨C₀, hC₀, hinitial⟩ := exists_abs_scaledSphereWord_heat_solution_le 0
  obtain ⟨C₁, hC₁, hInverse⟩ := exists_abs_scaledSphereWord_angularHeatInverse_le_of_unit_time_decay j
  obtain ⟨C₂, hC₂, hTrace⟩ := exists_abs_scaledSphereWord_angularHeatTraceAdjustment_le j
  obtain ⟨C₃, hC₃, hTime⟩ := exists_abs_time_deriv_angularHeatAdjusted_word_le j
  let B := 2 + (9 / 2) * C₀
  let C := C₁ + C₂ * B + C₃ * B
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro J D₁ a M f F Uₐ hf hF hUₐ hJ ha ha₁ hb hM hdec hext w hFword hwords x hx y
  let r := 1 / (2 * J)
  let b := D₁ ^ 2
  let G := fun z => F z - (J ^ 2)⁻¹ * sphericalLaplaceAt Uₐ z
  let q := ((1 + x / b) ^ j)⁻¹
  have hr : 0 < r := one_div_pos.mpr (mul_pos zero_lt_two hJ)
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hq : 0 ≤ q := by dsimp only [q]; positivity [ha.trans hx]
  have hG : ContDiff ℝ ∞ G := hF.sub (contDiff_const.mul (contDiff_sphericalLaplaceAt hUₐ))
  have hslice (t : ℝ) : ContDiff ℝ ∞ (f t) := hf.comp (contDiff_const.prodMk contDiff_id)
  have hsource := hdec.exists_heatSourceDecay hf hJ ha zero_lt_one hb
  have hqual := exists_heatSourceDecay_normalizedLaplace_word hslice hJ hsource w
  have hsize (t : ℝ) (ht : a ≤ t) (z : UnitSphere) :
      |scaledAngularWord J w (f t) (z : Space)| ≤ M * ((1 + t) ^ (j + 2))⁻¹ :=
    hwords w (Nat.le_add_right _ _) t ht z
  have hsizeTime (t : ℝ) (ht : a ≤ t) (z : UnitSphere) :
      |scaledAngularWord J w (f t) (z : Space)| ≤ B * M * ((1 + t) ^ (j + 2))⁻¹ :=
    (hsize t ht z).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hM
      (by dsimp only [B]; linarith)) (by positivity [ha.trans ht]))
  have hsizeLap (t : ℝ) (ht : a ≤ t) (z : UnitSphere) :
      |r ^ 2 * sphericalLaplaceAt (scaledAngularWord J w (f t)) (z : Space)| ≤
        B * M * ((1 + t) ^ (j + 2))⁻¹ := by
    have hcoef : r ^ 2 = (1 / 4) * (J ^ 2)⁻¹ := by dsimp only [r]; ring
    rw [hcoef, mul_assoc, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    calc
      _ ≤ (1 / 4) * ((9 / 2) * (M * ((1 + t) ^ (j + 2))⁻¹)) :=
        mul_le_mul_of_nonneg_left
          (abs_inv_sq_mul_sphericalLaplaceAt_scaledAngularWord_le hJ (hslice t) w z
            (fun ij => hwords (ij :: ij :: w) (by simp only [List.length_cons]; omega) t ht z)) (by norm_num)
      _ = (9 / 8) * M * ((1 + t) ^ (j + 2))⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith) hM) (by positivity [ha.trans ht])
  have hUword (ij : Fin 3 × Fin 3) (z : UnitSphere) :
      |scaledAngularWord J (w ++ [ij, ij]) Uₐ (z : Space)| ≤ C₀ * M := by
    let v := w ++ [ij, ij]
    have hsourceWord (t : ℝ) (ht : a ≤ t) (p : UnitSphere) :
        |scaledSphereWord J v (fun z => f t (z : Space)) p| ≤ M * ((1 + t / 1) ^ (0 + 2))⁻¹ := by
      rw [scaledSphereWord_restrict J v (hslice t), div_one, Nat.zero_add]
      apply (hwords v (by simp [v]) t ht p).trans
      have hbase : 1 ≤ 1 + t := le_add_of_nonneg_right (ha.trans ht)
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (zero_lt_one.trans_le hbase) _)
        (pow_le_pow_right₀ hbase (Nat.le_add_left 2 j))) hM
    have h := hinitial hf hJ ha hb zero_lt_one hb hdec le_rfl v hsourceWord z
    rw [← funext hext, scaledSphereWord_restrict J v hUₐ] at h
    simpa only [pow_zero, inv_one, mul_one] using h
  have hsizeG (z : UnitSphere) :
      |scaledAngularWord J w G (z : Space)| ≤ B * M :=
    (abs_scaledAngularWord_sub_inv_sq_mul_sphericalLaplaceAt_le hJ hF hUₐ w z
      (fun ij => hUword ij z)).trans
      ((add_le_add (hFword z) le_rfl).trans (by dsimp only [B]; nlinarith only [hM]))
  constructor
  · have hU := hInverse hJ hr hb ha hx hf hsource w hsize y
    have hV := hTrace (r := r) (b := b) (a := a) hr ha ha₁ hb hx (mul_nonneg hB hM) hG w hsizeG y
    rw [scaledSphereWord_angularHeatAdjusted hf hF hUₐ hJ ha hb hx hsource w]
    change |angularHeatInverse r b a (fun t => scaledAngularWord J w (f t)) x y +
      angularHeatTraceAdjustment r b a (scaledAngularWord J w G) x y| ≤ C * b * M * q
    have hU' : |angularHeatInverse r b a (fun t => scaledAngularWord J w (f t)) x y| ≤
        C₁ * M * q := by
      rw [scaledSphereWord_angularHeatInverse hf hJ ha hb hx hsource w] at hU
      exact hU
    have hV' : |angularHeatTraceAdjustment r b a (scaledAngularWord J w G) x y| ≤
        C₂ * b * (B * M) * q := by
      rw [scaledSphereWord_angularHeatTraceAdjustment hG J hb₀ hx w] at hV
      exact hV
    calc
      _ ≤ C₁ * M * q + C₂ * b * (B * M) * q := (abs_add_le _ _).trans (add_le_add hU' hV')
      _ ≤ b * (C₁ * M * q) + C₂ * b * (B * M) * q := add_le_add
        (le_mul_of_one_le_left (mul_nonneg (mul_nonneg hC₁ hM) hq) hb) le_rfl
      _ = (C₁ + C₂ * B) * b * M * q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hC₃ hB)) hb₀.le) hM) hq
  · obtain ⟨d, hd, hbound⟩ := hTime hf hF hUₐ hJ ha ha₁ hb (mul_nonneg hB hM) hsource w
      hqual hsizeTime hsizeLap hsizeG x hx y
    refine ⟨d, hd, hbound.trans ?_⟩
    change C₃ * (B * M) * q ≤ C * M * q
    rw [← mul_assoc C₃]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (add_nonneg hC₁ (mul_nonneg hC₂ hB))) hM) hq

end NLW
