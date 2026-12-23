module

public import NLW.Angular.HomogeneousHeat
public import NLW.Angular.InverseWords
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import NLW.Angular.TraceTime
import NLW.Angular.WordBounds
import NLW.Angular.MixedLaplacian
import NLW.Angular.LaplaceWordCommute
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform higher time derivative bounds for the heat trace adjustment -/

public section

open Function Set
open scoped ContDiff

namespace NLW

private theorem abs_inv_pow_mul_le_iff {k u A : ℝ} (hk : 0 < k) (n : ℕ) :
    |k⁻¹ ^ n * u| ≤ A ↔ |u| ≤ k ^ n * A := by
  rw [inv_pow, abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_pos hk n).le),
    ← div_eq_inv_mul, div_le_iff₀ (pow_pos hk n), mul_comm A]

/-- Each normalized spherical Laplacian costs two scaled rotations, with
an explicit bound uniform in the radius and in the original word. -/
theorem abs_inv_sq_pow_mul_scaledAngularWord_iterate_sphericalLaplaceAt_le
    {J M : ℝ} {F : Space → ℝ} (hJ : 0 < J) (hF : ContDiff ℝ ∞ F)
    (n : ℕ) (w : List (Fin 3 × Fin 3)) (y : UnitSphere)
    (hM : ∀ v : List (Fin 3 × Fin 3), v.length ≤ w.length + 2 * n →
      |scaledAngularWord J v F (y : Space)| ≤ M) :
    |((J ^ 2)⁻¹) ^ n * scaledAngularWord J w ((sphericalLaplaceAt^[n]) F) (y : Space)| ≤
      (9 / 2 : ℝ) ^ n * M := by
  induction n generalizing w with
  | zero =>
    simpa only [pow_zero, one_mul, iterate_zero_apply] using hM w (by simp)
  | succ n ih =>
    rw [iterate_succ_apply', pow_succ, mul_assoc, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ((J ^ 2)⁻¹) ^ n)]
    have hsize (ij : Fin 3 × Fin 3) :
        |scaledAngularWord J (w ++ [ij, ij]) ((sphericalLaplaceAt^[n]) F) (y : Space)| ≤
          (J ^ 2) ^ n * ((9 / 2 : ℝ) ^ n * M) := by
      apply (abs_inv_pow_mul_le_iff (pow_pos hJ 2) n).mp
      exact ih (w ++ [ij, ij]) (fun v hv => hM v (by
        simp only [List.length_append, List.length_cons, List.length_nil] at hv
        omega))
    have hnext := abs_inv_sq_mul_scaledAngularWord_sphericalLaplaceAt_le hJ
      (contDiff_iterate_sphericalLaplaceAt hF n) w y hsize
    refine (mul_le_mul_of_nonneg_left hnext (by positivity)).trans_eq ?_
    calc
      _ = (((J ^ 2)⁻¹) ^ n * (J ^ 2) ^ n) * ((9 / 2) * ((9 / 2 : ℝ) ^ n * M)) := by ring
      _ = _ := by
        rw [← mul_pow, inv_mul_cancel₀ (pow_ne_zero _ hJ.ne'), one_pow, one_mul, pow_succ]
        ring

/-- Iterated spherical Laplacians commute with scaled angular words at unit
points. Smooth ambient extensions give the same intrinsic Laplacian. -/
theorem iterate_sphericalLaplaceAt_scaledAngularWord
    (J : ℝ) (n : ℕ) (w : List (Fin 3 × Fin 3)) {F : Space → ℝ}
    (hF : ContDiff ℝ ∞ F) (y : UnitSphere) :
    (sphericalLaplaceAt^[n]) (scaledAngularWord J w F) (y : Space) =
      scaledAngularWord J w ((sphericalLaplaceAt^[n]) F) (y : Space) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    have h₁ := contDiff_iterate_sphericalLaplaceAt (contDiff_scaledAngularWord J w hF) n
    have h₂ := contDiff_scaledAngularWord J w (contDiff_iterate_sphericalLaplaceAt hF n)
    simp only [iterate_succ_apply']
    rw [← sphereLaplacian_restrict h₁ y, funext ih, sphereLaplacian_restrict h₂ y,
      sphericalLaplaceAt_scaledAngularWord J w (contDiff_iterate_sphericalLaplaceAt hF n) y]

/-- A power of the radius-normalized spherical Laplacian of a datum word has
the same uniform bound as the word of the normalized Laplacian power. -/
theorem abs_inv_sq_pow_mul_iterate_sphericalLaplaceAt_scaledAngularWord_le
    {J M : ℝ} {F : Space → ℝ} (hJ : 0 < J) (hF : ContDiff ℝ ∞ F)
    (n : ℕ) (w : List (Fin 3 × Fin 3)) (y : UnitSphere)
    (hM : ∀ v : List (Fin 3 × Fin 3), v.length ≤ w.length + 2 * n →
      |scaledAngularWord J v F (y : Space)| ≤ M) :
    |((J ^ 2)⁻¹) ^ n * (sphericalLaplaceAt^[n]) (scaledAngularWord J w F) (y : Space)| ≤
      (9 / 2 : ℝ) ^ n * M := by
  rw [iterate_sphericalLaplaceAt_scaledAngularWord J n w hF y]
  exact abs_inv_sq_pow_mul_scaledAngularWord_iterate_sphericalLaplaceAt_le hJ hF n w y hM

/-- A positive time derivative of a scaled angular word of the homogeneous
heat trace adjustment decays on scale `b`. The constant depends only on the
time derivative order and decay exponent. The estimate includes the right
derivative at the initial time. -/
theorem exists_abs_iteratedDerivWithin_succ_scaledSphereWord_angularHeatTraceAdjustment_le
    (n j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J b a x M : ℝ} {F : Space → ℝ},
      0 < J → 0 ≤ a → a ≤ 1 → 1 ≤ b → a ≤ x → ContDiff ℝ ∞ F →
      ∀ w : List (Fin 3 × Fin 3),
        (∀ v : List (Fin 3 × Fin 3), v.length ≤ w.length + 2 * n →
          ∀ z : UnitSphere, |scaledAngularWord J v F (z : Space)| ≤ M) →
        ∀ y : UnitSphere,
          |iteratedDerivWithin (n + 1)
            (fun t => scaledSphereWord J w (angularHeatTraceAdjustment (1 / (2 * J)) b a F t) y)
            (Ici a) x| ≤ C * M * ((1 + x / b) ^ j)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_iteratedDerivWithin_succ_angularHeatTraceAdjustment_le j
  refine ⟨C * (9 / 8 : ℝ) ^ n, by positivity, ?_⟩
  intro J b a x M F hJ ha ha₁ hb hx hF w hM y
  let r : ℝ := 1 / (2 * J)
  have hr : 0 < r := by dsimp [r]; positivity
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM w (by omega) y)
  have heq : EqOn (fun t => scaledSphereWord J w (angularHeatTraceAdjustment r b a F t) y)
      (fun t => angularHeatTraceAdjustment r b a (scaledAngularWord J w F) t y) (Ici a) :=
    fun t ht => congrFun
      (scaledSphereWord_angularHeatTraceAdjustment hF J (zero_lt_one.trans_le hb) ht w) y
  have hsize (z : UnitSphere) :
      |(sphericalLaplaceAt^[n]) (scaledAngularWord J w F) (z : Space)| ≤
        (J ^ 2) ^ n * ((9 / 2 : ℝ) ^ n * M) := by
    exact (abs_inv_pow_mul_le_iff (pow_pos hJ 2) n).mp
      (abs_inv_sq_pow_mul_iterate_sphericalLaplaceAt_scaledAngularWord_le hJ hF n w z
        (fun v hv => hM v hv z))
  change |iteratedDerivWithin (n + 1)
    (fun t => scaledSphereWord J w (angularHeatTraceAdjustment r b a F t) y) (Ici a) x| ≤ _
  rw [iteratedDerivWithin_congr heq hx]
  have hscale : r ^ 2 * J ^ 2 * (9 / 2) = 9 / 8 := by
    dsimp [r]
    field_simp [hJ.ne']
    ring
  refine (hbound hr ha ha₁ hb hx (by positivity) (contDiff_scaledAngularWord J w hF) n
    hsize y).trans_eq ?_
  calc
    _ = C * (r ^ 2 * J ^ 2 * (9 / 2)) ^ n * M * ((1 + x / b) ^ j)⁻¹ := by
      rw [mul_pow, mul_pow]
      ring
    _ = _ := by rw [hscale]

end NLW
