module

public import NLW.Angular.LowWords

import NLW.Angular.InverseEquation
import NLW.Angular.LowTransfer
import NLW.Angular.WordDecay
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Mixed scaled angular words and spherical Laplacians -/

public section

open scoped BigOperators ContDiff

namespace NLW

/-- Applying a concatenated scaled word amounts to composition in list order. -/
theorem scaledAngularWord_append (J : ℝ) (w v : List (Fin 3 × Fin 3)) (F : Space → ℝ) :
    scaledAngularWord J (w ++ v) F = scaledAngularWord J w (scaledAngularWord J v F) := by
  induction w with
  | nil => rfl
  | cons ij w ih => simp only [List.cons_append, scaledAngularWord, ih]

/-- Every scaled angular word sends the zero function to zero. -/
theorem scaledAngularWord_zero (J : ℝ) (w : List (Fin 3 × Fin 3)) :
    scaledAngularWord J w (fun _ => 0) = fun _ => 0 := by
  induction w with
  | nil => rfl
  | cons ij w ih =>
    simp only [scaledAngularWord, ih, angularDerivative, fderiv_const_apply, zero_apply, mul_zero]

/-- A scaled angular word commutes with multiplication by a constant on smooth inputs. -/
theorem scaledAngularWord_const_mul (J c : ℝ) (w : List (Fin 3 × Fin 3))
    {F : Space → ℝ} (hF : ContDiff ℝ ∞ F) :
    scaledAngularWord J w (fun z => c * F z) = fun z => c * scaledAngularWord J w F z := by
  simpa only [zero_add, scaledAngularWord_zero] using
    scaledAngularWord_add_const_mul J c w (contDiff_const (c := (0 : ℝ))) hF

/-- A scaled angular word distributes over finite sums of smooth functions. -/
theorem scaledAngularWord_finset_sum {ι : Type*} (s : Finset ι) (J : ℝ)
    (w : List (Fin 3 × Fin 3)) {F : ι → Space → ℝ} (hF : ∀ i ∈ s, ContDiff ℝ ∞ (F i)) :
    scaledAngularWord J w (fun z => ∑ i ∈ s, F i z) =
      fun z => ∑ i ∈ s, scaledAngularWord J w (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using scaledAngularWord_zero J w
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, ContDiff ℝ ∞ (F j) := fun j hj => hF j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [show scaledAngularWord J w (fun z => F i z + ∑ j ∈ s, F j z) =
        (fun z => scaledAngularWord J w (F i) z +
          scaledAngularWord J w (fun x => ∑ j ∈ s, F j x) z) by
      simpa only [one_mul] using
        scaledAngularWord_add_const_mul J 1 w (hF i (Finset.mem_insert_self _ _))
          (ContDiff.sum hs), ih hs]

private theorem sphericalLaplaceAt_eq_sum_scaledAngularWord_pair {J : ℝ} (hJ : 0 < J)
    {F : Space → ℝ} (hF : ContDiff ℝ ∞ F) (y : UnitSphere) :
    sphericalLaplaceAt F (y : Space) =
      (J ^ 2 * (1 / 2)) * ∑ ij : Fin 3 × Fin 3, scaledAngularWord J [ij, ij] F (y : Space) := by
  have hpair (i j : Fin 3) :
      sphereAngularDerivative i j (sphereAngularDerivative i j (fun z => F (z : Space))) y =
        J ^ 2 * scaledAngularWord J [(i, j), (i, j)] F (y : Space) := by
    rw [funext (sphereAngularDerivative_restrict hF i j),
      sphereAngularDerivative_restrict (contDiff_angular_derivative hF i j) i j y]
    calc
      _ = scaledAngularWord 1 [(i, j), (i, j)] F (y : Space) := by
        simp only [scaledAngularWord, inv_one, one_mul]
      _ = _ := congrFun (scaledAngularWord_one_eq_mul hJ [(i, j), (i, j)] hF) (y : Space)
  rw [← sphereLaplacian_restrict hF y]
  simp only [sphereLaplacian, Fintype.sum_prod_type, hpair, ← Finset.mul_sum]
  ring

/-- A scaled angular word applied to the normalized Laplacian appends two equal rotations. -/
theorem inv_sq_mul_scaledAngularWord_sphericalLaplaceAt {J : ℝ} (hJ : 0 < J)
    {F : Space → ℝ} (hF : ContDiff ℝ ∞ F) (w : List (Fin 3 × Fin 3)) (y : UnitSphere) :
    (J ^ 2)⁻¹ * scaledAngularWord J w (sphericalLaplaceAt F) (y : Space) =
      (1 / 2) * ∑ ij : Fin 3 × Fin 3, scaledAngularWord J (w ++ [ij, ij]) F (y : Space) := by
  let G : Space → ℝ := fun z => (J ^ 2 * (1 / 2)) *
    ∑ ij : Fin 3 × Fin 3, scaledAngularWord J [ij, ij] F z
  have hsum : ContDiff ℝ ∞ (fun z => ∑ ij : Fin 3 × Fin 3, scaledAngularWord J [ij, ij] F z) :=
    ContDiff.sum fun ij _ => contDiff_scaledAngularWord J [ij, ij] hF
  have hG : ContDiff ℝ ∞ G := contDiff_const.mul hsum
  have heq : Set.EqOn (sphericalLaplaceAt F) G (Metric.sphere (0 : Space) 1) :=
    fun z hz => sphericalLaplaceAt_eq_sum_scaledAngularWord_pair hJ hF ⟨z, hz⟩
  rw [scaledAngularWord_eqOn_unitSphere J w (contDiff_sphericalLaplaceAt hF) hG heq y.property]
  dsimp only [G]
  rw [scaledAngularWord_const_mul J _ w hsum,
    scaledAngularWord_finset_sum Finset.univ J w (fun ij _ =>
      contDiff_scaledAngularWord J [ij, ij] hF)]
  simp only [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hJ.ne'), one_mul,
    scaledAngularWord_append]

/-- Taking the normalized Laplacian of a scaled angular word prepends two equal rotations. -/
theorem inv_sq_mul_sphericalLaplaceAt_scaledAngularWord {J : ℝ} (hJ : 0 < J)
    {F : Space → ℝ} (hF : ContDiff ℝ ∞ F) (w : List (Fin 3 × Fin 3)) (y : UnitSphere) :
    (J ^ 2)⁻¹ * sphericalLaplaceAt (scaledAngularWord J w F) (y : Space) =
      (1 / 2) * ∑ ij : Fin 3 × Fin 3, scaledAngularWord J (ij :: ij :: w) F (y : Space) := by
  rw [sphericalLaplaceAt_eq_sum_scaledAngularWord_pair hJ (contDiff_scaledAngularWord J w hF) y]
  simp only [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hJ.ne'), one_mul,
    ← scaledAngularWord_append, List.cons_append, List.nil_append]

private theorem abs_half_sum_rotation_pairs_le {a : Fin 3 × Fin 3 → ℝ} {M : ℝ}
    (hM : ∀ ij, |a ij| ≤ M) :
    |(1 / 2 : ℝ) * ∑ ij, a ij| ≤ (9 / 2) * M := by
  have hsum : |∑ ij, a ij| ≤ ∑ _ij : Fin 3 × Fin 3, M :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ij _ => hM ij)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ _ij : Fin 3 × Fin 3, M :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]
      ring

/-- Pointwise bounds on the extended words control the word of the normalized Laplacian. -/
theorem abs_inv_sq_mul_scaledAngularWord_sphericalLaplaceAt_le {J M : ℝ} (hJ : 0 < J)
    {F : Space → ℝ} (hF : ContDiff ℝ ∞ F) (w : List (Fin 3 × Fin 3)) (y : UnitSphere)
    (hM : ∀ ij : Fin 3 × Fin 3, |scaledAngularWord J (w ++ [ij, ij]) F (y : Space)| ≤ M) :
    |(J ^ 2)⁻¹ * scaledAngularWord J w (sphericalLaplaceAt F) (y : Space)| ≤ (9 / 2) * M := by
  rw [inv_sq_mul_scaledAngularWord_sphericalLaplaceAt hJ hF w y]
  exact abs_half_sum_rotation_pairs_le hM

/-- Pointwise bounds on the extended words control the normalized Laplacian of the word. -/
theorem abs_inv_sq_mul_sphericalLaplaceAt_scaledAngularWord_le {J M : ℝ} (hJ : 0 < J)
    {F : Space → ℝ} (hF : ContDiff ℝ ∞ F) (w : List (Fin 3 × Fin 3)) (y : UnitSphere)
    (hM : ∀ ij : Fin 3 × Fin 3, |scaledAngularWord J (ij :: ij :: w) F (y : Space)| ≤ M) :
    |(J ^ 2)⁻¹ * sphericalLaplaceAt (scaledAngularWord J w F) (y : Space)| ≤ (9 / 2) * M := by
  rw [inv_sq_mul_sphericalLaplaceAt_scaledAngularWord hJ hF w y]
  exact abs_half_sum_rotation_pairs_le hM

/-- The scaled derivatives of the residual are bounded by the derivatives of the datum
and the two-rotation extensions of the word on the Laplacian input. -/
theorem abs_scaledAngularWord_sub_inv_sq_mul_sphericalLaplaceAt_le {J M : ℝ} (hJ : 0 < J)
    {F U : Space → ℝ} (hF : ContDiff ℝ ∞ F) (hU : ContDiff ℝ ∞ U)
    (w : List (Fin 3 × Fin 3)) (y : UnitSphere)
    (hM : ∀ ij : Fin 3 × Fin 3, |scaledAngularWord J (w ++ [ij, ij]) U (y : Space)| ≤ M) :
    |scaledAngularWord J w (fun z => F z - (J ^ 2)⁻¹ * sphericalLaplaceAt U z) (y : Space)| ≤
      |scaledAngularWord J w F (y : Space)| + (9 / 2) * M := by
  have hsplit := congrFun
    (scaledAngularWord_add_const_mul J (-((J ^ 2)⁻¹)) w hF (contDiff_sphericalLaplaceAt hU))
    (y : Space)
  simp only [neg_mul, ← sub_eq_add_neg] at hsplit
  rw [hsplit]
  exact (abs_sub _ _).trans (add_le_add le_rfl
    (abs_inv_sq_mul_scaledAngularWord_sphericalLaplaceAt_le hJ hU w y hM))

end NLW
