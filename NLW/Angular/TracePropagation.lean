module

public import NLW.Angular.AdjustedEquation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Propagation of the adjusted trace over a finite time interval -/

public section

open Set
open scoped BigOperators ContDiff

namespace NLW

/-- All scaled words have genuine derivatives along the nontrivial rotations. -/
@[expose] def HasScaledSphereWordRotation (J : ℝ) (u : UnitSphere → ℝ) : Prop :=
  ∀ (w : List (Fin 3 × Fin 3)) (i j : Fin 3) (hij : i ≠ j) (y : UnitSphere) (s : ℝ),
    HasDerivAt (fun z => scaledSphereWord J w u (sphereMap (rotPlane i j hij z) y))
      (J * scaledSphereWord J ((i, j) :: w) u (sphereMap (rotPlane i j hij s) y)) s

/-- Concatenation of words corresponds to composition. -/
theorem scaledSphereWord_append (J : ℝ) (w v : List (Fin 3 × Fin 3)) (u : UnitSphere → ℝ) :
    scaledSphereWord J (w ++ v) u = scaledSphereWord J w (scaledSphereWord J v u) := by
  induction w with
  | nil => rfl
  | cons ij w ih => simp only [List.cons_append, scaledSphereWord, ih]

/-- An intrinsic rotation derivative commutes with a finite sum when the
summands have genuine derivatives along rotations. -/
theorem sphereAngularDerivative_finset_sum {ι : Type*} (S : Finset ι) {u : ι → UnitSphere → ℝ}
    (hu : ∀ k ∈ S, SphereRotationDifferentiable (u k)) (i j : Fin 3) :
    sphereAngularDerivative i j (fun y => ∑ k ∈ S, u k y) =
      fun y => ∑ k ∈ S, sphereAngularDerivative i j (u k) y := by
  funext y
  by_cases hij : i ≠ j
  · have hs := HasDerivAt.fun_sum (u := S)
      (fun k hk => (hu k hk i j hij y).hasDerivAt)
    simpa only [sphereAngularDerivative, dite_eq_left hij] using hs.deriv
  · simp only [sphereAngularDerivative, dite_eq_right hij, Finset.sum_const_zero]

/-- A scaled word commutes with a finite sum when all summand words have
genuine rotation derivatives. -/
theorem scaledSphereWord_finset_sum (J : ℝ) (w : List (Fin 3 × Fin 3)) {ι : Type*}
    (S : Finset ι) {u : ι → UnitSphere → ℝ}
    (hu : ∀ v, ∀ k ∈ S, SphereRotationDifferentiable (scaledSphereWord J v (u k))) :
    scaledSphereWord J w (fun y => ∑ k ∈ S, u k y) =
      fun y => ∑ k ∈ S, scaledSphereWord J w (u k) y := by
  induction w with
  | nil => rfl
  | cons ij w ih =>
    funext y
    simp only [scaledSphereWord, ih, sphereAngularDerivative_finset_sum S (hu w) ij.1 ij.2,
      Finset.mul_sum]

/-- The scaled Laplacian is half the sum of the scaled words of length two
with a repeated rotation generator. -/
theorem inv_sq_mul_sphereLaplacian_eq_sum_scaledSphereWord (J : ℝ) (u : UnitSphere → ℝ) :
    (fun y => (J ^ 2)⁻¹ * sphereLaplacian u y) =
      fun y => (1 / 2 : ℝ) * ∑ ij : Fin 3 × Fin 3, scaledSphereWord J [ij, ij] u y := by
  funext y
  simp only [sphereLaplacian, Fintype.sum_prod_type, scaledSphereWord,
    sphereAngularDerivative_const_mul, ← Finset.mul_sum]
  rw [pow_two, mul_inv_rev]
  ring

private theorem rotationDifferentiable_scaledSphereWord_scaledLaplacian {J : ℝ}
    {u : UnitSphere → ℝ} (hu : HasScaledSphereWordRotation J u) (w : List (Fin 3 × Fin 3)) :
    SphereRotationDifferentiable (scaledSphereWord J w (fun y => (J ^ 2)⁻¹ * sphereLaplacian u y)) := by
  rw [inv_sq_mul_sphereLaplacian_eq_sum_scaledSphereWord, scaledSphereWord_const_mul,
    scaledSphereWord_finset_sum]
  · intro i j hij y
    simp only [← scaledSphereWord_append]
    apply DifferentiableAt.const_mul
    exact DifferentiableAt.fun_sum fun ij _ => (hu (w ++ [ij, ij]) i j hij y 0).differentiableAt
  · intro v ij _ i j hij y
    rw [← scaledSphereWord_append]
    exact (hu (v ++ [ij, ij]) i j hij y 0).differentiableAt

/-- Applying a scaled word to the scaled Laplacian reduces to words with
two matching rotations appended to the original word. -/
theorem scaledSphereWord_inv_sq_mul_sphereLaplacian {J : ℝ} {u : UnitSphere → ℝ}
    (hu : HasScaledSphereWordRotation J u) (w : List (Fin 3 × Fin 3)) :
    scaledSphereWord J w (fun y => (J ^ 2)⁻¹ * sphereLaplacian u y) =
      fun y => (1 / 2 : ℝ) * ∑ ij : Fin 3 × Fin 3, scaledSphereWord J (w ++ [ij, ij]) u y := by
  rw [inv_sq_mul_sphereLaplacian_eq_sum_scaledSphereWord, scaledSphereWord_const_mul,
    scaledSphereWord_finset_sum]
  · simp only [scaledSphereWord_append]
  · intro v ij _ i j hij y
    rw [← scaledSphereWord_append]
    exact (hu (v ++ [ij, ij]) i j hij y 0).differentiableAt

/-- The time derivative of a scaled Laplacian word is half the sum of the
time derivatives of the nine corresponding longer words. -/
theorem hasDerivWithinAt_scaledSphereWord_scaledLaplacian {H : ℝ → UnitSphere → ℝ}
    {J a b x : ℝ} (hrot : ∀ t ∈ Icc a b, HasScaledSphereWordRotation J (H t))
    (w : List (Fin 3 × Fin 3)) (y : UnitSphere) {D : (Fin 3 × Fin 3) → ℝ → ℝ}
    (htime : ∀ (ij : Fin 3 × Fin 3) t, t ∈ Icc a b →
      HasDerivWithinAt (fun s => scaledSphereWord J (w ++ [ij, ij]) (H s) y) (D ij t) (Icc a b) t)
    (hx : x ∈ Icc a b) :
    HasDerivWithinAt
      (fun t => scaledSphereWord J w (fun z => (J ^ 2)⁻¹ * sphereLaplacian (H t) z) y)
      ((1 / 2 : ℝ) * ∑ ij : Fin 3 × Fin 3, D ij x) (Icc a b) x := by
  have h := (HasDerivWithinAt.fun_sum (u := Finset.univ)
    (fun ij _ => htime ij x hx)).const_mul (1 / 2 : ℝ)
  exact h.congr
    (fun t ht => congrFun (scaledSphereWord_inv_sq_mul_sphereLaplacian (hrot t ht) w) y)
    (congrFun (scaledSphereWord_inv_sq_mul_sphereLaplacian (hrot x hx) w) y)

/-- Over a finite interval a scaled Laplacian word changes by at most nine
halves times the maximum derivative bound on its nine longer words times
the interval length. -/
theorem abs_sub_scaledSphereWord_scaledLaplacian_le {H : ℝ → UnitSphere → ℝ}
    {J a b M : ℝ} (hab : a ≤ b) (hrot : ∀ t ∈ Icc a b, HasScaledSphereWordRotation J (H t))
    (w : List (Fin 3 × Fin 3)) (y : UnitSphere) {D : (Fin 3 × Fin 3) → ℝ → ℝ}
    (htime : ∀ (ij : Fin 3 × Fin 3) t, t ∈ Icc a b →
      HasDerivWithinAt (fun s => scaledSphereWord J (w ++ [ij, ij]) (H s) y) (D ij t) (Icc a b) t)
    (hbound : ∀ (ij : Fin 3 × Fin 3) t, t ∈ Icc a b → |D ij t| ≤ M) :
    |scaledSphereWord J w (fun z => (J ^ 2)⁻¹ * sphereLaplacian (H b) z) y -
      scaledSphereWord J w (fun z => (J ^ 2)⁻¹ * sphereLaplacian (H a) z) y| ≤
      (9 / 2 : ℝ) * M * (b - a) := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) :=
    hasDerivWithinAt_scaledSphereWord_scaledLaplacian hrot w y htime ht
  have hnorm (t : ℝ) (ht : t ∈ Ico a b) : ‖(1 / 2 : ℝ) * ∑ ij : Fin 3 × Fin 3, D ij t‖ ≤
      (9 / 2 : ℝ) * M := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    calc
      _ ≤ (1 / 2 : ℝ) * ∑ ij : Fin 3 × Fin 3, |D ij t| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ∑ _ : Fin 3 × Fin 3, M :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun ij _ => hbound ij t (Ico_subset_Icc_self ht)) (by norm_num)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]; norm_num; ring
  simpa only [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment' hd hnorm b ⟨hab, le_rfl⟩

/-- For a fixed smooth ambient target, a word of the trace discrepancy is
the target word minus the corresponding scaled Laplacian word. -/
theorem scaledSphereWord_trace_discrepancy {F : Space → ℝ} (hF : ContDiff ℝ ∞ F)
    {J : ℝ} {u : UnitSphere → ℝ} (hu : HasScaledSphereWordRotation J u)
    (w : List (Fin 3 × Fin 3)) :
    scaledSphereWord J w (fun z => F (z : Space) - (J ^ 2)⁻¹ * sphereLaplacian u z) =
      fun y : UnitSphere => scaledAngularWord J w F (y : Space) -
        scaledSphereWord J w (fun z => (J ^ 2)⁻¹ * sphereLaplacian u z) y := by
  have heq : (fun z : UnitSphere => F (z : Space) - (J ^ 2)⁻¹ * sphereLaplacian u z) =
      (fun z : UnitSphere => F (z : Space) + (-1 : ℝ) * ((J ^ 2)⁻¹ * sphereLaplacian u z)) := by
    funext z
    ring
  rw [heq, scaledSphereWord_add]
  · rw [scaledSphereWord_restrict J w hF,
      scaledSphereWord_const_mul J w (-1) (fun z => (J ^ 2)⁻¹ * sphereLaplacian u z)]
    simp only [neg_one_mul, sub_eq_add_neg]
  · intro v _ _ i j hij y
    rw [scaledSphereWord_restrict J v hF]
    exact (hasDerivAt_restrict_rotPlane (contDiff_scaledAngularWord J v hF) i j hij y 0).differentiableAt
  · intro v _ _
    rw [scaledSphereWord_const_mul]
    intro i j hij y
    exact (rotationDifferentiable_scaledSphereWord_scaledLaplacian hu v i j hij y).const_mul _

/-- The temporal change of the scaled trace discrepancy has the same bound
as the scaled Laplacian word. The target is independent of time. -/
theorem abs_sub_scaledSphereWord_trace_discrepancy_le {F : Space → ℝ} (hF : ContDiff ℝ ∞ F)
    {H : ℝ → UnitSphere → ℝ} {J a b M : ℝ} (hab : a ≤ b)
    (hrot : ∀ t ∈ Icc a b, HasScaledSphereWordRotation J (H t))
    (w : List (Fin 3 × Fin 3)) (y : UnitSphere) {D : (Fin 3 × Fin 3) → ℝ → ℝ}
    (htime : ∀ (ij : Fin 3 × Fin 3) t, t ∈ Icc a b →
      HasDerivWithinAt (fun s => scaledSphereWord J (w ++ [ij, ij]) (H s) y) (D ij t) (Icc a b) t)
    (hbound : ∀ (ij : Fin 3 × Fin 3) t, t ∈ Icc a b → |D ij t| ≤ M) :
    |scaledSphereWord J w (fun z => F (z : Space) - (J ^ 2)⁻¹ * sphereLaplacian (H b) z) y -
      scaledSphereWord J w (fun z => F (z : Space) - (J ^ 2)⁻¹ * sphereLaplacian (H a) z) y| ≤
      (9 / 2 : ℝ) * M * (b - a) := by
  rw [scaledSphereWord_trace_discrepancy hF (hrot b ⟨hab, le_rfl⟩) w,
    scaledSphereWord_trace_discrepancy hF (hrot a ⟨le_rfl, hab⟩) w]
  have hcancel (f u v : ℝ) : |(f - u) - (f - v)| = |u - v| := by
    rw [show (f - u) - (f - v) = -(u - v) by ring, abs_neg]
  rw [hcancel]
  exact abs_sub_scaledSphereWord_scaledLaplacian_le hab hrot w y htime hbound

end NLW
