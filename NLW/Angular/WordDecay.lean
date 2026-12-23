module

public import NLW.Angular.InverseWords

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spherical Laplacian bounds from scaled angular derivatives -/

public section

open scoped BigOperators ContDiff

namespace NLW

private theorem scaledAngularWord_cons_unscale_apply {J : ℝ} (hJ : 0 < J)
    (ij : Fin 3 × Fin 3) (w : List (Fin 3 × Fin 3)) (F : Space → ℝ) (x : Space) :
    angularDerivative ij.1 ij.2 (scaledAngularWord J w F) x =
      J * scaledAngularWord J (ij :: w) F x := by
  simp only [scaledAngularWord, ← mul_assoc, mul_inv_cancel₀ hJ.ne', one_mul]

private theorem angularDerivative_const_mul_apply (i j : Fin 3) (c : ℝ)
    {F : Space → ℝ} (hF : DifferentiableAt ℝ F x) :
    angularDerivative i j (fun z => c * F z) x = c * angularDerivative i j F x := by
  simp only [angularDerivative, (hF.hasFDerivAt.const_mul c).fderiv, smul_apply, smul_eq_mul]

/-- Conversion from normalized angular words to ordinary angular words. -/
theorem scaledAngularWord_one_eq_mul {J : ℝ} (hJ : 0 < J)
    (w : List (Fin 3 × Fin 3)) {F : Space → ℝ} (hF : ContDiff ℝ ∞ F) :
    scaledAngularWord 1 w F = fun x => J ^ w.length * scaledAngularWord J w F x := by
  induction w with
  | nil => simp only [scaledAngularWord, List.length_nil, pow_zero, one_mul]
  | cons ij w ih =>
    funext x
    simp only [scaledAngularWord, inv_one, one_mul, List.length_cons]
    rw [ih, angularDerivative_const_mul_apply _ _ _
      ((contDiff_scaledAngularWord J w hF).differentiable (by simp) x)]
    rw [pow_succ, mul_assoc, ← mul_assoc J, mul_inv_cancel₀ hJ.ne', one_mul]

private theorem iterate_sphericalLaplaceAt_eq_on_sphere (m : ℕ)
    {F G : Space → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (heq : ∀ y : UnitSphere, F (y : Space) = G (y : Space)) (y : UnitSphere) :
    (sphericalLaplaceAt^[m]) F (y : Space) = (sphericalLaplaceAt^[m]) G (y : Space) := by
  induction m generalizing y with
  | zero => exact heq y
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    rw [← sphereLaplacian_restrict (contDiff_iterate_sphericalLaplaceAt hF m) y,
      ← sphereLaplacian_restrict (contDiff_iterate_sphericalLaplaceAt hG m) y,
      funext ih]

private theorem iterate_sphericalLaplaceAt_const_mul (m : ℕ) (c : ℝ)
    {F : Space → ℝ} (hF : ContDiff ℝ ∞ F) :
    (sphericalLaplaceAt^[m]) (fun x => c * F x) =
      fun x => c * (sphericalLaplaceAt^[m]) F x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply', ih]
    exact funext fun _ => sphericalLaplaceAt_const_mul c
      (((contDiff_iterate_sphericalLaplaceAt hF m).of_le (by simp)).contDiffAt)

private theorem iterate_sphericalLaplaceAt_sum {ι : Type*} [Fintype ι] (m : ℕ)
    {F : ι → Space → ℝ} (hF : ∀ i, ContDiff ℝ ∞ (F i)) :
    (sphericalLaplaceAt^[m]) (fun x => ∑ i, F i x) =
      fun x => ∑ i, (sphericalLaplaceAt^[m]) (F i) x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply', ih]
    exact funext fun _ => sphericalLaplaceAt_finset_sum Finset.univ
      (fun i _ => ((contDiff_iterate_sphericalLaplaceAt (hF i) m).of_le (by simp)).contDiffAt)

private theorem sphericalLaplaceAt_eq_scaled_word_sum {J : ℝ} (hJ : 0 < J)
    {F : Space → ℝ} (hF : ContDiff ℝ ∞ F)
    (w : List (Fin 3 × Fin 3)) (y : UnitSphere) :
    sphericalLaplaceAt (scaledAngularWord J w F) (y : Space) =
      (J ^ 2 / 2) * ∑ ij : Fin 3 × Fin 3, scaledAngularWord J (ij :: ij :: w) F (y : Space) := by
  have hw := contDiff_scaledAngularWord J w hF
  have hnorm : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have h := two_mul_sphericalLaplaceAt_eq_sum_angularDerivative hw hnorm
  have hterm (ij : Fin 3 × Fin 3) :
      angularDerivative ij.1 ij.2 (angularDerivative ij.1 ij.2 (scaledAngularWord J w F)) (y : Space) =
        J ^ 2 * scaledAngularWord J (ij :: ij :: w) F (y : Space) := by
    rw [show angularDerivative ij.1 ij.2 (scaledAngularWord J w F) =
        (fun x => J * scaledAngularWord J (ij :: w) F x) from
      funext (scaledAngularWord_cons_unscale_apply hJ ij w F)]
    rw [angularDerivative_const_mul_apply _ _ _
      ((contDiff_scaledAngularWord J (ij :: w) hF).differentiable (by simp) _),
      scaledAngularWord_cons_unscale_apply hJ ij (ij :: w) F]
    ring
  have hprod := Fintype.sum_prod_type (fun ij : Fin 3 × Fin 3 =>
    angularDerivative ij.1 ij.2 (angularDerivative ij.1 ij.2 (scaledAngularWord J w F)) (y : Space))
  rw [← hprod] at h
  simp_rw [hterm, ← Finset.mul_sum] at h
  linarith

/-- Uniform bounds on angular words control every spherical Laplacian power
of each word, with the same time weight. -/
theorem exists_bound_iterate_sphericalLaplaceAt_scaledAngularWord
    {f : ℝ → Space → ℝ} {W : ℝ → ℝ} {J a : ℝ}
    (hf : ∀ t, ContDiff ℝ ∞ (f t)) (hJ : 0 < J)
    (hword : ∀ w, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ a, ∀ y : UnitSphere,
      |scaledAngularWord J w (f t) (y : Space)| ≤ M * W t)
    (m : ℕ) (w : List (Fin 3 × Fin 3)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ a, ∀ y : UnitSphere,
      |(sphericalLaplaceAt^[m]) (scaledAngularWord J w (f t)) (y : Space)| ≤ M * W t := by
  induction m generalizing w with
  | zero => exact hword w
  | succ m ih =>
    let K := J ^ 2 / 2
    let G (ij : Fin 3 × Fin 3) (t : ℝ) := scaledAngularWord J (ij :: ij :: w) (f t)
    choose M hM hbound using fun ij : Fin 3 × Fin 3 => ih (ij :: ij :: w)
    have hK : 0 ≤ K := by unfold K; positivity
    have hsum : 0 ≤ ∑ ij, M ij := Finset.sum_nonneg fun ij _ => hM ij
    refine ⟨K * ∑ ij, M ij, mul_nonneg hK hsum, ?_⟩
    intro t ht y
    have hG (ij : Fin 3 × Fin 3) : ContDiff ℝ ∞ (G ij t) :=
      contDiff_scaledAngularWord J _ (hf t)
    have he := iterate_sphericalLaplaceAt_eq_on_sphere m
      (contDiff_sphericalLaplaceAt (contDiff_scaledAngularWord J w (hf t)))
      (contDiff_const.mul (ContDiff.sum fun ij _ => hG ij))
      (fun z => sphericalLaplaceAt_eq_scaled_word_sum hJ (hf t) w z) y
    rw [Function.iterate_succ_apply, he, iterate_sphericalLaplaceAt_const_mul m K
      (ContDiff.sum fun ij _ => hG ij), iterate_sphericalLaplaceAt_sum m hG,
      abs_mul, abs_of_nonneg hK, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ij _ => hbound ij t ht y)

/-- The source decay condition for every word follows from pointwise word
bounds, since the sixth spherical Laplacian adds finitely many rotations. -/
theorem exists_heatSourceDecay_scaledAngularWord
    {f : ℝ → Space → ℝ} {J a b : ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hJ : 0 < J)
    (hword : ∀ w, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ a, ∀ y : UnitSphere,
      |scaledAngularWord J w (f t) (y : Space)| ≤ M * ((1 + t / b) ^ 2)⁻¹)
    (w : List (Fin 3 × Fin 3)) :
    ∃ A : ℝ, 0 ≤ A ∧ HasHeatSourceDecay A a b (fun t => scaledAngularWord J w (f t)) := by
  have hslice (t : ℝ) : ContDiff ℝ ∞ (f t) := hf.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨A, hA, hvalue⟩ := hword w
  obtain ⟨B, _, hlap⟩ :=
    exists_bound_iterate_sphericalLaplaceAt_scaledAngularWord hslice hJ hword 6 w
  refine ⟨max A B, hA.trans (le_max_left _ _), fun t ht y => ⟨?_, ?_⟩⟩
  · exact (hvalue t ht y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (hlap t ht y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Scaled pointwise word bounds give analogous ordinary word bounds, with
constants that may depend on the scale. -/
theorem exists_bound_scaledAngularWord_one
    {f : ℝ → Space → ℝ} {W : ℝ → ℝ} {J a : ℝ}
    (hf : ∀ t, ContDiff ℝ ∞ (f t)) (hJ : 0 < J)
    (hword : ∀ w, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ a, ∀ y : UnitSphere,
      |scaledAngularWord J w (f t) (y : Space)| ≤ M * W t)
    (w : List (Fin 3 × Fin 3)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ a, ∀ y : UnitSphere,
      |scaledAngularWord 1 w (f t) (y : Space)| ≤ M * W t := by
  obtain ⟨M, hM, hbound⟩ := hword w
  have hpow : 0 ≤ J ^ w.length := pow_nonneg hJ.le _
  refine ⟨J ^ w.length * M, mul_nonneg hpow hM, fun t ht y => ?_⟩
  rw [scaledAngularWord_one_eq_mul hJ w (hf t), abs_mul, abs_of_nonneg hpow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbound t ht y) hpow

/-- The scale-one sources also satisfy the heat source decay condition. -/
theorem exists_heatSourceDecay_scaledAngularWord_one
    {f : ℝ → Space → ℝ} {J a b : ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hJ : 0 < J)
    (hword : ∀ w, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ a, ∀ y : UnitSphere,
      |scaledAngularWord J w (f t) (y : Space)| ≤ M * ((1 + t / b) ^ 2)⁻¹)
    (w : List (Fin 3 × Fin 3)) :
    ∃ A : ℝ, 0 ≤ A ∧ HasHeatSourceDecay A a b (fun t => scaledAngularWord 1 w (f t)) :=
  exists_heatSourceDecay_scaledAngularWord hf zero_lt_one
    (exists_bound_scaledAngularWord_one (fun _ => hf.comp (contDiff_const.prodMk contDiff_id)) hJ hword) w

end NLW
