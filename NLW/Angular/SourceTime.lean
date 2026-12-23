module

public import NLW.Angular.HeatPolynomial
public import NLW.Angular.LowWords
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import NLW.Angular.AdjustedTime
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.NormNum

/-! # Time derivatives of angular operators on smooth sources -/

public section

open Function Set
open scoped BigOperators ContDiff

namespace NLW

private theorem fderiv_space_slice_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × Space → E} {t : ℝ} {x : Space} (hF : DifferentiableAt ℝ F (t, x)) (v : Space) :
    fderiv ℝ (fun z => F (t, z)) x v = fderiv ℝ F (t, x) (0, v) := by
  have h := hF.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.id_apply, comp_def] using congrFun
      (congrArg DFunLike.coe h.fderiv) v

private theorem deriv_time_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × Space → E} {t : ℝ} {x : Space} (hF : DifferentiableAt ℝ F (t, x)) :
    deriv (fun s => F (s, x)) t = fderiv ℝ F (t, x) (1, 0) := by
  have h : HasDerivAt (fun s : ℝ => (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (HasFDerivAt.comp_hasDerivAt t hF.hasFDerivAt h).deriv

private theorem fderiv_apply_fixed {F : ℝ × Space → (ℝ × Space →L[ℝ] ℝ)}
    {p : ℝ × Space} (hF : DifferentiableAt ℝ F p) (u v : ℝ × Space) :
    fderiv ℝ (fun q => F q u) p v = fderiv ℝ F p v u := by
  have h := (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp p hF.hasFDerivAt
  exact congrFun (congrArg DFunLike.coe h.fderiv) v

/-- The iterated time derivative field of a jointly smooth source is jointly smooth. -/
theorem contDiff_uncurry_iteratedDeriv_time {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (m : ℕ) :
    ContDiff ℝ ∞ (uncurry fun t x => iteratedDeriv m (fun s => f s x) t) := by
  induction m generalizing f with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ m ih =>
    simp only [iteratedDeriv_succ']
    apply ih
    have heq : (uncurry fun t x => deriv (fun s => f s x) t) =
        (fun p => fderiv ℝ (uncurry f) p (1, 0)) := by
      funext p
      obtain ⟨t, x⟩ := p
      exact deriv_time_slice (hf.differentiable (by simp) (t, x))
    rw [heq]
    exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- One time derivative commutes with an infinitesimal rotation at every ambient point.
The two orders of differentiation use the symmetry of the joint second Fréchet derivative. -/
theorem deriv_angularDerivative {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (i j : Fin 3) (t : ℝ) (x : Space) :
    deriv (fun s => angularDerivative i j (f s) x) t =
      angularDerivative i j (fun z => deriv (fun s => f s z) t) x := by
  let F := uncurry f
  let v := x i • EuclideanSpace.basisFun (Fin 3) ℝ j -
    x j • EuclideanSpace.basisFun (Fin 3) ℝ i
  have hF : Differentiable ℝ F := hf.differentiable (by simp)
  have hd : ContDiff ℝ ∞ (fderiv ℝ F) := hf.fderiv_right (by simp)
  have heqSpace : (fun s => angularDerivative i j (f s) x) =
      (fun s => fderiv ℝ F (s, x) (0, v)) := by
    funext s
    exact fderiv_space_slice_apply (hF (s, x)) v
  have heqTime : (fun z => deriv (fun s => f s z) t) =
      (fun z => fderiv ℝ F (t, z) (1, 0)) := by
    funext z
    exact deriv_time_slice (hF (t, z))
  rw [heqSpace, heqTime]
  change deriv (fun s => fderiv ℝ F (s, x) (0, v)) t =
    fderiv ℝ (fun z => fderiv ℝ F (t, z) (1, 0)) x v
  rw [deriv_time_slice (F := fun p => fderiv ℝ F p (0, v))
        ((hd.clm_apply contDiff_const).differentiable (by simp) (t, x)),
    fderiv_space_slice_apply (F := fun p => fderiv ℝ F p (1, 0))
      ((hd.clm_apply contDiff_const).differentiable (by simp) (t, x)),
    fderiv_apply_fixed (hd.differentiable (by simp) (t, x)),
    fderiv_apply_fixed (hd.differentiable (by simp) (t, x))]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, v)

/-- A time derivative commutes with a fixed scaled angular word on the ambient space. -/
theorem deriv_scaledAngularWord {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (J : ℝ) (w : List (Fin 3 × Fin 3)) (t : ℝ) (x : Space) :
    deriv (fun s => scaledAngularWord J w (f s) x) t =
      scaledAngularWord J w (fun z => deriv (fun s => f s z) t) x := by
  induction w generalizing x with
  | nil => rfl
  | cons ij w ih =>
    simp only [scaledAngularWord]
    rw [deriv_const_mul_field,
      deriv_angularDerivative (contDiff_uncurry_scaledAngularWord J w hf),
      funext ih]

/-- Time derivatives of every order commute with a fixed scaled angular word at every
ambient point. -/
theorem iteratedDeriv_scaledAngularWord {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (J : ℝ) (w : List (Fin 3 × Fin 3))
    (m : ℕ) (t : ℝ) (x : Space) :
    iteratedDeriv m (fun s => scaledAngularWord J w (f s) x) t =
      scaledAngularWord J w (fun z => iteratedDeriv m (fun s => f s z) t) x := by
  induction m generalizing f with
  | zero => simp only [iteratedDeriv_zero]
  | succ m ih =>
    simp only [iteratedDeriv_succ']
    rw [show (deriv fun s => scaledAngularWord J w (f s) x) =
      (fun s => scaledAngularWord J w (fun z => deriv (fun r => f r z) s) x) from
        funext fun s => deriv_scaledAngularWord hf J w s x]
    exact ih (by simpa only [iteratedDeriv_one] using contDiff_uncurry_iteratedDeriv_time hf 1)

/-- Taking any power of the spherical Laplacian on each spatial slice preserves joint smoothness. -/
theorem contDiff_uncurry_iterate_sphericalLaplaceAt {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (n : ℕ) :
    ContDiff ℝ ∞ (uncurry fun t => (sphericalLaplaceAt^[n]) (f t)) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    simp only [iterate_succ_apply']
    exact contDiff_uncurry_sphericalLaplaceAt ih

private theorem deriv_sphericalLaplaceAt {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (t : ℝ) (y : UnitSphere) :
    deriv (fun s => sphericalLaplaceAt (f s) (y : Space)) t =
      sphericalLaplaceAt (fun z => deriv (fun s => f s z) t) (y : Space) := by
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hs (s : ℝ) : ContDiff ℝ ∞ (f s) := hf.comp (contDiff_const.prodMk contDiff_id)
  have hd : ContDiff ℝ ∞ (uncurry fun s z => deriv (fun r => f r z) s) := by
    simpa only [iteratedDeriv_one] using contDiff_uncurry_iteratedDeriv_time hf 1
  have heq (s : ℝ) : 2 * sphericalLaplaceAt (f s) (y : Space) =
      ∑ i : Fin 3, ∑ j : Fin 3, angularDerivative i j (angularDerivative i j (f s)) (y : Space) :=
    two_mul_sphericalLaplaceAt_eq_sum_angularDerivative (hs s) hy
  have hword (i j : Fin 3) : ContDiff ℝ ∞
      (fun s => angularDerivative i j (angularDerivative i j (f s)) (y : Space)) :=
    (contDiff_uncurry_angularDerivative (contDiff_uncurry_angularDerivative hf i j) i j).comp
      (contDiff_id.prodMk contDiff_const)
  have hds : ContDiff ℝ ∞ (fun z => deriv (fun s => f s z) t) :=
    hd.comp (contDiff_const.prodMk contDiff_id)
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [← deriv_const_mul_field, funext heq,
    two_mul_sphericalLaplaceAt_eq_sum_angularDerivative hds hy,
    deriv_fun_sum (fun i _ => (ContDiff.sum fun j _ => hword i j).differentiable (by simp) t)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [deriv_fun_sum (fun j _ => (hword i j).differentiable (by simp) t)]
  exact Finset.sum_congr rfl fun j _ => by
    rw [deriv_angularDerivative (contDiff_uncurry_angularDerivative hf i j),
      funext fun z => deriv_angularDerivative hf i j t z]

private theorem deriv_iterate_sphericalLaplaceAt {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (n : ℕ) (t : ℝ) (y : UnitSphere) :
    deriv (fun s => (sphericalLaplaceAt^[n]) (f s) (y : Space)) t =
      (sphericalLaplaceAt^[n]) (fun z => deriv (fun s => f s z) t) (y : Space) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    simp only [iterate_succ_apply']
    have hL := contDiff_uncurry_iterate_sphericalLaplaceAt hf n
    have hleft : ContDiff ℝ ∞ (fun z =>
        deriv (fun s => (sphericalLaplaceAt^[n]) (f s) z) t) := by
      have h := contDiff_uncurry_iteratedDeriv_time hL 1
      simpa only [iteratedDeriv_one, comp_def, uncurry_def, id_eq] using h.comp (contDiff_const.prodMk contDiff_id)
    have hright : ContDiff ℝ ∞
        ((sphericalLaplaceAt^[n]) (fun z => deriv (fun s => f s z) t)) := by
      apply contDiff_iterate_sphericalLaplaceAt
      have h := contDiff_uncurry_iteratedDeriv_time hf 1
      simpa only [iteratedDeriv_one, comp_def, uncurry_def, id_eq] using h.comp (contDiff_const.prodMk contDiff_id)
    rw [deriv_sphericalLaplaceAt hL t y, ← sphereLaplacian_restrict hleft y,
      ← sphereLaplacian_restrict hright y, funext ih]

/-- At each point of the unit sphere, arbitrary iterates of the spherical Laplacian
commute with arbitrary iterates of the time derivative on a jointly smooth source. -/
theorem iteratedDeriv_iterate_sphericalLaplaceAt {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (m n : ℕ) (t : ℝ) (y : UnitSphere) :
    iteratedDeriv m (fun s => (sphericalLaplaceAt^[n]) (f s) (y : Space)) t =
      (sphericalLaplaceAt^[n]) (fun z => iteratedDeriv m (fun s => f s z) t) (y : Space) := by
  induction m generalizing f with
  | zero => simp only [iteratedDeriv_zero]
  | succ m ih =>
    simp only [iteratedDeriv_succ']
    rw [show (deriv fun s => (sphericalLaplaceAt^[n]) (f s) (y : Space)) =
      (fun s => (sphericalLaplaceAt^[n]) (fun z => deriv (fun r => f r z) s) (y : Space)) from
        funext fun s => deriv_iterate_sphericalLaplaceAt hf n s y]
    exact ih (by simpa only [iteratedDeriv_one] using contDiff_uncurry_iteratedDeriv_time hf 1)

/-- The scaled-word commutation also holds for time derivatives within any
time set with unique derivatives, including a closed half-line at its endpoint. -/
theorem iteratedDerivWithin_scaledAngularWord {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (J : ℝ) (w : List (Fin 3 × Fin 3))
    (m : ℕ) {S : Set ℝ} (hS : UniqueDiffOn ℝ S) {t : ℝ} (ht : t ∈ S) (x : Space) :
    iteratedDerivWithin m (fun s => scaledAngularWord J w (f s) x) S t =
      scaledAngularWord J w (fun z => iteratedDerivWithin m (fun s => f s z) S t) x := by
  have hslice (z : Space) : ContDiff ℝ ∞ (fun s => f s z) :=
    hf.comp (contDiff_id.prodMk contDiff_const)
  have hword : ContDiff ℝ ∞ (fun s => scaledAngularWord J w (f s) x) :=
    (contDiff_uncurry_scaledAngularWord J w hf).comp (contDiff_id.prodMk contDiff_const)
  rw [iteratedDerivWithin_eq_iteratedDeriv hS (hword.contDiffAt.of_le (by simp)) ht,
    iteratedDeriv_scaledAngularWord hf J w,
    show (fun z => iteratedDerivWithin m (fun s => f s z) S t) =
      (fun z => iteratedDeriv m (fun s => f s z) t) from
        funext fun z => iteratedDerivWithin_eq_iteratedDeriv hS
          ((hslice z).contDiffAt.of_le (by simp)) ht]

/-- The spherical-Laplacian commutation also holds for time derivatives within
any time set with unique derivatives, including a closed half-line at its endpoint. -/
theorem iteratedDerivWithin_iterate_sphericalLaplaceAt {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (m n : ℕ) {S : Set ℝ}
    (hS : UniqueDiffOn ℝ S) {t : ℝ} (ht : t ∈ S) (y : UnitSphere) :
    iteratedDerivWithin m (fun s => (sphericalLaplaceAt^[n]) (f s) (y : Space)) S t =
      (sphericalLaplaceAt^[n]) (fun z => iteratedDerivWithin m (fun s => f s z) S t) (y : Space) := by
  have hslice (z : Space) : ContDiff ℝ ∞ (fun s => f s z) :=
    hf.comp (contDiff_id.prodMk contDiff_const)
  have hL : ContDiff ℝ ∞ (fun s => (sphericalLaplaceAt^[n]) (f s) (y : Space)) :=
    (contDiff_uncurry_iterate_sphericalLaplaceAt hf n).comp (contDiff_id.prodMk contDiff_const)
  rw [iteratedDerivWithin_eq_iteratedDeriv hS (hL.contDiffAt.of_le (by simp)) ht,
    iteratedDeriv_iterate_sphericalLaplaceAt hf m n,
    show (fun z => iteratedDerivWithin m (fun s => f s z) S t) =
      (fun z => iteratedDeriv m (fun s => f s z) t) from
        funext fun z => iteratedDerivWithin_eq_iteratedDeriv hS
          ((hslice z).contDiffAt.of_le (by simp)) ht]

end NLW
