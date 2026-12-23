module

public import NLW.Statement
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Interchange of spatial jets and covector derivatives

Appendix B.4, (B.19): the symbol estimates bound `∂_ξ^i ∂_y^j q`. The covector derivatives of the
Fourier amplitude in `y` are the Fourier transforms of `∂_ξ^i q`, whose decay is measured by `∂_y^j
∂_ξ^i q`. For a jointly smooth symbol the two families of mixed derivatives have the same bounds.
-/

public section

open scoped ContDiff

namespace NLW

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem slotCov_contDiff_fderiv_right {f : Space → Space → G}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry fun x y ↦ fderiv ℝ (f x) y) :=
  ContDiff.fderiv (f := fun (w : Space × Space) y ↦ f w.1 y)
    (hf.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd (by simp)

private theorem slotCov_contDiff_fderiv_left {f : Space → Space → G}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry fun x y ↦ fderiv ℝ (fun x' ↦ f x' y) x) :=
  ContDiff.fderiv (f := fun (w : Space × Space) x ↦ f x w.2)
    (hf.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))) contDiff_fst (by simp)

private theorem slotCov_fderiv_left_eq {f : Space → Space → G}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (x y e : Space) :
    fderiv ℝ (fun x' ↦ f x' y) x e = fderiv ℝ (Function.uncurry f) (x, y) (e, 0) := by
  have h := ((hf.differentiable (by simp)) (x, y)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const y x))
  change HasFDerivAt (fun x' ↦ f x' y) _ x at h
  rw [h.fderiv]
  rfl

private theorem slotCov_fderiv_right_eq {f : Space → Space → G}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (x y e : Space) :
    fderiv ℝ (f x) y e = fderiv ℝ (Function.uncurry f) (x, y) (0, e) := by
  have h := ((hf.differentiable (by simp)) (x, y)).hasFDerivAt.comp y
    ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))
  change HasFDerivAt (f x) _ y at h
  rw [h.fderiv]
  rfl

private theorem slotCov_mixed_symm {f : Space → Space → G}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (x y e v : Space) :
    fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ f x' y') x) y v e =
      fderiv ℝ (fun x' ↦ fderiv ℝ (f x') y) x e v := by
  let F := Function.uncurry f
  have hD : Differentiable ℝ (fderiv ℝ F) :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hl := slotCov_contDiff_fderiv_left hf
  have hr := slotCov_contDiff_fderiv_right hf
  have h₁ : fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ f x' y') x) y v e =
      fderiv ℝ (fderiv ℝ F) (x, y) (0, v) (e, 0) := by
    have hd : DifferentiableAt ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ f x' y') x) y :=
      ((hl.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) y
    have h := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const e y)).fderiv
    have hh := (((hD (x, y)).hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) y))).clm_apply (hasFDerivAt_const (e, (0 : Space)) y)).fderiv
    have he : (fun y' ↦ fderiv ℝ (fun x' ↦ f x' y') x e) =
        fun y' ↦ (fderiv ℝ F ∘ fun y' ↦ (x, y')) y' (e, 0) :=
      funext fun y' ↦ slotCov_fderiv_left_eq hf x y' e
    have hv := congrArg (fun L : Space →L[ℝ] G ↦ L v) h
    have hv' := congrArg (fun L : Space →L[ℝ] G ↦ L v) hh
    rw [he] at hv
    simpa using hv.symm.trans hv'
  have h₂ : fderiv ℝ (fun x' ↦ fderiv ℝ (f x') y) x e v =
      fderiv ℝ (fderiv ℝ F) (x, y) (e, 0) (0, v) := by
    have hd : DifferentiableAt ℝ (fun x' ↦ fderiv ℝ (f x') y) x :=
      ((hr.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) x
    have h := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv
    have hh := (((hD (x, y)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk
      (hasFDerivAt_const y x))).clm_apply (hasFDerivAt_const ((0 : Space), v) x)).fderiv
    have he : (fun x' ↦ fderiv ℝ (f x') y v) =
        fun x' ↦ (fderiv ℝ F ∘ fun x' ↦ (x', y)) x' (0, v) :=
      funext fun x' ↦ slotCov_fderiv_right_eq hf x' y v
    have hv := congrArg (fun L : Space →L[ℝ] G ↦ L e) h
    have hv' := congrArg (fun L : Space →L[ℝ] G ↦ L e) hh
    rw [he] at hv
    simpa using hv.symm.trans hv'
  rw [h₁, h₂]
  exact (hf.contDiffAt (x := (x, y))).isSymmSndFDerivAt (by simp) (0, v) (e, 0)

private theorem slotCov_contDiff_jet {f : Space → Space → G}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (n : ℕ) (y : Space) :
    ContDiff ℝ ∞ fun x ↦ iteratedFDeriv ℝ n (f x) y := by
  induction n generalizing G with
  | zero =>
    have h := (continuousMultilinearCurryFin0 ℝ Space G).symm.contDiff (n := ∞).comp
      (hf.comp (contDiff_id.prodMk (contDiff_const (c := y))))
    exact h
  | succ n ih =>
    have h := (continuousMultilinearCurryRightEquiv' ℝ n Space G).symm.contDiff (n := ∞).comp
      (ih (slotCov_contDiff_fderiv_right hf))
    have he : (fun x ↦ iteratedFDeriv ℝ (n + 1) (f x) y) =
        (continuousMultilinearCurryRightEquiv' ℝ n Space G).symm ∘
          fun x ↦ iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (f x) y) y := by
      funext x
      rw [iteratedFDeriv_succ_eq_comp_right]
      rfl
    rw [he]
    exact h

private theorem slotCov_differentiableAt_jet_apply {f : Space → Space → G}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (n : ℕ) (x y : Space) (m : Fin n → Space) :
    DifferentiableAt ℝ (fun x' ↦ iteratedFDeriv ℝ n (f x') y m) x := by
  have hd := ((slotCov_contDiff_jet hf n y).differentiable (by simp)) x
  have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ Space) G m).hasFDerivAt.comp x
    hd.hasFDerivAt
  exact h.differentiableAt

/-- Interchange of a spatial jet with one covector derivative, evaluated on vectors. -/
theorem slotCov_iteratedFDeriv_fderiv_apply {f : Space → Space → G}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (n : ℕ) (x y e : Space) (m : Fin n → Space) :
    iteratedFDeriv ℝ n (fun y' ↦ fderiv ℝ (fun x' ↦ f x' y') x) y m e =
      fderiv ℝ (fun x' ↦ iteratedFDeriv ℝ n (f x') y m) x e := by
  induction n generalizing G with
  | zero => simp only [iteratedFDeriv_zero_apply]
  | succ n ih =>
    let g (x y : Space) : Space →L[ℝ] G := fderiv ℝ (f x) y
    have hg : ContDiff ℝ ∞ (Function.uncurry g) := slotCov_contDiff_fderiv_right hf
    let T (y' : Space) : Space →L[ℝ] Space →L[ℝ] G :=
      fderiv ℝ (fun y'' ↦ fderiv ℝ (fun x' ↦ f x' y'') x) y'
    let S (y' : Space) : Space →L[ℝ] Space →L[ℝ] G := fderiv ℝ (fun x' ↦ g x' y') x
    let v := m (Fin.last n)
    have hS : ContDiff ℝ ∞ S :=
      (slotCov_contDiff_fderiv_left hg).comp (contDiff_const.prodMk contDiff_id)
    have hT : ContDiff ℝ ∞ T :=
      ((slotCov_contDiff_fderiv_left hf).comp
        (contDiff_const.prodMk contDiff_id)).fderiv_right (m := ∞) (by simp)
    have hn : ((n : ℕ) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
    have hTS : iteratedFDeriv ℝ n T y (Fin.init m) v e = iteratedFDeriv ℝ n S y (Fin.init m) e v := by
      rw [← iteratedFDeriv_clm_apply_const_apply hT hn,
        ← iteratedFDeriv_clm_apply_const_apply (hT.clm_apply contDiff_const) hn,
        ← iteratedFDeriv_clm_apply_const_apply hS hn,
        ← iteratedFDeriv_clm_apply_const_apply (hS.clm_apply contDiff_const) hn]
      congr 2
      funext y'
      exact slotCov_mixed_symm hf x y' e v
    rw [iteratedFDeriv_succ_apply_right]
    refine hTS.trans ?_
    change iteratedFDeriv ℝ n (fun y' ↦ fderiv ℝ (fun x' ↦ g x' y') x) y (Fin.init m) e
      (m (Fin.last n)) = _
    rw [ih hg]
    have hd : DifferentiableAt ℝ (fun x' ↦ iteratedFDeriv ℝ n (g x') y (Fin.init m)) x :=
      slotCov_differentiableAt_jet_apply hg n x y _
    have h := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (m (Fin.last n)) x)).fderiv
    simp only [iteratedFDeriv_succ_apply_right]
    have hv := congrArg (fun L : Space →L[ℝ] G ↦ L e) h
    simpa using hv.symm

private theorem slotCov_fderiv_jet_apply {f : Space → Space → G}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (n : ℕ) (x y e : Space) (m : Fin n → Space) :
    fderiv ℝ (fun x' ↦ iteratedFDeriv ℝ n (f x') y m) x e =
      fderiv ℝ (fun x' ↦ iteratedFDeriv ℝ n (f x') y) x e m := by
  have hd := ((slotCov_contDiff_jet hf n y).differentiable (by simp)) x
  have h := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ Space) G m).hasFDerivAt.comp x
    hd.hasFDerivAt).fderiv
  exact congrArg (fun L : Space →L[ℝ] G ↦ L e) h

/-- One covector derivative: the spatial jets of the derivative are bounded by the
derivative of the spatial jets. -/
theorem norm_slotCov_iteratedFDeriv_fderiv_le {f : Space → Space → G}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (n : ℕ) (x y : Space) :
    ‖iteratedFDeriv ℝ n (fun y' ↦ fderiv ℝ (fun x' ↦ f x' y') x) y‖ ≤
      ‖iteratedFDeriv ℝ 1 (fun x' ↦ iteratedFDeriv ℝ n (f x') y) x‖ := by
  rw [norm_iteratedFDeriv_one]
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e ↦ ?_
  rw [slotCov_iteratedFDeriv_fderiv_apply hf, slotCov_fderiv_jet_apply hf]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _)
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq ?_
  exact mul_right_comm _ _ _

/-- Two covector derivatives: the spatial jets of the second derivative are bounded
by the second derivative of the spatial jets. -/
theorem norm_slotCov_iteratedFDeriv_fderiv_fderiv_le {f : Space → Space → G}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (n : ℕ) (x y : Space) :
    ‖iteratedFDeriv ℝ n (fun y' ↦ fderiv ℝ (fderiv ℝ (fun x' ↦ f x' y')) x) y‖ ≤
      ‖iteratedFDeriv ℝ 2 (fun x' ↦ iteratedFDeriv ℝ n (f x') y) x‖ := by
  let g (x y : Space) : Space →L[ℝ] G := fderiv ℝ (fun x' ↦ f x' y) x
  have hg : ContDiff ℝ ∞ (Function.uncurry g) := slotCov_contDiff_fderiv_left hf
  let j (x : Space) := iteratedFDeriv ℝ n (f x) y
  have hj : ContDiff ℝ ∞ j := slotCov_contDiff_jet hf n y
  have hj' : Differentiable ℝ (fderiv ℝ j) :=
    (hj.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  change ‖iteratedFDeriv ℝ n (fun y' ↦ fderiv ℝ (fun x' ↦ g x' y') x) y‖ ≤ ‖iteratedFDeriv ℝ 2 j x‖
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e' ↦ ?_
  have hkey : iteratedFDeriv ℝ n (fun y' ↦ fderiv ℝ (fun x' ↦ g x' y') x) y m e e' =
      fderiv ℝ (fderiv ℝ j) x e e' m := by
    rw [slotCov_iteratedFDeriv_fderiv_apply hg]
    have hd : DifferentiableAt ℝ (fun x' ↦ iteratedFDeriv ℝ n (g x') y m) x :=
      slotCov_differentiableAt_jet_apply hg n x y _
    have h := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const e' x)).fderiv
    have hv := congrArg (fun L : Space →L[ℝ] G ↦ L e) h
    have he : (fun x' ↦ iteratedFDeriv ℝ n (g x') y m e') = fun x' ↦ fderiv ℝ j x' e' m := by
      funext x'
      rw [slotCov_iteratedFDeriv_fderiv_apply hf, slotCov_fderiv_jet_apply hf]
    have h₂ := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ Space) G m).hasFDerivAt.comp x
      ((hj' x).hasFDerivAt.clm_apply (hasFDerivAt_const e' x))).fderiv
    have hv₂ := congrArg (fun L : Space →L[ℝ] G ↦ L e) h₂
    rw [he] at hv
    have hv₃ := hv.symm.trans hv₂
    simpa using hv₃
  have htwo : fderiv ℝ (fderiv ℝ j) x e e' = iteratedFDeriv ℝ 2 j x ![e, e'] := by
    rw [iteratedFDeriv_two_apply]
    rfl
  rw [hkey, htwo]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (ContinuousMultilinearMap.le_opNorm _ _)
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end NLW
