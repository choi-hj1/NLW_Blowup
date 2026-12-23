module

public import NLW.Angular.MeanDerivative
public import NLW.Angular.SlowSecond

import Mathlib.Algebra.Ring.CharZero
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Integration by parts for angular means

Fixed directional derivatives are skew under torus averaging. At second order,
the same formula and symmetry of mixed derivatives give the skew pairing of
a first directional derivative with a pure second directional derivative.
-/

public section

namespace NLW

variable {F G : ℝ × ℝ → ℝ}

private theorem angularMean_mul_comm (f g : ℝ × ℝ → ℝ) :
    angularMean (fun x => f x * g x) = angularMean (fun x => g x * f x) :=
  congrArg angularMean (funext fun x => mul_comm (f x) (g x))

/-- Integration by parts in a fixed direction for the normalized two-torus mean. -/
theorem angularMean_fderiv_mul_eq_neg {F G : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hF₁ : ∀ x y : ℝ, F (x + 2 * Real.pi, y) = F (x, y))
    (hF₂ : ∀ x y : ℝ, F (x, y + 2 * Real.pi) = F (x, y))
    (hG₁ : ∀ x y : ℝ, G (x + 2 * Real.pi, y) = G (x, y))
    (hG₂ : ∀ x y : ℝ, G (x, y + 2 * Real.pi) = G (x, y))
    (u : ℝ × ℝ) :
    angularMean (fun x => fderiv ℝ F x u * G x) =
      -angularMean (fun x => F x * fderiv ℝ G x u) := by
  have hmean := angularMean_fderiv_eq_zero (f := fun x => F x * G x) (hF.mul hG)
    (fun x y => by rw [hF₁, hG₁]) (fun x y => by rw [hF₂, hG₂]) u
  have hproduct (x : ℝ × ℝ) :
      fderiv ℝ (fun y => F y * G y) x u = fderiv ℝ F x u * G x + F x * fderiv ℝ G x u := by
    rw [fderiv_fun_mul (hF.differentiable one_ne_zero x) (hG.differentiable one_ne_zero x)]
    change F x * fderiv ℝ G x u + G x * fderiv ℝ F x u = _
    rw [mul_comm (G x), add_comm]
  have hF' := (hF.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := u))
  have hG' := (hG.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := u))
  simp_rw [hproduct] at hmean
  rw [angularMean_add (f := fun x => fderiv ℝ F x u * G x)
    (g := fun x => F x * fderiv ℝ G x u)
    (hF'.mul hG.continuous) (hF.continuous.mul hG')] at hmean
  exact eq_neg_of_add_eq_zero_left hmean

private theorem contDiff_fderiv_apply (hF : ContDiff ℝ 2 F) (w : ℝ × ℝ) :
    ContDiff ℝ 1 (fun x => fderiv ℝ F x w) :=
  (hF.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const

private theorem fderiv_apply_periodic_fst
    (hF₁ : ∀ x y : ℝ, F (x + 2 * Real.pi, y) = F (x, y)) (w : ℝ × ℝ) (x y : ℝ) :
    fderiv ℝ F (x + 2 * Real.pi, y) w = fderiv ℝ F (x, y) w := by
  have hp : Function.Periodic F (2 * Real.pi, 0) := by
    rintro ⟨a, b⟩
    simpa only [Prod.mk_add_mk, add_zero] using hF₁ a b
  simpa only [Prod.mk_add_mk, add_zero] using periodic_fderiv_apply hp w (x, y)

private theorem fderiv_apply_periodic_snd
    (hF₂ : ∀ x y : ℝ, F (x, y + 2 * Real.pi) = F (x, y)) (w : ℝ × ℝ) (x y : ℝ) :
    fderiv ℝ F (x, y + 2 * Real.pi) w = fderiv ℝ F (x, y) w := by
  have hp : Function.Periodic F (0, 2 * Real.pi) := by
    rintro ⟨a, b⟩
    simpa only [Prod.mk_add_mk, add_zero] using hF₂ a b
  simpa only [Prod.mk_add_mk, add_zero] using periodic_fderiv_apply hp w (x, y)

private theorem fderiv_fderiv_apply_comm (hF : ContDiff ℝ 2 F) (x u w : ℝ × ℝ) :
    fderiv ℝ (fun y => fderiv ℝ F y u) x w = fderiv ℝ (fun y => fderiv ℝ F y w) x u := by
  have hF' : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.contDiffAt.fderiv_right_succ (n := 1)).differentiableAt_one
  have heval (v : ℝ × ℝ) :
      HasFDerivAt (fun y => fderiv ℝ F y v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ F) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hF'.hasFDerivAt
  rw [(heval u).fderiv, (heval w).fderiv]
  exact (hF.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)).eq w u

/-- Moving one derivative off a pure second directional derivative gives the
negative mean of the product of the two first directional derivatives. -/
theorem angularMean_mul_graphSecond_eq_neg {F G : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 2 G)
    (hF₁ : ∀ x y : ℝ, F (x + 2 * Real.pi, y) = F (x, y))
    (hF₂ : ∀ x y : ℝ, F (x, y + 2 * Real.pi) = F (x, y))
    (hG₁ : ∀ x y : ℝ, G (x + 2 * Real.pi, y) = G (x, y))
    (hG₂ : ∀ x y : ℝ, G (x, y + 2 * Real.pi) = G (x, y))
    (w : ℝ × ℝ) :
    angularMean (fun x => F x * graphSecond G x w) =
      -angularMean (fun x => fderiv ℝ F x w * fderiv ℝ G x w) := by
  rw [angularMean_mul_comm F (fun x => graphSecond G x w)]
  have h := angularMean_fderiv_mul_eq_neg (contDiff_fderiv_apply hG w) hF
    (fderiv_apply_periodic_fst hG₁ w) (fderiv_apply_periodic_snd hG₂ w) hF₁ hF₂ w
  simpa only [graphSecond, mul_comm] using h

/-- The pairing of a first directional derivative with a pure second directional
derivative is skew under interchange of the two periodic functions. -/
theorem angularMean_fderiv_mul_graphSecond_eq_neg {F G : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hF₁ : ∀ x y : ℝ, F (x + 2 * Real.pi, y) = F (x, y))
    (hF₂ : ∀ x y : ℝ, F (x, y + 2 * Real.pi) = F (x, y))
    (hG₁ : ∀ x y : ℝ, G (x + 2 * Real.pi, y) = G (x, y))
    (hG₂ : ∀ x y : ℝ, G (x, y + 2 * Real.pi) = G (x, y))
    (D₀ w : ℝ × ℝ) :
    angularMean (fun x => fderiv ℝ F x D₀ * graphSecond G x w) =
      -angularMean (fun x => fderiv ℝ G x D₀ * graphSecond F x w) := by
  have hFw₁ := fderiv_apply_periodic_fst hF₁ w
  have hFw₂ := fderiv_apply_periodic_snd hF₂ w
  have hGw₁ := fderiv_apply_periodic_fst hG₁ w
  have hGw₂ := fderiv_apply_periodic_snd hG₂ w
  have h :=
    angularMean_fderiv_mul_eq_neg (contDiff_fderiv_apply hF w) (contDiff_fderiv_apply hG w)
      hFw₁ hFw₂ hGw₁ hGw₂ D₀
  rw [angularMean_mul_graphSecond_eq_neg (contDiff_fderiv_apply hF D₀) hG
      (fderiv_apply_periodic_fst hF₁ D₀) (fderiv_apply_periodic_snd hF₂ D₀) hG₁ hG₂ w,
    angularMean_mul_graphSecond_eq_neg (contDiff_fderiv_apply hG D₀) hF
      (fderiv_apply_periodic_fst hG₁ D₀) (fderiv_apply_periodic_snd hG₂ D₀) hF₁ hF₂ w]
  simp_rw [fderiv_fderiv_apply_comm hF _ D₀ w, fderiv_fderiv_apply_comm hG _ D₀ w,
    neg_neg]
  rw [h, neg_neg]
  exact angularMean_mul_comm _ _

/-- The skew pairing of the two directional derivatives vanishes on the diagonal. -/
theorem angularMean_fderiv_mul_graphSecond_eq_zero {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ 2 F)
    (hF₁ : ∀ x y : ℝ, F (x + 2 * Real.pi, y) = F (x, y))
    (hF₂ : ∀ x y : ℝ, F (x, y + 2 * Real.pi) = F (x, y))
    (D₀ w : ℝ × ℝ) :
    angularMean (fun x => fderiv ℝ F x D₀ * graphSecond F x w) = 0 := by
  exact CharZero.eq_neg_self_iff.mp
    (angularMean_fderiv_mul_graphSecond_eq_neg hF hF hF₁ hF₂ hF₁ hF₂ D₀ w)

end NLW
