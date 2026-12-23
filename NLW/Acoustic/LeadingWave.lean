module

public import NLW.Statement
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring

/-! # Wave operator on the leading oscillating profile -/

public section

open Filter InnerProductSpace
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

private theorem oscillator_contDiff_two {P v : ℝ → ℝ} {p : ℕ}
    (hP : ∀ r, HasDerivAt P (v r) r) (hv : ∀ r, HasDerivAt v (-(P r ^ p)) r) :
    ContDiff ℝ 2 P := by
  have hPd : deriv P = v := funext fun r => (hP r).deriv
  have hvd : deriv v = fun r => -(P r ^ p) := funext fun r => (hv r).deriv
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun r => (hP r).continuousAt
  have hvc : ContDiff ℝ 1 v := contDiff_one_iff_deriv.mpr
    ⟨fun r => (hv r).differentiableAt, hvd ▸ (hPc.pow p).neg⟩
  change ContDiff ℝ (1 + 1) P
  rw [contDiff_succ_iff_deriv, hPd]
  exact ⟨fun r => (hP r).differentiableAt, by simp, hvc⟩

private theorem second_iterated_deriv (g : ℝ → ℝ) : iteratedDeriv 2 g = deriv (deriv g) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

private theorem second_deriv_mul_oscillation {A θ P v : ℝ → ℝ} {p : ℕ} {t : ℝ}
    (hA : ContDiffAt ℝ 2 A t) (hθ : ContDiffAt ℝ 2 θ t)
    (hP : ∀ r, HasDerivAt P (v r) r) (hv : ∀ r, HasDerivAt v (-(P r ^ p)) r) :
    deriv (deriv (fun s => A s * P (θ s))) t =
      deriv (deriv A) t * P (θ t) +
      (2 * deriv A t * deriv θ t + A t * deriv (deriv θ) t) * v (θ t) -
      A t * P (θ t) ^ p * deriv θ t ^ 2 := by
  have hPc := (oscillator_contDiff_two hP hv).contDiffAt (x := θ t)
  have hcompC := hPc.comp t hθ
  have hfirst : deriv (P ∘ θ) t = v (θ t) * deriv θ t :=
    ((hP (θ t)).comp t (hθ.differentiableAt (by simp)).hasDerivAt).deriv
  have hsecond : iteratedDeriv 2 (P ∘ θ) t =
      -(P (θ t) ^ p) * deriv θ t ^ 2 + v (θ t) * deriv (deriv θ) t := by
    rw [iteratedDeriv_comp_two hPc hθ, second_iterated_deriv P, second_iterated_deriv θ,
      (hP (θ t)).deriv, show deriv P = v from funext fun r => (hP r).deriv, (hv (θ t)).deriv]
  rw [← second_iterated_deriv]
  change iteratedDeriv 2 (A * (P ∘ θ)) t = _
  rw [iteratedDeriv_mul hA hcompC]
  norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one, hfirst, hsecond,
    second_iterated_deriv A, Function.comp_apply]
  ring

private theorem hasDerivAt_affine_line (x w : Space) (r : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • w) w r := by
  simpa only [one_smul] using ((hasDerivAt_id' r).smul_const w).const_add x

private theorem affine_line_first_deriv {f : Space → ℝ} {x w : Space} {r : ℝ}
    (hf : DifferentiableAt ℝ f (x + r • w)) :
    deriv (fun s : ℝ => f (x + s • w)) r = fderiv ℝ f (x + r • w) w :=
  (hf.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_affine_line x w r)).deriv

private theorem affine_line_second_deriv {f : Space → ℝ} {x w : Space}
    (hf : ContDiffAt ℝ 2 f x) :
    deriv (deriv (fun s : ℝ => f (x + s • w))) 0 = iteratedFDeriv ℝ 2 f x ![w, w] := by
  have hline := hasDerivAt_affine_line x w 0
  have heq : (fun s : ℝ => x + s • w) 0 = x := by simp
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, ContDiffAt ℝ 2 f (x + s • w) := by
    have ht : Tendsto (fun s : ℝ => x + s • w) (𝓝 0) (𝓝 x) := by
      simpa only [heq] using hline.continuousAt.tendsto
    exact ht.eventually (hf.eventually (by simp))
  have hpoint : deriv (fun s : ℝ => f (x + s • w)) =ᶠ[𝓝 0]
      (fun s : ℝ => fderiv ℝ f (x + s • w) w) :=
    hnear.mono fun _ hs => affine_line_first_deriv (hs.differentiableAt (by simp))
  have hdf : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right le_rfl
  have hD := (hdf.differentiableAt (by simp)).hasFDerivAt
  have hlineDf := hD.comp_hasDerivAt_of_eq 0 hline heq.symm
  have heval : HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • w) w)
      (fderiv ℝ (fderiv ℝ f) x w w) 0 := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
      ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt 0 hlineDf)
  rw [(heval.congr_of_eventuallyEq hpoint).deriv]
  change _ = iteratedFDeriv ℝ (1 + 1) f x ![w, w]
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply]
  rfl

private theorem affine_line_smooth {f : Space → ℝ} {x w : Space}
    (hf : ContDiffAt ℝ 2 f x) : ContDiffAt ℝ 2 (fun s : ℝ => f (x + s • w)) 0 := by
  have hline : ContDiff ℝ 2 (fun s : ℝ => x + s • w) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have h : ContDiffAt ℝ 2 f ((fun s : ℝ => x + s • w) 0) := by simpa using hf
  simpa only [Function.comp_def] using h.comp 0 hline.contDiffAt

private theorem affine_line_first_deriv_eq_inner {f : Space → ℝ} {x w : Space}
    (hf : ContDiffAt ℝ 2 f x) :
    deriv (fun s : ℝ => f (x + s • w)) 0 = ⟪gradient f x, w⟫_ℝ := by
  have h : DifferentiableAt ℝ f (x + (0 : ℝ) • w) := by
    simpa using hf.differentiableAt (by simp)
  rw [affine_line_first_deriv h, zero_smul, add_zero, inner_gradient_left]

/-- The spatial Laplacian of the amplitude times the composed oscillator, obtained
by applying the scalar chain rule along each orthonormal direction. -/
theorem laplacian_mul_oscillation {A θ : Space → ℝ} {P v : ℝ → ℝ} {p : ℕ} {x : Space}
    (hA : ContDiffAt ℝ 2 A x) (hθ : ContDiffAt ℝ 2 θ x)
    (hP : ∀ r, HasDerivAt P (v r) r) (hv : ∀ r, HasDerivAt v (-(P r ^ p)) r) :
    Laplacian.laplacian (fun y => A y * P (θ y)) x =
      Laplacian.laplacian A x * P (θ x) +
      (2 * ⟪gradient A x, gradient θ x⟫_ℝ + A x * Laplacian.laplacian θ x) * v (θ x) -
      A x * P (θ x) ^ p * ‖gradient θ x‖ ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let g := fun y => A y * P (θ y)
  have hg : ContDiffAt ℝ 2 g x := hA.mul ((oscillator_contDiff_two hP hv).contDiffAt.comp x hθ)
  have hLapA := congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis A b) x
  have hLapθ := congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis θ b) x
  have hInner : ∑ i, ⟪gradient A x, b i⟫_ℝ * ⟪gradient θ x, b i⟫_ℝ =
      ⟪gradient A x, gradient θ x⟫_ℝ := by
    calc
      _ = ∑ i, ⟪gradient A x, b i⟫_ℝ * ⟪b i, gradient θ x⟫_ℝ :=
        Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (b i) (gradient θ x)]
      _ = _ := b.sum_inner_mul_inner (gradient A x) (gradient θ x)
  have hNorm : ∑ i, ⟪gradient θ x, b i⟫_ℝ ^ 2 = ‖gradient θ x‖ ^ 2 := by
    calc
      _ = ∑ i, ⟪gradient θ x, b i⟫_ℝ * ⟪b i, gradient θ x⟫_ℝ :=
        Finset.sum_congr rfl fun i _ => by simp only [pow_two, real_inner_comm (b i) (gradient θ x)]
      _ = ⟪gradient θ x, gradient θ x⟫_ℝ := b.sum_inner_mul_inner (gradient θ x) (gradient θ x)
      _ = _ := real_inner_self_eq_norm_sq _
  calc
    Laplacian.laplacian g x = ∑ i, iteratedFDeriv ℝ 2 g x ![b i, b i] :=
      congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis g b) x
    _ = ∑ i, (P (θ x) * iteratedFDeriv ℝ 2 A x ![b i, b i] +
        (2 * v (θ x)) * (⟪gradient A x, b i⟫_ℝ * ⟪gradient θ x, b i⟫_ℝ) +
        (v (θ x) * A x) * iteratedFDeriv ℝ 2 θ x ![b i, b i] -
        (A x * P (θ x) ^ p) * ⟪gradient θ x, b i⟫_ℝ ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← affine_line_second_deriv hg, ← affine_line_second_deriv hA,
        ← affine_line_second_deriv hθ]
      change deriv (deriv (fun s : ℝ => A (x + s • b i) * P (θ (x + s • b i)))) 0 = _
      rw [second_deriv_mul_oscillation (affine_line_smooth hA) (affine_line_smooth hθ) hP hv,
        affine_line_first_deriv_eq_inner hA, affine_line_first_deriv_eq_inner hθ]
      simp only [zero_smul, add_zero]
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [← hLapA, ← hLapθ, hInner, hNorm]
      ring

private theorem time_slice_contDiffAt {F : ℝ → Space → ℝ} {t : ℝ} {x : Space}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (t, x)) :
    ContDiffAt ℝ 2 (fun s => F s x) t := by
  have hline : ContDiff ℝ 2 (fun s : ℝ => (s, x)) := contDiff_id.prodMk contDiff_const
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using hF.comp t hline.contDiffAt

private theorem space_slice_contDiffAt {F : ℝ → Space → ℝ} {t : ℝ} {x : Space}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (t, x)) : ContDiffAt ℝ 2 (F t) x := by
  have hline : ContDiff ℝ 2 (fun y : Space => (t, y)) := contDiff_const.prodMk contDiff_id
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using hF.comp x hline.contDiffAt

/-- The pointwise expansion of the defocusing wave operator on the leading
oscillation, using ordinary time derivatives and the spatial Laplacian. -/
theorem leading_oscillation_wave_formula {A θ : ℝ → Space → ℝ} {P v : ℝ → ℝ} {p : ℕ}
    {t : ℝ} {x : Space} (hA : ContDiffAt ℝ 2 (Function.uncurry A) (t, x))
    (hθ : ContDiffAt ℝ 2 (Function.uncurry θ) (t, x))
    (hP : ∀ r, HasDerivAt P (v r) r) (hv : ∀ r, HasDerivAt v (-(P r ^ p)) r) :
    let u := fun (s : ℝ) (y : Space) => A s y * P (θ s y)
    deriv (deriv (u · x)) t - Laplacian.laplacian (u t) x + u t x ^ p =
      (deriv (deriv (A · x)) t - Laplacian.laplacian (A t) x) * P (θ t x) +
      (2 * (deriv (A · x) t * deriv (θ · x) t - ⟪gradient (A t) x, gradient (θ t) x⟫_ℝ) +
        A t x * (deriv (deriv (θ · x)) t - Laplacian.laplacian (θ t) x)) * v (θ t x) +
      (A t x ^ p - A t x * (deriv (θ · x) t ^ 2 - ‖gradient (θ t) x‖ ^ 2)) * P (θ t x) ^ p := by
  dsimp only
  rw [second_deriv_mul_oscillation (time_slice_contDiffAt hA) (time_slice_contDiffAt hθ) hP hv,
    laplacian_mul_oscillation (space_slice_contDiffAt hA) (space_slice_contDiffAt hθ) hP hv,
    mul_pow]
  ring

/-- The eikonal and transport identities leave only the wave operator on the
amplitude in the residual of the leading oscillation. -/
theorem leading_oscillation_wave_cancellation {A θ : ℝ → Space → ℝ} {P v : ℝ → ℝ} {p : ℕ}
    {t : ℝ} {x : Space} (hA : ContDiffAt ℝ 2 (Function.uncurry A) (t, x))
    (hθ : ContDiffAt ℝ 2 (Function.uncurry θ) (t, x))
    (hP : ∀ r, HasDerivAt P (v r) r) (hv : ∀ r, HasDerivAt v (-(P r ^ p)) r)
    (hp : 1 ≤ p)
    (heikonal : A t x ^ (p - 1) = deriv (θ · x) t ^ 2 - ‖gradient (θ t) x‖ ^ 2)
    (htransport :
      2 * (deriv (A · x) t * deriv (θ · x) t - ⟪gradient (A t) x, gradient (θ t) x⟫_ℝ) +
        A t x * (deriv (deriv (θ · x)) t - Laplacian.laplacian (θ t) x) = 0) :
    let u := fun (s : ℝ) (y : Space) => A s y * P (θ s y)
    deriv (deriv (u · x)) t - Laplacian.laplacian (u t) x + u t x ^ p =
      (deriv (deriv (A · x)) t - Laplacian.laplacian (A t) x) * P (θ t x) := by
  have hpow : A t x ^ p = A t x * A t x ^ (p - 1) := calc
    A t x ^ p = A t x ^ ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp]
    _ = _ := pow_succ' _ _
  dsimp only
  rw [leading_oscillation_wave_formula hA hθ hP hv, htransport, ← heikonal, hpow]
  ring

end NLW

end
