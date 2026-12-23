module

public import NLW.Angular.InwardSignMean
public import NLW.Angular.LayerEquation
public import NLW.Angular.InverseEquation
public import NLW.Acoustic.NullCoordinates

import NLW.Angular.FrameSupport
import NLW.Angular.SphericalGreen
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Exact round equation on the corrected moving section -/

public section

open scoped BigOperators ContDiff

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pair two tangential differentials with the inverse metric of the round
projection chart, using the lifted coordinate directions at the evaluation point. -/
@[expose] noncomputable def inwardRoundPairing (J : ℝ) (B U : E → ℝ)
    (x Y₁ Y₂ Yᵣ : E) : ℝ :=
  fderiv ℝ B x Y₁ * fderiv ℝ U x Y₁ + fderiv ℝ B x Y₂ * fderiv ℝ U x Y₂ -
    (J ^ 2)⁻¹ * (fderiv ℝ B x Yᵣ * fderiv ℝ U x Yᵣ)

/-- The product rule for the round flux separates the full graph Laplacian
from the first-order pairing with the projection cometric. -/
theorem inwardRoundFluxDiv_eq_mul_laplacian_add_pairing {B U : E → ℝ} {x : E}
    (hB : ContDiffAt ℝ 2 B x) (hU : DifferentiableAt ℝ U x)
    (J ε : ℝ) (Y₁ Y₂ Yᵣ : E) :
    inwardRoundFluxDiv J ε U B x Y₁ Y₂ Yᵣ =
      U x * inwardRoundLaplacian J ε B x Y₁ Y₂ Yᵣ +
        inwardRoundPairing J B U x Y₁ Y₂ Yᵣ := by
  have hflux (Y : E) : fderiv ℝ (fun z => U z * fderiv ℝ B z Y) x Y =
      U x * graphSecond B x Y + fderiv ℝ B x Y * fderiv ℝ U x Y := by
    have hd : DifferentiableAt ℝ (fun z => fderiv ℝ B z Y) x :=
      (hB.fderiv_right_succ (n := 1)).differentiableAt_one.clm_apply
        (differentiableAt_const Y)
    rw [fderiv_fun_mul hU hd]
    rfl
  simp only [inwardRoundFluxDiv, inwardRoundLaplacian, inwardRoundPairing, hflux]
  ring

private theorem fderiv_layer_div_sub {f g : E → ℝ} {x : E} (Y : E) {c : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hc : c ≠ 0) :
    fderiv ℝ f x Y - fderiv ℝ g x Y =
      c * fderiv ℝ (fun y => (f y - g y) / c) x Y := by
  simp only [div_eq_mul_inv]
  rw [fderiv_mul_const (c := fun y => f y - g y) (hf.sub hg), fderiv_fun_sub hf hg]
  change _ = c * (c⁻¹ * (fderiv ℝ f x Y - fderiv ℝ g x Y))
  rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

private theorem graphSecond_layer_div_sub {f g : E → ℝ} {x : E} (Y : E) {c : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hc : c ≠ 0) :
    graphSecond f x Y - graphSecond g x Y =
      c * graphSecond (fun y => (f y - g y) / c) x Y := by
  have htrace : (fun y => fderiv ℝ (fun w => (f w - g w) / c) y Y) =
      fun y => (fderiv ℝ f y Y - fderiv ℝ g y Y) / c := by
    funext y
    exact (eq_div_iff hc).2
      (by rw [mul_comm, ← fderiv_layer_div_sub Y
        (hf.differentiable (by simp) y) (hg.differentiable (by simp) y) hc])
  have hdiff {k : E → ℝ} (hk : ContDiff ℝ 2 k) :
      DifferentiableAt ℝ (fun y => fderiv ℝ k y Y) x :=
    (hk.contDiffAt.fderiv_right_succ (n := 1)).differentiableAt_one.clm_apply
      (differentiableAt_const Y)
  unfold graphSecond
  rw [htrace]
  exact fderiv_layer_div_sub Y (hdiff hf) (hdiff hg) hc

private theorem inwardRoundLaplacian_layer_div_sub {f g : E → ℝ} {x : E} {c : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hc : c ≠ 0)
    (J ε : ℝ) (Y₁ Y₂ Yᵣ : E) :
    inwardRoundLaplacian J ε f x Y₁ Y₂ Yᵣ - inwardRoundLaplacian J ε g x Y₁ Y₂ Yᵣ =
      c * inwardRoundLaplacian J ε (fun y => (f y - g y) / c) x Y₁ Y₂ Yᵣ := by
  have hd (Y : E) := eq_add_of_sub_eq (graphSecond_layer_div_sub (x := x) Y hf hg hc)
  have hfirst := eq_add_of_sub_eq (fderiv_layer_div_sub Yᵣ (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x) hc)
  simp only [inwardRoundLaplacian, hd, hfirst]
  ring

/-- The exact round layer equation at fixed section parameter. The curvature
coefficient uses the round Laplacian of the corrected graph, including its
first-order drift. The two fixed-normal residuals have opposite signs. -/
theorem inward_round_graph_layer_equation {G Gin R Rin : ℝ × E → ℝ} {B : ℝ → E → ℝ}
    (hG : ContDiff ℝ 2 G) (hGin : ContDiff ℝ 2 Gin)
    (hR : ContDiff ℝ 1 R) (hRin : ContDiff ℝ 1 Rin)
    (hGR : ∀ p, R p = 2 * fderiv ℝ G p (1, 0))
    (hGinRin : ∀ p, Rin p = 2 * fderiv ℝ Gin p (1, 0))
    {ε r dB : ℝ} (J L : ℝ) (x D₀ Y₁ Y₂ Yᵣ : E)
    (hB : ContDiff ℝ 2 (B r))
    (hBr : HasDerivAt (fun t => B t x) (-(ε ^ 2) * dB) r)
    (hε : ε ≠ 0) (hdB : dB ≠ 0) (hU : R (B r x, x) ≠ 0)
    (hUin : Rin (B r x, x) ≠ 0) :
    let P := fun y => (B r y, y)
    let U := R ∘ P
    let Uin := Rin ∘ P
    let u := fun y => (Uin y - U y) / ε ^ 2
    let h := fun y => (G (P y) - Gin (P y)) / ε ^ 4
    let ur := deriv (fun t => (Rin (B t x, x) - R (B t x, x)) / ε ^ 2) r
    let Ein := inwardRoundTilt J ε (Uin x) (B r) x D₀ Y₁ Y₂ Yᵣ
    let A := -Ein / ε ^ 2 + u x / (Uin x * U x)
    let V := fderiv ℝ u x D₀ / ε -
      inwardRoundPairing J (B r) u x Y₁ Y₂ Yᵣ / (2 * ε ^ 2)
    let c := dB * (-inwardRoundLaplacian J ε (B r) x Y₁ Y₂ Yᵣ / (4 * ε ^ 2) +
      fderiv ℝ Rin (P x) (1, 0) / (Uin x * U x))
    let residual := fun (F S : ℝ × E → ℝ) =>
      flatGraphResidual ε (B r x) (S (P x)) (fderiv ℝ S (P x) (1, 0)) L
        (fderiv ℝ S (P x) (0, D₀))
        (inwardRoundLaplacian J ε F (P x) (0, Y₁) (0, Y₂) (0, Yᵣ))
    A * ur + dB * V - dB / 2 * inwardRoundLaplacian J ε h x Y₁ Y₂ Yᵣ + c * u x =
      dB / ε ^ 2 * residual Gin Rin - dB / ε ^ 2 * residual G R := by
  intro P U Uin u h ur Ein A V c residual
  have hP : ContDiff ℝ 2 P := hB.prodMk contDiff_id
  have hUd : DifferentiableAt ℝ U x :=
    (hR.comp (hP.of_le (by simp))).differentiable one_ne_zero x
  have hUind : DifferentiableAt ℝ Uin x :=
    (hRin.comp (hP.of_le (by simp))).differentiable one_ne_zero x
  have hu : Uin x - U x = ε ^ 2 * u x :=
    ((eq_div_iff (pow_ne_zero 2 hε)).1 (rfl : u x = _)).symm.trans (mul_comm _ _)
  have hdu (Y : E) : fderiv ℝ Uin x Y - fderiv ℝ U x Y = ε ^ 2 * fderiv ℝ u x Y :=
    fderiv_layer_div_sub Y hUind hUd (pow_ne_zero 2 hε)
  have hpair : inwardRoundPairing J (B r) Uin x Y₁ Y₂ Yᵣ -
      inwardRoundPairing J (B r) U x Y₁ Y₂ Yᵣ =
        ε ^ 2 * inwardRoundPairing J (B r) u x Y₁ Y₂ Yᵣ := by
    simp only [inwardRoundPairing, eq_add_of_sub_eq (hdu Y₁), eq_add_of_sub_eq (hdu Y₂),
      eq_add_of_sub_eq (hdu Yᵣ)]
    ring
  have hlap : inwardRoundLaplacian J ε (G ∘ P) x Y₁ Y₂ Yᵣ -
      inwardRoundLaplacian J ε (Gin ∘ P) x Y₁ Y₂ Yᵣ =
        ε ^ 4 * inwardRoundLaplacian J ε h x Y₁ Y₂ Yᵣ :=
    inwardRoundLaplacian_layer_div_sub (hG.comp hP) (hGin.comp hP)
      (pow_ne_zero 4 hε) J ε Y₁ Y₂ Yᵣ
  have hrad : fderiv ℝ R (P x) (1, 0) - fderiv ℝ Rin (P x) (1, 0) = ur / dB :=
    layer_radial_velocity_difference hBr (hR.differentiable one_ne_zero _)
      (hRin.differentiable one_ne_zero _) hε hdB
  let Et := inwardRoundTilt J ε (U x) (B r) x D₀ Y₁ Y₂ Yᵣ
  have htilt : Et - Ein = -(ε ^ 2) * u x / (Uin x * U x) := by
    calc
      _ = (Uin x)⁻¹ - (U x)⁻¹ := by
        simp only [Et, Ein, inwardRoundTilt, one_div]
        ring
      _ = _ := by rw [inv_sub_inv (show Uin x ≠ 0 from hUin) (show U x ≠ 0 from hU), ← neg_sub (Uin x) (U x), hu, neg_mul]
  have hsub := congrArg₂ (· - ·)
    (inward_round_graph_identity hGin hRin hB hGinRin J ε L x D₀ Y₁ Y₂ Yᵣ)
    (inward_round_graph_identity hG hR hB hGR J ε L x D₀ Y₁ Y₂ Yᵣ)
  change residual Gin Rin - residual G R =
    (Ein * fderiv ℝ Rin (P x) (1, 0) + fderiv ℝ Uin x D₀ / ε + 2 * L +
      inwardRoundLaplacian J ε (Gin ∘ P) x Y₁ Y₂ Yᵣ / (2 * ε ^ 2) +
      Uin x * inwardRoundLaplacian J ε (B r) x Y₁ Y₂ Yᵣ / (4 * ε ^ 2) -
      inwardRoundFluxDiv J ε Uin (B r) x Y₁ Y₂ Yᵣ / (2 * ε ^ 2)) -
    (Et * fderiv ℝ R (P x) (1, 0) + fderiv ℝ U x D₀ / ε + 2 * L +
      inwardRoundLaplacian J ε (G ∘ P) x Y₁ Y₂ Yᵣ / (2 * ε ^ 2) +
      U x * inwardRoundLaplacian J ε (B r) x Y₁ Y₂ Yᵣ / (4 * ε ^ 2) -
      inwardRoundFluxDiv J ε U (B r) x Y₁ Y₂ Yᵣ / (2 * ε ^ 2)) at hsub
  rw [inwardRoundFluxDiv_eq_mul_laplacian_add_pairing hB.contDiffAt hUind,
    inwardRoundFluxDiv_eq_mul_laplacian_add_pairing hB.contDiffAt hUd] at hsub
  change ((-Ein / ε ^ 2 + u x / (Uin x * U x)) * ur + dB *
      (fderiv ℝ u x D₀ / ε - inwardRoundPairing J (B r) u x Y₁ Y₂ Yᵣ / (2 * ε ^ 2)) -
      dB / 2 * inwardRoundLaplacian J ε h x Y₁ Y₂ Yᵣ +
      dB * (-inwardRoundLaplacian J ε (B r) x Y₁ Y₂ Yᵣ / (4 * ε ^ 2) +
        fderiv ℝ Rin (P x) (1, 0) / (Uin x * U x)) * u x) = _
  rw [← mul_sub, hsub, eq_add_of_sub_eq htilt, eq_add_of_sub_eq hrad,
    eq_add_of_sub_eq (hdu D₀), eq_add_of_sub_eq hlap, eq_add_of_sub_eq hpair,
    eq_add_of_sub_eq hu]
  field_simp
  ring


private theorem inwardRoundLaplacian_mul {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (J ε : ℝ) (Y₁ Y₂ Yᵣ : E) :
    inwardRoundLaplacian J ε (fun z => f z * g z) x Y₁ Y₂ Yᵣ =
      f x * inwardRoundLaplacian J ε g x Y₁ Y₂ Yᵣ +
      g x * inwardRoundLaplacian J ε f x Y₁ Y₂ Yᵣ +
      2 * inwardRoundPairing J f g x Y₁ Y₂ Yᵣ := by
  have hd {k : E → ℝ} {z : E} (hk : ContDiffAt ℝ 2 k z) :
      DifferentiableAt ℝ k z := hk.differentiableAt (by simp)
  have hfirst {z : E} (hfz : ContDiffAt ℝ 2 f z) (hgz : ContDiffAt ℝ 2 g z) (Y : E) :
      fderiv ℝ (fun w => f w * g w) z Y =
        f z * fderiv ℝ g z Y + g z * fderiv ℝ f z Y := by
    rw [fderiv_fun_mul (hd hfz) (hd hgz)]
    rfl
  have hsecond (Y : E) : graphSecond (fun z => f z * g z) x Y =
      f x * graphSecond g x Y + g x * graphSecond f x Y +
        2 * (fderiv ℝ f x Y * fderiv ℝ g x Y) := by
    have hnear : (fun z => fderiv ℝ (fun w => f w * g w) z Y) =ᶠ[nhds x]
        (fun z => f z * fderiv ℝ g z Y + g z * fderiv ℝ f z Y) := by
      filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z hfz hgz
      exact hfirst hfz hgz Y
    have hdir {k : E → ℝ} (hk : ContDiffAt ℝ 2 k x) :
        DifferentiableAt ℝ (fun z => fderiv ℝ k z Y) x :=
      (hk.fderiv_right_succ (n := 1)).differentiableAt_one.clm_apply
        (differentiableAt_const Y)
    unfold graphSecond
    have hfg : DifferentiableAt ℝ (fun z => f z * fderiv ℝ g z Y) x :=
      (hd hf).mul (hdir hg)
    have hgf : DifferentiableAt ℝ (fun z => g z * fderiv ℝ f z Y) x :=
      (hd hg).mul (hdir hf)
    rw [hnear.fderiv_eq, fderiv_fun_add hfg hgf,
      fderiv_fun_mul (hd hf) (hdir hg), fderiv_fun_mul (hd hg) (hdir hf)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  simp only [inwardRoundLaplacian, hsecond, hfirst hf hg, inwardRoundPairing]
  ring

private theorem sphereLaplacian_restrict_mul {f g : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (y : UnitSphere) :
    sphereLaplacian (fun z => f (z : Space) * g (z : Space)) y =
      f y * sphereLaplacian (fun z => g (z : Space)) y +
      g y * sphereLaplacian (fun z => f (z : Space)) y +
      ∑ i : Fin 3, ∑ j : Fin 3, angularDerivative i j f y * angularDerivative i j g y := by
  have hmul (i j : Fin 3) :
      angularDerivative i j (fun z => f z * g z) =
        fun z => f z * angularDerivative i j g z + g z * angularDerivative i j f z := by
    funext z
    exact angularDerivative_mul i j (hf.differentiable (by simp) z)
      (hg.differentiable (by simp) z)
  have htwo (i j : Fin 3) :
      angularDerivative i j (angularDerivative i j (fun z => f z * g z)) y =
        f y * angularDerivative i j (angularDerivative i j g) y +
        g y * angularDerivative i j (angularDerivative i j f) y +
        2 * (angularDerivative i j f y * angularDerivative i j g y) := by
    have hf' := contDiff_angular_derivative hf i j
    have hg' := contDiff_angular_derivative hg i j
    rw [hmul]
    have hl : DifferentiableAt ℝ (fun z => f z * angularDerivative i j g z) (y : Space) :=
      (hf.mul hg').differentiable (by simp) _
    have hr : DifferentiableAt ℝ (fun z => g z * angularDerivative i j f z) (y : Space) :=
      (hg.mul hf').differentiable (by simp) _
    have hadd : angularDerivative i j (fun z => f z * angularDerivative i j g z +
        g z * angularDerivative i j f z) y =
        angularDerivative i j (fun z => f z * angularDerivative i j g z) y +
        angularDerivative i j (fun z => g z * angularDerivative i j f z) y := by
      exact congrArg (fun D : Space →L[ℝ] ℝ =>
        D ((y : Space) i • EuclideanSpace.basisFun (Fin 3) ℝ j -
          (y : Space) j • EuclideanSpace.basisFun (Fin 3) ℝ i))
        (fderiv_fun_add hl hr)
    rw [hadd]
    rw [angularDerivative_mul i j (hf.differentiable (by simp) _) (hg'.differentiable (by simp) _),
      angularDerivative_mul i j (hg.differentiable (by simp) _) (hf'.differentiable (by simp) _)]
    ring
  have hrestrict {k : Space → ℝ} (hk : ContDiff ℝ ∞ k) (i j : Fin 3) :
      sphereAngularDerivative i j (sphereAngularDerivative i j (fun z => k (z : Space))) y =
        angularDerivative i j (angularDerivative i j k) y := by
    rw [funext (sphereAngularDerivative_restrict hk i j)]
    exact sphereAngularDerivative_restrict (contDiff_angular_derivative hk i j) i j y
  simp only [sphereLaplacian, hrestrict (hf.mul hg), hrestrict hf, hrestrict hg, htwo,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- In the physical projection chart the pairing is the scaled intrinsic
rotation pairing. The factor one half counts each rotation plane once. -/
theorem inwardRoundPairing_eq_sphereAngularDerivative {f g : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p y : UnitSphere) {J : ℝ}
    (hJ : 0 < J) (hy : J * dist y p < J) :
    let x := frameProjection p (J • (y : Space))
    let F := fun w => f (J⁻¹ • frameChart p J w)
    let G := fun w => g (J⁻¹ • frameChart p J w)
    inwardRoundPairing J F G x (1, 0) (0, 1) x =
      (J ^ 2)⁻¹ * (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        sphereAngularDerivative i j (fun z => f (z : Space)) y *
        sphereAngularDerivative i j (fun z => g (z : Space)) y := by
  intro x F G
  have hhem : J • (y : Space) ∈ frameChartHemisphere p J := by
    apply mem_frameChartHemisphere_of_dist_lt hJ p (sphereDilation hJ y)
    rwa [dist_sphereDilation hJ y p]
  have hchart : J⁻¹ • frameChart p J x = (y : Space) := by
    rw [show frameChart p J x = J • (y : Space) from frameChart_frameProjection hhem,
      inv_smul_smul₀ hJ.ne']
  have hlocal {k : Space → ℝ} (hk : ContDiff ℝ ∞ k) :
      ContDiffAt ℝ 2 (fun w => k (J⁻¹ • frameChart p J w)) x :=
    (hk.of_le (by simp)).contDiffAt.comp x
      ((contDiffAt_frameChart p (frameProjection_mem_disk hhem)).const_smul _)
  have hprod := inwardRoundLaplacian_mul (hlocal hf) (hlocal hg) J 1 (1, 0) (0, 1) x
  change inwardRoundLaplacian J 1 (fun w => F w * G w) x (1, 0) (0, 1) x =
    F x * inwardRoundLaplacian J 1 G x (1, 0) (0, 1) x +
    G x * inwardRoundLaplacian J 1 F x (1, 0) (0, 1) x +
    2 * inwardRoundPairing J F G x (1, 0) (0, 1) x at hprod
  rw [show F x = f y from congrArg f hchart, show G x = g y from congrArg g hchart,
    inwardRoundLaplacian_eq_sphereLaplacian (hf.mul hg) p y hJ hy,
    inwardRoundLaplacian_eq_sphereLaplacian hf p y hJ hy,
    inwardRoundLaplacian_eq_sphereLaplacian hg p y hJ hy, sphereLaplacian_restrict_mul hf hg] at hprod
  simp only [sphereAngularDerivative_restrict hf, sphereAngularDerivative_restrict hg]
  linear_combination -hprod / 2


private theorem round_chart_pullback_jets {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (p y : UnitSphere) {J : ℝ} (hJ : 0 < J) (x : E) (T : (ℝ × ℝ) →L[ℝ] E) (ε : ℝ) :
    let z := frameProjection p (J • (y : Space))
    let F := fun w : Space => f (T (frameProjection p (J • w)) + (x - T z))
    let v := fun w => F (J⁻¹ • frameChart p J w)
    ∀ d : ℝ × ℝ, fderiv ℝ f x (ε • T d) = ε * fderiv ℝ v z d ∧
      graphSecond f x (ε • T d) = ε ^ 2 * graphSecond v z d := by
  intro z F v d
  let A := fun w => T w + (x - T z)
  have hAz : A z = x := by
    change T z + (x - T z) = x
    rw [← add_sub_assoc, add_sub_cancel_left]
  have hv : v = f ∘ A := by
    funext w
    simp only [v, F, smul_inv_smul₀ hJ.ne', frameProjection_frameChart, Function.comp_apply, A]
  have hA (w : ℝ × ℝ) : HasFDerivAt A T w := T.hasFDerivAt.add_const _
  have hcomp {k : E → ℝ} {w : ℝ × ℝ} (hk : DifferentiableAt ℝ k (A w)) :
      fderiv ℝ (k ∘ A) w d = fderiv ℝ k (A w) (T d) :=
    congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L d)
      (hk.hasFDerivAt.comp w (hA w)).fderiv
  have hdir (q : E) : ContDiff ℝ 1 (fun w => fderiv ℝ f w q) :=
    (hf.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hvfirst : (fun w => fderiv ℝ v w d) = (fun w => fderiv ℝ f w (T d)) ∘ A := by
    funext w
    rw [hv, hcomp (hf.differentiable (by simp) (A w))]
    rfl
  have hsecond : graphSecond v z d = graphSecond f x (T d) := by
    rw [graphSecond, hvfirst, hcomp ((hdir (T d)).differentiable one_ne_zero (A z)), hAz]
    rfl
  constructor
  · rw [map_smul, smul_eq_mul, hv, hcomp (hf.differentiable (by simp) (A z)), hAz]
  · rw [hsecond]
    have hscale : (fun w => fderiv ℝ f w (ε • T d)) =
        fun w => ε * fderiv ℝ f w (T d) := by
      simp only [map_smul, smul_eq_mul]
    unfold graphSecond
    rw [hscale, fderiv_const_mul ((hdir (T d)).differentiable one_ne_zero x),
      smul_apply, smul_eq_mul, map_smul, smul_eq_mul]
    ring

/-- At a fixed original angle, an affine chart lift gives the scaled
spherical Laplacian. Its scale is the inverse square of the physical
radius J / ε. The linear part of the lift can include the phase shear. -/
theorem inwardRoundLaplacian_lift_eq_scaled_sphereLaplacian {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (p y : UnitSphere) {J : ℝ}
    (hJ : 0 < J) (hy : J * dist y p < J) (x : E) (T : (ℝ × ℝ) →L[ℝ] E) (ε : ℝ) :
    let z := frameProjection p (J • (y : Space))
    let F := fun w : Space => f (T (frameProjection p (J • w)) + (x - T z))
    inwardRoundLaplacian J ε f x (ε • T (1, 0)) (ε • T (0, 1)) (ε • T z) =
      ε ^ 2 * (J ^ 2)⁻¹ * sphereLaplacian (fun w => F (w : Space)) y := by
  intro z F
  have hF : ContDiff ℝ ∞ F :=
    hf.comp ((T.contDiff.comp ((contDiff_frameProjection p).comp
      (contDiff_id.const_smul J))).add contDiff_const)
  have hjet := round_chart_pullback_jets (hf.of_le (by simp)) p y hJ x T ε
  calc
    _ = ε ^ 2 * inwardRoundLaplacian J 1 (fun w => F (J⁻¹ • frameChart p J w))
        z (1, 0) (0, 1) z := by
      simp only [inwardRoundLaplacian, (hjet (1, 0)).2, (hjet (0, 1)).2, (hjet z).2, (hjet z).1]
      ring
    _ = _ := by rw [inwardRoundLaplacian_eq_sphereLaplacian hF p y hJ hy, mul_assoc]

/-- The first-order transport pairing after the same affine lift is the
intrinsic rotation pairing with both rotations scaled by ε / J. -/
theorem inwardRoundPairing_lift_eq_scaled_sphereAngularDerivative {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p y : UnitSphere) {J : ℝ}
    (hJ : 0 < J) (hy : J * dist y p < J) (x : E) (T : (ℝ × ℝ) →L[ℝ] E) (ε : ℝ) :
    let z := frameProjection p (J • (y : Space))
    let F := fun w : Space => f (T (frameProjection p (J • w)) + (x - T z))
    let G := fun w : Space => g (T (frameProjection p (J • w)) + (x - T z))
    inwardRoundPairing J f g x (ε • T (1, 0)) (ε • T (0, 1)) (ε • T z) =
      ε ^ 2 * (J ^ 2)⁻¹ * (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        sphereAngularDerivative i j (fun w => F (w : Space)) y *
        sphereAngularDerivative i j (fun w => G (w : Space)) y := by
  intro z F G
  have hchart : ContDiff ℝ ∞ (fun w : Space => T (frameProjection p (J • w)) + (x - T z)) :=
    (T.contDiff.comp ((contDiff_frameProjection p).comp
      (contDiff_id.const_smul J))).add contDiff_const
  have hF : ContDiff ℝ ∞ F := hf.comp hchart
  have hG : ContDiff ℝ ∞ G := hg.comp hchart
  have hfjet := round_chart_pullback_jets (hf.of_le (by simp)) p y hJ x T ε
  have hgjet := round_chart_pullback_jets (hg.of_le (by simp)) p y hJ x T ε
  calc
    _ = ε ^ 2 * inwardRoundPairing J (fun w => F (J⁻¹ • frameChart p J w))
        (fun w => G (J⁻¹ • frameChart p J w)) z (1, 0) (0, 1) z := by
      simp only [inwardRoundPairing, (hfjet (1, 0)).1, (hfjet (0, 1)).1, (hfjet z).1,
        (hgjet (1, 0)).1, (hgjet (0, 1)).1, (hgjet z).1]
      ring
    _ = _ := by
      rw [inwardRoundPairing_eq_sphereAngularDerivative hF hG p y hJ hy]
      ring


/-- The residual in the layer equation uses the unscaled physical angular
Laplacian of the fixed-normal slice at radius J. The angular factor ε²
cancels inside each residual before the layer prefactor is applied. -/
theorem inward_round_layer_residual_eq_physical {G R : ℝ × E → ℝ}
    (hG : ContDiff ℝ ∞ G) (p y : UnitSphere) {J ε : ℝ}
    (hJ : 0 < J) (hy : J * dist y p < J) (hε : ε ≠ 0)
    (κ L : ℝ) (x D₀ : E) (T : (ℝ × ℝ) →L[ℝ] E) :
    let z := frameProjection p (J • (y : Space))
    let F := fun w : Space => G (κ, T (frameProjection p (J • w)) + (x - T z))
    flatGraphResidual ε κ (R (κ, x)) (fderiv ℝ R (κ, x) (1, 0)) L
        (fderiv ℝ R (κ, x) (0, D₀))
        (inwardRoundLaplacian J ε G (κ, x) (0, ε • T (1, 0)) (0, ε • T (0, 1)) (0, ε • T z)) =
      fderiv ℝ R (κ, x) (0, D₀) / ε +
        (κ - 1 / R (κ, x)) * fderiv ℝ R (κ, x) (1, 0) +
        2 * L + sphericalLaplaceAtRadius J F y / 2 := by
  intro z F
  let S := (ContinuousLinearMap.inr ℝ ℝ E).comp T
  have hS (w : ℝ × ℝ) : S w = (0, T w) := rfl
  have hdir (w : ℝ × ℝ) : ε • S w = (0, ε • T w) := by
    rw [hS]
    change (ε • (0 : ℝ), ε • T w) = _
    rw [smul_zero]
  have hF : ContDiff ℝ ∞ F :=
    hG.comp (contDiff_const.prodMk ((T.contDiff.comp ((contDiff_frameProjection p).comp
      (contDiff_id.const_smul J))).add contDiff_const))
  have heq (w : Space) :
      S (frameProjection p (J • w)) + ((κ, x) - S z) =
        (κ, T (frameProjection p (J • w)) + (x - T z)) := by
    rw [hS, hS, Prod.mk_sub_mk, Prod.mk_add_mk, sub_zero, zero_add]
  have hlap := inwardRoundLaplacian_lift_eq_scaled_sphereLaplacian hG p y hJ hy (κ, x) S ε
  change inwardRoundLaplacian J ε G (κ, x) (ε • S (1, 0)) (ε • S (0, 1)) (ε • S z) =
    ε ^ 2 * (J ^ 2)⁻¹ * sphereLaplacian
      (fun w => G (S (frameProjection p (J • (w : Space))) + ((κ, x) - S z))) y at hlap
  simp only [heq, hdir] at hlap
  change _ = ε ^ 2 * (J ^ 2)⁻¹ * sphereLaplacian (fun w => F (w : Space)) y at hlap
  rw [flatGraphResidual, hlap, sphereLaplacian_restrict hF, sphericalLaplaceAtRadius]
  congr 1
  field_simp

end NLW
