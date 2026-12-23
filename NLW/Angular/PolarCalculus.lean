module

public import NLW.Angular.SphereExtension
public import NLW.Angular.HeatPolynomial
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Cartesian differentiation in polar variables

The angular variable is represented by its unit vector in the ambient space.
All differential identities are local at nonzero Cartesian points.
-/

public section

open ContinuousLinearMap Filter InnerProductSpace
open scoped BigOperators ContDiff Topology

namespace NLW

/-- The Cartesian norm has derivative given by pairing with the radial unit vector. -/
theorem hasFDerivAt_norm_eq_innerSL_sphereNormalize {x : Space} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Space => ‖y‖) (innerSL ℝ (sphereNormalize x : Space)) x := by
  have hn := norm_ne_zero_iff.mpr hx
  have hs := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hs
  apply hs.congr_fderiv
  rw [coe_sphereNormalize_of_ne_zero hx, map_smul, ← ofNat_smul_eq_nsmul ℝ 2, smul_smul]
  congr 1
  field_simp

/-- The Cartesian polar pullback has the same local regularity as the joint ambient profile. -/
theorem contDiffAt_polar {n : ℕ∞} {F : ℝ → Space → ℝ} {x : Space} (hx : x ≠ 0)
    (hF : ContDiffAt ℝ n (Function.uncurry F) (‖x‖, (sphereNormalize x : Space))) :
    ContDiffAt ℝ n (fun y : Space => F ‖y‖ (sphereNormalize y : Space)) x :=
  hF.comp x ((contDiffAt_norm ℝ hx).prodMk ((contDiffAt_sphereNormalize hx).of_le (by simp)))

private theorem fderiv_uncurry_apply {F : ℝ → Space → ℝ} {r : ℝ} {w : Space}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (r, w)) (a : ℝ) (v : Space) :
    fderiv ℝ (Function.uncurry F) (r, w) (a, v) =
      deriv (fun s => F s w) r * a + fderiv ℝ (F r) w v := by
  have hr := hF.hasFDerivAt.comp_hasDerivAt r (HasDerivAt.prodMk (hasDerivAt_id r) (hasDerivAt_const r w))
  have hw := hF.hasFDerivAt.comp w ((hasFDerivAt_const r w).prodMk (hasFDerivAt_id w))
  have hsplit : (a, v) = a • ((1 : ℝ), (0 : Space)) + (0, v) := by
    ext <;> simp
  have hr' : deriv (fun s => F s w) r =
      fderiv ℝ (Function.uncurry F) (r, w) (1, 0) := hr.deriv
  have hw' : fderiv ℝ (F r) w = (fderiv ℝ (Function.uncurry F) (r, w)).comp
      ((0 : Space →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space)) := hw.fderiv
  rw [hr', hw']
  change _ = fderiv ℝ (Function.uncurry F) (r, w) (1, 0) * a +
    fderiv ℝ (Function.uncurry F) (r, w) (0, v)
  rw [hsplit, map_add, map_smul, smul_eq_mul, mul_comm a]

/-- The Cartesian Fréchet derivative splits into a radial derivative and an ambient
angular derivative applied to the tangential projection of the increment. -/
theorem fderiv_polar_apply {F : ℝ → Space → ℝ} {x : Space} (hx : x ≠ 0)
    (hF : DifferentiableAt ℝ (Function.uncurry F) (‖x‖, (sphereNormalize x : Space)))
    (v : Space) :
    fderiv ℝ (fun y : Space => F ‖y‖ (sphereNormalize y : Space)) x v =
      deriv (fun s => F s (sphereNormalize x : Space)) ‖x‖ *
        inner ℝ (sphereNormalize x : Space) v +
      ‖x‖⁻¹ * fderiv ℝ (F ‖x‖) (sphereNormalize x : Space)
        (v - inner ℝ (sphereNormalize x : Space) v • (sphereNormalize x : Space)) := by
  have hd := (hF.hasFDerivAt.comp x
    ((hasFDerivAt_norm_eq_innerSL_sphereNormalize hx).prodMk
      (hasFDerivAt_sphereNormalize hx))).fderiv
  rw [show (fun y : Space => F ‖y‖ (sphereNormalize y : Space)) =
    Function.uncurry F ∘ (fun y : Space => (‖y‖, (sphereNormalize y : Space))) from rfl, hd]
  simp only [comp_apply, ContinuousLinearMap.prod_apply, innerSL_apply_apply, smul_apply, sub_apply, id_apply,
    smulRight_apply, fderiv_uncurry_apply hF, map_smul, smul_eq_mul]

/-- The spherical gradient at a unit vector is the tangential projection of the
gradient of the ambient extension. On the sphere of radius J it is scaled by the inverse radius. -/
@[expose] noncomputable def sphericalGradientAt (F : Space → ℝ) (w : UnitSphere) : Space :=
  gradient F w - inner ℝ (w : Space) (gradient F w) • (w : Space)

private theorem inner_gradient_eq_fderiv (F : Space → ℝ) (w v : Space) :
    inner ℝ (gradient F w) v = fderiv ℝ F w v := by
  rw [← toDual_apply_apply, toDual_gradient]

/-- Pairing with the spherical gradient evaluates the ambient differential on
the tangential projection of the increment. -/
theorem inner_sphericalGradientAt (F : Space → ℝ) (w : UnitSphere) (v : Space) :
    inner ℝ (sphericalGradientAt F w) v =
      fderiv ℝ F w (v - inner ℝ (w : Space) v • (w : Space)) := by
  simp only [sphericalGradientAt, inner_sub_left, real_inner_smul_left, map_sub, map_smul,
    smul_eq_mul, ← inner_gradient_eq_fderiv]
  rw [real_inner_comm (gradient F w) (w : Space), mul_comm (inner ℝ (gradient F w) (w : Space))]

/-- The spherical gradient is orthogonal to the radial direction. -/
theorem inner_sphericalGradientAt_self (F : Space → ℝ) (w : UnitSphere) :
    inner ℝ (sphericalGradientAt F w) (w : Space) = 0 := by
  have hw := mem_sphere_zero_iff_norm.mp w.property
  rw [inner_sphericalGradientAt, real_inner_self_eq_norm_sq, hw, one_pow, one_smul,
    sub_self, map_zero]

/-- The Cartesian gradient of the polar pullback decomposes into a radial vector
and the spherical gradient divided by the Cartesian radius. -/
theorem gradient_polar {F : ℝ → Space → ℝ} {x : Space} (hx : x ≠ 0)
    (hF : DifferentiableAt ℝ (Function.uncurry F) (‖x‖, (sphereNormalize x : Space))) :
    gradient (fun y : Space => F ‖y‖ (sphereNormalize y : Space)) x =
      deriv (fun s => F s (sphereNormalize x : Space)) ‖x‖ • (sphereNormalize x : Space) +
        ‖x‖⁻¹ • sphericalGradientAt (F ‖x‖) (sphereNormalize x) := by
  apply (toDual ℝ Space).injective
  ext v
  simp only [toDual_apply_apply, inner_add_left, real_inner_smul_left, inner_sphericalGradientAt]
  rw [inner_gradient_eq_fderiv, fderiv_polar_apply hx hF]

/-- Cartesian gradient pairing in polar variables, with unit-sphere angular derivatives. -/
theorem inner_gradient_polar {F G : ℝ → Space → ℝ} {x : Space} (hx : x ≠ 0)
    (hF : DifferentiableAt ℝ (Function.uncurry F) (‖x‖, (sphereNormalize x : Space)))
    (hG : DifferentiableAt ℝ (Function.uncurry G) (‖x‖, (sphereNormalize x : Space))) :
    inner ℝ (gradient (fun y : Space => F ‖y‖ (sphereNormalize y : Space)) x)
        (gradient (fun y : Space => G ‖y‖ (sphereNormalize y : Space)) x) =
      deriv (fun s => F s (sphereNormalize x : Space)) ‖x‖ *
        deriv (fun s => G s (sphereNormalize x : Space)) ‖x‖ +
      ‖x‖⁻¹ ^ 2 * inner ℝ (sphericalGradientAt (F ‖x‖) (sphereNormalize x))
        (sphericalGradientAt (G ‖x‖) (sphereNormalize x)) := by
  rw [gradient_polar hx hF, gradient_polar hx hG]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_sphericalGradientAt_self, real_inner_self_eq_norm_sq, norm_sphereNormalize, one_pow,
    mul_one, mul_zero, add_zero]
  rw [real_inner_comm (sphericalGradientAt (G ‖x‖) (sphereNormalize x)) (sphereNormalize x : Space),
    inner_sphericalGradientAt_self]
  ring

/-- Cartesian gradient pairing with the angular gradients measured on the sphere of radius J. -/
theorem inner_gradient_polar_scaled {F G : ℝ → Space → ℝ} {x : Space} (hx : x ≠ 0)
    (hF : DifferentiableAt ℝ (Function.uncurry F) (‖x‖, (sphereNormalize x : Space)))
    (hG : DifferentiableAt ℝ (Function.uncurry G) (‖x‖, (sphereNormalize x : Space)))
    {J : ℝ} (hJ : 0 < J) :
    inner ℝ (gradient (fun y : Space => F ‖y‖ (sphereNormalize y : Space)) x)
        (gradient (fun y : Space => G ‖y‖ (sphereNormalize y : Space)) x) =
      deriv (fun s => F s (sphereNormalize x : Space)) ‖x‖ *
        deriv (fun s => G s (sphereNormalize x : Space)) ‖x‖ +
      (J ^ 2 / ‖x‖ ^ 2) * inner ℝ (J⁻¹ • sphericalGradientAt (F ‖x‖) (sphereNormalize x))
        (J⁻¹ • sphericalGradientAt (G ‖x‖) (sphereNormalize x)) := by
  rw [inner_gradient_polar hx hF hG, real_inner_smul_left, real_inner_smul_right]
  field_simp [hJ.ne', norm_ne_zero_iff.mpr hx]

private theorem eventually_ne_zero {x : Space} (hx : x ≠ 0) :
    ∀ᶠ y in 𝓝 x, y ≠ 0 :=
  isOpen_compl_singleton.mem_nhds hx

private theorem eventuallyEq_comp_sphereNormalize {F G : Space → ℝ} {w : UnitSphere}
    (hn : (w : Space) ≠ 0) (h : (fun y : UnitSphere => F y) =ᶠ[𝓝 w] fun y => G y) :
    (fun y : Space => F (sphereNormalize y : Space)) =ᶠ[𝓝 (w : Space)]
      fun y => G (sphereNormalize y : Space) := by
  have hc : ContinuousAt sphereNormalize (w : Space) := by
    apply ContinuousAt.codRestrict
    exact (contDiffAt_sphereNormalize hn).continuousAt
  have ht := hc.tendsto
  rw [sphereNormalize_coe] at ht
  exact ht.eventually h

/-- The spherical gradient depends only on the germ of the extension on the unit sphere. -/
theorem sphericalGradientAt_congr {F G : Space → ℝ} {w : UnitSphere}
    (hF : DifferentiableAt ℝ F (w : Space)) (hG : DifferentiableAt ℝ G (w : Space))
    (h : (fun y : UnitSphere => F y) =ᶠ[𝓝 w] fun y => G y) :
    sphericalGradientAt F w = sphericalGradientAt G w := by
  have hn : (w : Space) ≠ 0 :=
    norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp w.property).trans_ne one_ne_zero)
  have he := eventuallyEq_comp_sphereNormalize hn h
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_sphereNormalize hn (by simpa only [sphereNormalize_coe] using hF),
    fderiv_comp_sphereNormalize hn (by simpa only [sphereNormalize_coe] using hG)] at hd
  apply (toDual ℝ Space).injective
  ext v
  have hv := congrArg (fun L : Space →L[ℝ] ℝ => L v) hd
  simp only [toDual_apply_apply, inner_sphericalGradientAt]
  simpa only [comp_apply, smul_apply, sub_apply, id_apply, smulRight_apply, innerSL_apply_apply,
    sphereNormalize_coe, mem_sphere_zero_iff_norm.mp w.property, inv_one, one_smul] using hv

section SecondDerivative

variable {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup K] [NormedSpace ℝ K]

private theorem fderiv_fderiv_apply_eq {f : E → K} {x : E}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (v : E) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x v = fderiv ℝ (fderiv ℝ f) x v v := by
  have h := (ContinuousLinearMap.apply ℝ K v).fderiv_comp_left hf
  have hv := congrArg (fun L : E →L[ℝ] K => L v) h
  simpa only [Function.comp_def, comp_apply, apply_apply] using hv

private theorem fderiv_fderiv_comp_apply {f : H → K} {g : E → H} {x : E}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) (v : E) :
    fderiv ℝ (fderiv ℝ (f ∘ g)) x v v =
      fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x v) (fderiv ℝ g x v) +
        fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ g) x v v) := by
  have he : (fun y => fderiv ℝ (f ∘ g) y v) =ᶠ[𝓝 x]
      fun y => fderiv ℝ f (g y) (fderiv ℝ g y v) := by
    filter_upwards [hg.eventually (by simp),
      hg.continuousAt.tendsto.eventually (hf.eventually (by simp))] with y hgy hfy
    rw [fderiv_comp y (hfy.differentiableAt (by simp)) (hgy.differentiableAt (by simp)), comp_apply]
  have hf' := (hf.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have hg' := (hg.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have hfd := hf'.hasFDerivAt.comp x (hg.differentiableAt (by simp)).hasFDerivAt
  have hgd := (ContinuousLinearMap.apply ℝ H v).hasFDerivAt.comp x hg'.hasFDerivAt
  have hd := (hfd.clm_apply hgd).fderiv
  have hcomp := ((hf.comp x hg).fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  rw [← fderiv_fderiv_apply_eq hcomp v, he.fderiv_eq]
  exact (congrArg (fun L : E →L[ℝ] K => L v) hd).trans (add_comm _ _)

end SecondDerivative

private theorem fderiv_norm_apply {x : Space} (hx : x ≠ 0) (v : Space) :
    fderiv ℝ (fun y : Space => ‖y‖) x v = inner ℝ (sphereNormalize x : Space) v :=
  congrArg (fun L : Space →L[ℝ] ℝ => L v) (hasFDerivAt_norm_eq_innerSL_sphereNormalize hx).fderiv

private theorem fderiv_sphereNormalize_apply {x : Space} (hx : x ≠ 0) (v : Space) :
    fderiv ℝ (fun y : Space => (sphereNormalize y : Space)) x v =
      ‖x‖⁻¹ • (v - inner ℝ (sphereNormalize x : Space) v • (sphereNormalize x : Space)) := by
  rw [(hasFDerivAt_sphereNormalize hx).fderiv]
  rfl

private theorem fderiv_fderiv_norm_apply {x : Space} (hx : x ≠ 0) (v : Space) :
    fderiv ℝ (fderiv ℝ (fun y : Space => ‖y‖)) x v v =
      inner ℝ (fderiv ℝ (fun y : Space => (sphereNormalize y : Space)) x v) v := by
  have he : (fun y : Space => fderiv ℝ (fun z : Space => ‖z‖) y v) =ᶠ[𝓝 x]
      fun y => inner ℝ (sphereNormalize y : Space) v :=
    (eventually_ne_zero hx).mono fun y hy => fderiv_norm_apply hy v
  have hd := ((hasFDerivAt_sphereNormalize hx).inner ℝ (hasFDerivAt_const v x)).fderiv
  have hdiff := ((contDiffAt_norm ℝ (n := 2) hx).fderiv_right (m := 1) le_rfl).differentiableAt
    (by simp)
  rw [← fderiv_fderiv_apply_eq hdiff v, he.fderiv_eq, hd, (hasFDerivAt_sphereNormalize hx).fderiv]
  simp only [comp_apply, ContinuousLinearMap.prod_apply, zero_apply, fderivInnerCLM_apply,
    inner_zero_right, zero_add]

private theorem fderiv_fderiv_sphereNormalize_apply {x : Space} (hx : x ≠ 0) (v : Space) :
    let w : Space := sphereNormalize x
    let d := fderiv ℝ (fun y : Space => (sphereNormalize y : Space)) x v
    fderiv ℝ (fderiv ℝ (fun y : Space => (sphereNormalize y : Space))) x v v =
      ‖x‖⁻¹ • (-(inner ℝ d v • w + inner ℝ w v • d)) +
        (-(‖x‖ ^ 2)⁻¹ * inner ℝ w v) • (v - inner ℝ w v • w) := by
  let W := fun y : Space => (sphereNormalize y : Space)
  let N := fderiv ℝ W x
  have hw : HasFDerivAt W N x := (hasFDerivAt_sphereNormalize hx).differentiableAt.hasFDerivAt
  have ha : HasFDerivAt (fun y : Space => ‖y‖⁻¹) _ x :=
    (hasFDerivAt_inv (norm_ne_zero_iff.mpr hx)).comp x
      (hasFDerivAt_norm_eq_innerSL_sphereNormalize hx)
  have hb : HasFDerivAt (fun y => v - inner ℝ (W y) v • W y) _ x :=
    (hasFDerivAt_const v x).sub ((hw.inner ℝ (hasFDerivAt_const v x)).smul hw)
  have hab : HasFDerivAt (fun y => ‖y‖⁻¹ • (v - inner ℝ (W y) v • W y)) _ x :=
    ha.smul hb
  have he : (fun y : Space => fderiv ℝ W y v) =ᶠ[𝓝 x]
      fun y => ‖y‖⁻¹ • (v - inner ℝ (W y) v • W y) :=
    (eventually_ne_zero hx).mono fun y hy => fderiv_sphereNormalize_apply hy v
  dsimp only
  have hdiff := ((contDiffAt_sphereNormalize hx).fderiv_right (m := 1) (by simp)).differentiableAt
    (by simp)
  rw [← fderiv_fderiv_apply_eq hdiff v, he.fderiv_eq, hab.fderiv]
  simp only [add_apply, smul_apply, zero_apply, comp_apply, smulRight_apply, neg_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, inner_zero_right, zero_add, zero_sub,
    toSpanSingleton_apply, innerSL_apply_apply, smul_eq_mul, W, N]
  rw [add_comm (inner ℝ (sphereNormalize x : Space) v • N v),
    mul_comm (inner ℝ (sphereNormalize x : Space) v)]

private theorem fderiv_fderiv_prod_apply {E H K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K] {a : E → H} {b : E → K} {x : E}
    (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℝ 2 b x) (v : E) :
    fderiv ℝ (fderiv ℝ (fun y => (a y, b y))) x v v =
      (fderiv ℝ (fderiv ℝ a) x v v, fderiv ℝ (fderiv ℝ b) x v v) := by
  have he : (fun y => fderiv ℝ (fun z => (a z, b z)) y v) =ᶠ[𝓝 x]
      fun y => (fderiv ℝ a y v, fderiv ℝ b y v) := by
    filter_upwards [ha.eventually (by simp), hb.eventually (by simp)] with y hay hby
    rw [(hay.differentiableAt (by simp)).fderiv_prodMk (hby.differentiableAt (by simp))]
    rfl
  have had := (ha.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have hbd := (hb.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have habd := ((ha.prodMk hb).fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have hae : DifferentiableAt ℝ (fun y => fderiv ℝ a y v) x :=
    (ContinuousLinearMap.apply ℝ H v).comp_differentiableAt had
  have hbe : DifferentiableAt ℝ (fun y => fderiv ℝ b y v) x :=
    (ContinuousLinearMap.apply ℝ K v).comp_differentiableAt hbd
  rw [← fderiv_fderiv_apply_eq habd v, he.fderiv_eq, hae.fderiv_prodMk hbe,
    ContinuousLinearMap.prod_apply, fderiv_fderiv_apply_eq had v, fderiv_fderiv_apply_eq hbd v]

private theorem polar_second {F : ℝ → Space → ℝ} {x : Space} (hx : x ≠ 0)
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (‖x‖, (sphereNormalize x : Space)))
    (v : Space) :
    let r := ‖x‖
    let w : Space := sphereNormalize x
    let a := inner ℝ w v
    let d := r⁻¹ • (v - a • w)
    fderiv ℝ (fderiv ℝ (fun y : Space => F ‖y‖ (sphereNormalize y : Space))) x v v =
      fderiv ℝ (fderiv ℝ (Function.uncurry F)) (r, w) (a, d) (a, d) +
        deriv (fun s => F s w) r * inner ℝ d v +
        fderiv ℝ (F r) w (r⁻¹ • (-(inner ℝ d v • w + a • d)) +
          (-(r ^ 2)⁻¹ * a) • (v - a • w)) := by
  let g := fun y : Space => (‖y‖, (sphereNormalize y : Space))
  have hn : ContDiffAt ℝ 2 (fun y : Space => ‖y‖) x := contDiffAt_norm ℝ hx
  have hw : ContDiffAt ℝ 2 (fun y : Space => (sphereNormalize y : Space)) x :=
    (contDiffAt_sphereNormalize hx).of_le (by simp)
  change fderiv ℝ (fderiv ℝ (Function.uncurry F ∘ g)) x v v = _
  rw [fderiv_fderiv_comp_apply (g := g) hF (hn.prodMk hw) v]
  dsimp only [g]
  rw [(hn.differentiableAt (by simp)).fderiv_prodMk (hw.differentiableAt (by simp)),
    ContinuousLinearMap.prod_apply, fderiv_fderiv_prod_apply hn hw,
    fderiv_fderiv_sphereNormalize_apply hx, fderiv_fderiv_norm_apply hx, fderiv_norm_apply hx]
  rw [fderiv_sphereNormalize_apply hx, fderiv_uncurry_apply (hF.differentiableAt (by simp))]
  ring

private theorem fderiv_fderiv_uncurry_radial {F : ℝ → Space → ℝ} {r : ℝ} {w : Space}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, w)) :
    fderiv ℝ (fderiv ℝ (Function.uncurry F)) (r, w) (1, 0) (1, 0) =
      deriv (deriv (fun s => F s w)) r := by
  let g := fun s : ℝ => (s, w)
  have hg : ContDiffAt ℝ 2 g r := contDiffAt_id.prodMk contDiffAt_const
  have hdf (s : ℝ) : fderiv ℝ g s = (ContinuousLinearMap.id ℝ ℝ).prod 0 :=
    ((hasFDerivAt_id s).prodMk (hasFDerivAt_const w s)).fderiv
  have hs := fderiv_fderiv_comp_apply (g := g) hF hg 1
  have hcomp := ((hF.comp r hg).fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  rw [← fderiv_fderiv_apply_eq hcomp 1] at hs
  simp only [funext hdf, fderiv_const_apply, zero_apply, ContinuousLinearMap.prod_apply, id_apply,
    map_zero, add_zero, fderiv_apply_one_eq_deriv] at hs
  exact hs.symm

private theorem fderiv_fderiv_uncurry_angular {F : ℝ → Space → ℝ} {r : ℝ} {w v : Space}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, w)) :
    fderiv ℝ (fderiv ℝ (Function.uncurry F)) (r, w) (0, v) (0, v) =
      fderiv ℝ (fderiv ℝ (F r)) w v v := by
  let g := fun y : Space => (r, y)
  have hg : ContDiffAt ℝ 2 g w := contDiffAt_const.prodMk contDiffAt_id
  have hdf (y : Space) : fderiv ℝ g y = (0 : Space →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space) :=
    ((hasFDerivAt_const r y).prodMk (hasFDerivAt_id y)).fderiv
  have hs := fderiv_fderiv_comp_apply (g := g) hF hg v
  simp only [funext hdf, fderiv_const_apply, zero_apply, ContinuousLinearMap.prod_apply, id_apply,
    map_zero, add_zero] at hs
  exact hs.symm

private theorem polar_second_radial {F : ℝ → Space → ℝ} {x : Space} (hx : x ≠ 0)
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (‖x‖, (sphereNormalize x : Space))) :
    let w : Space := sphereNormalize x
    fderiv ℝ (fderiv ℝ (fun y : Space => F ‖y‖ (sphereNormalize y : Space))) x w w =
      deriv (deriv (fun s => F s w)) ‖x‖ := by
  dsimp only
  simpa only [real_inner_self_eq_norm_sq, norm_sphereNormalize, one_pow, one_smul, sub_self,
    smul_zero, inner_zero_left, zero_smul, add_zero, neg_zero, map_zero, mul_zero,
    fderiv_fderiv_uncurry_radial hF] using polar_second hx hF (sphereNormalize x : Space)

private theorem polar_second_tangent {F : ℝ → Space → ℝ} {x v : Space} (hx : x ≠ 0)
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (‖x‖, (sphereNormalize x : Space)))
    (hv : ‖v‖ = 1) (ht : inner ℝ (sphereNormalize x : Space) v = 0) :
    let r := ‖x‖
    let w : Space := sphereNormalize x
    fderiv ℝ (fderiv ℝ (fun y : Space => F ‖y‖ (sphereNormalize y : Space))) x v v =
      r⁻¹ * deriv (fun s => F s w) r +
        r⁻¹ ^ 2 * (fderiv ℝ (fderiv ℝ (F r)) w v v - fderiv ℝ (F r) w w) := by
  dsimp only
  rw [polar_second hx hF]
  simp only [ht, zero_smul, sub_zero, real_inner_smul_left, real_inner_self_eq_norm_sq, hv,
    one_pow, mul_one, mul_zero, add_zero, smul_neg, map_neg, map_smul, smul_eq_mul]
  have hscale : ((0 : ℝ), ‖x‖⁻¹ • v) = ‖x‖⁻¹ • ((0 : ℝ), v) := by
    simp only [Prod.smul_mk, smul_zero]
  rw [hscale]
  simp only [map_smul, smul_apply, smul_eq_mul, fderiv_fderiv_uncurry_angular hF]
  ring

private theorem exists_orthonormalBasis_radial (w : UnitSphere) :
    ∃ e : OrthonormalBasis (Fin 3) ℝ Space, e 0 = (w : Space) := by
  have ho : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ => (w : Space))) := by
    rw [orthonormal_subsingleton_iff]
    exact fun _ => mem_sphere_zero_iff_norm.mp w.property
  obtain ⟨e, he⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (by simp [Space])
  exact ⟨e, he 0 (Set.mem_singleton 0)⟩

/-- The Cartesian Laplacian is the second radial derivative, the radial divergence
term, and the spherical Laplacian divided by the square of the Cartesian radius. -/
theorem laplacian_polar {F : ℝ → Space → ℝ} {x : Space} (hx : x ≠ 0)
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (‖x‖, (sphereNormalize x : Space))) :
    Laplacian.laplacian (fun y : Space => F ‖y‖ (sphereNormalize y : Space)) x =
      deriv (deriv (fun s => F s (sphereNormalize x : Space))) ‖x‖ +
        2 * deriv (fun s => F s (sphereNormalize x : Space)) ‖x‖ / ‖x‖ +
        ‖x‖⁻¹ ^ 2 * sphericalLaplaceAt (F ‖x‖) (sphereNormalize x : Space) := by
  obtain ⟨e, he⟩ := exists_orthonormalBasis_radial (sphereNormalize x)
  rw [sphericalLaplaceAt, laplacian_eq_iteratedFDeriv_orthonormalBasis _ e,
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Fin.sum_univ_three, Fin.sum_univ_three, he, polar_second_radial hx hF]
  have ht (i : Fin 3) (hi : i ≠ 0) : inner ℝ (sphereNormalize x : Space) (e i) = 0 := by
    rw [← he]
    exact e.orthonormal.inner_eq_zero hi.symm
  rw [polar_second_tangent hx hF (e.orthonormal.norm_eq_one 1) (ht 1 (by decide)),
    polar_second_tangent hx hF (e.orthonormal.norm_eq_one 2) (ht 2 (by decide)), div_eq_mul_inv]
  ring

/-- The Cartesian Laplacian with the angular Laplacian measured on the sphere of radius J. -/
theorem laplacian_polar_scaled {F : ℝ → Space → ℝ} {x : Space} (hx : x ≠ 0)
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (‖x‖, (sphereNormalize x : Space)))
    {J : ℝ} (hJ : 0 < J) :
    Laplacian.laplacian (fun y : Space => F ‖y‖ (sphereNormalize y : Space)) x =
      deriv (deriv (fun s => F s (sphereNormalize x : Space))) ‖x‖ +
        2 * deriv (fun s => F s (sphereNormalize x : Space)) ‖x‖ / ‖x‖ +
        (J ^ 2 / ‖x‖ ^ 2) * ((J ^ 2)⁻¹ * sphericalLaplaceAt (F ‖x‖) (sphereNormalize x : Space)) := by
  rw [laplacian_polar hx hF]
  field_simp [hJ.ne', norm_ne_zero_iff.mpr hx]

/-- At a unit vector, the Euclidean Laplacian of the radially constant extension
is the spherical Laplacian of the original ambient extension. -/
theorem laplacian_comp_sphereNormalize_coe {F : Space → ℝ} {w : UnitSphere}
    (hF : ContDiffAt ℝ 2 F (w : Space)) :
    Laplacian.laplacian (fun y : Space => F (sphereNormalize y : Space)) (w : Space) =
      sphericalLaplaceAt F (w : Space) := by
  have hw := mem_sphere_zero_iff_norm.mp w.property
  have hn : (w : Space) ≠ 0 := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
  have hC : ContDiffAt ℝ 2 (Function.uncurry (fun (_ : ℝ) => F))
      (‖(w : Space)‖, (sphereNormalize (w : Space) : Space)) := by
    rw [sphereNormalize_coe]
    exact hF.comp (‖(w : Space)‖, (w : Space)) contDiffAt_snd
  simpa only [sphereNormalize_coe, deriv_const', deriv_const, mul_zero, zero_div, zero_add,
    hw, inv_one, one_pow, one_mul] using laplacian_polar hn hC

/-- The spherical Laplacian depends only on the germ of the extension on the unit sphere. -/
theorem sphericalLaplaceAt_congr {F G : Space → ℝ} {w : UnitSphere}
    (hF : ContDiffAt ℝ 2 F (w : Space)) (hG : ContDiffAt ℝ 2 G (w : Space))
    (h : (fun y : UnitSphere => F y) =ᶠ[𝓝 w] fun y => G y) :
    sphericalLaplaceAt F (w : Space) = sphericalLaplaceAt G (w : Space) := by
  have hn : (w : Space) ≠ 0 :=
    norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp w.property).trans_ne one_ne_zero)
  have he := eventuallyEq_comp_sphereNormalize hn h
  rw [← laplacian_comp_sphereNormalize_coe hF, ← laplacian_comp_sphereNormalize_coe hG]
  exact (laplacian_congr_nhds he).self_of_nhds

end NLW
