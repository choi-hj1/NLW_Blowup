module

public import NLW.Acoustic.VanishCloseRayGeomProfile
public import NLW.Acoustic.VanishCloseRayGeomJets

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # First derivatives of an outer profile along a displacement

(7.16), the change of variables from `(a, r, y)` to `(a, κ, y)`. A displacement `(c, u)` of phase
and similarity variable moves `(a, κ, y)` with rates `(c, κ', ω / J)`. The derivatives of a scalar
function of `(a, κ, y)` and of the angular gradient are computed in these rates, with the angular
derivatives of the round sphere of radius `J`.

* `hasDerivAt_rayGeomPoint_scalar`: scalar functions.
* `rayGeomHess`: the derivative of the angular gradient in the directions of the sphere.
* `hasDerivAt_rayGeomPoint_angular`: the angular gradient.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Profile" => ℝ × ℝ × Space

/-- The coordinates `(a, κ, y)` of a point in similarity variables. -/
@[expose] def rayGeomPoint (α L : ℝ) (z : ST) : Profile :=
  (z.1, rayGeomKappa α L z.2, (sphereNormalize z.2 : Space))

/-- The rate of `κ` for a displacement `u` at `y`. -/
@[expose] def rayGeomKappaRate (α L : ℝ) (y u : Space) : ℝ :=
  -2 / (α * L * (1 + ‖y‖) ^ 2) * ⟪(sphereNormalize y : Space), u⟫_ℝ

/-- The rate of the position on the sphere of radius `J` for a displacement `u` at `y`. -/
@[expose] def rayGeomAngleRate (J : ℝ) (y u : Space) : Space :=
  (J * ‖y‖⁻¹) • rayGeomTangent y u

/-- The derivative of the angular gradient in the directions of the sphere of radius `J`. Its
tangential part is the covariant Hessian. -/
@[expose] def rayGeomHess (J : ℝ) (G : Profile → ℝ) (a κ : ℝ) (ang : UnitSphere) :
    Space →L[ℝ] Space :=
  J⁻¹ • fderiv ℝ (fun y ↦ phaseGraphAngularGradient J G a κ (sphereNormalize y)) (ang : Space)

variable {α L J a c : ℝ} {y u : Space} {G : Profile → ℝ}

theorem inner_rayGeomAngleRate (hy : y ≠ 0) :
    ⟪(sphereNormalize y : Space), rayGeomAngleRate J y u⟫_ℝ = 0 := by
  rw [coe_sphereNormalize_of_ne_zero hy, rayGeomAngleRate, real_inner_smul_left,
    real_inner_smul_right, inner_rayGeomTangent hy, mul_zero, mul_zero]

/-- The coordinates of a moving point. -/
theorem hasDerivAt_rayGeomPoint (hαL : α * L ≠ 0) (hJ : J ≠ 0) (hy : y ≠ 0) (a c : ℝ)
    (u : Space) :
    HasDerivAt (fun s : ℝ ↦ rayGeomPoint α L (a + s * c, y + s • u))
      (c, rayGeomKappaRate α L y u, J⁻¹ • rayGeomAngleRate J y u) 0 := by
  have h₀ : (fun s : ℝ ↦ y + s • u) 0 = y := by simp only [zero_smul, add_zero]
  have hy' : (fun s : ℝ ↦ y + s • u) 0 ≠ 0 := by rw [h₀]; exact hy
  have dy : HasDerivAt (fun s : ℝ ↦ y + s • u) u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add y
  have da : HasDerivAt (fun s : ℝ ↦ a + s * c) c 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const c).const_add a
  have dn := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasFDerivAt_sphereNormalize hy') dy
  have dr := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasFDerivAt_norm_eq_innerSL_sphereNormalize hy') dy
  have dκ := (hasDerivAt_nullPlaneCoords_snd_unit hαL
    (by positivity : (1 : ℝ) + ‖(fun s : ℝ ↦ y + s • u) 0‖ ≠ 0)).comp (0 : ℝ) dr
  have h := da.prodMk (dκ.prodMk dn)
  have e : J⁻¹ • rayGeomAngleRate J y u =
      ‖y‖⁻¹ • (u - ⟪(sphereNormalize y : Space), u⟫_ℝ • (sphereNormalize y : Space)) := by
    have hn := norm_ne_zero_iff.mpr hy
    rw [rayGeomAngleRate, smul_smul, ← mul_assoc, inv_mul_cancel₀ hJ, one_mul, rayGeomTangent,
      coe_sphereNormalize_of_ne_zero hy, real_inner_smul_left, smul_smul]
    congr 3
    field_simp
  have h₁ : y + (0 : ℝ) • u = y := h₀
  simp only [h₁] at h
  rw [e]
  exact h

/-- A scalar function of `(a, κ, y)` along a displacement. -/
theorem hasDerivAt_rayGeomPoint_scalar {F : Profile → ℝ} (hαL : α * L ≠ 0) (hJ : J ≠ 0)
    (hy : y ≠ 0) (c : ℝ) (u : Space)
    (hF : DifferentiableAt ℝ F (rayGeomPoint α L (a, y))) :
    let κ := rayGeomKappa α L y
    let p := rayGeomPoint α L (a, y)
    HasDerivAt (fun s : ℝ ↦ F (rayGeomPoint α L (a + s * c, y + s • u)))
      (c * fderiv ℝ F p (1, 0, 0) + rayGeomKappaRate α L y u * fderiv ℝ F p (0, 1, 0) +
        ⟪phaseGraphAngularGradient J F a κ (sphereNormalize y), rayGeomAngleRate J y u⟫_ℝ) 0 := by
  intro κ p
  have h₀ : rayGeomPoint α L (a + 0 * c, y + (0 : ℝ) • u) = p := by
    simp only [zero_mul, zero_smul, add_zero, p]
  have h := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rw [h₀]; exact hF.hasFDerivAt)
    (hasDerivAt_rayGeomPoint hαL hJ hy a c u)
  refine h.congr_deriv ?_
  set κ' := rayGeomKappaRate α L y u
  set Y := rayGeomAngleRate J y u with hY
  change fderiv ℝ F p (c, κ', J⁻¹ • Y) = _
  have hsplit : ((c, κ', J⁻¹ • Y) : Profile) = c • ((1, 0, 0) : Profile) +
      κ' • ((0, 1, 0) : Profile) + J⁻¹ • ((0, 0, Y) : Profile) := by
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, smul_zero, mul_one, mul_zero,
      add_zero, zero_add]
  rw [hsplit, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, inner_phaseGraphAngularGradient J hF, hY, inner_rayGeomAngleRate hy, zero_smul,
    sub_zero]
  rfl

/-- The angular gradient with the direction free is differentiable. -/
theorem differentiableAt_phaseGraphAngular {κ : ℝ} {n : Space} (hn : n ≠ 0)
    (hG : ContDiffAt ℝ 2 G (a, κ, (sphereNormalize n : Space))) :
    DifferentiableAt ℝ (fun z : Profile ↦
      phaseGraphAngularGradient J G z.1 z.2.1 (sphereNormalize z.2.2)) (a, κ, n) := by
  let q : Profile := (a, κ, n)
  let N : Profile → Space := fun z ↦ (sphereNormalize z.2.2 : Space)
  let P : Profile → Profile := fun z ↦ (z.1, z.2.1, N z)
  let I : Space →L[ℝ] Profile :=
    (ContinuousLinearMap.inr ℝ ℝ (ℝ × Space)).comp (ContinuousLinearMap.inr ℝ ℝ Space)
  let Γ : Profile → Space := fun z ↦
    (InnerProductSpace.toDual ℝ Space).symm ((fderiv ℝ G (P z)).comp I)
  have hS : DifferentiableAt ℝ (fun y : Space ↦ (sphereNormalize y : Space)) q.2.2 :=
    (hasFDerivAt_sphereNormalize hn).differentiableAt
  have hN : DifferentiableAt ℝ N q :=
    DifferentiableAt.comp (g := fun y : Space ↦ (sphereNormalize y : Space)) q hS
      differentiableAt_snd.snd
  have hP : DifferentiableAt ℝ P q :=
    differentiableAt_fst.prodMk (differentiableAt_snd.fst.prodMk hN)
  have hD : DifferentiableAt ℝ (fun z ↦ fderiv ℝ G (P z)) q :=
    DifferentiableAt.comp q ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)) hP
  have hΓ : DifferentiableAt ℝ Γ q :=
    (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.differentiableAt.comp q
      (hD.clm_comp (differentiableAt_const I))
  have hnear : ∀ᶠ z in 𝓝 q, DifferentiableAt ℝ G (P z) :=
    hP.continuousAt.eventually ((hG.eventually (by simp)).mono fun _ h ↦
      h.differentiableAt (by norm_num))
  have hW : DifferentiableAt ℝ (fun z ↦ J⁻¹ • (Γ z - ⟪N z, Γ z⟫_ℝ • N z)) q :=
    (hΓ.fun_sub ((hN.inner ℝ hΓ).fun_smul hN)).fun_const_smul J⁻¹
  refine hW.congr_of_eventuallyEq (hnear.mono fun z hz ↦ ?_)
  have hs : HasFDerivAt (fun u ↦ G (z.1, z.2.1, u)) ((fderiv ℝ G (P z)).comp I) (N z) :=
    hz.hasFDerivAt.comp (N z) (I.hasFDerivAt.const_add (z.1, z.2.1, 0) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by simp [I]))
  have hg : gradient (fun u ↦ G (z.1, z.2.1, u)) (N z) = Γ z := by
    rw [gradient, hs.fderiv]
  change J⁻¹ • (gradient (fun u ↦ G (z.1, z.2.1, u)) (N z) -
    ⟪N z, gradient (fun u ↦ G (z.1, z.2.1, u)) (N z)⟫_ℝ • N z) = _
  rw [hg]

/-- The pairings of the derivative of the angular gradient at a point of the unit sphere. -/
private theorem inner_fderiv_angular {κ : ℝ} {n : UnitSphere}
    (hG : ContDiffAt ℝ 2 G (a, κ, (n : Space))) (v : Profile) (e : Space) :
    let dn := v.2.2 - ⟪(n : Space), v.2.2⟫_ℝ • (n : Space)
    let p : Profile := (a, κ, (n : Space))
    ⟪fderiv ℝ (fun z : Profile ↦ phaseGraphAngularGradient J G z.1 z.2.1 (sphereNormalize z.2.2))
        p v, e⟫_ℝ =
      J⁻¹ * (fderiv ℝ (fderiv ℝ G) p (v.1, v.2.1, dn)
          (0, 0, e - ⟪(n : Space), e⟫_ℝ • (n : Space)) +
        fderiv ℝ G p (0, 0, -(⟪dn, e⟫_ℝ • (n : Space) + ⟪(n : Space), e⟫_ℝ • dn))) := by
  intro dn p
  have hn : (n : Space) ≠ 0 := ne_zero_of_mem_unit_sphere n
  have hG' : ContDiffAt ℝ 2 G (a, κ, (sphereNormalize (n : Space) : Space)) := by
    rwa [sphereNormalize_coe]
  have h := fderiv_inner_phaseGraphAngularGradient_normalized_apply (J := J) hn hG' v e
  have hd := differentiableAt_phaseGraphAngular (J := J) hn hG'
  rw [fderiv_inner_apply ℝ hd (differentiableAt_const e)] at h
  simp only [fderiv_fun_const, sphereNormalize_coe, norm_eq_of_mem_sphere, inv_one,
    one_smul] at h
  refine Eq.trans ?_ h
  change _ = ⟪phaseGraphAngularGradient J G a κ n, (0 : Space)⟫_ℝ + _
  rw [inner_zero_right, zero_add]

/-- The angular gradient along a displacement: the slow derivative and the radial coefficient
enter through their own angular gradients. -/
theorem hasDerivAt_rayGeomPoint_angular (hαL : α * L ≠ 0) (hJ : J ≠ 0) (hy : y ≠ 0) (c : ℝ)
    (u : Space) (hG : ContDiffAt ℝ 2 G (rayGeomPoint α L (a, y))) :
    let κ := rayGeomKappa α L y
    let n := sphereNormalize y
    HasDerivAt (fun s : ℝ ↦ phaseGraphAngularGradient J G (a + s * c)
        (rayGeomKappa α L (y + s • u)) (sphereNormalize (y + s • u)))
      (c • phaseGraphAngularGradient J (fun q ↦ fderiv ℝ G q (1, 0, 0)) a κ n +
        (rayGeomKappaRate α L y u / 2) • phaseGraphAngularGradient J (phaseGraphRadial G) a κ n +
          rayGeomHess J G a κ n (rayGeomAngleRate J y u)) 0 := by
  intro κ n
  let W : Profile → Space := fun z ↦
    phaseGraphAngularGradient J G z.1 z.2.1 (sphereNormalize z.2.2)
  let p : Profile := (a, κ, (n : Space))
  have hG' : ContDiffAt ℝ 2 G p := hG
  have hn : (n : Space) ≠ 0 := ne_zero_of_mem_unit_sphere n
  have hW : DifferentiableAt ℝ W p :=
    differentiableAt_phaseGraphAngular hn (by rwa [sphereNormalize_coe])
  have h₀ : rayGeomPoint α L (a + 0 * c, y + (0 : ℝ) • u) = p := by
    simp only [zero_mul, zero_smul, add_zero]
    rfl
  have h := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rw [h₀]; exact hW.hasFDerivAt)
    (hasDerivAt_rayGeomPoint hαL hJ hy a c u)
  have hfun : (W ∘ fun s : ℝ ↦ rayGeomPoint α L (a + s * c, y + s • u)) =
      fun s : ℝ ↦ phaseGraphAngularGradient J G (a + s * c)
        (rayGeomKappa α L (y + s • u)) (sphereNormalize (y + s • u)) := by
    funext s
    change phaseGraphAngularGradient J G _ _ (sphereNormalize (sphereNormalize _ : Space)) = _
    rw [sphereNormalize_coe]
    rfl
  rw [hfun] at h
  refine h.congr_deriv ?_
  change fderiv ℝ W p _ = _
  set κ' := rayGeomKappaRate α L y u
  set Y := rayGeomAngleRate J y u
  have hsplit : ((c, κ', J⁻¹ • Y) : Profile) = c • ((1, 0, 0) : Profile) +
      κ' • ((0, 1, 0) : Profile) + J⁻¹ • ((0, 0, Y) : Profile) := by
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, smul_zero, mul_one, mul_zero,
      add_zero, zero_add]
  have hsym := hG'.isSymmSndFDerivAt (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ G) p :=
    (hG'.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdir (v w : Profile) :
      fderiv ℝ (fun q ↦ fderiv ℝ G q v) p w = fderiv ℝ (fderiv ℝ G) p v w := by
    rw [((hD.hasFDerivAt).clm_apply (hasFDerivAt_const v p)).fderiv]
    simp only [ContinuousLinearMap.comp_zero, zero_add]
    exact hsym w v
  have hdiff (v : Profile) : DifferentiableAt ℝ (fun q ↦ fderiv ℝ G q v) p :=
    hD.clm_apply (differentiableAt_const v)
  have h₁ : fderiv ℝ W p (1, 0, 0) =
      phaseGraphAngularGradient J (fun q ↦ fderiv ℝ G q (1, 0, 0)) a κ n := by
    refine ext_inner_right ℝ fun e ↦ ?_
    rw [inner_fderiv_angular hG', inner_phaseGraphAngularGradient J (hdiff (1, 0, 0)), hdir]
    simp only [inner_zero_right, zero_smul, sub_zero, inner_zero_left, smul_zero, add_zero,
      neg_zero]
    rw [show ((0, 0, 0) : Profile) = 0 from rfl, map_zero, add_zero]
  have h₂ : fderiv ℝ W p (0, 1, 0) =
      (2 : ℝ)⁻¹ • phaseGraphAngularGradient J (phaseGraphRadial G) a κ n := by
    refine ext_inner_right ℝ fun e ↦ ?_
    have hr : fderiv ℝ (phaseGraphRadial G) p =
        (2 : ℝ) • fderiv ℝ (fun q ↦ fderiv ℝ G q (0, 1, 0)) p :=
      ((hdiff (0, 1, 0)).hasFDerivAt.const_smul (2 : ℝ)).fderiv
    have hr' : DifferentiableAt ℝ (phaseGraphRadial G) p := (hdiff (0, 1, 0)).const_smul (2 : ℝ)
    rw [inner_fderiv_angular hG', real_inner_smul_left, inner_phaseGraphAngularGradient J hr', hr]
    change _ = (2 : ℝ)⁻¹ * (J⁻¹ * (2 * fderiv ℝ (fun q ↦ fderiv ℝ G q (0, 1, 0)) p _))
    rw [hdir]
    simp only [inner_zero_right, zero_smul, sub_zero, inner_zero_left, smul_zero, add_zero,
      neg_zero]
    rw [show ((0, 0, 0) : Profile) = 0 from rfl, map_zero, add_zero]
    ring
  have h₃ : fderiv ℝ W p (0, 0, Y) =
      fderiv ℝ (fun y ↦ phaseGraphAngularGradient J G a κ (sphereNormalize y)) (n : Space) Y := by
    have hs := hW.hasFDerivAt.comp (n : Space)
      ((hasFDerivAt_const a (n : Space)).prodMk
        ((hasFDerivAt_const κ (n : Space)).prodMk (hasFDerivAt_id (n : Space))))
    exact (DFunLike.congr_fun hs.fderiv Y).symm
  rw [hsplit, map_add, map_add, map_smul, map_smul, map_smul, h₁, h₂, h₃, smul_smul,
    ← div_eq_mul_inv]
  rfl

/-- The slow and radial derivatives commute. -/
theorem fderiv_slow_radial {p : Profile} (hG : ContDiffAt ℝ 2 G p) :
    fderiv ℝ (fun q ↦ fderiv ℝ G q (1, 0, 0)) p (0, 1, 0) =
      fderiv ℝ (phaseGraphRadial G) p (1, 0, 0) / 2 := by
  have hsym := hG.isSymmSndFDerivAt (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ G) p :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdir (v w : Profile) :
      fderiv ℝ (fun q ↦ fderiv ℝ G q v) p w = fderiv ℝ (fderiv ℝ G) p v w := by
    rw [((hD.hasFDerivAt).clm_apply (hasFDerivAt_const v p)).fderiv]
    simp only [ContinuousLinearMap.comp_zero, zero_add]
    exact hsym w v
  have hr : fderiv ℝ (phaseGraphRadial G) p =
      (2 : ℝ) • fderiv ℝ (fun q ↦ fderiv ℝ G q (0, 1, 0)) p :=
    ((hD.clm_apply (differentiableAt_const _)).hasFDerivAt.const_smul (2 : ℝ)).fderiv
  rw [hr]
  change _ = 2 * fderiv ℝ (fun q ↦ fderiv ℝ G q (0, 1, 0)) p (1, 0, 0) / 2
  rw [hdir, hdir, hsym (1, 0, 0) (0, 1, 0)]
  ring

/-- The radial coefficient and the slow derivative of the profile are differentiable. -/
theorem differentiableAt_profile_first {p : Profile} (hG : ContDiffAt ℝ 2 G p) :
    DifferentiableAt ℝ (fun q ↦ fderiv ℝ G q (1, 0, 0)) p ∧
      DifferentiableAt ℝ (phaseGraphRadial G) p := by
  have hD : DifferentiableAt ℝ (fderiv ℝ G) p :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact ⟨hD.clm_apply (differentiableAt_const _),
    (hD.clm_apply (differentiableAt_const _)).const_smul (2 : ℝ)⟩

/-- The normal part of the derivative of the angular gradient. -/
theorem inner_rayGeomHess_normal {κ : ℝ} {n : UnitSphere}
    (hG : ContDiffAt ℝ 2 G (a, κ, (n : Space))) {Y : Space} (hY : ⟪(n : Space), Y⟫_ℝ = 0) :
    ⟪rayGeomHess J G a κ n Y, (n : Space)⟫_ℝ =
      -(J⁻¹ * ⟪phaseGraphAngularGradient J G a κ n, Y⟫_ℝ) := by
  have hn : (n : Space) ≠ 0 := ne_zero_of_mem_unit_sphere n
  have hG' : ContDiffAt ℝ 2 G (a, κ, (sphereNormalize (n : Space) : Space)) := by
    rwa [sphereNormalize_coe]
  have hW := differentiableAt_phaseGraphAngular (J := J) hn hG'
  have hs := hW.hasFDerivAt.comp (n : Space)
    ((hasFDerivAt_const a (n : Space)).prodMk
      ((hasFDerivAt_const κ (n : Space)).prodMk (hasFDerivAt_id (n : Space))))
  have h := inner_fderiv_angular (J := J) hG (0, 0, Y) (n : Space)
  have e : rayGeomHess J G a κ n Y = J⁻¹ • fderiv ℝ (fun z : Profile ↦
      phaseGraphAngularGradient J G z.1 z.2.1 (sphereNormalize z.2.2)) (a, κ, (n : Space))
        (0, 0, Y) := congrArg (J⁻¹ • ·) (DFunLike.congr_fun hs.fderiv Y)
  have h1 : ⟪(n : Space), (n : Space)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  rw [e, real_inner_smul_left, h, inner_phaseGraphAngularGradient J
    (hG.differentiableAt (by norm_num))]
  simp only [hY, h1, zero_smul, sub_zero, one_smul, sub_self, real_inner_comm (n : Space) Y,
    zero_add]
  rw [show ((0, 0, 0) : Profile) = 0 from rfl, map_zero, zero_add,
    show ((0, 0, -Y) : Profile) = -(0, 0, Y) by simp only [Prod.neg_mk, neg_zero], map_neg]
  ring

/-- The full derivative of the angular gradient is bounded by the covariant Hessian and by the
curvature term `‖∇G‖ / J`. -/
theorem norm_rayGeomHess_le {κ h : ℝ} {n : UnitSphere} (hJ : 0 < J) (h₀ : 0 ≤ h)
    (hG : ContDiffAt ℝ 2 G (a, κ, (n : Space)))
    (hh : ∀ Y e : Space, ⟪(n : Space), Y⟫_ℝ = 0 → ⟪(n : Space), e⟫_ℝ = 0 →
      |⟪rayGeomHess J G a κ n Y, e⟫_ℝ| ≤ h * ‖Y‖ * ‖e‖)
    {Y : Space} (hY : ⟪(n : Space), Y⟫_ℝ = 0) :
    ‖rayGeomHess J G a κ n Y‖ ≤ (h + ‖phaseGraphAngularGradient J G a κ n‖ / J) * ‖Y‖ := by
  set Z := rayGeomHess J G a κ n Y with hZ
  set T := Z - ⟪(n : Space), Z⟫_ℝ • (n : Space) with hT
  have h1 : ⟪(n : Space), (n : Space)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  have hnT : ⟪(n : Space), T⟫_ℝ = 0 := by
    rw [hT, inner_sub_right, real_inner_smul_right, h1, mul_one, sub_self]
  have hTT : ⟪Z, T⟫_ℝ = ‖T‖ ^ 2 := by
    have e : Z = T + ⟪(n : Space), Z⟫_ℝ • (n : Space) := by rw [hT, sub_add_cancel]
    conv_lhs => rw [e]
    rw [inner_add_left, real_inner_smul_left, hnT, mul_zero, add_zero, real_inner_self_eq_norm_sq]
  have hT₁ : ‖T‖ ≤ h * ‖Y‖ := by
    have h₂ := hh Y T hY hnT
    rw [← hZ, hTT, abs_of_nonneg (sq_nonneg _)] at h₂
    rcases (norm_nonneg T).eq_or_lt with h₃ | h₃
    · rw [← h₃]
      positivity
    · exact le_of_mul_le_mul_right (by linarith only [h₂, sq ‖T‖]) h₃
  have hN : |⟪(n : Space), Z⟫_ℝ| ≤ ‖phaseGraphAngularGradient J G a κ n‖ / J * ‖Y‖ := by
    rw [real_inner_comm, hZ, inner_rayGeomHess_normal hG hY, abs_neg, abs_mul,
      abs_of_pos (inv_pos.mpr hJ)]
    calc J⁻¹ * |⟪phaseGraphAngularGradient J G a κ n, Y⟫_ℝ| ≤
        J⁻¹ * (‖phaseGraphAngularGradient J G a κ n‖ * ‖Y‖) := by
          gcongr
          exact abs_real_inner_le_norm _ _
      _ = _ := by ring
  have e : Z = T + ⟪(n : Space), Z⟫_ℝ • (n : Space) := by rw [hT, sub_add_cancel]
  calc ‖Z‖ ≤ ‖T‖ + ‖⟪(n : Space), Z⟫_ℝ • (n : Space)‖ := by
        conv_lhs => rw [e]
        exact norm_add_le _ _
    _ ≤ h * ‖Y‖ + ‖phaseGraphAngularGradient J G a κ n‖ / J * ‖Y‖ := by
        rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs]
        exact add_le_add hT₁ hN
    _ = _ := by ring

end NLW
