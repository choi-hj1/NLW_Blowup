module

public import NLW.Acoustic.ModelEstimate
public import NLW.Acoustic.ScaledEquation
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Model residual of the scaled acoustic graph

The scalar comparison applies to the profile derivatives in a radial-adapted
orthonormal frame. The angular Hessian includes the curvature correction for
restriction to the reference sphere.
-/

public section

open Filter InnerProductSpace ContinuousLinearMap
open scoped ContDiff Topology

namespace NLW

/-- A unit angular label can be the first vector of an ambient orthonormal basis. -/
theorem exists_acoustic_orthonormalBasis_radial (ang : UnitSphere) :
    ∃ e : OrthonormalBasis (Fin 3) ℝ Space, e 0 = (ang : Space) := by
  have ho : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ => (ang : Space))) := by
    rw [orthonormal_subsingleton_iff]
    exact fun _ => mem_sphere_zero_iff_norm.mp ang.property
  obtain ⟨e, he⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp [Space])
  exact ⟨e, he 0 (Set.mem_singleton 0)⟩

/-- The derivatives of an actual graph profile in a radial-adapted frame.
The last two basis vectors give the tangent frame. The Hessian is that of the
restriction to the sphere with angular derivatives measured at radius `J`. -/
@[expose] noncomputable def scaledAcousticGraphJet (J : ℝ) (G : ℝ × ℝ × Space → ℝ)
    (a κ : ℝ) (ang : UnitSphere) (e : OrthonormalBasis (Fin 3) ℝ Space) :
    ScaledAcousticJet :=
  let p := (a, κ, (ang : Space))
  let D := fderiv ℝ G p
  let K := fderiv ℝ (fderiv ℝ G) p
  let v := fun i => ((0, 0, e i) : ℝ × ℝ × Space)
  let g := fun i => J⁻¹ * D (v i)
  let B := fun u i => J⁻¹ * K u (v i)
  let H := fun i j => J⁻¹ ^ 2 *
    (K (v i) (v j) - inner ℝ (e i) (e j) * D (0, 0, (ang : Space)))
  ⟨phaseGraphRadial G p, 2 * K (0, 1, 0) (0, 1, 0), 2 * K (1, 0, 0) (0, 1, 0),
    D (1, 0, 0), K (1, 0, 0) (1, 0, 0), g 1, g 2, B (0, 1, 0) 1, B (0, 1, 0) 2,
    B (1, 0, 0) 1, B (1, 0, 0) 2, H 1 1, H 1 2, H 2 2⟩

/-- The leading model residual in the original graph coordinates. -/
@[expose] noncomputable def acousticModelGraphRhs (J L δ : ℝ)
    (G : ℝ × ℝ × Space → ℝ) (a κ : ℝ) (ang : UnitSphere) : ℝ :=
  let p := (a, κ, (ang : Space))
  let R := phaseGraphRadial G
  fderiv ℝ R p (1, 0, 0) + (κ - 1 / R p) * fderiv ℝ R p (0, 1, 0) +
    sphericalLaplaceAtRadius J (fun y => G (a, κ, y)) ang / 2 + δ * R p + 2 * L

private theorem graphJet_eval {G : ℝ × ℝ × Space → ℝ} {p : ℝ × ℝ × Space}
    (hG : ContDiffAt ℝ 2 G p) (v : ℝ × ℝ × Space) :
    HasFDerivAt (fun q => fderiv ℝ G q v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ G) p)) p :=
  (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p
    (hG.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt

private theorem radial_fderiv_apply {G : ℝ × ℝ × Space → ℝ} {p : ℝ × ℝ × Space}
    (hG : ContDiffAt ℝ 2 G p) (v : ℝ × ℝ × Space) :
    fderiv ℝ (phaseGraphRadial G) p v = 2 * fderiv ℝ (fderiv ℝ G) p v (0, 1, 0) :=
  DFunLike.congr_fun ((graphJet_eval hG (0, 1, 0)).const_mul 2).fderiv v

private theorem sphere_label_ne_zero (ang : UnitSphere) : (ang : Space) ≠ 0 :=
  norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp ang.property).trans_ne one_ne_zero)

private theorem graphJet_lap {J a κ : ℝ} {ang : UnitSphere} {G : ℝ × ℝ × Space → ℝ}
    (e : OrthonormalBasis (Fin 3) ℝ Space) (he : e 0 = (ang : Space))
    (hG : ContDiffAt ℝ 2 G (a, κ, (ang : Space))) :
    (scaledAcousticGraphJet J G a κ ang e).lapG =
      sphericalLaplaceAtRadius J (fun y => G (a, κ, y)) ang := by
  let x : Space := ang
  let p := (a, κ, x)
  let F := fun y : Space => G (a, κ, y)
  let I : Space →L[ℝ] ℝ × ℝ × Space := (0 : Space →L[ℝ] ℝ).prod
    ((0 : Space →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space))
  let S := fun y : Space => (a, κ, y)
  have hs (y : Space) : HasFDerivAt S I y :=
    (hasFDerivAt_const a y).prodMk ((hasFDerivAt_const κ y).prodMk (hasFDerivAt_id y))
  have hs₂ : ContDiffAt ℝ 2 S x := contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)
  have hF : ContDiffAt ℝ 2 F x := hG.comp x hs₂
  have hD : fderiv ℝ F x x = fderiv ℝ G p (0, 0, x) :=
    DFunLike.congr_fun ((hG.differentiableAt (by simp)).hasFDerivAt.comp x (hs x)).fderiv x
  have hK (u : Space) :
      fderiv ℝ (fderiv ℝ F) x u u = fderiv ℝ (fderiv ℝ G) p (0, 0, u) (0, 0, u) := by
    have hnear : (fun y => fderiv ℝ F y u) =ᶠ[𝓝 x]
        (fun y => fderiv ℝ G (S y) (0, 0, u)) := by
      filter_upwards [(hs x).continuousAt.eventually (hG.eventually (by simp))] with y hy
      exact DFunLike.congr_fun ((hy.differentiableAt (by simp)).hasFDerivAt.comp y (hs y)).fderiv u
    have hleft := ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x
      (hF.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt).fderiv
    have hright := ((graphJet_eval hG (0, 0, u)).comp x (hs x)).fderiv
    exact DFunLike.congr_fun (hleft.symm.trans (hnear.fderiv_eq.trans hright)) u
  change _ = (J ^ 2)⁻¹ * sphericalLaplaceAt F x
  rw [sphericalLaplaceAt, laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  dsimp only
  rw [Fin.sum_univ_three]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, he, hK, hD]
  simp only [scaledAcousticGraphJet, ScaledAcousticJet.lapG, real_inner_self_eq_norm_sq,
    e.orthonormal.norm_eq_one, one_pow, one_mul, inv_pow]
  ring

private theorem graphJet_component {J a κ : ℝ} {ang : UnitSphere} {G : ℝ × ℝ × Space → ℝ}
    (hG : DifferentiableAt ℝ G (a, κ, (ang : Space))) {u : Space}
    (hu : inner ℝ (ang : Space) u = 0) :
    inner ℝ (phaseGraphAngularGradient J G a κ ang) u =
      J⁻¹ * fderiv ℝ G (a, κ, (ang : Space)) (0, 0, u) := by
  rw [inner_phaseGraphAngularGradient J hG, hu, zero_smul, sub_zero]

private theorem graphJet_tangent {ang : UnitSphere} {e : OrthonormalBasis (Fin 3) ℝ Space}
    (he : e 0 = (ang : Space)) {i : Fin 3} (hi : i ≠ 0) :
    inner ℝ (ang : Space) (e i) = 0 := by
  rw [← he]
  exact e.orthonormal.inner_eq_zero hi.symm

private theorem graphJet_normal_component {J a κ : ℝ} {ang : UnitSphere}
    {G : ℝ × ℝ × Space → ℝ} (hG : DifferentiableAt ℝ G (a, κ, (ang : Space))) :
    inner ℝ (phaseGraphAngularGradient J G a κ ang) (ang : Space) = 0 := by
  rw [inner_phaseGraphAngularGradient J hG, real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp ang.property, one_pow, one_smul, sub_self]
  change J⁻¹ * fderiv ℝ G (a, κ, (ang : Space)) 0 = 0
  rw [map_zero, mul_zero]

private theorem graphJet_grad_coordinates {J a κ : ℝ} {ang : UnitSphere}
    {G : ℝ × ℝ × Space → ℝ} {e : OrthonormalBasis (Fin 3) ℝ Space}
    (he : e 0 = (ang : Space)) (hG : DifferentiableAt ℝ G (a, κ, (ang : Space))) :
    let j := scaledAcousticGraphJet J G a κ ang e
    phaseGraphAngularGradient J G a κ ang = j.G₁ • e 1 + j.G₂ • e 2 := by
  intro j
  let g := phaseGraphAngularGradient J G a κ ang
  change g = _
  rw [← e.sum_repr' g, Fin.sum_univ_three]
  have hc (i : Fin 3) : inner ℝ (e i) g = inner ℝ g (e i) := real_inner_comm _ _
  simp only [hc]
  dsimp only [g]
  simp only [he, graphJet_normal_component hG, zero_smul, zero_add,
    graphJet_component hG (graphJet_tangent he (by decide : (1 : Fin 3) ≠ 0)),
    graphJet_component hG (graphJet_tangent he (by decide : (2 : Fin 3) ≠ 0))]
  rfl

private theorem graphJet_gradSq {J a κ : ℝ} {ang : UnitSphere} {G : ℝ × ℝ × Space → ℝ}
    {e : OrthonormalBasis (Fin 3) ℝ Space}
    (he : e 0 = (ang : Space)) (hG : DifferentiableAt ℝ G (a, κ, (ang : Space))) :
    ‖phaseGraphAngularGradient J G a κ ang‖ ^ 2 =
      (scaledAcousticGraphJet J G a κ ang e).gradSq := by
  rw [← real_inner_self_eq_norm_sq, graphJet_grad_coordinates he hG]
  simp only [inner_add_left, inner_add_right]
  simp only [real_inner_smul_left, real_inner_smul_right,
    e.orthonormal.inner_eq_zero (by decide : (1 : Fin 3) ≠ 2),
    e.orthonormal.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1), real_inner_self_eq_norm_sq,
    mul_zero, zero_add, add_zero, norm_smul, Real.norm_eq_abs,
    e.orthonormal.norm_eq_one, mul_one, sq_abs, ScaledAcousticJet.gradSq]
  simp only [pow_two]

private theorem graphJet_fderiv_gradSq {J a κ : ℝ} {ang : UnitSphere}
    {G : ℝ × ℝ × Space → ℝ} {e : OrthonormalBasis (Fin 3) ℝ Space}
    (he : e 0 = (ang : Space)) (hG : ContDiffAt ℝ 2 G (a, κ, (ang : Space)))
    (v : ℝ × ℝ × Space) (hv : inner ℝ (ang : Space) v.2.2 = 0) :
    let p := (a, κ, (ang : Space))
    let j := scaledAcousticGraphJet J G a κ ang e
    let Q := fun z : ℝ × ℝ × Space =>
      ‖phaseGraphAngularGradient J G z.1 z.2.1 (sphereNormalize z.2.2)‖ ^ 2
    let d := fun i => J⁻¹ * (fderiv ℝ (fderiv ℝ G) p v (0, 0, e i) -
      inner ℝ v.2.2 (e i) * fderiv ℝ G p (0, 0, (ang : Space)))
    DifferentiableAt ℝ Q p ∧ fderiv ℝ Q p v = 2 * (j.G₁ * d 1 + j.G₂ * d 2) := by
  intro p j Q d
  let c := fun (i : Fin 3) (z : ℝ × ℝ × Space) =>
    inner ℝ (phaseGraphAngularGradient J G z.1 z.2.1 (sphereNormalize z.2.2)) (e i)
  have hc (i : Fin 3) : DifferentiableAt ℝ (c i) p := by
    -- The gradient pairing is a product of the graph differential and the moving tangent projection.
    let n : (ℝ × ℝ × Space) → Space := fun z => (sphereNormalize z.2.2 : Space)
    let P := fun z : ℝ × ℝ × Space => (z.1, z.2.1, n z)
    have hn : DifferentiableAt ℝ n p := (hasFDerivAt_sphereNormalize
      (sphere_label_ne_zero ang)).differentiableAt.comp (g := fun y : Space => (sphereNormalize y : Space)) p
        (differentiableAt_snd.comp p differentiableAt_snd)
    have hp : DifferentiableAt ℝ P p := differentiableAt_fst.prodMk
      ((differentiableAt_fst.comp p differentiableAt_snd).prodMk hn)
    have hp₀ : P p = p := by simp [P, p, n, sphereNormalize_coe]
    have hG' : ContDiffAt ℝ 2 G (P p) := hp₀.symm ▸ hG
    have hf := ((hG'.fderiv_right (m := 1) le_rfl).differentiableAt_one.comp p hp)
    have hu : DifferentiableAt ℝ
        (fun z => ((0, 0, e i - inner ℝ (n z) (e i) • n z) : ℝ × ℝ × Space)) p :=
      (differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk
        ((differentiableAt_const _).sub ((hn.inner ℝ (differentiableAt_const _)).smul hn)))
    apply (hf.clm_apply hu |>.const_mul J⁻¹).congr_of_eventuallyEq
    filter_upwards [hp.continuousAt.eventually (hG'.eventually (by simp))] with z hz
    exact inner_phaseGraphAngularGradient J (hz.differentiableAt (by simp)) (e i)
  have hQ : Q = fun z => c 0 z ^ 2 + c 1 z ^ 2 + c 2 z ^ 2 := by
    funext z
    dsimp only [Q, c]
    rw [← real_inner_self_eq_norm_sq, ← e.sum_inner_mul_inner, Fin.sum_univ_three]
    simp only [real_inner_comm (e _) (phaseGraphAngularGradient ..), pow_two]
  have hv' : (v.1, v.2.1, v.2.2) = v := by cases v; rfl
  have hci {i : Fin 3} (hi : i ≠ 0) : fderiv ℝ (c i) p v = d i := by
    have h := fderiv_inner_phaseGraphAngularGradient_normalized_apply (J := J)
      (sphere_label_ne_zero ang) (by simpa only [sphereNormalize_coe] using hG) v (e i)
    simp only [sphereNormalize_coe, mem_sphere_zero_iff_norm.mp ang.property, inv_one, hv,
      graphJet_tangent he hi, zero_smul, sub_zero, one_smul, add_zero, hv'] at h
    change _ = J⁻¹ * (_ + fderiv ℝ G p (0, 0, -(inner ℝ v.2.2 (e i) • (ang : Space)))) at h
    have heq : ((0, 0, -(inner ℝ v.2.2 (e i) • (ang : Space))) : ℝ × ℝ × Space) =
        -(inner ℝ v.2.2 (e i) • ((0, 0, (ang : Space)) : ℝ × ℝ × Space)) := by simp
    rw [heq, map_neg, map_smul, smul_eq_mul] at h
    simpa only [d, sub_eq_add_neg] using h
  have hval {i : Fin 3} (hi : i ≠ 0) :
      c i p = J⁻¹ * fderiv ℝ G p (0, 0, e i) := by
    change inner ℝ (phaseGraphAngularGradient J G a κ (sphereNormalize (ang : Space))) (e i) = _
    rw [sphereNormalize_coe, graphJet_component (hG.differentiableAt (by simp))
      (graphJet_tangent he hi)]
  have hzero : c 0 p = 0 := by
    change inner ℝ (phaseGraphAngularGradient J G a κ (sphereNormalize (ang : Space))) (e 0) = _
    rw [sphereNormalize_coe, he, graphJet_normal_component (hG.differentiableAt (by simp))]
  have h := (((hc 0).hasFDerivAt.pow 2).fun_add ((hc 1).hasFDerivAt.pow 2)).fun_add
    ((hc 2).hasFDerivAt.pow 2)
  rw [hQ]
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    hzero, mul_zero, zero_mul, zero_add]
  rw [hci (by decide : (1 : Fin 3) ≠ 0), hci (by decide : (2 : Fin 3) ≠ 0),
    hval (by decide : (1 : Fin 3) ≠ 0), hval (by decide : (2 : Fin 3) ≠ 0)]
  change 2 * j.G₁ * d 1 + 2 * j.G₂ * d 2 = _
  ring

private theorem graphJet_fderiv_numerator {α L a κ : ℝ} {ang : UnitSphere}
    {G : ℝ × ℝ × Space → ℝ} {e : OrthonormalBasis (Fin 3) ℝ Space}
    (he : e 0 = (ang : Space)) (hG : ContDiffAt ℝ 2 G (a, κ, (ang : Space)))
    (hd : ScaledAcousticJet.chartDenom α L κ ≠ 0)
    (v : ℝ × ℝ × Space) (hv : inner ℝ (ang : Space) v.2.2 = 0) :
    let p := (a, κ, (ang : Space))
    let J := nullSphereRadius (α * L)
    let j := scaledAcousticGraphJet J G a κ ang e
    let r := 2 * fderiv ℝ (fderiv ℝ G) p v (0, 1, 0)
    let d := fun i => J⁻¹ * (fderiv ℝ (fderiv ℝ G) p v (0, 0, e i) -
      inner ℝ v.2.2 (e i) * fderiv ℝ G p (0, 0, (ang : Space)))
    fderiv ℝ (phaseGraphMetricLift α L G) p v =
      2 * r - α * (v.2.1 * j.R ^ 2 + 2 * κ * j.R * r +
        (ScaledAcousticJet.angularCoeffκ α L κ * v.2.1) * j.gradSq +
        2 * ScaledAcousticJet.angularCoeff α L κ * (j.G₁ * d 1 + j.G₂ * d 2)) := by
  intro p J j r d
  let R : ℝ × ℝ × Space → ℝ := fun z =>
    phaseGraphRadial G (z.1, z.2.1, (sphereNormalize z.2.2 : Space))
  let b := ScaledAcousticJet.angularCoeff α L
  let k : ℝ × ℝ × Space → ℝ := fun z => z.2.1
  let Q := fun z : ℝ × ℝ × Space =>
    ‖phaseGraphAngularGradient J G z.1 z.2.1 (sphereNormalize z.2.2)‖ ^ 2
  have hR₀ : R p = j.R := by simp only [R, p, sphereNormalize_coe]; rfl
  have hRd : DifferentiableAt ℝ R p := by
    have hn := (hasFDerivAt_sphereNormalize (sphere_label_ne_zero ang)).comp p
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)).comp p hasFDerivAt_snd)
    have hP := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
      ((hasFDerivAt_fst.comp p hasFDerivAt_snd).prodMk hn)
    have hG' : ContDiffAt ℝ 2 G (a, κ, (sphereNormalize (ang : Space) : Space)) := by
      simpa only [sphereNormalize_coe] using hG
    exact ((graphJet_eval hG' (0, 1, 0)).const_mul 2).differentiableAt.comp (g := phaseGraphRadial G) p
      hP.differentiableAt
  have hR : fderiv ℝ R p v = r := by
    have hG' : ContDiffAt ℝ 2 G (a, κ, (sphereNormalize (ang : Space) : Space)) := by
      simpa only [sphereNormalize_coe] using hG
    have h := fderiv_phase_graph_sphereNormalize_apply (sphere_label_ne_zero ang)
      ((graphJet_eval hG' (0, 1, 0)).const_mul 2).differentiableAt v
    simp only [sphereNormalize_coe, mem_sphere_zero_iff_norm.mp ang.property, inv_one,
      one_smul, sub_apply, id_apply, smulRight_apply, innerSL_apply_apply, hv,
      zero_smul, sub_zero] at h
    change fderiv ℝ R p v = _ at h
    rw [h, show (v.1, v.2.1, v.2.2) = v from by cases v; rfl]
    exact radial_fderiv_apply hG v
  have hk : HasFDerivAt k ((ContinuousLinearMap.fst ℝ ℝ Space).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))) p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  have hb := (ScaledAcousticJet.hasDerivAt_angularCoeff hd).hasFDerivAt.comp p hk
  obtain ⟨hQd, hQ⟩ := graphJet_fderiv_gradSq (J := J) he hG v hv
  have hQ₀ : Q p = j.gradSq := by
    simpa only [Q, p, sphereNormalize_coe] using
      graphJet_gradSq (J := J) he (hG.differentiableAt (by simp))
  have hcoeff (z : ℝ) : nullAngularCoefficient (α * L) z = b z := by
    change (1 - α * L) ^ 2 / (1 - α * L * z) ^ 2 = ((1 - α * L) / (1 - α * L * z)) ^ 2
    rw [div_pow]
  have heq : phaseGraphMetricLift α L G = fun z =>
      2 * R z - (α * k z) * R z ^ 2 - (α * b (k z)) * Q z := by
    funext z
    simp only [phaseGraphMetricLift, phaseGraphMetricNumerator, hcoeff, R, k, Q, J]
  have h := ((hRd.hasFDerivAt.const_mul 2).fun_sub
    ((hk.const_mul α).fun_mul (hRd.hasFDerivAt.pow 2))).fun_sub
    ((hb.const_mul α).fun_mul hQd.hasFDerivAt)
  have hh := DFunLike.congr_fun h.fderiv v
  change fderiv ℝ (fun z => 2 * R z - (α * k z) * R z ^ 2 - (α * b (k z)) * Q z) p v = _ at hh
  change fderiv ℝ Q p v = 2 * (j.G₁ * d 1 + j.G₂ * d 2) at hQ
  rw [heq, hh]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, comp_apply,
    toSpanSingleton_apply, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, hR₀, hR]
  change 2 * r - (α * κ * (2 * j.R * r) + j.R ^ 2 * (α * v.2.1)) -
    (α * b κ * fderiv ℝ Q p v + Q p * (α * (v.2.1 * ScaledAcousticJet.angularCoeffκ α L κ))) = _
  rw [hQ, hQ₀]
  ring

private theorem graphJet_inner_numerator {α L a κ : ℝ} {ang : UnitSphere}
    {G : ℝ × ℝ × Space → ℝ} {e : OrthonormalBasis (Fin 3) ℝ Space}
    (he : e 0 = (ang : Space)) (hG : ContDiffAt ℝ 2 G (a, κ, (ang : Space)))
    (hd : ScaledAcousticJet.chartDenom α L κ ≠ 0) :
    let J := nullSphereRadius (α * L)
    let j := scaledAcousticGraphJet J G a κ ang e
    inner ℝ (phaseGraphAngularGradient J G a κ ang)
      (phaseGraphAngularGradient J (phaseGraphMetricLift α L G) a κ ang) =
      j.gradGNumerator α L κ := by
  intro J j
  let p := (a, κ, (ang : Space))
  let N := phaseGraphMetricLift α L G
  let K := fderiv ℝ (fderiv ℝ G) p
  let D := fderiv ℝ G p
  let X := fun i : Fin 3 => ((0, 0, e i) : ℝ × ℝ × Space)
  let C := fun i k : Fin 3 =>
    J⁻¹ ^ 2 * (K (X i) (X k) - inner ℝ (e i) (e k) * D (0, 0, (ang : Space)))
  let P := fun i : Fin 3 => J⁻¹ * K (0, 1, 0) (X i)
  have hNd : DifferentiableAt ℝ N p :=
    (contDiffAt_phaseGraphMetricLift (α := α) (L := L) (sphere_label_ne_zero ang) hd
      (by simpa only [sphereNormalize_coe] using hG)).differentiableAt_one
  have hcomp {i : Fin 3} (hi : i ≠ 0) :
      inner ℝ (phaseGraphAngularGradient J N a κ ang) (e i) =
        2 * (2 * P i) - α * (2 * κ * j.R * (2 * P i) +
          2 * ScaledAcousticJet.angularCoeff α L κ * (j.G₁ * C i 1 + j.G₂ * C i 2)) := by
    have ht : inner ℝ (ang : Space) (e i) = 0 := graphJet_tangent he hi
    rw [graphJet_component hNd ht]
    have hf := graphJet_fderiv_numerator he hG hd (X i) ht
    dsimp only at hf
    change fderiv ℝ N p (X i) = 2 * (2 * K (X i) (0, 1, 0)) -
      α * (0 * j.R ^ 2 + 2 * κ * j.R * (2 * K (X i) (0, 1, 0)) +
        (ScaledAcousticJet.angularCoeffκ α L κ * 0) * j.gradSq +
        2 * ScaledAcousticJet.angularCoeff α L κ *
          (j.G₁ * (J⁻¹ * (K (X i) (X 1) - inner ℝ (e i) (e 1) * D (0, 0, (ang : Space)))) +
           j.G₂ * (J⁻¹ * (K (X i) (X 2) - inner ℝ (e i) (e 2) * D (0, 0, (ang : Space)))))) at hf
    rw [hf, hG.isSymmSndFDerivAt (by simp) (X i) (0, 1, 0)]
    dsimp only [P, C]
    ring
  have hsym : C 2 1 = C 1 2 := by
    dsimp only [C]
    rw [hG.isSymmSndFDerivAt (by simp) (X 2) (X 1), real_inner_comm (e 2) (e 1)]
  have hcomm (i : Fin 3) :
      inner ℝ (e i) (phaseGraphAngularGradient J N a κ ang) =
        inner ℝ (phaseGraphAngularGradient J N a κ ang) (e i) := real_inner_comm _ _
  rw [graphJet_grad_coordinates he (hG.differentiableAt (by simp)), inner_add_left]
  simp only [real_inner_smul_left]
  change j.G₁ * inner ℝ (e 1) (phaseGraphAngularGradient J N a κ ang) +
    j.G₂ * inner ℝ (e 2) (phaseGraphAngularGradient J N a κ ang) = _
  rw [hcomm 1, hcomm 2, hcomp (by decide : (1 : Fin 3) ≠ 0),
    hcomp (by decide : (2 : Fin 3) ≠ 0), hsym]
  change j.G₁ * (2 * (2 * j.Gκ₁) - α * (2 * κ * j.R * (2 * j.Gκ₁) +
      2 * ScaledAcousticJet.angularCoeff α L κ * (j.G₁ * j.G₁₁ + j.G₂ * j.G₁₂))) +
    j.G₂ * (2 * (2 * j.Gκ₂) - α * (2 * κ * j.R * (2 * j.Gκ₂) +
      2 * ScaledAcousticJet.angularCoeff α L κ * (j.G₁ * j.G₁₂ + j.G₂ * j.G₂₂))) = _
  unfold ScaledAcousticJet.gradGNumerator ScaledAcousticJet.gradGκ ScaledAcousticJet.hessGG
  ring

/-- The scalar jet gives the actual metric numerator of the graph. -/
theorem scaledAcousticGraphJet_numerator_eq {α L a κ : ℝ} {ang : UnitSphere}
    {G : ℝ × ℝ × Space → ℝ} {e : OrthonormalBasis (Fin 3) ℝ Space}
    (he : e 0 = (ang : Space)) (hG : DifferentiableAt ℝ G (a, κ, (ang : Space))) :
    (scaledAcousticGraphJet (nullSphereRadius (α * L)) G a κ ang e).numerator α L κ =
      phaseGraphMetricNumerator α L G a κ ang := by
  unfold ScaledAcousticJet.numerator phaseGraphMetricNumerator
  rw [graphJet_gradSq he hG]
  simp only [ScaledAcousticJet.angularCoeff, ScaledAcousticJet.chartDenom,
    div_pow, nullAngularCoefficient]
  rfl

/-- The model computed from the frame entries equals the residual formed directly
from the radial and phase derivatives and the angular Laplacian of the profile. -/
theorem scaledAcousticGraphJet_modelRhs_eq {J L δ a κ : ℝ} {ang : UnitSphere}
    {G : ℝ × ℝ × Space → ℝ} {e : OrthonormalBasis (Fin 3) ℝ Space}
    (he : e 0 = (ang : Space)) (hG : ContDiffAt ℝ 2 G (a, κ, (ang : Space))) :
    (scaledAcousticGraphJet J G a κ ang e).modelRhs L κ δ =
      acousticModelGraphRhs J L δ G a κ ang := by
  unfold ScaledAcousticJet.modelRhs acousticModelGraphRhs
  dsimp only
  rw [graphJet_lap e he hG, radial_fderiv_apply hG, radial_fderiv_apply hG]
  rfl

/-- The exactly scaled graph expression equals the scalar expression evaluated
on the profile jet. This uses the radial and angular derivatives of the lifted
numerator and the phase quotient rule. -/
theorem scaledAcousticGraphJet_scaledRhs_eq {α L δ a κ : ℝ} {ang : UnitSphere}
    {G : ℝ × ℝ × Space → ℝ} {e : OrthonormalBasis (Fin 3) ℝ Space}
    (he : e 0 = (ang : Space)) (hG : ContDiffAt ℝ 2 G (a, κ, (ang : Space)))
    (hd : ScaledAcousticJet.chartDenom α L κ ≠ 0)
    (hw : phaseGraphSlope α G (a, κ, (ang : Space)) ≠ 0) :
    (scaledAcousticGraphJet (nullSphereRadius (α * L)) G a κ ang e).scaledRhs α L κ δ =
      scaledAcousticGraphRhs α L δ G a κ ang := by
  let p := (a, κ, (ang : Space))
  let J := nullSphereRadius (α * L)
  let j := scaledAcousticGraphJet J G a κ ang e
  let N := phaseGraphMetricLift α L G
  let w := phaseGraphSlope α G
  have hH : N p = j.numerator α L κ := by
    exact (phaseGraphMetricLift_coe α L G a κ ang).trans
      (scaledAcousticGraphJet_numerator_eq he (hG.differentiableAt (by simp))).symm
  have hκ : fderiv ℝ N p (0, 1, 0) = j.numeratorκ α L κ := by
    have h := graphJet_fderiv_numerator he hG hd (0, 1, 0) (inner_zero_right _)
    dsimp only at h
    simp only [inner_zero_left, zero_mul, sub_zero, mul_one, one_mul] at h
    change _ = 2 * j.Rκ - α * (j.R ^ 2 + 2 * κ * j.R * j.Rκ +
      ScaledAcousticJet.angularCoeffκ α L κ * j.gradSq +
      2 * ScaledAcousticJet.angularCoeff α L κ * j.gradGκ) at h
    exact h
  have ha : fderiv ℝ N p (1, 0, 0) = j.numeratorA α L κ := by
    have h := graphJet_fderiv_numerator he hG hd (1, 0, 0) (inner_zero_right _)
    dsimp only at h
    simp only [inner_zero_left, zero_mul, mul_zero, sub_zero, zero_add, add_zero] at h
    change _ = 2 * j.Ra - α * (2 * κ * j.R * j.Ra +
      2 * ScaledAcousticJet.angularCoeff α L κ * j.gradGa) at h
    exact h
  have hquot : fderiv ℝ (fun z => N z / w z) p (1, 0, 0) =
      j.numeratorA α L κ / w p - j.numerator α L κ * (α * j.Gaa) / w p ^ 2 := by
    have h := fderiv_phaseGraph_numerator_div_slope_phase hd hG hw
    change fderiv ℝ (fun z => N z / w z) p (1, 0, 0) =
      (fderiv ℝ N p (1, 0, 0) * w p - N p * fderiv ℝ w p (1, 0, 0)) / w p ^ 2 at h
    rw [h, ha, hH, fderiv_phaseGraphSlope_phase hG]
    change (j.numeratorA α L κ * w p - j.numerator α L κ * (α * j.Gaa)) / w p ^ 2 = _
    field_simp [show w p ≠ 0 from hw]
  have hcoef : nullAngularCoefficient (α * L) κ = ScaledAcousticJet.angularCoeff α L κ := by
    rw [nullAngularCoefficient, ScaledAcousticJet.angularCoeff, div_pow]
    rfl
  unfold scaledAcousticGraphRhs
  dsimp only
  change j.scaledRhs α L κ δ = κ * fderiv ℝ (phaseGraphRadial G) p (0, 1, 0) +
    (nullAngularCoefficient (α * L) κ / 2) * sphericalLaplaceAtRadius J (fun y => G (a, κ, y)) ang +
    2 * L / (1 - α * L * κ) + (α - 2 * α * L * κ / (1 - α * L * κ)) * j.R -
    (1 - α * κ * j.R) * (fderiv ℝ N p (0, 1, 0) / N p) +
    (α * nullAngularCoefficient (α * L) κ / (2 * N p)) *
      inner ℝ (phaseGraphAngularGradient J G a κ ang) (phaseGraphAngularGradient J N a κ ang) +
    ((1 + 2 * α) / 2) * (fderiv ℝ (fun z => N z / w z) p (1, 0, 0) + δ * (N p / w p))
  rw [hquot, hκ, hH, graphJet_inner_numerator he hG hd, hcoef, ← graphJet_lap e he hG,
    radial_fderiv_apply hG]
  rfl

/-- Uniform zeroth-order comparison for actual graph profiles. The bound
`B⁻¹ ≤ R` gives both positivity of the first radial derivative and the inverse
bound. A common `B` gives the same error at every point where these scalar
bounds hold, including at zero and negative radial coordinates. -/
theorem scaled_acoustic_graph_model_estimate {α L δ a κ B : ℝ} {ang : UnitSphere}
    {G : ℝ × ℝ × Space → ℝ} {e : OrthonormalBasis (Fin 3) ℝ Space}
    (he : e 0 = (ang : Space)) (hG : ContDiffAt ℝ 2 G (a, κ, (ang : Space)))
    (hB : 1 ≤ B) (hα : 0 ≤ α) (hsmall : α * (2 * B) ^ 64 ≤ 1)
    (hL : |L| ≤ B) (hκ : |κ| ≤ B) (hδ : |δ| ≤ B)
    (hj : (scaledAcousticGraphJet (nullSphereRadius (α * L)) G a κ ang e).Bounded B)
    (hR : B⁻¹ ≤ phaseGraphRadial G (a, κ, (ang : Space))) :
    0 < 1 - α * L * κ ∧ 0 < phaseGraphSlope α G (a, κ, (ang : Space)) ∧
      0 < phaseGraphMetricNumerator α L G a κ ang ∧
      |scaledAcousticGraphRhs α L δ G a κ ang -
        acousticModelGraphRhs (nullSphereRadius (α * L)) L δ G a κ ang| ≤
          α * (2 * B) ^ 128 := by
  let j := scaledAcousticGraphJet (nullSphereRadius (α * L)) G a κ ang e
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hjR : 0 < j.R := (inv_pos.mpr hB₀).trans_le hR
  have hjRi : j.R⁻¹ ≤ B := (inv_le_comm₀ hjR hB₀).mpr hR
  obtain ⟨hd, hw, hH, herr⟩ := j.scaledRhs_model_estimate hB hα hsmall hL hκ hδ hj hjR hjRi
  have hw' : 0 < phaseGraphSlope α G (a, κ, (ang : Space)) := hw
  rw [scaledAcousticGraphJet_numerator_eq he (hG.differentiableAt (by simp))] at hH
  rw [scaledAcousticGraphJet_scaledRhs_eq he hG hd.ne' hw'.ne',
    scaledAcousticGraphJet_modelRhs_eq he hG] at herr
  exact ⟨hd, hw', hH, herr⟩

/-- At a local inverse graph the actual normalized Cartesian phase operator
differs from the model residual by at most the uniform scalar error. For an
exact phase solution this bounds the absolute model residual itself. -/
theorem scaled_acoustic_phase_model_estimate {α L δ T B : ℝ} {x : Space}
    {G a : ℝ × ℝ × Space → ℝ} (hα : 0 < α) (hL : 0 < L)
    (hq : 0 < T + ‖x‖) (hx : x ≠ 0) (hB : 1 ≤ B)
    (hsmall : α * (2 * B) ^ 64 ≤ 1) (hLB : |L| ≤ B) (hδ : |δ| ≤ B) :
    let z := nullPlaneCoords (α * L) T ‖x‖
    let ang := sphereNormalize x
    let y := (z.1, z.2, (ang : Space))
    let p := (a y, y.2)
    let J := nullSphereRadius (α * L)
    let w := phaseGraphSlope α G p
    let H := phaseGraphMetricNumerator α L G p.1 z.2 ang
    let A := nullPullback (α * L) (phaseGraphChartProfile a Prod.fst)
    ∀ (e : OrthonormalBasis (Fin 3) ℝ Space), e 0 = (ang : Space) →
      ContDiffAt ℝ 2 G p → ContDiffAt ℝ 2 a y →
      (∀ᶠ u in 𝓝 y, a u + α * G (a u, u.2) = u.1) →
      |z.2| ≤ B → (scaledAcousticGraphJet J G p.1 z.2 ang e).Bounded B →
      B⁻¹ ≤ phaseGraphRadial G p →
      (|H * phaseOperator α δ A (-T) x / (2 * w) -
        acousticModelGraphRhs J L δ G p.1 z.2 ang| ≤ α * (2 * B) ^ 128) ∧
      (phaseOperator α δ A (-T) x = 0 →
        |acousticModelGraphRhs J L δ G p.1 z.2 ang| ≤ α * (2 * B) ^ 128) := by
  intro z ang y p J w H A e he hG ha hgraph hκ hj hR
  have ht : 1 ≤ 2 * B := by linarith only [hB]
  have hp : 2 * B ≤ (2 * B) ^ 64 := by
    simpa only [pow_one] using pow_le_pow_right₀ ht (show (1 : ℕ) ≤ 64 by decide)
  have hαB := (mul_le_mul_of_nonneg_left hp hα.le).trans hsmall
  have hαL : α * L ≤ α * B :=
    mul_le_mul_of_nonneg_left ((le_abs_self L).trans hLB) hα.le
  have hLam : α * L < 1 := by linarith only [hαB, hαL]
  obtain ⟨_, hw, hH, herr⟩ :=
    scaled_acoustic_graph_model_estimate he hG hB hα.le hsmall hLB hκ hδ hj hR
  have heq : H * phaseOperator α δ A (-T) x / (2 * w) =
      scaledAcousticGraphRhs α L δ G p.1 z.2 ang :=
    scaled_acoustic_graph_eq hα hL hLam hq hx hG ha hgraph hw hH
  have hcomparison : |H * phaseOperator α δ A (-T) x / (2 * w) -
      acousticModelGraphRhs J L δ G p.1 z.2 ang| ≤ α * (2 * B) ^ 128 := heq ▸ herr
  refine ⟨hcomparison, fun hzero => ?_⟩
  simpa only [hzero, mul_zero, zero_div, zero_sub, abs_neg] using hcomparison

end NLW
