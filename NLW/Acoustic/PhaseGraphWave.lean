module

public import NLW.Acoustic.NullCoordinates
public import NLW.Acoustic.GraphHessian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The Cartesian wave operator of an inverse phase graph

The inverse Hessian enters in the two scalar null directions and in the
angular trace at fixed null coordinates.
-/

public section

open Filter
open scoped BigOperators ContDiff Topology

namespace NLW

private abbrev ProfilePoint := (ℝ × ℝ) × Space

private noncomputable abbrev assocProfile : ProfilePoint ≃ₗᵢ[ℝ] ℝ × (ℝ × Space) :=
  LinearIsometryEquiv.prodAssoc ℝ ℝ ℝ Space

private theorem fderiv_affine_slice {E H K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (L : E →L[ℝ] H) (c : H) {f : H → K} {x : E}
    (hf : DifferentiableAt ℝ f (L x + c)) (v : E) :
    fderiv ℝ (fun y => f (L y + c)) x v = fderiv ℝ f (L x + c) (L v) := by
  simpa only [Function.comp_def, Pi.add_apply, add_zero, ContinuousLinearMap.comp_apply] using
    DFunLike.congr_fun (hf.hasFDerivAt.comp x
      (L.hasFDerivAt.add (hasFDerivAt_const c x))).fderiv v

private theorem fderiv_directional {E K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup K] [NormedSpace ℝ K]
    {f : E → K} {x : E} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (u v : E) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x u = fderiv ℝ (fderiv ℝ f) x u v :=
  DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ K v).hasFDerivAt.comp x
    hf.hasFDerivAt).fderiv u

private theorem fderiv_two_affine_slice {E H K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (L : E →L[ℝ] H) (c : H) {f : H → K} {x : E}
    (hf : ContDiffAt ℝ 2 f (L x + c)) (u v : E) :
    fderiv ℝ (fderiv ℝ (fun y => f (L y + c))) x u v =
      fderiv ℝ (fderiv ℝ f) (L x + c) (L u) (L v) := by
  have hL : ContDiffAt ℝ 2 (fun y => L y + c) x :=
    L.contDiff.contDiffAt.add contDiffAt_const
  have hnear : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f (L y + c) :=
    hL.continuousAt.eventually (hf.eventually (by simp))
  have he : (fun y => fderiv ℝ (fun z => f (L z + c)) y v) =ᶠ[𝓝 x]
      fun y => fderiv ℝ f (L y + c) (L v) := by
    filter_upwards [hnear] with y hy
    exact fderiv_affine_slice L c (hy.differentiableAt (by simp)) v
  have hfcomp : ContDiffAt ℝ 2 (fun y => f (L y + c)) x := hf.comp x hL
  have hF := (hfcomp.fderiv_right (m := 1) (by decide)).differentiableAt_one
  have hD := (hf.fderiv_right (m := 1) (by decide)).differentiableAt_one
  have hDv : DifferentiableAt ℝ (fun y => fderiv ℝ f y (L v)) (L x + c) :=
    ((ContinuousLinearMap.apply ℝ K (L v)).hasFDerivAt.comp _ hD.hasFDerivAt).differentiableAt
  rw [← fderiv_directional hF, he.fderiv_eq, fderiv_affine_slice L c hDv,
    fderiv_directional hD]

private theorem fderiv_graph_reassociated {α s κ : ℝ} {dir : Space}
    {G : ProfilePoint → ℝ} {a : ℝ × (ℝ × Space) → ℝ}
    (ha : DifferentiableAt ℝ a (s, κ, dir))
    (hG : DifferentiableAt ℝ G ((a (s, κ, dir), κ), dir))
    (hw : 1 + α * fderiv ℝ G ((a (s, κ, dir), κ), dir) ((1, 0), 0) ≠ 0)
    (hgraph : ∀ᶠ y in 𝓝 (s, κ, dir), a y + α * G ((a y, y.2.1), y.2.2) = y.1)
    (v : ProfilePoint) :
    let p := ((a (s, κ, dir), κ), dir)
    fderiv ℝ (a ∘ assocProfile) ((s, κ), dir) v =
      (v.1.1 - α * fderiv ℝ G p ((0, v.1.2), v.2)) /
        (1 + α * fderiv ℝ G p ((1, 0), 0)) := by
  let R := assocProfile.toContinuousLinearEquiv
  have hR (u : ℝ × (ℝ × Space)) :
      fderiv ℝ (G ∘ R.symm) (a (s, κ, dir), κ, dir) u =
        fderiv ℝ G ((a (s, κ, dir), κ), dir) (R.symm u) :=
    DFunLike.congr_fun (hG.hasFDerivAt.comp (a (s, κ, dir), κ, dir)
      R.symm.toContinuousLinearMap.hasFDerivAt).fderiv u
  have hslope : phaseGraphSlope α (G ∘ R.symm) (a (s, κ, dir), κ, dir) =
      1 + α * fderiv ℝ G ((a (s, κ, dir), κ), dir) ((1, 0), 0) := by
    rw [phaseGraphSlope, hR]
    rfl
  have h := fderiv_phase_graph_inverse_apply ha
    (hG.comp (a (s, κ, dir), κ, dir) R.symm.toContinuousLinearMap.differentiableAt) (hslope.symm ▸ hw)
    hgraph (R v)
  simp only [Function.comp_def, ContinuousLinearEquiv.coe_coe] at h hR hslope
  rw [hslope, hR] at h
  exact (DFunLike.congr_fun (ha.hasFDerivAt.comp ((s, κ), dir)
    R.toContinuousLinearMap.hasFDerivAt).fderiv v).trans h

private theorem fderiv_two_graph_reassociated {α s κ : ℝ} {dir : Space}
    {G : ProfilePoint → ℝ} {a : ℝ × (ℝ × Space) → ℝ}
    (ha : ContDiffAt ℝ 2 a (s, κ, dir))
    (hG : ContDiffAt ℝ 2 G ((a (s, κ, dir), κ), dir))
    (hw : 1 + α * fderiv ℝ G ((a (s, κ, dir), κ), dir) ((1, 0), 0) ≠ 0)
    (hgraph : ∀ᶠ y in 𝓝 (s, κ, dir), a y + α * G ((a y, y.2.1), y.2.2) = y.1)
    (u v : ProfilePoint) :
    let p := ((a (s, κ, dir), κ), dir)
    let w := 1 + α * fderiv ℝ G p ((1, 0), 0)
    let lift := fun z : ProfilePoint =>
      (((z.1.1 - α * fderiv ℝ G p ((0, z.1.2), z.2)) / w, z.1.2), z.2)
    fderiv ℝ (fderiv ℝ (a ∘ assocProfile)) ((s, κ), dir) u v =
      (-α / w) * fderiv ℝ (fderiv ℝ G) p (lift u) (lift v) := by
  let R := assocProfile.toContinuousLinearEquiv
  have hR (z : ℝ × (ℝ × Space)) :
      fderiv ℝ (G ∘ R.symm) (a (s, κ, dir), κ, dir) z =
        fderiv ℝ G ((a (s, κ, dir), κ), dir) (R.symm z) :=
    DFunLike.congr_fun ((hG.differentiableAt (by simp)).hasFDerivAt.comp (a (s, κ, dir), κ, dir)
      R.symm.toContinuousLinearMap.hasFDerivAt).fderiv z
  have hslope : phaseGraphSlope α (G ∘ R.symm) (a (s, κ, dir), κ, dir) =
      1 + α * fderiv ℝ G ((a (s, κ, dir), κ), dir) ((1, 0), 0) := by
    rw [phaseGraphSlope, hR]
    rfl
  have h := iteratedFDeriv_two_phase_graph_inverse_apply ha
    (hG.comp (a (s, κ, dir), κ, dir) R.symm.toContinuousLinearMap.contDiff.contDiffAt) (hslope.symm ▸ hw)
    hgraph (R u) (R v)
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    phaseGraphLift, Function.comp_def, ContinuousLinearEquiv.coe_coe] at h
  simp only [Function.comp_def] at hslope hR
  rw [hslope, hR, hR] at h
  have hleft := fderiv_two_affine_slice R.toContinuousLinearMap 0
    (f := a) (x := ((s, κ), dir)) (by
      rw [add_zero]
      exact ha) u v
  simp only [add_zero, ContinuousLinearEquiv.coe_coe] at hleft
  have hright (z z' : ℝ × (ℝ × Space)) := fderiv_two_affine_slice
    R.symm.toContinuousLinearMap 0 (f := G) (x := (a (s, κ, dir), κ, dir))
    (by
      rw [add_zero]
      exact hG) z z'
  simp only [add_zero, ContinuousLinearEquiv.coe_coe] at hright
  rw [hright] at h
  exact hleft.trans h

private theorem hessian_smul_add_self {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) {e v : E} (h : B v e = B e v) (c : ℝ) :
    B (c • e + v) (c • e + v) = B v v + 2 * c * B v e + c ^ 2 * B e e := by
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, h]
  ring1

private theorem fderiv_angular_slice {G : ProfilePoint → ℝ} {p : ProfilePoint}
    (hG : DifferentiableAt ℝ G p) (v : Space) :
    fderiv ℝ (fun y => G (p.1, y)) p.2 v = fderiv ℝ G p (0, v) := by
  simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, zero_add, add_zero] using
    fderiv_affine_slice (ContinuousLinearMap.inr ℝ (ℝ × ℝ) Space) (p.1, 0)
      (x := p.2) (f := G) (by simpa using hG) v

private theorem fderiv_two_angular_slice {G : ProfilePoint → ℝ} {p : ProfilePoint}
    (hG : ContDiffAt ℝ 2 G p) (u v : Space) :
    fderiv ℝ (fderiv ℝ (fun y => G (p.1, y))) p.2 u v =
      fderiv ℝ (fderiv ℝ G) p (0, u) (0, v) := by
  simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, zero_add, add_zero] using
    fderiv_two_affine_slice (ContinuousLinearMap.inr ℝ (ℝ × ℝ) Space) (p.1, 0)
      (x := p.2) (f := G) (by simpa using hG) u v

private theorem sphericalLaplaceAt_eq_tangent_trace (F : Space → ℝ) (dir : UnitSphere)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (he : e 0 = (dir : Space)) :
    sphericalLaplaceAt F (dir : Space) =
      fderiv ℝ (fderiv ℝ F) (dir : Space) (e 1) (e 1) +
        fderiv ℝ (fderiv ℝ F) (dir : Space) (e 2) (e 2) -
        2 * fderiv ℝ F (dir : Space) (dir : Space) := by
  rw [sphericalLaplaceAt, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.sum_univ_three, he]
  ring1

private theorem spherical_inner_eq_two_tangent {X Y : Space} {dir : UnitSphere}
    (e : OrthonormalBasis (Fin 3) ℝ Space) (he : e 0 = (dir : Space))
    (hX : inner ℝ X (dir : Space) = 0) :
    inner ℝ X Y = inner ℝ X (e 1) * inner ℝ Y (e 1) +
      inner ℝ X (e 2) * inner ℝ Y (e 2) := by
  rw [← e.sum_inner_mul_inner X Y, Fin.sum_univ_three, he, hX, zero_mul, zero_add,
    real_inner_comm (e 1) Y, real_inner_comm (e 2) Y]

/-- The angular trace of the local inverse graph at fixed null coordinates.
The angular derivatives of the graph profile hold the phase and radial label fixed. -/
theorem phase_graph_sphericalLaplaceAt {α s κ : ℝ} {dir : UnitSphere}
    {G : (ℝ × ℝ) × Space → ℝ} {a : ℝ × (ℝ × Space) → ℝ}
    (ha : ContDiffAt ℝ 2 a (s, κ, (dir : Space)))
    (hG : ContDiffAt ℝ 2 G ((a (s, κ, (dir : Space)), κ), (dir : Space)))
    (hw : 1 + α * fderiv ℝ G ((a (s, κ, (dir : Space)), κ), (dir : Space)) ((1, 0), 0) ≠ 0)
    (hgraph : ∀ᶠ y in 𝓝 (s, κ, (dir : Space)), a y + α * G ((a y, y.2.1), y.2.2) = y.1) :
    let p := ((a (s, κ, (dir : Space)), κ), (dir : Space))
    let w := 1 + α * fderiv ℝ G p ((1, 0), 0)
    let P := fun y : Space => G (p.1, y)
    let Pa := fun y : Space => fderiv ℝ G (p.1, y) ((1, 0), 0)
    let Gaa := fderiv ℝ (fderiv ℝ G) p ((1, 0), 0) ((1, 0), 0)
    w * sphericalLaplaceAt (fun y : Space => a (s, κ, y)) (dir : Space) =
      -α * (sphericalLaplaceAt P (dir : Space) -
        2 * α / w * inner ℝ (sphericalGradientAt P dir) (sphericalGradientAt Pa dir) +
        (α / w) ^ 2 * ‖sphericalGradientAt P dir‖ ^ 2 * Gaa) := by
  intro p w P Pa Gaa
  let x : ProfilePoint := ((s, κ), (dir : Space))
  let F := fun y : Space => a (s, κ, y)
  let B := fderiv ℝ (fderiv ℝ G) p
  have hA : ContDiffAt ℝ 2 (a ∘ assocProfile) x :=
    ha.comp x assocProfile.toContinuousLinearMap.contDiff.contDiffAt
  have hsymm : ∀ u v, B u v = B v u := hG.isSymmSndFDerivAt (by simp)
  have hfirst (v : Space) :
      fderiv ℝ F (dir : Space) v =
        (-α / w) * fderiv ℝ P (dir : Space) v := by
    change fderiv ℝ (fun y => (a ∘ assocProfile) (x.1, y)) x.2 v = _
    rw [fderiv_angular_slice (hA.differentiableAt (by simp))]
    change fderiv ℝ (a ∘ assocProfile) ((s, κ), (dir : Space)) ((0, 0), v) = _
    have h := fderiv_graph_reassociated (ha.differentiableAt (by simp))
      (hG.differentiableAt (by simp)) hw hgraph ((0, 0), v)
    change _ = (0 - α * fderiv ℝ G p (0, v)) / w at h
    rw [h, fderiv_angular_slice (p := p) (hG.differentiableAt (by simp))]
    ring1
  have hsecond (v : Space) :
      fderiv ℝ (fderiv ℝ F) (dir : Space) v v = (-α / w) *
        (fderiv ℝ (fderiv ℝ P) (dir : Space) v v -
          2 * α / w * fderiv ℝ P (dir : Space) v * fderiv ℝ Pa (dir : Space) v +
          (α / w) ^ 2 * (fderiv ℝ P (dir : Space) v) ^ 2 * Gaa) := by
    change fderiv ℝ (fderiv ℝ (fun y => (a ∘ assocProfile) (x.1, y))) x.2 v v = _
    rw [fderiv_two_angular_slice hA]
    change fderiv ℝ (fderiv ℝ (a ∘ assocProfile)) ((s, κ), (dir : Space))
      ((0, 0), v) ((0, 0), v) = _
    have hD : DifferentiableAt ℝ (fderiv ℝ G) p :=
      (hG.fderiv_right (m := 1) (by decide)).differentiableAt_one
    have hDa : DifferentiableAt ℝ (fun y => fderiv ℝ G y ((1, 0), 0)) p :=
      ((ContinuousLinearMap.apply ℝ ℝ (((1, 0), 0) : ProfilePoint)).hasFDerivAt.comp
        p hD.hasFDerivAt).differentiableAt
    change _ = (-α / w) * (fderiv ℝ (fderiv ℝ (fun y => G (p.1, y))) p.2 v v -
      2 * α / w * fderiv ℝ (fun y => G (p.1, y)) p.2 v *
        fderiv ℝ (fun y => fderiv ℝ G (p.1, y) ((1, 0), 0)) p.2 v +
      (α / w) ^ 2 * (fderiv ℝ (fun y => G (p.1, y)) p.2 v) ^ 2 * Gaa)
    rw [fderiv_two_angular_slice (p := p) hG,
      fderiv_angular_slice (p := p) (hG.differentiableAt (by simp)),
      fderiv_angular_slice hDa, fderiv_directional hD]
    have h := fderiv_two_graph_reassociated ha hG hw hgraph ((0, 0), v) ((0, 0), v)
    let c := (0 - α * fderiv ℝ G p (0, v)) / w
    change _ = (-α / w) * B ((c, 0), v) ((c, 0), v) at h
    have hsplit : (((c, 0), v) : ProfilePoint) = c • (((1, 0), 0) : ProfilePoint) + (0, v) := by
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, smul_zero,
        add_zero, zero_add]
    rw [h, hsplit, hessian_smul_add_self B (hsymm _ _)]
    dsimp only [c, Gaa, B]
    ring1
  have ho : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ => (dir : Space))) := by
    rw [orthonormal_subsingleton_iff]
    exact fun _ => mem_sphere_zero_iff_norm.mp dir.property
  obtain ⟨e, he'⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp [Space])
  have he : e 0 = (dir : Space) := he' 0 (Set.mem_singleton 0)
  have ht (i : Fin 3) (hi : i ≠ 0) : inner ℝ (dir : Space) (e i) = 0 := by
    rw [← he]
    exact e.orthonormal.inner_eq_zero hi.symm
  have hgrad (K : Space → ℝ) (i : Fin 3) (hi : i ≠ 0) :
      inner ℝ (sphericalGradientAt K dir) (e i) = fderiv ℝ K (dir : Space) (e i) := by
    rw [inner_sphericalGradientAt, ht i hi, zero_smul, sub_zero]
  have hmul : w * (-α / w) = -α := by field_simp [show w ≠ 0 from hw]
  change w * sphericalLaplaceAt F (dir : Space) = _
  rw [sphericalLaplaceAt_eq_tangent_trace F dir e he, sphericalLaplaceAt_eq_tangent_trace P dir e he,
    hsecond, hsecond, hfirst, ← real_inner_self_eq_norm_sq,
    spherical_inner_eq_two_tangent (Y := sphericalGradientAt Pa dir) e he
      (inner_sphericalGradientAt_self P dir),
    spherical_inner_eq_two_tangent (Y := sphericalGradientAt P dir) e he
      (inner_sphericalGradientAt_self P dir)]
  simp only [hgrad _ 1 (by decide), hgrad _ 2 (by decide)]
  rw [show ∀ c x y z : ℝ, c * x + c * y - 2 * (c * z) = c * (x + y - 2 * z) from
    fun c x y z => by ring, ← mul_assoc, hmul]
  ring1

private theorem fderiv_scalar_slice {F : ProfilePoint → ℝ} {p : ProfilePoint}
    (hF : DifferentiableAt ℝ F p) (v : ℝ × ℝ) :
    fderiv ℝ (fun y => F (y, p.2)) p.1 v = fderiv ℝ F p (v, 0) := by
  simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, zero_add, add_zero] using
    fderiv_affine_slice (ContinuousLinearMap.inl ℝ (ℝ × ℝ) Space) (0, p.2)
      (x := p.1) (f := F) (by simpa using hF) v

private theorem fderiv_two_scalar_slice {F : ProfilePoint → ℝ} {p : ProfilePoint}
    (hF : ContDiffAt ℝ 2 F p) (u v : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (fun y => F (y, p.2))) p.1 u v =
      fderiv ℝ (fderiv ℝ F) p (u, 0) (v, 0) := by
  simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, zero_add, add_zero] using
    fderiv_two_affine_slice (ContinuousLinearMap.inl ℝ (ℝ × ℝ) Space) (0, p.2)
      (x := p.1) (f := F) (by simpa using hF) u v

/-- The complete scaled Cartesian wave operator of a local inverse phase graph. Here the scalar
chart is built with parameter lam, which is α L in the paper. The formula includes the angular trace
on the reference sphere and applies through κ = 0. -/
theorem scaled_phase_graph_waveOperator {α lam T : ℝ} {x : Space}
    {G : (ℝ × ℝ) × Space → ℝ} {a : ℝ × (ℝ × Space) → ℝ}
    (hlam : 0 < lam) (hlam' : lam < 1) (hq : 0 < T + ‖x‖) (hx : x ≠ 0) :
    let q := T + ‖x‖
    let z := nullPlaneCoords lam T ‖x‖
    let dir := sphereNormalize x
    let p := ((a (z.1, z.2, (dir : Space)), z.2), (dir : Space))
    let w := 1 + α * fderiv ℝ G p ((1, 0), 0)
    let R := 2 * fderiv ℝ G p ((0, 1), 0)
    let J := nullSphereRadius lam
    let b := nullAngularCoefficient lam z.2
    let d := 1 - lam * z.2
    let P := fun y : Space => G (p.1, y)
    let Pa := fun y : Space => fderiv ℝ G (p.1, y) ((1, 0), 0)
    let gradG := sphericalGradientAtRadius J P dir
    let H := 2 * R - α * z.2 * R ^ 2 - α * b * ‖gradG‖ ^ 2
    let B := fderiv ℝ (fderiv ℝ G) p
    ContDiffAt ℝ 2 a (z.1, z.2, (dir : Space)) →
    ContDiffAt ℝ 2 G p →
    w ≠ 0 →
    (∀ᶠ y in 𝓝 (z.1, z.2, (dir : Space)), a y + α * G ((a y, y.2.1), y.2.2) = y.1) →
    w * (lam * q ^ 2 * waveOperator (nullPullback lam (fun y =>
      a (y.1.1, y.1.2, y.2))) (-T) x) =
      4 * lam / d - (4 * α * lam * z.2 / d) * R +
        α * (4 * z.2 * B ((0, 1), 0) ((0, 1), 0) +
          (4 * (1 - α * z.2 * R) / w) * B ((1, 0), 0) ((0, 1), 0) +
          b * sphericalLaplaceAtRadius J P dir -
          (2 * α * b / w) * inner ℝ gradG (sphericalGradientAtRadius J Pa dir) -
          (α * H / w ^ 2) * B ((1, 0), 0) ((1, 0), 0)) := by
  intro q z dir p w R J b d P Pa gradG H B ha hG hw hgraph
  let y₀ : ProfilePoint := (z, (dir : Space))
  let A := fun y : ℝ × ℝ => a (y.1, y.2, (dir : Space))
  let Gκ := fderiv ℝ G p ((0, 1), 0)
  let ea : ProfilePoint := ((1, 0), 0)
  let eκ : ProfilePoint := ((0, 1), 0)
  have hA : ContDiffAt ℝ 2 (a ∘ assocProfile) y₀ :=
    ha.comp y₀ assocProfile.toContinuousLinearMap.contDiff.contDiffAt
  have hfirst (v : ℝ × ℝ) : fderiv ℝ A z v =
      (v.1 - α * fderiv ℝ G p ((0, v.2), 0)) / w := by
    change fderiv ℝ (fun y => (a ∘ assocProfile) (y, y₀.2)) y₀.1 v = _
    rw [fderiv_scalar_slice (hA.differentiableAt (by simp))]
    exact fderiv_graph_reassociated (ha.differentiableAt (by simp))
      (hG.differentiableAt (by simp)) hw hgraph (v, 0)
  have hs : fderiv ℝ A z (1, 0) = 1 / w := by
    rw [hfirst]
    change (1 - α * fderiv ℝ G p 0) / w = 1 / w
    rw [map_zero, mul_zero, sub_zero]
  have hk : fderiv ℝ A z (0, 1) = -α * Gκ / w := by
    rw [hfirst]
    change (0 - α * Gκ) / w = _
    ring1
  have hsecond (u v : ℝ × ℝ) :
      fderiv ℝ (fderiv ℝ A) z u v =
        (-α / w) * B (fderiv ℝ A z u • ea + u.2 • eκ) (fderiv ℝ A z v • ea + v.2 • eκ) := by
    change fderiv ℝ (fderiv ℝ (fun y => (a ∘ assocProfile) (y, y₀.2))) y₀.1 u v = _
    rw [fderiv_two_scalar_slice hA, hfirst, hfirst]
    simpa only [ea, eκ, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero,
      smul_zero, add_zero, zero_add] using fderiv_two_graph_reassociated ha hG hw hgraph (u, 0) (v, 0)
  have hsk : fderiv ℝ (fderiv ℝ A) z (1, 0) (0, 1) =
      (-α / w) * (B ea eκ / w - α * Gκ / w ^ 2 * B ea ea) := by
    rw [hsecond, hs, hk]
    simp only [zero_smul, one_smul, add_zero, map_smul, map_add, smul_apply, smul_eq_mul]
    field_simp [hw]
    ring1
  have hkk : fderiv ℝ (fderiv ℝ A) z (0, 1) (0, 1) =
      (-α / w) * (B eκ eκ - 2 * α * Gκ / w * B ea eκ + (α * Gκ / w) ^ 2 * B ea ea) := by
    have hsymm : B eκ ea = B ea eκ := hG.isSymmSndFDerivAt (by simp) _ _
    rw [hsecond, hk, one_smul, hessian_smul_add_self B hsymm, hsymm]
    ring1
  have hang : w * sphericalLaplaceAtRadius J (fun y => a (z.1, z.2, y)) dir =
      -α * (sphericalLaplaceAtRadius J P dir -
        (2 * α / w) * inner ℝ gradG (sphericalGradientAtRadius J Pa dir) +
        (α / w) ^ 2 * ‖gradG‖ ^ 2 * B ea ea) := by
    have h := phase_graph_sphericalLaplaceAt ha hG hw hgraph
    change w * sphericalLaplaceAt (fun y => a (z.1, z.2, y)) (dir : Space) =
      -α * (sphericalLaplaceAt P (dir : Space) -
        (2 * α / w) * inner ℝ (sphericalGradientAt P dir) (sphericalGradientAt Pa dir) +
        (α / w) ^ 2 * ‖sphericalGradientAt P dir‖ ^ 2 * B ea ea) at h
    simp only [gradG, sphericalLaplaceAtRadius, sphericalGradientAtRadius,
      real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inv_pow]
    rw [show ∀ w j l : ℝ, w * (j * l) = j * (w * l) from fun w j l => by ring, h]
    ring1
  have hwave := scaled_nullPullback_waveOperator hlam hlam' hq hx hA
  change lam * q ^ 2 * waveOperator (nullPullback lam (fun y => a (y.1.1, y.1.2, y.2))) (-T) x =
    (4 * lam / d) * fderiv ℝ A z (1, 0) + (8 * lam * z.2 / d) * fderiv ℝ A z (0, 1) -
      4 * iteratedFDeriv ℝ 2 A z ![(1, 0), (0, 1)] -
      4 * z.2 * iteratedFDeriv ℝ 2 A z ![(0, 1), (0, 1)] -
      b * sphericalLaplaceAtRadius J (fun y => a (z.1, z.2, y)) dir at hwave
  rw [hwave]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hs, hk, hsk, hkk]
  rw [show ∀ w f g h i b l : ℝ, w * (f + g - h - i - b * l) =
    w * (f + g - h - i) - b * (w * l) from fun w f g h i b l => by ring, hang]
  have hd : d ≠ 0 := by
    change 1 - lam * (nullPlaneCoords lam T ‖x‖).2 ≠ 0
    rw [one_sub_mul_nullPlaneCoords_snd hlam.ne' hq.ne']
    exact div_ne_zero (mul_ne_zero (by norm_num) (norm_ne_zero_iff.mpr hx)) hq.ne'
  change _ = 4 * lam / d - (4 * α * lam * z.2 / d) * (2 * Gκ) +
    α * (4 * z.2 * B eκ eκ + (4 * (1 - α * z.2 * (2 * Gκ)) / w) * B ea eκ +
      b * sphericalLaplaceAtRadius J P dir -
      (2 * α * b / w) * inner ℝ gradG (sphericalGradientAtRadius J Pa dir) -
      (α * (2 * (2 * Gκ) - α * z.2 * (2 * Gκ) ^ 2 - α * b * ‖gradG‖ ^ 2) / w ^ 2) * B ea ea)
  field_simp [hw, hd]
  ring1

end NLW
