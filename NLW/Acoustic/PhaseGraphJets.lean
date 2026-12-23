module

public import NLW.Acoustic.PhaseGraphMetric
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

/-! # First derivatives of the scaled phase graph coefficients

These identities use the ambient differential of the graph profile and the
angular metric of the reference sphere in the scaled equation.
-/

public section

open Filter InnerProductSpace
open scoped ContDiff Topology
open ContinuousLinearMap

namespace NLW

/-- The first phase derivative of a graph profile at fixed radial and angular coordinates. -/
@[expose] noncomputable def phaseGraphPartialA (G : ℝ × ℝ × Space → ℝ)
    (p : ℝ × ℝ × Space) : ℝ :=
  fderiv ℝ G p (1, 0, 0)

/-- The metric numerator pulled back by normalization of the ambient angle. -/
@[expose] noncomputable def phaseGraphNormalizedNumerator (α L : ℝ)
    (G : ℝ × ℝ × Space → ℝ) (p : ℝ × ℝ × Space) : ℝ :=
  phaseGraphMetricNumerator α L G p.1 p.2.1 (sphereNormalize p.2.2)

private theorem hasFDerivAt_graphJet_eval {G : ℝ × ℝ × Space → ℝ}
    {p : ℝ × ℝ × Space} (hG : ContDiffAt ℝ 2 G p) (v : ℝ × ℝ × Space) :
    HasFDerivAt (fun q => fderiv ℝ G q v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ G) p)) p :=
  (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p
    (hG.fderiv_right (m := 1) (by decide)).differentiableAt_one.hasFDerivAt

/-- The phase derivative is differentiable for a locally `C²` graph. -/
theorem differentiableAt_phaseGraphPartialA {G : ℝ × ℝ × Space → ℝ}
    {p : ℝ × ℝ × Space} (hG : ContDiffAt ℝ 2 G p) :
    DifferentiableAt ℝ (phaseGraphPartialA G) p :=
  (hasFDerivAt_graphJet_eval hG (1, 0, 0)).differentiableAt

/-- The graph slope is differentiable for a locally `C²` graph. -/
theorem differentiableAt_phaseGraphSlope {α : ℝ} {G : ℝ × ℝ × Space → ℝ}
    {p : ℝ × ℝ × Space} (hG : ContDiffAt ℝ 2 G p) :
    DifferentiableAt ℝ (phaseGraphSlope α G) p :=
  ((hasFDerivAt_graphJet_eval hG (1, 0, 0)).const_mul α |>.const_add 1).differentiableAt

/-- The differential of the graph slope, in particular its phase and radial partials. -/
theorem fderiv_phaseGraphSlope_apply {α : ℝ} {G : ℝ × ℝ × Space → ℝ}
    {p : ℝ × ℝ × Space} (hG : ContDiffAt ℝ 2 G p) (v : ℝ × ℝ × Space) :
    fderiv ℝ (phaseGraphSlope α G) p v =
      α * fderiv ℝ (phaseGraphPartialA G) p v := by
  change fderiv ℝ (fun q => 1 + α * phaseGraphPartialA G q) p v = _
  rw [((differentiableAt_phaseGraphPartialA hG).hasFDerivAt.const_mul α
    |>.const_add 1).fderiv, smul_apply, smul_eq_mul]

/-- The phase partial of the slope is `α G_aa`. -/
theorem fderiv_phaseGraphSlope_phase {α : ℝ} {G : ℝ × ℝ × Space → ℝ}
    {p : ℝ × ℝ × Space} (hG : ContDiffAt ℝ 2 G p) :
    fderiv ℝ (phaseGraphSlope α G) p (1, 0, 0) =
      α * fderiv ℝ (fderiv ℝ G) p (1, 0, 0) (1, 0, 0) := by
  rw [fderiv_phaseGraphSlope_apply hG]
  exact congrArg (α * ·)
    (DFunLike.congr_fun (hasFDerivAt_graphJet_eval hG (1, 0, 0)).fderiv (1, 0, 0))

/-- The radial partial of the slope is `α G_aκ`. -/
theorem fderiv_phaseGraphSlope_radial {α : ℝ} {G : ℝ × ℝ × Space → ℝ}
    {p : ℝ × ℝ × Space} (hG : ContDiffAt ℝ 2 G p) :
    fderiv ℝ (phaseGraphSlope α G) p (0, 1, 0) =
      α * fderiv ℝ (phaseGraphPartialA G) p (0, 1, 0) :=
  fderiv_phaseGraphSlope_apply hG _

/-- The scaled angular gradient of the slope is `α ∇G_a`. -/
theorem phaseGraphAngularGradient_slope {α J a κ : ℝ} {G : ℝ × ℝ × Space → ℝ}
    {ang : UnitSphere} (hG : ContDiffAt ℝ 2 G (a, κ, (ang : Space))) :
    phaseGraphAngularGradient J (phaseGraphSlope α G) a κ ang =
      α • phaseGraphAngularGradient J (phaseGraphPartialA G) a κ ang := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_phaseGraphAngularGradient J (differentiableAt_phaseGraphSlope hG),
    real_inner_smul_left,
    inner_phaseGraphAngularGradient J (differentiableAt_phaseGraphPartialA hG),
    fderiv_phaseGraphSlope_apply hG, mul_left_comm]

private def graphJetAngularInclusion : Space →L[ℝ] ℝ × ℝ × Space :=
  (0 : Space →L[ℝ] ℝ).prod ((0 : Space →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space))

private noncomputable def graphJetAngularRiesz : ((ℝ × ℝ × Space) →L[ℝ] ℝ) →L[ℝ] Space :=
  (toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ Space (ℝ × ℝ × Space) ℝ).flip graphJetAngularInclusion)

private theorem inner_graphJetAngularRiesz (D : (ℝ × ℝ × Space) →L[ℝ] ℝ) (v : Space) :
    inner ℝ (graphJetAngularRiesz D) v = D (0, 0, v) :=
  toDual_symm_apply

private theorem phaseGraphAngularGradient_eq_projected {J a κ : ℝ}
    {G : ℝ × ℝ × Space → ℝ} {ang : UnitSphere}
    (hG : DifferentiableAt ℝ G (a, κ, (ang : Space))) :
    let U := graphJetAngularRiesz (fderiv ℝ G (a, κ, (ang : Space)))
    phaseGraphAngularGradient J G a κ ang =
      J⁻¹ • (U - inner ℝ (ang : Space) U • (ang : Space)) := by
  dsimp only
  apply ext_inner_right ℝ
  intro v
  rw [inner_phaseGraphAngularGradient J hG, real_inner_smul_left, inner_sub_left,
    real_inner_smul_left,
    ← inner_graphJetAngularRiesz (fderiv ℝ G (a, κ, (ang : Space)))
      (v - inner ℝ (ang : Space) v • (ang : Space)),
    inner_sub_right, real_inner_smul_right,
    real_inner_comm (graphJetAngularRiesz (fderiv ℝ G (a, κ, (ang : Space)))) (ang : Space),
    mul_comm (inner ℝ (ang : Space) v)]

private noncomputable def graphJetNormalize (p : ℝ × ℝ × Space) : ℝ × ℝ × Space :=
  (p.1, p.2.1, (sphereNormalize p.2.2 : Space))

private theorem contDiffAt_graphJetNormalize {p : ℝ × ℝ × Space} (hx : p.2.2 ≠ 0) :
    ContDiffAt ℝ 1 graphJetNormalize p := by
  have hκ : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × Space => q.2.1) p :=
    contDiffAt_fst.comp p contDiffAt_snd
  have hxproj : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × Space => q.2.2) p :=
    contDiffAt_snd.comp p contDiffAt_snd
  have hω : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × Space => (sphereNormalize q.2.2 : Space)) p :=
    ((contDiffAt_sphereNormalize hx).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp (g := fun y : Space => (sphereNormalize y : Space)) p hxproj
  exact contDiffAt_fst.prodMk (hκ.prodMk hω)

/-- The normalized numerator is differentiable wherever the angle can be normalized,
the profile is locally `C²`, and the radial denominator is nonzero. -/
theorem differentiableAt_phaseGraphNormalizedNumerator {α L : ℝ}
    {G : ℝ × ℝ × Space → ℝ} {p : ℝ × ℝ × Space} (hx : p.2.2 ≠ 0)
    (hb : 1 - α * L * p.2.1 ≠ 0)
    (hG : ContDiffAt ℝ 2 G (p.1, p.2.1, (sphereNormalize p.2.2 : Space))) :
    DifferentiableAt ℝ (phaseGraphNormalizedNumerator α L G) p := by
  have hn := (contDiffAt_graphJetNormalize hx).differentiableAt_one
  have hD := (hG.fderiv_right (m := 1) (by decide)).differentiableAt_one
  have hU : DifferentiableAt ℝ
      (fun q => graphJetAngularRiesz (fderiv ℝ G (graphJetNormalize q))) p :=
    graphJetAngularRiesz.differentiableAt.comp p (hD.comp p hn)
  have hωproj : DifferentiableAt ℝ (fun q : ℝ × ℝ × Space => q.2.2) (graphJetNormalize p) :=
    differentiableAt_snd.comp _ differentiableAt_snd
  have hω : DifferentiableAt ℝ (fun q : ℝ × ℝ × Space => (sphereNormalize q.2.2 : Space)) p :=
    hωproj.comp p hn
  have hκ : DifferentiableAt ℝ (fun q : ℝ × ℝ × Space => q.2.1) p :=
    differentiableAt_fst.comp p differentiableAt_snd
  have hR : DifferentiableAt ℝ (fun q => phaseGraphRadial G (graphJetNormalize q)) p :=
    (((hasFDerivAt_graphJet_eval hG (0, 1, 0)).differentiableAt).comp
      (f := graphJetNormalize) p hn).const_mul 2
  let den := fun q : ℝ × ℝ × Space => (1 - α * L * q.2.1) ^ 2
  have hconst : DifferentiableAt ℝ (fun _ : ℝ × ℝ × Space => (1 : ℝ)) p :=
    differentiableAt_const 1
  have hd : DifferentiableAt ℝ den p := (hconst.fun_sub (hκ.const_mul (α * L))).fun_pow 2
  have hinv := (hasDerivAt_inv (show den p ≠ 0 from pow_ne_zero _ hb)).hasFDerivAt.comp
    (f := den) p hd.hasFDerivAt
  have hb' : DifferentiableAt ℝ (fun q : ℝ × ℝ × Space =>
      nullAngularCoefficient (α * L) q.2.1) p := by
    simp only [nullAngularCoefficient, div_eq_mul_inv]
    exact hinv.differentiableAt.const_mul _
  have hQ := (hU.sub ((hω.inner ℝ hU).smul hω)).const_smul (nullSphereRadius (α * L))⁻¹
  have hgrad : DifferentiableAt ℝ (fun q : ℝ × ℝ × Space =>
      phaseGraphAngularGradient (nullSphereRadius (α * L)) G q.1 q.2.1
        (sphereNormalize q.2.2)) p := by
    apply hQ.congr_of_eventuallyEq
    filter_upwards [hn.continuousAt.eventually (hG.eventually (by simp))] with q hq
    exact phaseGraphAngularGradient_eq_projected (hq.differentiableAt (by simp))
  exact ((hR.const_mul 2).sub ((hκ.const_mul α).mul (hR.pow 2))).sub
    ((hb'.const_mul α).mul (hgrad.norm_sq ℝ))

private theorem hasDerivAt_graphJet_phaseSlice (a κ : ℝ) (x : Space) :
    HasDerivAt (fun t : ℝ => (t, κ, x)) (1, 0, 0) a :=
  (hasDerivAt_id a).prodMk ((hasDerivAt_const a κ).prodMk (hasDerivAt_const a x))

private noncomputable def graphJetScaledProjection (J : ℝ) (ang : UnitSphere) :
    Space →L[ℝ] Space :=
  J⁻¹ • (ContinuousLinearMap.id ℝ Space -
    (innerSL ℝ (ang : Space)).smulRight (ang : Space))

/-- The phase derivative commutes with the radius-scaled angular gradient.
The graph Hessian is symmetric on the phase and tangential increments. -/
theorem hasDerivAt_phaseGraphAngularGradient {J a κ : ℝ} {G : ℝ × ℝ × Space → ℝ}
    {ang : UnitSphere} (hG : ContDiffAt ℝ 2 G (a, κ, (ang : Space))) :
    HasDerivAt (fun t => phaseGraphAngularGradient J G t κ ang)
      (phaseGraphAngularGradient J (phaseGraphPartialA G) a κ ang) a := by
  let p : ℝ × ℝ × Space := (a, κ, (ang : Space))
  let P := (graphJetScaledProjection J ang).comp graphJetAngularRiesz
  have hslice := hasDerivAt_graphJet_phaseSlice a κ (ang : Space)
  have hD := (hG.fderiv_right (m := 1) (by decide)).differentiableAt_one
  have h := (P.hasFDerivAt.comp p hD.hasFDerivAt).comp_hasDerivAt
    (f := fun t => (t, κ, (ang : Space))) a hslice
  have hnear : (fun t : ℝ => phaseGraphAngularGradient J G t κ ang) =ᶠ[𝓝 a]
      fun t => P (fderiv ℝ G (t, κ, (ang : Space))) := by
    filter_upwards [hslice.continuousAt.eventually (hG.eventually (by simp))] with t ht
    exact phaseGraphAngularGradient_eq_projected (ht.differentiableAt (by simp))
  refine (h.congr_of_eventuallyEq hnear).congr_deriv ?_
  apply ext_inner_right ℝ
  intro v
  let D := fderiv ℝ (fderiv ℝ G) p (1, 0, 0)
  change inner ℝ (P D) v = _
  rw [inner_phaseGraphAngularGradient J (differentiableAt_phaseGraphPartialA hG),
    show P D = J⁻¹ • (graphJetAngularRiesz D -
      inner ℝ (ang : Space) (graphJetAngularRiesz D) • (ang : Space)) from rfl,
    real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    real_inner_comm (graphJetAngularRiesz D) (ang : Space),
    mul_comm (inner ℝ (graphJetAngularRiesz D) (ang : Space)) (inner ℝ (ang : Space) v),
    ← real_inner_smul_right, ← inner_sub_right, inner_graphJetAngularRiesz,
    show phaseGraphPartialA G = (fun q => fderiv ℝ G q (1, 0, 0)) from rfl,
    (hasFDerivAt_graphJet_eval hG (1, 0, 0)).fderiv]
  exact congrArg (J⁻¹ * ·) (hG.isSymmSndFDerivAt (by simp) _ _)

/-- The phase partial of the normalized metric numerator in the scaled equation. -/
theorem fderiv_phaseGraphNormalizedNumerator_phase {α L a κ : ℝ} {x : Space}
    {G : ℝ × ℝ × Space → ℝ} (hx : x ≠ 0) (hb : 1 - α * L * κ ≠ 0)
    (hG : ContDiffAt ℝ 2 G (a, κ, (sphereNormalize x : Space))) :
    let ang := sphereNormalize x
    let p := (a, κ, (ang : Space))
    let J := nullSphereRadius (α * L)
    fderiv ℝ (phaseGraphNormalizedNumerator α L G) (a, κ, x) (1, 0, 0) =
      4 * (1 - α * κ * phaseGraphRadial G p) *
        fderiv ℝ (phaseGraphPartialA G) p (0, 1, 0) -
      2 * α * nullAngularCoefficient (α * L) κ *
        inner ℝ (phaseGraphAngularGradient J G a κ ang)
          (phaseGraphAngularGradient J (phaseGraphPartialA G) a κ ang) := by
  dsimp only
  let ang := sphereNormalize x
  let p : ℝ × ℝ × Space := (a, κ, (ang : Space))
  let J := nullSphereRadius (α * L)
  let Ra := fun t => phaseGraphRadial G (t, κ, (ang : Space))
  let Q := fun t => phaseGraphAngularGradient J G t κ ang
  let B := fderiv ℝ (phaseGraphPartialA G) p (0, 1, 0)
  have hs := hasDerivAt_graphJet_phaseSlice a κ (ang : Space)
  have hB : fderiv ℝ (fderiv ℝ G) p (1, 0, 0) (0, 1, 0) = B := by
    change _ = fderiv ℝ (fun q => fderiv ℝ G q (1, 0, 0)) p (0, 1, 0)
    rw [(hasFDerivAt_graphJet_eval hG (1, 0, 0)).fderiv]
    exact hG.isSymmSndFDerivAt (by simp) _ _
  have hR : HasDerivAt Ra (2 * B) a := by
    rw [← hB]
    exact ((hasFDerivAt_graphJet_eval hG (0, 1, 0)).comp_hasDerivAt
      (f := fun t => (t, κ, (ang : Space))) a hs).const_mul 2
  have hQ := (hasDerivAt_phaseGraphAngularGradient (J := J) hG).norm_sq
  have h1 := (hR.const_mul 2).fun_sub ((hR.fun_pow 2).const_mul (α * κ))
  have h2 := h1.fun_sub (hQ.const_mul (α * nullAngularCoefficient (α * L) κ))
  have hd : DifferentiableAt ℝ (phaseGraphNormalizedNumerator α L G) (a, κ, x) :=
    differentiableAt_phaseGraphNormalizedNumerator hx hb hG
  have hh := (hd.hasFDerivAt.comp_hasDerivAt
    (f := fun t => (t, κ, x)) a (hasDerivAt_graphJet_phaseSlice a κ x)).deriv
  rw [← hh]
  change deriv (fun t => 2 * Ra t - (α * κ) * Ra t ^ 2 -
    (α * nullAngularCoefficient (α * L) κ) * ‖Q t‖ ^ 2) a = _
  rw [h2.deriv]
  change 2 * (2 * B) - α * κ * (2 * Ra a ^ 1 * (2 * B)) -
      α * nullAngularCoefficient (α * L) κ * (2 * inner ℝ (Q a) _) =
    4 * (1 - α * κ * Ra a) * B -
      2 * α * nullAngularCoefficient (α * L) κ * inner ℝ (Q a) _
  rw [pow_one]
  ring

private theorem differentiableAt_phaseGraphNormalizedNumerator_on_sphere {α L a κ : ℝ}
    {ang : UnitSphere} {G : ℝ × ℝ × Space → ℝ} (hb : 1 - α * L * κ ≠ 0)
    (hG : ContDiffAt ℝ 2 G (a, κ, (ang : Space))) :
    DifferentiableAt ℝ (phaseGraphNormalizedNumerator α L G) (a, κ, (ang : Space)) :=
  differentiableAt_phaseGraphNormalizedNumerator
    (p := (a, κ, (ang : Space)))
    (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp ang.property).trans_ne one_ne_zero))
    hb (by simpa only [sphereNormalize_coe] using hG)

/-- Differential of the logarithmic phase coefficient at a unit angular label. -/
theorem fderiv_phaseGraph_logCoefficient_apply {α L a κ : ℝ}
    {ang : UnitSphere} {G : ℝ × ℝ × Space → ℝ} (hb : 1 - α * L * κ ≠ 0)
    (hG : ContDiffAt ℝ 2 G (a, κ, (ang : Space)))
    (hH : phaseGraphNormalizedNumerator α L G (a, κ, (ang : Space)) ≠ 0)
    (hw : phaseGraphSlope α G (a, κ, (ang : Space)) ≠ 0) (v : ℝ × ℝ × Space) :
    let p := (a, κ, (ang : Space))
    let H := phaseGraphNormalizedNumerator α L G
    let w := phaseGraphSlope α G
    fderiv ℝ (fun q => Real.log (H q) - Real.log L + 2 * (q.1 + α * G q) -
      2 * Real.log (w q)) p v =
      fderiv ℝ H p v / H p + 2 * (v.1 + α * fderiv ℝ G p v) -
        2 * (fderiv ℝ w p v / w p) := by
  dsimp only
  have hnum := (differentiableAt_phaseGraphNormalizedNumerator_on_sphere hb hG).hasFDerivAt.log hH
  have hphase' := (hasFDerivAt_fst.add
    ((hG.differentiableAt (by simp)).hasFDerivAt.const_mul α)).const_mul 2
  have hslope := ((differentiableAt_phaseGraphSlope hG).hasFDerivAt.log hw).const_mul 2
  have h := ((hnum.sub_const (Real.log L)).fun_add hphase').fun_sub hslope
  have hv : (ContinuousLinearMap.fst ℝ ℝ (ℝ × Space)) v = v.1 := rfl
  simpa only [Pi.add_apply, sub_apply, add_apply, smul_apply, smul_eq_mul, hv,
    div_eq_inv_mul] using DFunLike.congr_fun h.fderiv v

/-- The phase derivative of the numerator divided by the slope at a unit angular label. -/
theorem fderiv_phaseGraph_numerator_div_slope_phase {α L a κ : ℝ}
    {ang : UnitSphere} {G : ℝ × ℝ × Space → ℝ} (hb : 1 - α * L * κ ≠ 0)
    (hG : ContDiffAt ℝ 2 G (a, κ, (ang : Space)))
    (hw : phaseGraphSlope α G (a, κ, (ang : Space)) ≠ 0) :
    let p := (a, κ, (ang : Space))
    let H := phaseGraphNormalizedNumerator α L G
    let w := phaseGraphSlope α G
    fderiv ℝ (fun q => H q / w q) p (1, 0, 0) =
      (fderiv ℝ H p (1, 0, 0) * w p - H p * fderiv ℝ w p (1, 0, 0)) / w p ^ 2 := by
  let p : ℝ × ℝ × Space := (a, κ, (ang : Space))
  let H := phaseGraphNormalizedNumerator α L G
  let w := phaseGraphSlope α G
  let slice := fun t : ℝ => (t, κ, (ang : Space))
  have hs : HasDerivAt slice (1, 0, 0) a := hasDerivAt_graphJet_phaseSlice a κ ang
  have hH : DifferentiableAt ℝ H p := differentiableAt_phaseGraphNormalizedNumerator_on_sphere hb hG
  have hW : DifferentiableAt ℝ w p := differentiableAt_phaseGraphSlope hG
  have hinv := (hasDerivAt_inv hw).hasFDerivAt.comp (f := w) p hW.hasFDerivAt
  have hquot : DifferentiableAt ℝ (fun q => H q / w q) p := by
    simp only [div_eq_mul_inv]
    exact hH.fun_mul hinv.differentiableAt
  dsimp only
  rw [← (hquot.hasFDerivAt.comp_hasDerivAt (f := slice) a hs).deriv]
  exact ((hH.hasFDerivAt.comp_hasDerivAt (f := slice) a hs).fun_div
    (hW.hasFDerivAt.comp_hasDerivAt (f := slice) a hs) hw).deriv

end NLW
