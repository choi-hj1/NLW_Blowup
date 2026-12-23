module

public import NLW.Acoustic.PhaseGraphMetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

/-! # The logarithm of the inverse phase metric in the regular null chart -/

public section

open Filter InnerProductSpace
open scoped ContDiff Topology

namespace NLW

/-- The metric numerator as an ambient graph profile, constant along positive
rays in its angular argument. -/
@[expose] noncomputable def phaseGraphMetricLift (α L : ℝ)
    (G : ℝ × ℝ × Space → ℝ) (p : ℝ × ℝ × Space) : ℝ :=
  phaseGraphMetricNumerator α L G p.1 p.2.1 (sphereNormalize p.2.2)

/-- At a unit angular label, the lift recovers the original numerator. -/
@[simp] theorem phaseGraphMetricLift_coe (α L : ℝ)
    (G : ℝ × ℝ × Space → ℝ) (a κ : ℝ) (ang : UnitSphere) :
    phaseGraphMetricLift α L G (a, κ, (ang : Space)) =
      phaseGraphMetricNumerator α L G a κ ang := by
  rw [phaseGraphMetricLift, sphereNormalize_coe]

/-- The graph profile for the logarithm of the true Cartesian metric square.
The term `2(a + α G)` represents the factor `q⁻²`. -/
@[expose] noncomputable def phaseGraphMetricLog (α L : ℝ)
    (G : ℝ × ℝ × Space → ℝ) (p : ℝ × ℝ × Space) : ℝ :=
  Real.log (phaseGraphMetricLift α L G p) - Real.log L +
    2 * (p.1 + α * G p) - 2 * Real.log (phaseGraphSlope α G p)

/-- The slope is locally `C¹` for a locally `C²` graph. -/
theorem contDiffAt_phaseGraphSlope {α : ℝ} {G : ℝ × ℝ × Space → ℝ}
    {p : ℝ × ℝ × Space} (hG : ContDiffAt ℝ 2 G p) :
    ContDiffAt ℝ 1 (phaseGraphSlope α G) p := by
  exact contDiffAt_const.add (contDiffAt_const.mul
    ((hG.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const))

/-- The lifted numerator is locally `C¹` away from the angular origin and
the pole of the null angular coefficient. -/
theorem contDiffAt_phaseGraphMetricLift {α L a κ : ℝ} {y : Space}
    {G : ℝ × ℝ × Space → ℝ} (hy : y ≠ 0) (hb : 1 - (α * L) * κ ≠ 0)
    (hG : ContDiffAt ℝ 2 G (a, κ, (sphereNormalize y : Space))) :
    ContDiffAt ℝ 1 (phaseGraphMetricLift α L G) (a, κ, y) := by
  let p : ℝ × ℝ × Space := (a, κ, y)
  let N : (ℝ × ℝ × Space) → Space := fun z => (sphereNormalize z.2.2 : Space)
  let P : (ℝ × ℝ × Space) → ℝ × ℝ × Space := fun z => (z.1, z.2.1, N z)
  let J := nullSphereRadius (α * L)
  let D : (ℝ × ℝ × Space) → ((ℝ × ℝ × Space) →L[ℝ] ℝ) :=
    fun z => fderiv ℝ G (P z)
  let restrict := (ContinuousLinearMap.compL ℝ Space (ℝ × ℝ × Space) ℝ).flip
    ((ContinuousLinearMap.inr ℝ ℝ (ℝ × Space)).comp (ContinuousLinearMap.inr ℝ ℝ Space))
  let dual := (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let V : (ℝ × ℝ × Space) → Space := fun z => dual (restrict (D z))
  have hk : ContDiffAt ℝ 1 (fun z : ℝ × ℝ × Space => z.2.1) p :=
    contDiffAt_fst.comp p contDiffAt_snd
  have hn₀ : ContDiffAt ℝ 1 (fun u : Space => (sphereNormalize u : Space)) y :=
    (contDiffAt_sphereNormalize hy).of_le (by simp)
  have hn : ContDiffAt ℝ 1 N p :=
    hn₀.comp (g := fun u : Space => (sphereNormalize u : Space))
      (f := fun z : ℝ × ℝ × Space => z.2.2) p (contDiffAt_snd.comp p contDiffAt_snd)
  have hp : ContDiffAt ℝ 1 P p := contDiffAt_fst.prodMk (hk.prodMk hn)
  have hd : ContDiffAt ℝ 1 D p := (hG.fderiv_right (m := 1) le_rfl).comp p hp
  have hv : ContDiffAt ℝ 1 V p :=
    dual.contDiff.contDiffAt.comp p (restrict.contDiff.contDiffAt.comp p hd)
  have hproj : ContDiffAt ℝ 1 (fun z => J⁻¹ • (V z - inner ℝ (N z) (V z) • N z)) p :=
    (contDiffAt_const (c := J⁻¹)).smul (hv.sub ((hn.inner ℝ hv).smul hn))
  have hg : ContDiffAt ℝ 1 (fun z : ℝ × ℝ × Space =>
      phaseGraphAngularGradient J G z.1 z.2.1 (sphereNormalize z.2.2)) p := by
    refine hproj.congr_of_eventuallyEq ?_
    filter_upwards [hp.continuousAt.eventually (hG.eventually (by simp))] with z hz
    apply ext_inner_right ℝ
    intro v
    rw [inner_phaseGraphAngularGradient J (hz.differentiableAt (by simp)),
      real_inner_smul_left, inner_sub_left, real_inner_smul_left]
    symm
    change J⁻¹ * (inner ℝ (V z) v - inner ℝ (N z) (V z) * inner ℝ (N z) v) = _
    have hdual (u : Space) : inner ℝ (V z) u = D z (0, 0, u) :=
      toDual_symm_apply
    rw [real_inner_comm (V z) (N z), hdual, hdual]
    congr 1
    let i : Space →L[ℝ] ℝ × ℝ × Space :=
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × Space)).comp (ContinuousLinearMap.inr ℝ ℝ Space)
    change D z (i v) - D z (i (N z)) * inner ℝ (N z) v =
      D z (i (v - inner ℝ (N z) v • N z))
    simp only [map_sub, map_smul, smul_eq_mul]
    ring
  have hr : ContDiffAt ℝ 1 (fun z => phaseGraphRadial G (P z)) p :=
    contDiffAt_const.mul (hd.clm_apply contDiffAt_const)
  have hcoef : ContDiffAt ℝ 1 (fun z => nullAngularCoefficient (α * L) z.2.1) p :=
    contDiffAt_const.div
      ((contDiffAt_const.sub (contDiffAt_const.mul hk)).pow 2) (pow_ne_zero 2 hb)
  exact ((contDiffAt_const.mul hr).sub ((contDiffAt_const.mul hk).mul (hr.pow 2))).sub
    ((contDiffAt_const.mul hcoef).mul (hg.norm_sq ℝ))

/-- The logarithmic metric profile is locally `C¹` at every regular graph
point with positive numerator and slope. -/
theorem contDiffAt_phaseGraphMetricLog {α L a κ : ℝ} {ang : UnitSphere}
    {G : ℝ × ℝ × Space → ℝ} (hb : 1 - (α * L) * κ ≠ 0)
    (hG : ContDiffAt ℝ 2 G (a, κ, (ang : Space)))
    (hH : 0 < phaseGraphMetricNumerator α L G a κ ang)
    (hw : 0 < phaseGraphSlope α G (a, κ, (ang : Space))) :
    ContDiffAt ℝ 1 (phaseGraphMetricLog α L G) (a, κ, (ang : Space)) := by
  have hy : (ang : Space) ≠ 0 := by
    intro hz
    have hn := norm_sphereNormalize (ang : Space)
    rw [sphereNormalize_coe, hz, norm_zero] at hn
    exact zero_ne_one hn
  have hH' := contDiffAt_phaseGraphMetricLift (α := α) (L := L) hy hb
    (by simpa only [sphereNormalize_coe] using hG)
  have hpos : 0 < phaseGraphMetricLift α L G (a, κ, (ang : Space)) := by
    rwa [phaseGraphMetricLift_coe]
  exact (((hH'.log hpos.ne').sub contDiffAt_const).add
    (contDiffAt_const.mul (contDiffAt_fst.add (contDiffAt_const.mul (hG.of_le (by simp)))))).sub
    (contDiffAt_const.mul ((contDiffAt_phaseGraphSlope hG).log hw.ne'))

/-- The differential of the logarithmic metric profile in any graph direction. -/
theorem fderiv_phaseGraphMetricLog_apply {α L a κ : ℝ} {ang : UnitSphere}
    {G : ℝ × ℝ × Space → ℝ} (hb : 1 - (α * L) * κ ≠ 0)
    (hG : ContDiffAt ℝ 2 G (a, κ, (ang : Space)))
    (hH : 0 < phaseGraphMetricNumerator α L G a κ ang)
    (hw : 0 < phaseGraphSlope α G (a, κ, (ang : Space))) (v : ℝ × ℝ × Space) :
    let p := (a, κ, (ang : Space))
    fderiv ℝ (phaseGraphMetricLog α L G) p v =
      fderiv ℝ (phaseGraphMetricLift α L G) p v / phaseGraphMetricLift α L G p +
        2 * (v.1 + α * fderiv ℝ G p v) -
        2 * (fderiv ℝ (phaseGraphSlope α G) p v / phaseGraphSlope α G p) := by
  let p : ℝ × ℝ × Space := (a, κ, (ang : Space))
  let H := phaseGraphMetricLift α L G
  have hy : (ang : Space) ≠ 0 := by
    intro hz
    have hn := norm_sphereNormalize (ang : Space)
    rw [sphereNormalize_coe, hz, norm_zero] at hn
    exact zero_ne_one hn
  have hHd : DifferentiableAt ℝ H p :=
    (contDiffAt_phaseGraphMetricLift hy hb
      (by simpa only [sphereNormalize_coe] using hG)).differentiableAt_one
  have hHp : H p ≠ 0 := by
    rw [show H p = _ from phaseGraphMetricLift_coe α L G a κ ang]
    exact hH.ne'
  have hdG := (hG.differentiableAt (by simp)).hasFDerivAt
  have hs : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ (ℝ × Space)) p := hasFDerivAt_fst
  have hHdlog := (hHd.hasFDerivAt.log hHp).sub_const (Real.log L)
  have hWdlog := ((contDiffAt_phaseGraphSlope hG).differentiableAt_one.hasFDerivAt.log hw.ne').const_mul 2
  have h := (hHdlog.add ((hs.add (hdG.const_mul α)).const_mul 2)).sub hWdlog
  have he := DFunLike.congr_fun h.fderiv v
  change fderiv ℝ (phaseGraphMetricLog α L G) p v = _
  change fderiv ℝ (phaseGraphMetricLog α L G) p v = _ at he
  rw [he]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
  change (H p)⁻¹ * fderiv ℝ H p v + 2 * (v.1 + α * fderiv ℝ G p v) -
    2 * ((phaseGraphSlope α G p)⁻¹ * fderiv ℝ (phaseGraphSlope α G) p v) = _
  change _ = fderiv ℝ H p v / H p + 2 * (v.1 + α * fderiv ℝ G p v) -
    2 * (fderiv ℝ (phaseGraphSlope α G) p v / phaseGraphSlope α G p)
  ring

private theorem continuousAt_graph_chart {lam T : ℝ} {x : Space} (hlam : lam ≠ 0)
    (hq : 0 < T + ‖x‖) (hx : x ≠ 0) :
    ContinuousAt (fun v : ℝ × Space =>
      let z := nullPlaneCoords lam (-v.1) ‖v.2‖
      (z.1, z.2, (sphereNormalize v.2 : Space))) (-T, x) := by
  let v : ℝ × Space := (-T, x)
  have ht := continuous_fst.continuousAt (x := v)
  have hx' := continuous_snd.continuousAt (x := v)
  have hr := continuous_norm.continuousAt.comp hx'
  have hc₀ : ContinuousAt (fun q : ℝ × ℝ => nullPlaneCoords lam q.1 q.2) (-(-T), ‖x‖) :=
    (contDiffAt_nullPlaneCoords (n := 1) hlam
      (show -(-T) + ‖x‖ ≠ 0 by simpa only [neg_neg] using hq.ne')).continuousAt
  have hc : ContinuousAt (fun w : ℝ × Space => nullPlaneCoords lam (-w.1) ‖w.2‖) v :=
    hc₀.comp_of_eq (ht.neg.prodMk hr) rfl
  have hn : ContinuousAt (fun w : ℝ × Space => (sphereNormalize w.2 : Space)) v :=
    (contDiffAt_sphereNormalize hx).continuousAt.comp
      (g := fun u : Space => (sphereNormalize u : Space)) hx'
  exact (continuous_fst.continuousAt.comp hc).prodMk
    ((continuous_snd.continuousAt.comp hc).prodMk hn)

/-- The Cartesian logarithm of the Lorentz square agrees on a neighborhood
with the pullback of the logarithmic metric profile. -/
theorem eventuallyEq_log_phaseGraph_lorentzSquare {α L T : ℝ} {x : Space}
    {G a : ℝ × ℝ × Space → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hLam₁ : α * L < 1) (hq : 0 < T + ‖x‖) (hx : x ≠ 0)
    (ha : let z := nullPlaneCoords (α * L) T ‖x‖
      ContDiffAt ℝ 1 a (z.1, z.2, (sphereNormalize x : Space)))
    (hG : let z := nullPlaneCoords (α * L) T ‖x‖
      let y := (z.1, z.2, (sphereNormalize x : Space))
      ContDiffAt ℝ 2 G (a y, y.2))
    (hw : let z := nullPlaneCoords (α * L) T ‖x‖
      let y := (z.1, z.2, (sphereNormalize x : Space))
      0 < phaseGraphSlope α G (a y, y.2))
    (hH : let z := nullPlaneCoords (α * L) T ‖x‖
      0 < phaseGraphMetricNumerator α L G (a (z.1, z.2, (sphereNormalize x : Space)))
        z.2 (sphereNormalize x))
    (hgraph : let z := nullPlaneCoords (α * L) T ‖x‖
      ∀ᶠ y in 𝓝 (z.1, z.2, (sphereNormalize x : Space)), a y + α * G (a y, y.2) = y.1) :
    let A := nullPullback (α * L) (phaseGraphChartProfile a Prod.fst)
    (fun v : ℝ × Space => Real.log (phaseLorentzSquare A v.1 v.2)) =ᶠ[𝓝 (-T, x)]
      Function.uncurry (nullPullback (α * L) (phaseGraphChartProfile a (phaseGraphMetricLog α L G))) := by
  let lam := α * L
  let Y : ℝ × Space → ℝ × ℝ × Space := fun v =>
    let z := nullPlaneCoords lam (-v.1) ‖v.2‖
    (z.1, z.2, (sphereNormalize v.2 : Space))
  let P : (ℝ × ℝ × Space) → ℝ × ℝ × Space := fun u => (a u, u.2)
  let z := nullPlaneCoords lam T ‖x‖
  let ang := sphereNormalize x
  let y : ℝ × ℝ × Space := (z.1, z.2, (ang : Space))
  have hlam := (mul_pos hα hL).ne'
  have hy : Y (-T, x) = y := by simp only [Y, neg_neg]; rfl
  have hY : Tendsto Y (𝓝 (-T, x)) (𝓝 y) :=
    hy ▸ continuousAt_graph_chart hlam hq hx
  have hP : ContinuousAt P y := ha.continuousAt.prodMk continuous_snd.continuousAt
  have hb : 1 - lam * z.2 ≠ 0 := by
    rw [one_sub_mul_nullPlaneCoords_snd hlam hq.ne']
    exact (div_pos (mul_pos two_pos (norm_pos_iff.mpr hx)) hq).ne'
  have hang : (ang : Space) ≠ 0 := by
    intro ho
    have hn := norm_sphereNormalize x
    change ‖(ang : Space)‖ = 1 at hn
    rw [ho, norm_zero] at hn
    exact zero_ne_one hn
  have hLift : ContinuousAt (phaseGraphMetricLift α L G) (P y) :=
    (contDiffAt_phaseGraphMetricLift hang hb (by simpa only [sphereNormalize_coe] using hG)).continuousAt
  have hpos : 0 < phaseGraphMetricLift α L G (P y) := by
    simpa only [P, y, phaseGraphMetricLift_coe] using hH
  have hSlope : ContinuousAt (phaseGraphSlope α G) (P y) :=
    (contDiffAt_phaseGraphSlope hG).continuousAt
  have hW : ∀ᶠ u in 𝓝 y, 0 < phaseGraphSlope α G (P u) :=
    (hSlope.comp hP) (Ioi_mem_nhds hw)
  have hN : ∀ᶠ u in 𝓝 y, 0 < phaseGraphMetricLift α L G (P u) :=
    (hLift.comp hP) (Ioi_mem_nhds hpos)
  have hGnear : ∀ᶠ u in 𝓝 y, ContDiffAt ℝ 2 G (P u) :=
    hP.eventually (hG.eventually (by simp))
  have hgraphNear : ∀ᶠ u in 𝓝 y, ∀ᶠ q in 𝓝 u, a q + α * G (a q, q.2) = q.1 :=
    eventually_eventually_nhds.mpr hgraph
  have hqc : ContinuousAt (fun v : ℝ × Space => -v.1 + ‖v.2‖) (-T, x) :=
    (continuous_fst.neg.add (continuous_norm.comp continuous_snd)).continuousAt
  have hqNear : ∀ᶠ v : ℝ × Space in 𝓝 (-T, x), 0 < -v.1 + ‖v.2‖ :=
    hqc (Ioi_mem_nhds (show 0 < -(-T) + ‖x‖ by rwa [neg_neg]))
  have hxNear : ∀ᶠ v : ℝ × Space in 𝓝 (-T, x), v.2 ≠ 0 :=
    continuous_snd.continuousAt.eventually (eventually_ne_nhds hx)
  filter_upwards [hY.eventually (ha.eventually (by simp)), hY.eventually hGnear,
    hY.eventually hW, hY.eventually hN, hY.eventually hgraphNear, hqNear, hxNear]
    with v hvA hvG hvW hvH hvEq hvq hvx
  let A := nullPullback lam (phaseGraphChartProfile a Prod.fst)
  have hm := (phaseGraph_lorentzSquare (T := -v.1) hα hL hLam₁ hvq hvx
    hvA (hvG.differentiableAt (by simp)) hvW.ne' hvEq).1
  have hM : phaseLorentzSquare A v.1 v.2 =
      phaseGraphMetricLift α L G (P (Y v)) /
        (L * (-v.1 + ‖v.2‖) ^ 2 * phaseGraphSlope α G (P (Y v)) ^ 2) := by
    simpa only [A, lam, Y, P, neg_neg, phaseGraphMetricLift_coe] using hm
  have hs := hvEq.self_of_nhds
  change a (Y v) + α * G (P (Y v)) = -Real.log (-v.1 + ‖v.2‖) at hs
  change Real.log (phaseLorentzSquare A v.1 v.2) = phaseGraphMetricLog α L G (P (Y v))
  rw [hM, phaseGraphMetricLog, hs,
    Real.log_div hvH.ne' (mul_ne_zero (mul_ne_zero hL.ne' (pow_ne_zero 2 hvq.ne'))
      (pow_ne_zero 2 hvW.ne')),
    Real.log_mul (mul_ne_zero hL.ne' (pow_ne_zero 2 hvq.ne')) (pow_ne_zero 2 hvW.ne'),
    Real.log_mul hL.ne' (pow_ne_zero 2 hvq.ne'), Real.log_pow, Real.log_pow]
  norm_num
  ring

private theorem lorentzPair_congr_second {A B C : ℝ → Space → ℝ} {t : ℝ} {x : Space}
    (he : Function.uncurry C =ᶠ[𝓝 (t, x)] Function.uncurry B) :
    lorentzPair A C t x = lorentzPair A B t x := by
  have ht : (C · x) =ᶠ[𝓝 t] (B · x) :=
    he.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
  have hx : C t =ᶠ[𝓝 x] B t :=
    he.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  simp only [lorentzPair, ht.deriv_eq, gradient, hx.fderiv_eq]

/-- The scaled Cartesian Lorentz pairing of the inverse phase with the
logarithm of its true Lorentz square, expressed in graph derivatives. -/
theorem scaled_phaseGraph_lorentzPair_log {α L T : ℝ} {x : Space}
    {G a : ℝ × ℝ × Space → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hLam₁ : α * L < 1) (hq : 0 < T + ‖x‖) (hx : x ≠ 0)
    (ha : let z := nullPlaneCoords (α * L) T ‖x‖
      ContDiffAt ℝ 1 a (z.1, z.2, (sphereNormalize x : Space)))
    (hG : let z := nullPlaneCoords (α * L) T ‖x‖
      let y := (z.1, z.2, (sphereNormalize x : Space))
      ContDiffAt ℝ 2 G (a y, y.2))
    (hw : let z := nullPlaneCoords (α * L) T ‖x‖
      let y := (z.1, z.2, (sphereNormalize x : Space))
      0 < phaseGraphSlope α G (a y, y.2))
    (hH : let z := nullPlaneCoords (α * L) T ‖x‖
      0 < phaseGraphMetricNumerator α L G (a (z.1, z.2, (sphereNormalize x : Space)))
        z.2 (sphereNormalize x))
    (hgraph : let z := nullPlaneCoords (α * L) T ‖x‖
      ∀ᶠ y in 𝓝 (z.1, z.2, (sphereNormalize x : Space)), a y + α * G (a y, y.2) = y.1) :
    let z := nullPlaneCoords (α * L) T ‖x‖
    let ang := sphereNormalize x
    let a₀ := a (z.1, z.2, (ang : Space))
    let p := (a₀, z.2, (ang : Space))
    let w := phaseGraphSlope α G p
    let R := phaseGraphRadial G p
    let H := phaseGraphMetricNumerator α L G a₀ z.2 ang
    let b := nullAngularCoefficient (α * L) z.2
    let J := nullSphereRadius (α * L)
    let A := nullPullback (α * L) (phaseGraphChartProfile a Prod.fst)
    let F := phaseGraphMetricLog α L G
    (α * L) * (T + ‖x‖) ^ 2 *
        lorentzPair A (fun t y => Real.log (phaseLorentzSquare A t y)) (-T) x =
      (α * H / w ^ 2) * fderiv ℝ F p (1, 0, 0) -
        (2 * (1 - α * z.2 * R) / w) * fderiv ℝ F p (0, 1, 0) +
        (α * b / w) * inner ℝ (phaseGraphAngularGradient J G a₀ z.2 ang)
          (phaseGraphAngularGradient J F a₀ z.2 ang) := by
  let z := nullPlaneCoords (α * L) T ‖x‖
  let A := nullPullback (α * L) (phaseGraphChartProfile a Prod.fst)
  let F := phaseGraphMetricLog α L G
  let B := nullPullback (α * L) (phaseGraphChartProfile a F)
  let C := fun t y => Real.log (phaseLorentzSquare A t y)
  have hLam := mul_pos hα hL
  have hb : 1 - (α * L) * z.2 ≠ 0 := by
    rw [one_sub_mul_nullPlaneCoords_snd hLam.ne' hq.ne']
    exact (div_pos (mul_pos two_pos (norm_pos_iff.mpr hx)) hq).ne'
  have hF := contDiffAt_phaseGraphMetricLog hb hG hH hw
  have he : Function.uncurry C =ᶠ[𝓝 (-T, x)] Function.uncurry B :=
    eventuallyEq_log_phaseGraph_lorentzSquare hα hL hLam₁ hq hx ha hG hw hH hgraph
  have hpair : lorentzPair A C (-T) x = lorentzPair A B (-T) x :=
    lorentzPair_congr_second he
  change (α * L) * (T + ‖x‖) ^ 2 * lorentzPair A C (-T) x = _
  rw [hpair]
  exact scaled_phaseGraph_lorentzPair hLam hLam₁ hq hx ha
    (hG.differentiableAt (by simp)) hw.ne' hgraph hF

end NLW
