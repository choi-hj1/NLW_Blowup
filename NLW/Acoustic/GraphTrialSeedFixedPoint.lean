module

public import NLW.Acoustic.SeedPhysicalChartMatch
public import NLW.Acoustic.SeedCartesianAxisEquation
public import NLW.Acoustic.SeedJoinedTrialIteration
import Mathlib.Tactic.Linarith
import NLW.Radial.JetBox
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Instances.AddCircle.Defs

/-! # Reading the chirped seed in the frozen graph charts

The correction is stored in a Cartesian ball chart and in a translated and
weighted outer chart. A common polar profile reads both representatives.
Taking angular arguments in a quotient torus gives the exact periods of the
frozen graph input, without any periodicity assumption on the representatives.
The fixed-point argument uses the complete low image of the high joined ball;
the uncut Cartesian equation converts to the polar jet input of the endpoint.
-/

public section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Torus[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂)
local notation "ST" => ℝ × Space
local notation "Polar" => ℝ × ℝ × Space

/-- Lift an angular torus profile to the real arguments of the graph charts. -/
@[expose] def graphTrialSeedLift {L₁ L₂ : ℝ} {X : Type*}
    (f : Torus[L₁,L₂] × X → ℝ) (q : Angles × X) : ℝ :=
  f (((q.1.1 : AddCircle L₁), (q.1.2 : AddCircle L₂)), q.2)

/-- The two angular periods occur as translations of the whole chart domain. -/
theorem graphTrialSeedLift_periodic {L₁ L₂ : ℝ} {X : Type*} [AddZeroClass X]
    (f : Torus[L₁,L₂] × X → ℝ) :
    Periodic (graphTrialSeedLift f) ((L₁, 0), 0) ∧
      Periodic (graphTrialSeedLift f) ((0, L₂), 0) := by
  constructor <;> intro q <;> simp only [graphTrialSeedLift, Prod.fst_add, Prod.snd_add,
    add_zero, AddCircle.coe_add_period]

/-- The polar representative: above the splice radius the Cartesian field is
translated backwards and multiplied by the radial amplitude. Below it the
stored outer field is read in its native coordinates. Choose the splice
strictly inside the chart overlap, not at the frozen graph seam. -/
@[expose] noncomputable def graphTrialSeedPolar {L₁ L₂ : ℝ}
    (α L k ε : ℝ) (Ω : Angles) (H d : ℝ → ℝ)
    (ball : Torus[L₁,L₂] × Space → ℝ) (shell : Torus[L₁,L₂] × ℝ × Space → ℝ)
    (q : Torus[L₁,L₂] × ℝ × Space) : ℝ :=
  if k ≤ q.2.1 then
    d q.2.1 * ball
      ((q.1.1 - (((H q.2.1 / ε) • Ω).1 : AddCircle L₁),
        q.1.2 - (((H q.2.1 / ε) • Ω).2 : AddCircle L₂)),
        Real.sinh (radialXi α L q.2.1) • q.2.2)
  else shell q

private theorem sinh_seedHyperboloidRadius (x : Space) :
    Real.sinh (seedHyperboloidRadius x) = ‖x‖ := by
  rw [seedHyperboloidRadius, ← Real.arsinh, Real.sinh_arsinh]

/-- **The exact phase for small damping** (Section 6.1): the periodic representative, pulled back by
the ball clock, recovers the original Cartesian correction, including at the axis. -/
theorem seedBallCorrection_graphTrialSeedPolar {L₁ L₂ α L k ε : ℝ}
    (Ω : Angles) (Θ : ℝ → Angles) (H d : ℝ → ℝ)
    (ball : Torus[L₁,L₂] × Space → ℝ) (shell : Torus[L₁,L₂] × ℝ × Space → ℝ)
    (hα : 0 < α) (hL : 0 < L) (z : ST)
    (hk : k ≤ radialKappa α L (seedHyperboloidRadius z.2))
    (hd : d (radialKappa α L (seedHyperboloidRadius z.2)) ≠ 0) :
    seedBallCorrection α L ε Ω Θ H d
        (graphTrialSeedLift (graphTrialSeedPolar α L k ε Ω H d ball shell)) z =
      graphTrialSeedLift ball (Θ z.1, z.2) := by
  have hx : ‖z.2‖ • (sphereNormalize z.2 : Space) = z.2 := by
    by_cases hz : z.2 = 0
    · simp only [hz, norm_zero, zero_smul]
    · rw [coe_sphereNormalize_of_ne_zero hz, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
  simp only [seedBallCorrection, acousticOuterFieldToBall, graphTrialSeedLift,
    graphTrialSeedPolar, ite_eq_left hk, radialXi_radialKappa hα hL, sinh_seedHyperboloidRadius,
    hx, Prod.fst_add, Prod.snd_add, AddCircle.coe_add, add_sub_cancel_right,
    ← mul_assoc, inv_mul_cancel₀ hd, one_mul]

/-- Below the splice there is no coordinate change in the stored outer field. -/
theorem graphTrialSeedLift_graphTrialSeedPolar_of_lt {L₁ L₂ α L k ε : ℝ}
    (Ω : Angles) (H d : ℝ → ℝ)
    (ball : Torus[L₁,L₂] × Space → ℝ) (shell : Torus[L₁,L₂] × ℝ × Space → ℝ)
    (q : Angles × ℝ × Space) (hq : q.2.1 < k) :
    graphTrialSeedLift (graphTrialSeedPolar α L k ε Ω H d ball shell) q =
      graphTrialSeedLift shell q := by
  simp only [graphTrialSeedLift, graphTrialSeedPolar, ite_eq_right hq.not_ge]

/-- The splice is invisible to all derivatives in the ball chart as long as
there is a strict radial buffer and the conjugating amplitude is nonzero. -/
theorem seedBallCorrection_graphTrialSeedPolar_eventuallyEq {L₁ L₂ α L k ε : ℝ}
    (Ω : Angles) (Θ : ℝ → Angles) (H d : ℝ → ℝ)
    (ball : Torus[L₁,L₂] × Space → ℝ) (shell : Torus[L₁,L₂] × ℝ × Space → ℝ)
    (hα : 0 < α) (hL : 0 < L) (z : ST) (hd : Continuous d)
    (hk : k < radialKappa α L (seedHyperboloidRadius z.2))
    (hd₀ : d (radialKappa α L (seedHyperboloidRadius z.2)) ≠ 0) :
    seedBallCorrection α L ε Ω Θ H d
        (graphTrialSeedLift (graphTrialSeedPolar α L k ε Ω H d ball shell)) =ᶠ[𝓝 z]
      fun q ↦ graphTrialSeedLift ball (Θ q.1, q.2) := by
  have hξ : Continuous seedHyperboloidRadius := by
    change Continuous (fun x : Space ↦ Real.arsinh ‖x‖)
    exact Real.continuous_arsinh.comp continuous_norm
  have hk' : Continuous (fun q : ST ↦ radialKappa α L (seedHyperboloidRadius q.2)) := by
    unfold radialKappa
    exact (Real.continuous_exp.comp (continuous_const.mul (hξ.comp continuous_snd))).div_const _
  filter_upwards [continuousAt_const.eventually_lt hk'.continuousAt hk,
    (hd.comp hk').continuousAt.eventually_ne hd₀] with q hq hdq
  exact seedBallCorrection_graphTrialSeedPolar Ω Θ H d ball shell hα hL q hq.le hdq

/-- The nonradial approximation `P` is read from the prescribed periodic
background, not from the nonlinear correction. The latter is the field `F`.
These are the four period hypotheses of the frozen base endpoint. -/
theorem graphTrialSeed_periodic_inputs {L₁ L₂ α L k ε : ℝ}
    (Ω : Angles) (H d : ℝ → ℝ) (P₀ shell : Torus[L₁,L₂] × ℝ × Space → ℝ)
    (ball : Torus[L₁,L₂] × Space → ℝ) :
    let P := graphTrialSeedLift P₀
    let F := graphTrialSeedLift (graphTrialSeedPolar α L k ε Ω H d ball shell)
    Periodic P ((L₁, 0), 0) ∧ Periodic P ((0, L₂), 0) ∧
      Periodic F ((L₁, 0), 0) ∧ Periodic F ((0, L₂), 0) := by
  obtain ⟨hP₁, hP₂⟩ := graphTrialSeedLift_periodic P₀
  exact ⟨hP₁, hP₂, graphTrialSeedLift_periodic _⟩

/-- The interior `hu` condition is inherited from the Cartesian representative
where the polar readback has a strict radial buffer. No regularity of a polar
extension at the axis is required. -/
theorem graphTrialSeed_interior_contDiffAt {n : ℕ∞ω} {L₁ L₂ α L k ε : ℝ}
    (Ω : Angles) (H d : ℝ → ℝ) (gb : Space → ℝ)
    (ball : Torus[L₁,L₂] × Space → ℝ) (shell : Torus[L₁,L₂] × ℝ × Space → ℝ)
    (hα : 0 < α) (hL : 0 < L) (hd : Continuous d) (z : Angles × Space)
    (hz : ‖z.2‖ < 1)
    (hk : k < radialKappa α L (seedHyperboloidRadius (similarityToHyperboloid z.2)))
    (hd₀ : d (radialKappa α L (seedHyperboloidRadius (similarityToHyperboloid z.2))) ≠ 0)
    (hgb : ContDiffAt ℝ n gb (similarityToHyperboloid z.2))
    (hball : ContDiffAt ℝ n (graphTrialSeedLift ball) (z.1, similarityToHyperboloid z.2)) :
    let F := graphTrialSeedLift (graphTrialSeedPolar α L k ε Ω H d ball shell)
    ContDiffAt ℝ n (fun q : Angles × Space ↦ interiorSimilarityGraph
      (seedBallGraph α ε gb (seedBallCorrection α L ε Ω (fun _ ↦ q.1) H d F)) (0, q.2)) z := by
  intro F
  let x (q : Angles × Space) := similarityToHyperboloid q.2
  have hx : ContDiffAt ℝ n x z :=
    (contDiffAt_similarityToHyperboloid_of_norm_lt_one hz).comp z contDiffAt_snd
  have hξ : Continuous seedHyperboloidRadius := by
    change Continuous (fun y : Space ↦ Real.arsinh ‖y‖)
    exact Real.continuous_arsinh.comp continuous_norm
  have hk' : ContinuousAt (fun q ↦ radialKappa α L (seedHyperboloidRadius (x q))) z := by
    unfold radialKappa
    exact (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (hξ.continuousAt.comp hx.continuousAt))).div_const _
  have he : (fun q : Angles × Space ↦ interiorSimilarityGraph
      (seedBallGraph α ε gb (seedBallCorrection α L ε Ω (fun _ ↦ q.1) H d F)) (0, q.2)) =ᶠ[𝓝 z]
      fun q ↦ gb (x q) + (α * ε / 2) * graphTrialSeedLift ball (q.1, x q) +
        Real.log (1 - ‖q.2‖ ^ 2) / 2 := by
    filter_upwards [continuousAt_const.eventually_lt hk' hk,
      (hd.continuousAt.comp hk').eventually_ne hd₀] with q hq hdq
    have hh := seedBallCorrection_graphTrialSeedPolar (ε := ε) Ω (fun _ ↦ q.1) H d ball shell hα hL
      (0, x q) hq.le hdq
    change gb (x q) + (α * ε / 2) * seedBallCorrection α L ε Ω (fun _ ↦ q.1) H d F (0, x q) +
      Real.log (1 - ‖q.2‖ ^ 2) / 2 = _
    rw [hh]
  have hnorm : ContDiffAt ℝ n (fun q : Angles × Space ↦ ‖q.2‖ ^ 2) z :=
    (contDiff_norm_sq ℝ (E := Space)).contDiffAt.comp z contDiffAt_snd
  have hpos : 0 < 1 - ‖z.2‖ ^ 2 := sub_pos.mpr (by
    simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg _) zero_le_one).2 hz)
  have hh : ContDiffAt ℝ n (fun q ↦ gb (x q) + (α * ε / 2) * graphTrialSeedLift ball (q.1, x q)) z :=
    (hgb.comp z hx).add (contDiffAt_const.mul (ContDiffAt.comp (g := graphTrialSeedLift ball)
      (f := fun q : Angles × Space ↦ (q.1, x q)) z hball (contDiffAt_fst.prodMk hx)))
  exact (hh.add (((contDiffAt_const.sub hnorm).log hpos.ne').div_const 2)).congr_of_eventuallyEq he

section PolarJets

open ContinuousLinearMap
open scoped RealInnerProductSpace

private noncomputable def seedNormalizePolar (q : Polar) : Polar :=
  (q.1, q.2.1, (sphereNormalize q.2.2 : Space))

private theorem hasFDerivAt_seedNormalizePolar {q : Polar} (hq : q.2.2 ≠ 0) :
    ∃ D : Polar →L[ℝ] Polar, HasFDerivAt seedNormalizePolar D q ∧ ∀ v,
      D v = (v.1, v.2.1, ‖q.2.2‖⁻¹ •
        (v.2.2 - ⟪(sphereNormalize q.2.2 : Space), v.2.2⟫ • (sphereNormalize q.2.2 : Space))) := by
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := q)
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk
    ((hasFDerivAt_fst.comp q hs).prodMk
      ((hasFDerivAt_sphereNormalize hq).comp q (hasFDerivAt_snd.comp q hs)))
  exact ⟨_, h, fun _ ↦ rfl⟩

private theorem seedNormalizePolar_first {a κ : ℝ} {ang : UnitSphere}
    {F : Polar → ℝ} (hF : ContDiffAt ℝ 2 F (a, κ, (ang : Space))) {v : Polar}
    (hv : ⟪(ang : Space), v.2.2⟫ = 0) :
    fderiv ℝ (F ∘ seedNormalizePolar) (a, κ, (ang : Space)) v =
      fderiv ℝ F (a, κ, (ang : Space)) v := by
  let q : Polar := (a, κ, (ang : Space))
  have hnorm : ‖(ang : Space)‖ = 1 := by simpa only [sphereNormalize_coe] using norm_sphereNormalize (ang : Space)
  have hq : q.2.2 ≠ 0 := norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero)
  have hN : seedNormalizePolar q = q := by simp only [seedNormalizePolar, q, sphereNormalize_coe]
  obtain ⟨D, hD, hDv⟩ := hasFDerivAt_seedNormalizePolar hq
  have hf : ContDiffAt ℝ 2 F (seedNormalizePolar q) := hN.symm ▸ (show ContDiffAt ℝ 2 F q from hF)
  change fderiv ℝ (F ∘ seedNormalizePolar) q v = fderiv ℝ F q v
  rw [fderiv_comp q (hf.differentiableAt (by simp)) hD.differentiableAt,
    ContinuousLinearMap.comp_apply, hD.fderiv, hN, hDv, show q.2.2 = (ang : Space) from rfl, hnorm,
    sphereNormalize_coe, hv, zero_smul, sub_zero, inv_one, one_smul]

private theorem seedNormalizePolar_second {a κ : ℝ} {ang : UnitSphere}
    {F : Polar → ℝ} (hF : ContDiffAt ℝ 2 F (a, κ, (ang : Space))) {u v : Polar}
    (hu : ⟪(ang : Space), u.2.2⟫ = 0) (hv : ⟪(ang : Space), v.2.2⟫ = 0) :
    fderiv ℝ (fderiv ℝ (F ∘ seedNormalizePolar)) (a, κ, (ang : Space)) u v =
      fderiv ℝ (fderiv ℝ F) (a, κ, (ang : Space)) u v -
        ⟪u.2.2, v.2.2⟫ * fderiv ℝ F (a, κ, (ang : Space)) (0, 0, (ang : Space)) := by
  let q : Polar := (a, κ, (ang : Space))
  let z (t : ℝ) := q + t • u
  let n (t : ℝ) : Space := sphereNormalize (z t).2.2
  have hnorm : ‖(ang : Space)‖ = 1 := by simpa only [sphereNormalize_coe] using norm_sphereNormalize (ang : Space)
  have hq : q.2.2 ≠ 0 := norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero)
  have hz : HasDerivAt z u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add q
  have hz₀ : z 0 = q := by simp only [z, zero_smul, add_zero]
  have hn₀ : n 0 = (ang : Space) := by simp only [n, hz₀, q, sphereNormalize_coe]
  have hN : seedNormalizePolar q = q := by simp only [seedNormalizePolar, q, sphereNormalize_coe]
  have hn : HasDerivAt n u.2.2 0 := by
    have h := (hasFDerivAt_sphereNormalize (show (z 0).2.2 ≠ 0 by rwa [hz₀])).comp_hasDerivAt 0 hz.snd.snd
    simpa only [Function.comp_def, n, hz₀, q, smul_apply, sub_apply,
      ContinuousLinearMap.id_apply, smulRight_apply, innerSL_apply_apply,
      sphereNormalize_coe, hnorm, hu, zero_smul, sub_zero, inv_one, one_smul] using h
  have hnormd : HasDerivAt (fun t ↦ ‖(z t).2.2‖) 0 0 := by
    have h := (hasFDerivAt_norm_eq_innerSL_sphereNormalize (show (z 0).2.2 ≠ 0 by rwa [hz₀])).comp_hasDerivAt 0 hz.snd.snd
    simpa only [Function.comp_def, hz₀, q, sphereNormalize_coe, innerSL_apply_apply, hu] using h
  let W (t : ℝ) : Polar := (v.1, v.2.1, ‖(z t).2.2‖⁻¹ • (v.2.2 - ⟪n t, v.2.2⟫ • n t))
  have hW₀ : W 0 = v := by simp only [W, hz₀, hn₀, q, hnorm, inv_one, hv, zero_smul, sub_zero, one_smul]
  have hW : HasDerivAt W (-(⟪u.2.2, v.2.2⟫ • (0, 0, (ang : Space)) : Polar)) 0 := by
    have hi := hnormd.inv (by rw [hz₀]; exact norm_ne_zero_iff.mpr hq)
    have hvd := (hasDerivAt_const (0 : ℝ) v.2.2).sub
      ((HasDerivAt.inner ℝ hn (hasDerivAt_const (0 : ℝ) v.2.2)).smul hn)
    have h := HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) v.1)
      (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) v.2.1) (hi.smul hvd))
    simpa only [W, Pi.inv_apply, Pi.smul_apply', Pi.sub_apply, hz₀, hn₀, q, hnorm, hv,
      inner_zero_right, zero_add, zero_smul, add_zero, zero_sub, zero_div, neg_zero,
      inv_one, one_smul, Prod.smul_mk, smul_zero, Prod.neg_mk] using h
  have hpath : HasDerivAt (seedNormalizePolar ∘ z) u 0 := hz.fst.prodMk (hz.snd.fst.prodMk hn)
  have hF' : ContDiffAt ℝ 2 F (seedNormalizePolar (z 0)) := by rwa [hz₀, hN]
  have hDf := (hF'.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt.comp_hasDerivAt 0 hpath
  have heval := hDf.clm_apply hW
  have he : (fun t ↦ fderiv ℝ (F ∘ seedNormalizePolar) (z t) v) =ᶠ[𝓝 0]
      fun t ↦ fderiv ℝ F (seedNormalizePolar (z t)) (W t) := by
    have hne : ∀ᶠ t in 𝓝 (0 : ℝ), (z t).2.2 ≠ 0 :=
      hz.continuousAt.snd.snd.eventually_ne (by rwa [hz₀])
    filter_upwards [hne, hpath.continuousAt.eventually (hF'.eventually (by simp))] with t ht hFt
    obtain ⟨D, hD, hDv⟩ := hasFDerivAt_seedNormalizePolar ht
    rw [fderiv_comp (z t) (hFt.differentiableAt (by simp)) hD.differentiableAt, ContinuousLinearMap.comp_apply, hD.fderiv, hDv]
  have hnp : ContDiffAt ℝ 2 (fun x : Space ↦ (sphereNormalize x : Space)) q.2.2 :=
    (contDiffAt_sphereNormalize hq).of_le (by simp)
  have hnpc : ContDiffAt ℝ 2 (fun p : Polar ↦ (sphereNormalize p.2.2 : Space)) q :=
    ContDiffAt.comp (g := fun x : Space ↦ (sphereNormalize x : Space))
      (f := fun p : Polar ↦ p.2.2) q hnp contDiffAt_snd.snd
  have hNP : ContDiffAt ℝ 2 seedNormalizePolar q :=
    contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk hnpc)
  have hcomp : ContDiffAt ℝ 2 (F ∘ seedNormalizePolar) q :=
    (show ContDiffAt ℝ 2 F (seedNormalizePolar q) by rwa [hz₀] at hF').comp q hNP
  rw [← hz₀] at hcomp
  have hd := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (z 0)
    (hcomp.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt).comp_hasDerivAt 0 hz
  have hh := hd.unique (heval.congr_of_eventuallyEq he)
  simpa only [hz₀, hN, hW₀, ContinuousLinearMap.comp_apply, Function.comp_apply, apply_apply, map_neg, map_smul, smul_eq_mul,
    sub_eq_add_neg, add_comm] using hh

/-- The scaled jet uses only the restriction of the profile to the unit sphere.
In particular the spherical Hessian term cancels dependence on the ambient
normal derivative, even for two different smooth extensions. -/
theorem scaledAcousticGraphJet_congr_normalized {J a κ : ℝ} {ang : UnitSphere}
    (e : OrthonormalBasis (Fin 3) ℝ Space) (he : e 0 = (ang : Space))
    {F G : Polar → ℝ} (hF : ContDiffAt ℝ 2 F (a, κ, (ang : Space)))
    (hG : ContDiffAt ℝ 2 G (a, κ, (ang : Space)))
    (heq : ∀ᶠ q in 𝓝 (a, κ, (ang : Space)),
      F (q.1, q.2.1, (sphereNormalize q.2.2 : Space)) =
        G (q.1, q.2.1, (sphereNormalize q.2.2 : Space))) :
    scaledAcousticGraphJet J F a κ ang e = scaledAcousticGraphJet J G a κ ang e := by
  let q : Polar := (a, κ, (ang : Space))
  have h : F ∘ seedNormalizePolar =ᶠ[𝓝 q] G ∘ seedNormalizePolar := heq
  have hD (v : Polar) (hv : ⟪(ang : Space), v.2.2⟫ = 0) :
      fderiv ℝ F q v = fderiv ℝ G q v := by
    rw [← seedNormalizePolar_first hF hv, ← seedNormalizePolar_first hG hv, h.fderiv_eq]
  have hH (u v : Polar) (hu : ⟪(ang : Space), u.2.2⟫ = 0)
      (hv : ⟪(ang : Space), v.2.2⟫ = 0) :
      fderiv ℝ (fderiv ℝ F) q u v - ⟪u.2.2, v.2.2⟫ * fderiv ℝ F q (0, 0, (ang : Space)) =
        fderiv ℝ (fderiv ℝ G) q u v - ⟪u.2.2, v.2.2⟫ * fderiv ℝ G q (0, 0, (ang : Space)) := by
    rw [← seedNormalizePolar_second hF hu hv, ← seedNormalizePolar_second hG hu hv, h.fderiv.fderiv_eq]
  have ht : ⟪(ang : Space), ((1, 0, 0) : Polar).2.2⟫ = 0 := inner_zero_right _
  have hk : ⟪(ang : Space), ((0, 1, 0) : Polar).2.2⟫ = 0 := inner_zero_right _
  have htan (i : Fin 3) (hi : i ≠ 0) : ⟪(ang : Space), e i⟫ = 0 :=
    he ▸ e.orthonormal.inner_eq_zero (Ne.symm hi)
  have h₁ := htan 1 (by decide)
  have h₂ := htan 2 (by decide)
  have htH (v : Polar) (hv : ⟪(ang : Space), v.2.2⟫ = 0) :
      fderiv ℝ (fderiv ℝ F) q (1, 0, 0) v = fderiv ℝ (fderiv ℝ G) q (1, 0, 0) v := by
    simpa only [inner_zero_left, zero_mul, sub_zero] using hH _ v ht hv
  have hkH (v : Polar) (hv : ⟪(ang : Space), v.2.2⟫ = 0) :
      fderiv ℝ (fderiv ℝ F) q (0, 1, 0) v = fderiv ℝ (fderiv ℝ G) q (0, 1, 0) v := by
    simpa only [inner_zero_left, zero_mul, sub_zero] using hH _ v hk hv
  simp only [scaledAcousticGraphJet, phaseGraphRadial, ← show q = (a, κ, (ang : Space)) from rfl,
    hD _ ht, hD _ hk, hD (0, 0, e 1) h₁, hD (0, 0, e 2) h₂, htH _ ht, htH _ hk, hkH _ hk,
    htH (0, 0, e 1) h₁, htH (0, 0, e 2) h₂, hkH (0, 0, e 1) h₁, hkH (0, 0, e 2) h₂,
    hH (0, 0, e 1) (0, 0, e 1) h₁ h₁, hH (0, 0, e 1) (0, 0, e 2) h₁ h₂,
    hH (0, 0, e 2) (0, 0, e 2) h₂ h₂]

private theorem seed_radial_null_change {b : ℝ} (hb : 0 < b) (hb₁ : b < 1) :
    let r := (1 - b) / (1 + b)
    let ξ := -Real.log b / 2
    r ∈ Ioo (0 : ℝ) 1 ∧
      ξ = (Real.log (1 + r) - Real.log (1 - r)) / 2 ∧
      Real.sinh ξ = r / Real.sqrt (1 - r ^ 2) := by
  intro r ξ
  have hd : 0 < 1 + b := by positivity
  have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (sub_pos.mpr hb₁) hd,
    (div_lt_one hd).2 (by linarith only [hb])⟩
  have hp : 0 < 1 + r := by positivity
  have hm : 0 < 1 - r := sub_pos.mpr hr.2
  have he : (1 - r) / (1 + r) = b := by
    apply (div_eq_iff hp.ne').2
    dsimp only [r]
    field_simp [hd.ne']
    ring
  have hlog : ξ = (Real.log (1 + r) - Real.log (1 - r)) / 2 := by
    dsimp only [ξ]
    rw [← he, Real.log_div hm.ne' hp.ne']
    ring
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨(by norm_num : (-1 : ℝ) < 0).trans hr.1, hr.2⟩
  refine ⟨hr, hlog, ?_⟩
  rw [show ξ = Real.artanh r by
    rw [hlog, Real.artanh_eq_half_log (Ioo_subset_Icc_self hr'), Real.log_div hp.ne' hm.ne']; ring,
    Real.sinh_artanh hr']

private theorem seed_polar_chart_eq {α L a κ : ℝ} (ang : UnitSphere)
    (hb : 0 < α * L * κ) (hb₁ : α * L * κ < 1) :
    let r := (1 - α * L * κ) / (1 + α * L * κ)
    let ξ := -Real.log (α * L * κ) / 2
    ‖r • (ang : Space)‖ < 1 ∧
      (a, similarityToHyperboloid (r • (ang : Space))) = (a, Real.sinh ξ • (ang : Space)) ∧
      ξ = (Real.log (1 + r) - Real.log (1 - r)) / 2 := by
  intro r ξ
  obtain ⟨hr, hlog, hs⟩ := seed_radial_null_change hb hb₁
  have hn : ‖r • (ang : Space)‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1,
      ← sphereNormalize_coe ang, norm_sphereNormalize, mul_one]
  refine ⟨hn.trans_lt hr.2, ?_, hlog⟩
  change (a, (Real.sqrt (1 - ‖r • (ang : Space)‖ ^ 2))⁻¹ • (r • (ang : Space))) = _
  rw [hn, smul_smul, hs, div_eq_inv_mul]

/-- On the punctured timelike ball, the ambient extensions in the Cartesian
seed equation and in the frozen-base endpoint produce the same scaled jet. -/
theorem acousticInteriorPolarProfile_scaledJet_eq_nullProfile {α L a κ J : ℝ}
    {g : ST → ℝ} {ang : UnitSphere} (e : OrthonormalBasis (Fin 3) ℝ Space)
    (he : e 0 = (ang : Space)) (hb : 0 < α * L * κ) (hb₁ : α * L * κ < 1)
    (hg : ContDiffAt ℝ 2 g (a, Real.sinh (-Real.log (α * L * κ) / 2) • (ang : Space))) :
    ContDiffAt ℝ 2 (acousticInteriorPolarProfile α L g) (a, κ, (ang : Space)) ∧
      scaledAcousticGraphJet J (acousticInteriorPolarProfile α L g) a κ ang e =
        scaledAcousticGraphJet J (acousticInteriorNullProfile α L g) a κ ang e := by
  let q : Polar := (a, κ, (ang : Space))
  let r (p : Polar) := (1 - α * L * p.2.1) / (1 + α * L * p.2.1)
  let ξ (p : Polar) := -Real.log (α * L * p.2.1) / 2
  let X (p : Polar) : ST := (p.1, similarityToHyperboloid (r p • p.2.2))
  let Y (p : Polar) : ST := (p.1, Real.sinh (ξ p) • p.2.2)
  obtain ⟨hr, hxy, _⟩ := seed_polar_chart_eq ang (a := a) hb hb₁
  have hξ : ContDiffAt ℝ 2 ξ q := by
    dsimp only [ξ]
    exact (((contDiffAt_const.mul contDiffAt_snd.fst).log (ne_of_gt hb)).neg).div_const 2
  have hY : ContDiffAt ℝ 2 Y q := contDiffAt_fst.prodMk (hξ.sinh.smul contDiffAt_snd.snd)
  have hr' : ContDiffAt ℝ 2 r q := by
    dsimp only [r]
    have h : ContDiffAt ℝ 2 (fun p : Polar ↦ α * L * p.2.1) q :=
      contDiffAt_const.mul contDiffAt_snd.fst
    exact (contDiffAt_const.sub h).div (contDiffAt_const.add h) (by dsimp [q]; positivity)
  have hX : ContDiffAt ℝ 2 X q := contDiffAt_fst.prodMk
    (ContDiffAt.comp (g := similarityToHyperboloid) (f := fun p : Polar ↦ r p • p.2.2) q
      (contDiffAt_similarityToHyperboloid_of_norm_lt_one hr) (hr'.smul contDiffAt_snd.snd))
  have hlog : ContDiffAt ℝ 2 (fun p ↦ (Real.log (1 + r p) - Real.log (1 - r p)) / 2) q := by
    obtain ⟨hr₀, _, _⟩ := seed_radial_null_change hb hb₁
    exact ((((contDiffAt_const.add hr').log (by change 1 + r q ≠ 0; linarith only [hr₀.1])).sub
      ((contDiffAt_const.sub hr').log (by change 1 - r q ≠ 0; linarith only [hr₀.2]))).div_const 2)
  have hgX : ContDiffAt ℝ 2 g (X q) := by
    change ContDiffAt ℝ 2 g (a, similarityToHyperboloid (r q • (ang : Space)))
    rw [show (a, similarityToHyperboloid (r q • (ang : Space))) = Y q from hxy]
    exact hg
  have hP : ContDiffAt ℝ 2 (acousticInteriorPolarProfile α L g) q :=
    ((hgX.comp q hX).sub hlog).div_const α
  have hQ : ContDiffAt ℝ 2 (acousticInteriorNullProfile α L g) q :=
    ((hg.comp q hY).sub hξ).div_const α
  refine ⟨hP, scaledAcousticGraphJet_congr_normalized e he hP hQ ?_⟩
  have hc : ContinuousAt (fun p : Polar ↦ α * L * p.2.1) q := continuousAt_const.mul continuousAt_snd.fst
  filter_upwards [continuousAt_const.eventually_lt hc hb, hc.eventually_lt continuousAt_const hb₁]
    with p hp hp₁
  obtain ⟨_, hh, hlog⟩ := seed_polar_chart_eq (sphereNormalize p.2.2) (a := p.1) hp hp₁
  change (g _ - _) / α = (g _ - _) / α
  rw [hh, ← hlog]
  rfl

private theorem acousticInteriorPolarProfile_cartesianJets {α L a : ℝ} {y : Space}
    {g : ST → ℝ} (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1)
    (hy : y ≠ 0) (hr : ‖y‖ < 1) (hg : ContDiffAt ℝ 2 g (a, similarityToHyperboloid y))
    (e : OrthonormalBasis (Fin 3) ℝ Space) (he : e 0 = (sphereNormalize y : Space)) :
    let κ := (nullPlaneCoords (α * L) 1 ‖y‖).2
    let ang := sphereNormalize y
    let ξ := -Real.log (α * L * κ) / 2
    let J := nullSphereRadius (α * L)
    let V := acousticInteriorPolarProfile α L g
    let j := scaledAcousticGraphJet J V a κ ang e
    ContDiffAt ℝ 2 V (a, κ, (ang : Space)) ∧
      acousticOverlapBallFirst α κ (J / Real.sinh ξ) j =
        acousticInteriorCartesianFirst e g (a, similarityToHyperboloid y) ∧
      acousticOverlapBallSecond α κ (J / Real.sinh ξ) (Real.cosh ξ / Real.sinh ξ) j =
        acousticInteriorCartesianSecond e g (a, similarityToHyperboloid y) := by
  intro κ ang ξ J V j
  have hr₀ := norm_pos_iff.mpr hy
  have hd : 0 < 1 + ‖y‖ := by positivity
  have hk : α * L * κ = (1 - ‖y‖) / (1 + ‖y‖) := by
    change α * L * ((1 - ‖y‖) / (α * L * (1 + ‖y‖))) = _
    field_simp [hα.ne', hL.ne', hd.ne']
  have hb : 0 < α * L * κ := hk ▸ div_pos (sub_pos.mpr hr) hd
  have hb₁ : α * L * κ < 1 := hk ▸ (div_lt_one hd).2 (by linarith only [hr₀])
  have hκ := pos_of_mul_pos_right hb (mul_pos hα hL).le
  have hξ : 0 < ξ := half_pos (neg_pos.mpr (Real.log_neg hb hb₁))
  have hJ := nullSphereRadius_pos (mul_pos hα hL) hαL
  have hrad : (1 - α * L * κ) / (1 + α * L * κ) = ‖y‖ := by
    apply (div_eq_iff (by positivity : 1 + α * L * κ ≠ 0)).2
    rw [hk]
    field_simp [hd.ne']
    ring
  have hang : ‖y‖ • (ang : Space) = y := by
    rw [show (ang : Space) = ‖y‖⁻¹ • y from coe_sphereNormalize_of_ne_zero hy,
      smul_smul, mul_inv_cancel₀ hr₀.ne', one_smul]
  obtain ⟨_, hx, _⟩ := seed_polar_chart_eq ang (a := a) hb hb₁
  rw [hrad, hang] at hx
  have hg' : ContDiffAt ℝ 2 g (a, Real.sinh ξ • (ang : Space)) := hx ▸ hg
  obtain ⟨hV, hj⟩ := acousticInteriorPolarProfile_scaledJet_eq_nullProfile e he hb hb₁ hg' (J := J)
  refine ⟨hV, ?_, ?_⟩
  · dsimp only [j, V]
    rw [hj, hx]
    exact (acousticInteriorCartesianFirst_eq_nullProfile g e he hα.ne' hL.ne' hκ.ne'
      hJ.ne' hξ (hg'.differentiableAt (by simp))).symm
  · dsimp only [j, V]
    rw [hj, hx]
    exact (acousticInteriorCartesianSecond_eq_nullProfile e he hα.ne' hL.ne' hκ.ne'
      hJ.ne' hξ hg').symm

/-- **The exact phase for small damping** (Section 6.1): the uncut Cartesian residual of the
reconstructed seed gives precisely the interior `hfix` package used by
`graphTrialFrozenBase_endpoint_inputs`. The witnesses are the actual Cartesian jets of the radial
background and the correction; the orthonormal frame is chosen radial only for the final readout. -/
theorem graphTrialSeed_hfix_of_cartesian_residual
    {α L K ε δ B c : ℝ} {Ω θ : Angles} {H d : ℝ → ℝ} {gb : Space → ℝ}
    {F : Angles × ℝ × Space → ℝ} {y : Space}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hαL : α * L < 1)
    (hε : 0 < ε) (hB : 0 ≤ B) (hc : 0 < c)
    (hsmall : ε * B ≤ c / 3) (hbudget : α * ε * B ≤ 1)
    (hy : y ≠ 0) (hyK : ‖y‖ ≤ interiorSimilarityRadius α L K)
    (b : OrthonormalBasis (Fin 3) ℝ Space) :
    let corr := seedBallCorrection α L ε Ω (fun a ↦ a • (ε⁻¹ • Ω) + θ) H d F
    let x := similarityToHyperboloid y
    let g := seedBallGraph α ε gb corr
    ContDiffAt ℝ 2 gb x → ContDiffAt ℝ 2 corr (0, x) →
    c * α ≤ 1 - ‖hyperboloidDualVector x (gradient gb x)‖ ^ 2 →
    ‖hyperboloidDualVector x (gradient (fun w ↦ corr (0, w)) x)‖ ≤ B →
    |fderiv ℝ corr (0, x) (1, 0)| ≤ B →
    acousticInteriorResidual α δ (acousticInteriorCartesianFirst b g (0, x))
        (acousticInteriorCartesianSecond b g (0, x)) = 0 →
    let V := acousticInteriorPolarProfile α L g
    let κ := (nullPlaneCoords (α * L) 1 ‖y‖).2
    let ang := sphereNormalize y
    let t := α * ε / 2
    ContDiffAt ℝ 2 V (0, κ, (ang : Space)) ∧
      ∃ (e : OrthonormalBasis (Fin 3) ℝ Space) (σ C : ℝ)
        (p v : SeedFirstJet 3) (J U : SeedHessianJet 3) (w₀ W₀ : ℝ),
        let j := scaledAcousticGraphJet (nullSphereRadius (α * L)) V 0 κ ang e
        e 0 = (ang : Space) ∧
        σ ^ 2 = κ * ScaledAcousticJet.angularCoeff α L κ ∧
        C = 1 + 2 * α * L * κ / ScaledAcousticJet.chartDenom α L κ ∧
        acousticOverlapBallFirst α κ σ j = seedJetSegment p v t 1 ∧
        acousticOverlapBallSecond α κ σ C j = J + t • U ∧
        w₀ ≤ seedSlope p ∧ W₀ ≤ seedSpacelike p ∧ 0 < w₀ ∧ 0 < W₀ ∧
        |v.1| ≤ B ∧ (∑ i, v.2 i ^ 2) ≤ B ^ 2 ∧
        |t| * B ≤ w₀ / 2 ∧ 2 * (|t| * B) + (|t| * B) ^ 2 ≤ W₀ / 2 ∧
        seedTrialOperator α t p v v J U +
          seedChirpCoefficient (interiorSeedChirp α) t δ 1 p v v =
            -acousticInteriorResidual α δ p J / t := by
  intro corr x g hgb hcorr hgap hspace htime hres V κ ang t
  have hr : ‖y‖ < 1 := hyK.trans_lt (by
    unfold interiorSimilarityRadius
    have hpos : 0 < α * L * K := by positivity
    exact (div_lt_one (by positivity)).2 (by linarith only [hpos]))
  let z : ST := (0, x)
  let g₀ : ST → ℝ := fun q ↦ gb q.2
  have hg₀ : ContDiffAt ℝ 2 g₀ z := hgb.fun_comp z contDiffAt_snd
  have hgdef : g = fun q ↦ g₀ q + t * corr q := rfl
  have hg : ContDiffAt ℝ 2 g z := hgdef.symm ▸ hg₀.add (contDiffAt_const.mul hcorr)
  obtain ⟨e, he⟩ := exists_acoustic_orthonormalBasis_radial ang
  obtain ⟨hV, hp, hJ⟩ := acousticInteriorPolarProfile_cartesianJets hα hL hαL hy hr hg e he
  obtain ⟨hσ, hC⟩ := acousticInteriorNull_scales_at_similarity hα hL hy hr
  let ξ := -Real.log (α * L * κ) / 2
  let p := acousticInteriorCartesianFirst e g₀ z
  let v := acousticInteriorCartesianFirst e corr z
  let J := acousticInteriorCartesianSecond e g₀ z
  let U := acousticInteriorCartesianSecond e corr z
  have hfirst : acousticInteriorCartesianFirst e g z = seedJetSegment p v t 1 := by
    rw [hgdef]
    simpa only [one_mul] using acousticInteriorCartesianFirst_seed_segment e
      (hg₀.differentiableAt (by simp)) (hcorr.differentiableAt (by simp)) t 1
  have hsecond : acousticInteriorCartesianSecond e g z = J + t • U :=
    acousticInteriorCartesianSecond_seed_add e hg₀ hcorr t
  have hw : 1 ≤ seedSlope p := by
    have hD := hgb.differentiableAt (by simp) |>.hasFDerivAt.comp z
      (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
    simp only [p, seedSlope, acousticInteriorCartesianFirst, show fderiv ℝ g₀ z = _ from hD.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', map_zero, add_zero, le_refl]
  have hW : c * α ≤ seedSpacelike p :=
    (seedSpacelike_acousticInteriorCartesianFirst_eq_dual e (hg₀.differentiableAt (by simp))).symm ▸ hgap
  have hv : ∑ i, v.2 i ^ 2 ≤ B ^ 2 := by
    have hh := seedSpacelike_acousticInteriorCartesianFirst_eq_dual e (hcorr.differentiableAt (by simp))
    change 1 - (∑ i, v.2 i ^ 2) = 1 - ‖hyperboloidDualVector x (gradient (fun w ↦ corr (0, w)) x)‖ ^ 2 at hh
    rw [sub_right_inj] at hh
    rw [hh]
    exact (sq_le_sq₀ (norm_nonneg _) hB).2 hspace
  have hb : α * ε * B ≤ min (1 : ℝ) 2 := le_min hbudget (hbudget.trans (by norm_num))
  obtain ⟨hbw, hbW⟩ := seed_segment_budgets_of_radial hα.le hε.le hB (le_refl (c * α)) hsmall hb
  have ht : t ≠ 0 := (half_pos (mul_pos hα hε)).ne'
  have hd := acousticInterior_seed_chirp_normalized_difference (α := α) (δ := δ) (p := p) (v := v) J U ht hw hW
    zero_lt_one (mul_pos hc hα) hB htime hv hbw hbW
  have hzero : acousticInteriorResidual α δ (seedJetSegment p v t 1) (J + t • U) = 0 := by
    rw [← hfirst, ← hsecond, acousticInteriorResidual_cartesian_basis_eq α δ e b]
    exact hres
  exact ⟨hV, e, nullSphereRadius (α * L) / Real.sinh ξ, Real.cosh ξ / Real.sinh ξ,
    p, v, J, U, 1, c * α, he, hσ, hC, hp.trans hfirst, hJ.trans hsecond, hw, hW,
    zero_lt_one, mul_pos hc hα, htime, hv, hbw, hbW,
    (seed_chirp_fixedPoint_residual_zero_iff ht hd).2 hzero⟩

end PolarJets

section JoinedIteration

open MeasureTheory

variable {S I T B G Q : Type*} [Fintype S] {X E : S → Type*} [∀ j, MeasurableSpace (X j)]
  [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)] [∀ j, CompleteSpace (E j)]
  {μ : (j : S) → Measure (X j)} {ν : I → (j : S) → Measure (X j)}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Q] [NormedSpace ℝ Q]

local notation "Slots" => SeedJoinedSlots E μ

/-- **The exact phase for small damping** (Section 6.1): on the localized joined ball, a half-radius
undamped source allowance and a quarter contraction allowance suffice for iteration at small
damping. The operator is split into a common linear part, an undamped trial part, and a chirp per
unit damping. The inverse estimates are for the full frozen trial operator. The derivative tests and
zero trace are preserved by its inverse; completeness is taken only after projecting to the low
slots. -/
theorem exists_seedJoined_fixedPoint_of_chirp_slack
    (forget : Slots →L[ℝ] B) (dirichlet : Submodule ℝ B)
    (hclosed : IsClosed (dirichlet : Set B)) (tests : T → Slots →L[ℝ] ℝ)
    (weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j))
    (ref : I) (href : ∀ j (v : Lp (E j) 2 (μ j)), ‖weight ref j v‖ = ‖v‖)
    (r : ℝ) (hr : 0 < r)
    (N : B → ℝ) (M : ℝ) (hN : ∀ z, ‖z‖ ≤ N z) (hM : ∀ z, N z ≤ M * ‖z‖)
    (j : G →L[ℝ] Q) (A : Slots →ₗ[ℝ] Q) (D C : Slots → Slots →ₗ[ℝ] Q)
    (R : ℝ → Slots → G → Slots) (g s : G)
    {δmax high low base extra : ℝ} (hδmax : 0 < δmax) (hhigh₀ : 0 ≤ high) (hlow₀ : 0 ≤ low)
    (hsource : high * ‖g‖ ≤ r / 2) (hbase : low * base ≤ 1 / 4) :
    let ball := seedJoinedTrialBall forget dirichlet tests weight r
    let L := fun (δ : ℝ) (v : Slots) ↦ A + D v + δ • C v
    (∀ δ, |δ| ≤ δmax → ∀ v ∈ ball, ∀ f, L δ v (R δ v f) = j f) →
    (∀ δ, |δ| ≤ δmax → ∀ v ∈ ball, ∀ f,
      forget (R δ v f) ∈ dirichlet ∧ (∀ t, tests t (R δ v f) = 0) ∧
        ∀ i, seedJoinedCenterNorm weight i (R δ v f) ≤ high * ‖f‖) →
    (∀ δ, |δ| ≤ δmax → ∀ v ∈ ball, ∀ u, N (forget u) ≤ low * ‖L δ v u‖) →
    (∀ v ∈ ball, ∀ w ∈ ball, ∀ u ∈ ball,
      ‖(D w - D v) u‖ ≤ base * N (forget (v - w))) →
    (∀ v ∈ ball, ∀ w ∈ ball, ∀ u ∈ ball,
      ‖(C w - C v) u‖ ≤ extra * N (forget (v - w))) →
    Set.InjOn forget ball →
    ∃ δstar > 0, ∀ δ, |δ| ≤ δstar →
      ∃ u ∈ ball, R δ u (g + δ • s) = u ∧ L δ u u = j (g + δ • s) := by
  intro ball L hsolve hhigh hlow hD hC hinj
  obtain ⟨δstar, hδstar, hslack⟩ := exists_seed_chirp_slack
    (high := high) (source := ‖s‖) (coeff := 0) (gain := low) (lip := extra) hr zero_lt_one
  refine ⟨min δstar δmax, lt_min hδstar hδmax, fun δ hδ ↦ ?_⟩
  have hδ' := hδ.trans (min_le_right _ _)
  obtain ⟨hsrc, _, hsmall⟩ := hslack δ (hδ.trans (min_le_left _ _))
  let f := g + δ • s
  let step := fun v ↦ R δ v f
  have hf : high * ‖f‖ ≤ r := by
    have h := mul_le_mul_of_nonneg_left (norm_add_le g (δ • s)) hhigh₀
    rw [norm_smul, Real.norm_eq_abs, mul_add, mul_left_comm high] at h
    exact h.trans (by linarith only [hsource, hsrc])
  have hstep : MapsTo step ball ball := by
    intro v hv
    obtain ⟨hdir, ht, hn⟩ := hhigh δ hδ' v hv f
    exact ⟨hdir, ht, fun i ↦ (hn i).trans hf⟩
  have hcontract (v : Slots) (hv : v ∈ ball) (w : Slots) (hw : w ∈ ball) :
      N (forget (step v) - forget (step w)) ≤ (1 / 2) * N (forget v - forget w) := by
    have heq : L δ v (step v - step w) = (D w - D v) (step w) + δ • (C w - C v) (step w) := by
      rw [map_sub, show L δ v (step v) = j f from hsolve δ hδ' v hv f,
        ← show L δ w (step w) = j f from hsolve δ hδ' w hw f]
      simp only [L, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_sub, add_sub_add_left_eq_sub, add_sub_add_comm]
    let n := N (forget (v - w))
    have hn : 0 ≤ n := (norm_nonneg _).trans (hN _)
    have hb := hD v hv w hw (step w) (hstep hw)
    have hc := hC v hv w hw (step w) (hstep hw)
    have hlip : low * (base + |δ| * extra) ≤ 1 / 2 := by
      rw [mul_add, mul_left_comm low, mul_comm |δ|]
      linarith only [hbase, hsmall]
    rw [← map_sub, ← map_sub]
    calc
      _ ≤ low * ‖L δ v (step v - step w)‖ := hlow δ hδ' v hv _
      _ ≤ low * ((base + |δ| * extra) * n) := by
        rw [heq, add_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hb ?_)) hlow₀
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
      _ ≤ (1 / 2) * n := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hlip hn
  have hcomplete : IsComplete (forget '' ball) :=
    isComplete_image_seedJoinedTrialBall forget dirichlet hclosed tests weight ref href r
  have hzero : (0 : Slots) ∈ ball := zero_mem_seedJoinedTrialBall forget dirichlet tests weight hr.le
  obtain ⟨u, hu, _, _, hfix⟩ := exists_fixedPoint_low_of_half_contraction forget step 0
    hzero hstep hcomplete N M hN hM hcontract
  have he : step u = u := hfix hinj
  have hs := hsolve δ hδ' u hu f
  change L δ u (step u) = j f at hs
  rw [he] at hs
  exact ⟨u, hu, he, hs⟩

end JoinedIteration

end NLW
