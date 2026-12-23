module

public import NLW.Acoustic.AcousticOverlapConjugation
public import NLW.Radial.Asymptotic
import NLW.Radial.JetBox
import NLW.Angular.ConeSurface
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical chart matching for the acoustic seed

The ball and outer profiles read one conjugated correction. The radial
normalization and the inward taper give the same graph on the open annulus.
-/

public section

open Filter Set
open scoped Topology RealInnerProductSpace

namespace NLW

/-- The inverse hyperbolic sine of the Euclidean radius in hyperboloid coordinates. -/
@[expose] noncomputable def seedHyperboloidRadius (x : Space) : ℝ :=
  Real.log (‖x‖ + Real.sqrt (1 + ‖x‖ ^ 2))

private theorem similarity_radial_coordinates {α L : ℝ} {y : Space}
    (hy : ‖y‖ < 1) :
    let ξ := seedHyperboloidRadius (similarityToHyperboloid y)
    ξ = (Real.log (1 + ‖y‖) - Real.log (1 - ‖y‖)) / 2 ∧
      radialKappa α L ξ = (nullPlaneCoords (α * L) 1 ‖y‖).2 ∧
      Real.sinh ξ = ‖similarityToHyperboloid y‖ := by
  let r := ‖y‖
  let s := Real.sqrt (1 - r ^ 2)
  have hp : 0 < 1 + r := by dsimp [r]; positivity
  have hm : 0 < 1 - r := sub_pos.mpr hy
  have ht : 0 < 1 - r ^ 2 := by
    rw [show 1 - r ^ 2 = (1 + r) * (1 - r) by ring]
    exact mul_pos hp hm
  have hs : 0 < s := Real.sqrt_pos.2 ht
  have hs₂ : s ^ 2 = 1 - r ^ 2 := Real.sq_sqrt ht.le
  have hx : ‖similarityToHyperboloid y‖ = r / s := by
    rw [similarityToHyperboloid, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)]
    exact (div_eq_inv_mul r s).symm
  have hroot : Real.sqrt (1 + (r / s) ^ 2) = s⁻¹ := by
    rw [show 1 + (r / s) ^ 2 = (s⁻¹) ^ 2 by
      field_simp [hs.ne']
      linarith only [hs₂], Real.sqrt_sq_eq_abs, abs_of_pos (inv_pos.2 hs)]
  have harg : 0 < (1 + r) / s := div_pos hp hs
  have hξ : seedHyperboloidRadius (similarityToHyperboloid y) = Real.log ((1 + r) / s) := by
    rw [seedHyperboloidRadius, hx, hroot, add_div, one_div, add_comm]
  have hlogs : Real.log s + Real.log s = Real.log (1 + r) + Real.log (1 - r) := by
    rw [← Real.log_mul hs.ne' hs.ne', ← Real.log_mul hp.ne' hm.ne', ← pow_two, hs₂]
    congr 1
    ring
  have hinv : ((1 + r) / s)⁻¹ = (1 - r) / s := by
    field_simp [hs.ne', hp.ne']
    nlinarith only [hs₂]
  have htwo : -2 * Real.log ((1 + r) / s) = Real.log ((1 - r) / (1 + r)) := by
    rw [Real.log_div hp.ne' hs.ne', Real.log_div hm.ne' hp.ne']
    linarith only [hlogs]
  dsimp only
  rw [hξ]
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.log_div hp.ne' hs.ne']
    linarith only [hlogs]
  · rw [radialKappa, htwo, Real.exp_log (div_pos hm hp)]
    change ((1 - r) / (1 + r)) / (α * L) = (1 - r) / (α * L * (1 + r))
    rw [div_div, mul_comm (1 + r)]
  · rw [Real.sinh_eq, Real.exp_log harg, Real.exp_neg, Real.exp_log harg, hinv, hx]
    ring

/-- The ball correction reads the lift with the forward time shift and inverse
amplitude. The outer radial coordinate for the shift and amplitude is κ. -/
@[expose] noncomputable def seedBallCorrection (α L ε : ℝ) (Ω : ℝ × ℝ)
    (Θ : ℝ → ℝ × ℝ) (H d : ℝ → ℝ) (F : (ℝ × ℝ) × ℝ × Space → ℝ)
    (z : ℝ × Space) : ℝ :=
  acousticOuterFieldToBall Ω ε (radialKappa α L) H d F
    (Θ z.1, seedHyperboloidRadius z.2, (sphereNormalize z.2 : Space))

/-- The seed in the regular interior chart, with increment α ε f / 2. -/
@[expose] noncomputable def seedBallGraph (α ε : ℝ) (gb : Space → ℝ)
    (f : ℝ × Space → ℝ) (z : ℝ × Space) : ℝ :=
  gb z.2 + (α * ε / 2) * f z

/-- The outer seed uses the same radial background and a nonradial background
tapered off between K/4 and K/2. Its correction is read at the translated clock
and divided by the radial amplitude before multiplication by ε/2. -/
@[expose] noncomputable def seedOuterGraph (K ε : ℝ) (Ω : ℝ × ℝ)
    (Θ : ℝ → ℝ × ℝ) (H d Gb : ℝ → ℝ) (P : ℝ × ℝ × Space → ℝ)
    (F : (ℝ × ℝ) × ℝ × Space → ℝ) (q : ℝ × ℝ × Space) : ℝ :=
  Gb q.2.1 + (1 - acousticRamp (K / 4) (K / 2) q.2.1) * P q +
    (ε / 2) * ((d q.2.1)⁻¹ *
      F (Θ q.1 + (H q.2.1 / ε) • Ω, q.2.1, q.2.2))

private theorem hyperboloid_polar {y : Space} (hy₀ : y ≠ 0) (hy : ‖y‖ < 1) :
    let x := similarityToHyperboloid y
    sphereNormalize x = sphereNormalize y ∧
      x = ‖x‖ • (sphereNormalize y : Space) := by
  have hd : 0 < Real.sqrt (1 - ‖y‖ ^ 2) := by
    apply Real.sqrt_pos.2
    nlinarith only [mul_pos (sub_pos.mpr hy) (show 0 < 1 + ‖y‖ by positivity)]
  have hrad : ‖similarityToHyperboloid y‖ = (Real.sqrt (1 - ‖y‖ ^ 2))⁻¹ * ‖y‖ := by
    rw [similarityToHyperboloid, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hd)]
  have hy' : y = ‖y‖ • (sphereNormalize y : Space) := by
    rw [coe_sphereNormalize_of_ne_zero hy₀, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy₀), one_smul]
  have hx : similarityToHyperboloid y = ‖similarityToHyperboloid y‖ •
      (sphereNormalize y : Space) := by
    rw [hrad]
    calc
      similarityToHyperboloid y = (Real.sqrt (1 - ‖y‖ ^ 2))⁻¹ • y := rfl
      _ = _ := by
        rw [← smul_smul]
        exact congrArg ((Real.sqrt (1 - ‖y‖ ^ 2))⁻¹ • ·) hy'
  refine ⟨?_, hx⟩
  rw [hx]
  apply sphereNormalize_pos_smul
  rw [hrad]
  exact mul_pos (inv_pos.2 hd) (norm_pos_iff.mpr hy₀)

private theorem seed_overlap_radius {α L K : ℝ} {y : Space}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2)
    (hy : (nullPlaneCoords (α * L) 1 ‖y‖).2 ∈ Ioo (K / 2) (2 * K)) :
    y ≠ 0 ∧ ‖y‖ < 1 := by
  have hκ : 0 < (nullPlaneCoords (α * L) 1 ‖y‖).2 := (by positivity : 0 < K / 2).trans hy.1
  have hden : 0 < α * L * (1 + ‖y‖) := by positivity
  have hr : ‖y‖ < 1 := by
    change 0 < (1 - ‖y‖) / (α * L * (1 + ‖y‖)) at hκ
    exact sub_pos.mp (by simpa only [zero_mul] using (lt_div_iff₀ hden).mp hκ)
  have hy₀ : y ≠ 0 := by
    intro hz
    have hu := hy.2
    rw [hz, norm_zero] at hu
    change (1 - 0) / (α * L * (1 + 0)) < 2 * K at hu
    rw [sub_zero, add_zero, mul_one, div_lt_iff₀ (mul_pos hα hL)] at hu
    linarith only [hu, hscale]
  exact ⟨hy₀, hr⟩

/-- Pointwise physical graph matching on the open overlap. The background
normalization is g_b = ξ + α G_b in polar coordinates on the same annulus. -/
theorem seed_similarity_graph_eq_on_overlap
    {α L K ε a : ℝ} {y : Space} (hα : 0 < α) (hL : 0 < L) (hK : 0 < K)
    (hscale : α * L * K ≤ 1 / 2)
    (Ω : ℝ × ℝ) (Θ : ℝ → ℝ × ℝ) (H d Gb : ℝ → ℝ) (gb : Space → ℝ)
    (P : ℝ × ℝ × Space → ℝ) (F : (ℝ × ℝ) × ℝ × Space → ℝ)
    (hGb : ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ω : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (ω : Space)) = radialXi α L κ + α * Gb κ)
    (hy : (nullPlaneCoords (α * L) 1 ‖y‖).2 ∈ Ioo (K / 2) (2 * K)) :
    interiorSimilarityGraph (seedBallGraph α ε gb (seedBallCorrection α L ε Ω Θ H d F)) (a, y) =
      outerSimilarityGraph α L (seedOuterGraph K ε Ω Θ H d Gb P F) (a, y) := by
  let κ := (nullPlaneCoords (α * L) 1 ‖y‖).2
  obtain ⟨hy₀, hr⟩ := seed_overlap_radius hα hL hK hscale hy
  obtain ⟨hξ, hk, hs⟩ := similarity_radial_coordinates (α := α) (L := L) hr
  obtain ⟨hang, hx⟩ := hyperboloid_polar hy₀ hr
  let x := similarityToHyperboloid y
  let ξ := seedHyperboloidRadius x
  change radialKappa α L ξ = κ at hk
  change Real.sinh ξ = ‖x‖ at hs
  change x = ‖x‖ • (sphereNormalize y : Space) at hx
  have hξk : radialXi α L κ = ξ := hk ▸ radialXi_radialKappa hα hL ξ
  have hbase : gb x = ξ + α * Gb κ := by
    have h := hGb κ hy (sphereNormalize y)
    rw [hξk, hs, ← hx] at h
    exact h
  let q := (Θ a + (H κ / ε) • Ω, κ, (sphereNormalize y : Space))
  have hchart : acousticOuterToBallChart Ω ε (radialXi α L) H q =
      (Θ a, ξ, (sphereNormalize y : Space)) := by
    dsimp only [q, acousticOuterToBallChart]
    rw [add_sub_cancel_right, hξk]
  have hf : seedBallCorrection α L ε Ω Θ H d F (a, x) = (d κ)⁻¹ * F q := by
    unfold seedBallCorrection
    dsimp only
    rw [hang, ← hchart]
    exact acousticOuterFieldToBall_apply_outerToBallChart Ω ε (radialKappa α L)
      (radialXi α L) H d F q (by change radialKappa α L (radialXi α L κ) = κ; rw [hξk, hk])
  apply interiorSimilarityGraph_eq_outerSimilarityGraph hr
  change gb x + (α * ε / 2) * seedBallCorrection α L ε Ω Θ H d F (a, x) =
    α * seedOuterGraph K ε Ω Θ H d Gb P F (a, κ, (sphereNormalize y : Space)) + _
  rw [hbase, hf, seedOuterGraph, acousticRamp_eq_one (by linarith only [hK]) hy.1.le]
  change ξ + α * Gb κ + (α * ε / 2) * ((d κ)⁻¹ * F q) =
    α * (Gb κ + (1 - 1) * P (a, κ, (sphereNormalize y : Space)) +
      (ε / 2) * ((d κ)⁻¹ * F q)) + _
  change ξ = (Real.log (1 + ‖y‖) - Real.log (1 - ‖y‖)) / 2 at hξ
  rw [← hξ]
  ring

/-- Glue the physical similarity graphs at the radius with null coordinate K. -/
@[expose] noncomputable def seedSimilarityGraph (α L K : ℝ) (g : ℝ × Space → ℝ)
    (G : ℝ × ℝ × Space → ℝ) (z : ℝ × Space) : ℝ :=
  if ‖z.2‖ ≤ interiorSimilarityRadius α L K then interiorSimilarityGraph g z
  else outerSimilarityGraph α L G z

private theorem seed_null_coordinate_continuous (α L : ℝ) :
    Continuous (fun z : ℝ × Space => (nullPlaneCoords (α * L) 1 ‖z.2‖).2) := by
  change Continuous (fun z : ℝ × Space => (1 - ‖z.2‖) / (α * L * (1 + ‖z.2‖)))
  have hn := continuous_norm.comp (continuous_snd : Continuous (Prod.snd : ℝ × Space → Space))
  by_cases h : α * L = 0
  · simp only [h, zero_mul, div_zero]
    exact continuous_const
  · exact (continuous_const.sub hn).div
      (continuous_const.mul (continuous_const.add hn))
      (fun z => mul_ne_zero h (by positivity))

private theorem seed_null_coordinate_at_seam {α L K : ℝ} {y : Space}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K)
    (hy : ‖y‖ = interiorSimilarityRadius α L K) :
    (nullPlaneCoords (α * L) 1 ‖y‖).2 = K := by
  have hd : 0 < 1 + α * L * K := by positivity
  change (1 - ‖y‖) / (α * L * (1 + ‖y‖)) = K
  rw [hy, interiorSimilarityRadius]
  have hsum : 1 + (1 - α * L * K) / (1 + α * L * K) = 2 / (1 + α * L * K) := by
    field_simp [hd.ne']
    ring
  rw [hsum]
  field_simp [hα.ne', hL.ne', hd.ne']
  ring

private theorem seed_overlap_eventually {α L K a : ℝ} {y : Space}
    (hy : (nullPlaneCoords (α * L) 1 ‖y‖).2 ∈ Ioo (K / 2) (2 * K)) :
    ∀ᶠ z : ℝ × Space in 𝓝 (a, y), (nullPlaneCoords (α * L) 1 ‖z.2‖).2 ∈
      Ioo (K / 2) (2 * K) :=
  (seed_null_coordinate_continuous α L).continuousAt.preimage_mem_nhds (Ioo_mem_nhds hy.1 hy.2)

/-- Throughout the open overlap, the glued graph has both chart germs. -/
theorem seed_similarity_graph_eventuallyEq_on_overlap
    {α L K a : ℝ} {y : Space} {g : ℝ × Space → ℝ} {G : ℝ × ℝ × Space → ℝ}
    (hy : (nullPlaneCoords (α * L) 1 ‖y‖).2 ∈ Ioo (K / 2) (2 * K))
    (hoverlap : ∀ z : ℝ × Space, (nullPlaneCoords (α * L) 1 ‖z.2‖).2 ∈ Ioo (K / 2) (2 * K) →
      interiorSimilarityGraph g z = outerSimilarityGraph α L G z) :
    (seedSimilarityGraph α L K g G =ᶠ[𝓝 (a, y)] interiorSimilarityGraph g) ∧
      (seedSimilarityGraph α L K g G =ᶠ[𝓝 (a, y)] outerSimilarityGraph α L G) := by
  have h : interiorSimilarityGraph g =ᶠ[𝓝 (a, y)] outerSimilarityGraph α L G :=
    (seed_overlap_eventually (a := a) hy).mono fun z hz => hoverlap z hz
  have hout : seedSimilarityGraph α L K g G =ᶠ[𝓝 (a, y)] outerSimilarityGraph α L G := by
    filter_upwards [h] with z hz
    simp only [seedSimilarityGraph, hz, ite_self]
  exact ⟨hout.trans h.symm, hout⟩

/-- An open overlap containing K gives the interior graph germ up to and
including the seam. -/
theorem seed_similarity_graph_eventuallyEq_interior
    {α L K a : ℝ} {y : Space} {g : ℝ × Space → ℝ} {G : ℝ × ℝ × Space → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hy : ‖y‖ ≤ interiorSimilarityRadius α L K)
    (hoverlap : ∀ z : ℝ × Space, (nullPlaneCoords (α * L) 1 ‖z.2‖).2 ∈ Ioo (K / 2) (2 * K) →
      interiorSimilarityGraph g z = outerSimilarityGraph α L G z) :
    seedSimilarityGraph α L K g G =ᶠ[𝓝 (a, y)] interiorSimilarityGraph g := by
  rcases lt_or_eq_of_le hy with hlt | heq
  · have hn : Continuous (fun z : ℝ × Space => ‖z.2‖) := continuous_norm.comp continuous_snd
    filter_upwards [(hn.continuousAt (x := (a, y))).eventually_lt_const hlt] with z hz
    exact ite_eq_left hz.le
  · have hκ : (nullPlaneCoords (α * L) 1 ‖y‖).2 ∈ Ioo (K / 2) (2 * K) := by
      rw [seed_null_coordinate_at_seam hα hL hK heq]
      exact ⟨by linarith only [hK], by linarith only [hK]⟩
    exact (seed_similarity_graph_eventuallyEq_on_overlap hκ hoverlap).1

/-- To the right of the seam the glued graph has the outer graph germ. -/
theorem seed_similarity_graph_eventuallyEq_outer
    {α L K a : ℝ} {y : Space} {ballProfile : ℝ × Space → ℝ} {outerProfile : ℝ × ℝ × Space → ℝ}
    (hy : interiorSimilarityRadius α L K < ‖y‖) :
    seedSimilarityGraph α L K ballProfile outerProfile =ᶠ[𝓝 (a, y)] outerSimilarityGraph α L outerProfile := by
  have hn : Continuous (fun z : ℝ × Space => ‖z.2‖) := continuous_norm.comp continuous_snd
  filter_upwards [(hn.continuousAt (x := (a, y))).eventually_const_lt hy] with z hz
  exact ite_eq_right (not_le.mpr hz)

private theorem seed_interior_similarity_differentiable {g : ℝ × Space → ℝ}
    {a : ℝ} {y : Space} (hy : ‖y‖ < 1)
    (hg : DifferentiableAt ℝ g (a, similarityToHyperboloid y)) :
    DifferentiableAt ℝ (interiorSimilarityGraph g) (a, y) := by
  let z : ℝ × Space := (a, y)
  have hs : 0 < 1 - ‖y‖ ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hy) (show 0 < 1 + ‖y‖ by positivity)]
  have hn := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.comp z hasFDerivAt_snd).differentiableAt
  have hd := hn.const_sub 1
  have hsqrt := hd.sqrt hs.ne'
  have hx := (hsqrt.inv (Real.sqrt_pos.2 hs).ne').smul differentiableAt_snd
  have harg := differentiableAt_fst.prodMk hx
  have hlog := ((Real.hasDerivAt_log hs.ne').comp_hasFDerivAt z hd.hasFDerivAt).mul_const
    (2 : ℝ)⁻¹
  change DifferentiableAt ℝ (fun p : ℝ × Space =>
    g (p.1, similarityToHyperboloid p.2) + Real.log (1 - ‖p.2‖ ^ 2) / 2) z
  simp only [div_eq_mul_inv]
  exact (hg.comp z harg).add hlog.differentiableAt

private theorem seed_outer_similarity_differentiable {α L a : ℝ} {y : Space}
    {G : ℝ × ℝ × Space → ℝ} (hy : y ≠ 0) (hαL : α * L ≠ 0)
    (hG : DifferentiableAt ℝ G
      (a, (nullPlaneCoords (α * L) 1 ‖y‖).2, (sphereNormalize y : Space))) :
    DifferentiableAt ℝ (outerSimilarityGraph α L G) (a, y) := by
  let z : ℝ × Space := (a, y)
  have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
  have hn := (hasFDerivAt_norm_eq_innerSL_sphereNormalize hy).comp z hsnd
  have hp : 0 < 1 + ‖y‖ := by positivity
  have hk := (hasDerivAt_nullPlaneCoords_snd_unit hαL hp.ne').comp_hasFDerivAt z hn
  have hw := (hasFDerivAt_sphereNormalize hy).comp z hsnd
  have harg := hasFDerivAt_fst.prodMk (hk.prodMk hw)
  have hlog := (Real.hasDerivAt_log hp.ne').comp_hasFDerivAt z (hn.const_add 1)
  exact (((hG.hasFDerivAt.comp z harg).const_mul α).add hlog).differentiableAt

section Seed

variable {α L K ε : ℝ} (Ω : ℝ × ℝ) (Θ : ℝ → ℝ × ℝ)
  (H d Gb : ℝ → ℝ) (gb : Space → ℝ) (P : ℝ × ℝ × Space → ℝ)
  (F : (ℝ × ℝ) × ℝ × Space → ℝ)

local notation "f" => seedBallCorrection α L ε Ω Θ H d F
local notation "g" => seedBallGraph α ε gb f
local notation "G" => seedOuterGraph K ε Ω Θ H d Gb P F

/-- The matched seed gives the identical spacelike factor and phase slope
in both chart expressions on the full open overlap. -/
theorem seed_overlap_spacelike_slope {a : ℝ} {y : Space}
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hK : 0 < K)
    (hscale : α * L * K ≤ 1 / 2)
    (hGb : ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ω : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (ω : Space)) = radialXi α L κ + α * Gb κ)
    (hy : (nullPlaneCoords (α * L) 1 ‖y‖).2 ∈ Ioo (K / 2) (2 * K))
    (hg : DifferentiableAt ℝ g (a, similarityToHyperboloid y))
    (hG : DifferentiableAt ℝ G
      (a, (nullPlaneCoords (α * L) 1 ‖y‖).2, (sphereNormalize y : Space))) :
    let κ := (nullPlaneCoords (α * L) 1 ‖y‖).2
    let x := similarityToHyperboloid y
    1 - ‖hyperboloidDualVector x (gradient (fun u => g (a, u)) x)‖ ^ 2 =
        α * κ * phaseGraphMetricNumerator α L G a κ (sphereNormalize y) ∧
      phaseGraphSlope 1 g (a, x) = phaseGraphSlope α G (a, κ, (sphereNormalize y : Space)) := by
  obtain ⟨hy₀, hr⟩ := seed_overlap_radius hα hL hK hscale hy
  refine acoustic_overlap_spacelike_slope hy₀ hr hα hL hαL hg ?_ hG
  filter_upwards [seed_overlap_eventually (a := a) hy] with z hz
  exact seed_similarity_graph_eq_on_overlap hα hL hK hscale Ω Θ H d Gb gb P F hGb hz

/-- The seed graph inherits the full-cone timelike margin from its regular
interior budget and the outer phase estimates. The agreement and
differentiability of the physical graph at the seam follow from the construction. -/
theorem seed_similarity_graph_full_cone_margin
    {a₀ B c m M A : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hK : 0 < K)
    (hscale : α * L * K ≤ 1 / 2)
    (hε : 0 ≤ ε) (hB : 0 ≤ B) (hc : 0 < c)
    (hsmall : ε * B ≤ c / 3) (hbudget : α * ε * B ≤ 1)
    (hm : 0 < m) (houterSmall : α * (K * M ^ 2 + 4 * A ^ 2) ≤ m) (hM : 0 ≤ M)
    (hGb : ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ω : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (ω : Space)) = radialXi α L κ + α * Gb κ)
    (hinterior : ∀ a > a₀, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L K →
      let x := similarityToHyperboloid y
      DifferentiableAt ℝ gb x ∧ DifferentiableAt ℝ f (a, x) ∧
      c * α ≤ 1 - ‖hyperboloidDualVector x (gradient gb x)‖ ^ 2 ∧
      ‖hyperboloidDualVector x (gradient (fun u => f (a, u)) x)‖ ≤ B ∧
      |fderiv ℝ f (a, x) (1, 0)| ≤ B)
    (houter : ∀ a > a₀, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
      DifferentiableAt ℝ G (a, κ, (ang : Space)) ∧
      m ≤ phaseGraphRadial G (a, κ, (ang : Space)) ∧
      phaseGraphRadial G (a, κ, (ang : Space)) ≤ M ∧
      ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G a κ ang‖ ≤ A ∧
      α * |fderiv ℝ G (a, κ, (ang : Space)) (1, 0, 0)| ≤ 1 / 2) :
    let ψ := seedSimilarityGraph α L K g G
    let R := fullConeSimilarityRadius α L
    let η := min (c * α / 8) (m / (L * (1 + R) ^ 2 * (2 * (1 + M / L))))
    1 < R ∧ 0 < η ∧ ∀ z ∈ Ioi a₀ ×ˢ Metric.ball (0 : Space) R,
      (let p := gradient (fun u => ψ (z.1, u)) z.2
       ‖p‖ + η ≤ 1 - ⟪p, z.2⟫) ∧
      1 / 2 ≤ phaseGraphSlope 1 ψ z ∧ phaseGraphSlope 1 ψ z ≤ 3 / 2 := by
  intro ψ R η
  have hmatch (z : ℝ × Space) (hz : (nullPlaneCoords (α * L) 1 ‖z.2‖).2 ∈
      Ioo (K / 2) (2 * K)) : interiorSimilarityGraph g z = outerSimilarityGraph α L G z :=
    seed_similarity_graph_eq_on_overlap hα hL hK hscale Ω Θ H d Gb gb P F hGb hz
  have hin {a : ℝ} {y : Space} (hy : ‖y‖ ≤ interiorSimilarityRadius α L K) :
      ψ =ᶠ[𝓝 (a, y)] interiorSimilarityGraph g :=
    seed_similarity_graph_eventuallyEq_interior hα hL hK hy hmatch
  have hr₀ : 0 ≤ interiorSimilarityRadius α L K := by
    unfold interiorSimilarityRadius
    exact div_nonneg (by linarith only [hscale]) (by positivity)
  have hr₁ : interiorSimilarityRadius α L K < 1 := by
    unfold interiorSimilarityRadius
    rw [div_lt_iff₀ (by positivity : 0 < 1 + α * L * K)]
    linarith only [mul_pos (mul_pos hα hL) hK]
  have hdψ : ∀ z ∈ Ioi a₀ ×ˢ Metric.ball (0 : Space) R, DifferentiableAt ℝ ψ z := by
    rintro ⟨a, y⟩ hz
    have ha : a₀ < a := hz.1
    have hy : ‖y‖ < R := by simpa only [mem_ball_zero_iff] using hz.2
    by_cases h : ‖y‖ ≤ interiorSimilarityRadius α L K
    · obtain ⟨hgb, hf, _, _, _⟩ := hinterior a ha y h
      have hg : DifferentiableAt ℝ g (a, similarityToHyperboloid y) := by
        exact (hgb.comp (a, similarityToHyperboloid y) differentiableAt_snd).add
          (hf.const_mul (α * ε / 2))
      exact (hin h).differentiableAt_iff.mpr (seed_interior_similarity_differentiable (h.trans_lt hr₁) hg)
    · have hlo := lt_of_not_ge h
      have hy₀ := norm_pos_iff.mp (hr₀.trans_lt hlo)
      have hκ : (nullPlaneCoords (α * L) 1 ‖y‖).2 ∈ Icc (-(1 / 4 : ℝ)) K := by
        have hd : 0 < α * L * (1 + ‖y‖) := by positivity
        have hdo : 0 < 1 - α * L / 4 := by linarith only [hαL]
        rw [interiorSimilarityRadius, div_lt_iff₀ (by positivity :
          0 < 1 + α * L * K)] at hlo
        change ‖y‖ < (1 + α * L / 4) / (1 - α * L / 4) at hy
        rw [lt_div_iff₀ hdo] at hy
        change -(1 / 4 : ℝ) ≤ (1 - ‖y‖) / (α * L * (1 + ‖y‖)) ∧
          (1 - ‖y‖) / (α * L * (1 + ‖y‖)) ≤ K
        rw [le_div_iff₀ hd, div_le_iff₀ hd]
        exact ⟨by linarith only [hy], by linarith only [hlo]⟩
      have hG := (houter a ha _ hκ (sphereNormalize y)).1
      exact (seed_similarity_graph_eventuallyEq_outer (ballProfile := g) (outerProfile := G)
        (a := a) (lt_of_not_ge h)).differentiableAt_iff.mpr
        (seed_outer_similarity_differentiable hy₀ (mul_ne_zero hα.ne' hL.ne') hG)
  refine graph_full_cone_margin_of_phase_bounds (gb := gb) (v := f)
    hα hL hαL hK hscale hε hB hc hsmall hbudget hm houterSmall hM hdψ ?_ ?_ houter
  · intro a ha y hy
    obtain ⟨hgb, hf, hw, hs, ht⟩ := hinterior a ha y hy
    exact ⟨hgb, hf, hw, hs, ht, hin hy⟩
  · intro a _ y hy _
    exact seed_similarity_graph_eventuallyEq_outer hy

end Seed

end NLW
