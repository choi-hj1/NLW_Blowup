module

public import NLW.Acoustic.GraphTrialFrozenBase
import NLW.Angular.ConeSurface
import NLW.Angular.PolarCalculus
import NLW.Angular.SphereExtension
import NLW.Radial.JetBox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The glued frozen base for the punctured graph endpoint

The frozen torus base with a separate field on the ball (Section 5.1 and Section 6.1). The ball
carries its own regular Cartesian field `fb`, the outer chart its own profile `Gc`, and the two are
compared only on the overlap `K / 2 < κ < 2 K` through the conjugated outer field `(d κ)⁻¹ F`. In
particular the ball field need not vanish at the axis, and the outer profile need not be a
perturbation of `G_b` near the cone.

The main theorem `graphTrialGluedBase_endpoint_inputs_of_timeZero` is the
analogue of `graphTrialFrozenBase_endpoint_inputs_of_timeZero` for this base.
-/

public section

open Filter Function Metric Set
open scoped ContDiff RealInnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

/-- The glued frozen torus base: the ball graph built from the regular ball
field `fb` and the outer graph built from the outer profile `Gc`, both read at
the slow angle `z.1`, glued at the radius with null coordinate `K`. -/
@[expose] noncomputable def graphTrialGluedBase (α L K ε : ℝ) (gb : Space → ℝ)
    (fb : Slow → ℝ) (Gc : Angles × ℝ × Space → ℝ) (z : Slow) : ℝ :=
  seedSimilarityGraph α L K (seedBallGraph α ε gb (fun w : ℝ × Space ↦ fb (z.1, w.2)))
    (fun q : ℝ × ℝ × Space ↦ Gc (z.1, q.2)) (0, z.2)

private theorem gluedBase_radial_coordinates {α L : ℝ} {y : Space}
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

private theorem gluedBase_hyperboloid_polar {y : Space} (hy₀ : y ≠ 0) (hy : ‖y‖ < 1) :
    let x := similarityToHyperboloid y
    x = ‖x‖ • (sphereNormalize y : Space) := by
  have hd : 0 < Real.sqrt (1 - ‖y‖ ^ 2) := by
    apply Real.sqrt_pos.2
    nlinarith only [mul_pos (sub_pos.mpr hy) (show 0 < 1 + ‖y‖ by positivity)]
  have hrad : ‖similarityToHyperboloid y‖ = (Real.sqrt (1 - ‖y‖ ^ 2))⁻¹ * ‖y‖ := by
    rw [similarityToHyperboloid, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hd)]
  have hy' : y = ‖y‖ • (sphereNormalize y : Space) := by
    rw [coe_sphereNormalize_of_ne_zero hy₀, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy₀), one_smul]
  dsimp only
  rw [hrad]
  calc
    similarityToHyperboloid y = (Real.sqrt (1 - ‖y‖ ^ 2))⁻¹ • y := rfl
    _ = _ := by
      rw [← smul_smul]
      exact congrArg ((Real.sqrt (1 - ‖y‖ ^ 2))⁻¹ • ·) hy'

private theorem gluedBase_overlap_radius {α L K : ℝ} {y : Space}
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

/-- Pointwise matching of the ball graph and the outer graph on the open
overlap, from the identity `g_b + (α ε / 2) f = ξ + α G` in polar coordinates
on the overlap annulus. -/
theorem ballGraph_eq_outerGraph_on_overlap {α L K ε a : ℝ} {y : Space}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2)
    {gb : Space → ℝ} {f : ℝ × Space → ℝ} {G : ℝ × ℝ × Space → ℝ}
    (hmatch : ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (ang : Space)) +
          (α * ε / 2) * f (a, Real.sinh (radialXi α L κ) • (ang : Space)) =
        radialXi α L κ + α * G (a, κ, (ang : Space)))
    (hy : (nullPlaneCoords (α * L) 1 ‖y‖).2 ∈ Ioo (K / 2) (2 * K)) :
    interiorSimilarityGraph (seedBallGraph α ε gb f) (a, y) =
      outerSimilarityGraph α L G (a, y) := by
  let κ := (nullPlaneCoords (α * L) 1 ‖y‖).2
  obtain ⟨hy₀, hr⟩ := gluedBase_overlap_radius hα hL hK hscale hy
  obtain ⟨hξ, hk, hs⟩ := gluedBase_radial_coordinates (α := α) (L := L) hr
  have hx := gluedBase_hyperboloid_polar hy₀ hr
  let x := similarityToHyperboloid y
  let ξ := seedHyperboloidRadius x
  change radialKappa α L ξ = κ at hk
  change Real.sinh ξ = ‖x‖ at hs
  change x = ‖x‖ • (sphereNormalize y : Space) at hx
  have hξk : radialXi α L κ = ξ := hk ▸ radialXi_radialKappa hα hL ξ
  have h := hmatch κ hy (sphereNormalize y)
  rw [hξk, hs, ← hx] at h
  apply interiorSimilarityGraph_eq_outerSimilarityGraph hr
  change gb x + (α * ε / 2) * f (a, x) = α * G (a, κ, (sphereNormalize y : Space)) + _
  change ξ = (Real.log (1 + ‖y‖) - Real.log (1 - ‖y‖)) / 2 at hξ
  rw [h, ← hξ]
  ring

/-- The overlap identity for the glued base: the background normalization
`hGb`, the gluing of the ball field `hglue` and of the outer profile `hGc`. -/
theorem graphTrialGluedBase_overlap_identity {α L K ε : ℝ} {Ω : Angles}
    {H d Gb : ℝ → ℝ} {gb : Space → ℝ} {fb : Slow → ℝ}
    {Gc F : Angles × ℝ × Space → ℝ}
    (hGb : ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (ang : Space)) = radialXi α L κ + α * Gb κ)
    (hglue : ∀ θ : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
      fb (θ, Real.sinh (radialXi α L κ) • (ang : Space)) =
        (d κ)⁻¹ * F (θ + (H κ / ε) • Ω, κ, (ang : Space)))
    (hGc : ∀ θ : Angles, ∀ κ : ℝ, ∀ ang : UnitSphere, κ ∈ Ioo (K / 2) (2 * K) →
      Gc (θ, κ, (ang : Space)) =
        Gb κ + (ε / 2) * (d κ)⁻¹ * F (θ + (H κ / ε) • Ω, κ, (ang : Space)))
    (θ : Angles) : ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (ang : Space)) +
          (α * ε / 2) * fb (θ, Real.sinh (radialXi α L κ) • (ang : Space)) =
        radialXi α L κ + α * Gc (θ, κ, (ang : Space)) := by
  intro κ hκ ang
  rw [hGb κ hκ ang, hglue θ κ hκ ang, hGc θ κ ang hκ]
  ring

/-- Every common period of the ball field and the outer profile is a period of
the glued base. -/
theorem graphTrialGluedBase_periodic (α L K ε : ℝ) (gb : Space → ℝ)
    {fb : Slow → ℝ} {Gc : Angles × ℝ × Space → ℝ} {b : Angles}
    (hf : Periodic fb (b, 0)) (hG : Periodic Gc (b, 0)) :
    Periodic (graphTrialGluedBase α L K ε gb fb Gc) (b, 0) := by
  intro z
  have hf' (x : Space) : fb (z.1 + b, x) = fb (z.1, x) := by
    simpa only [Prod.mk_add_mk, add_zero] using hf (z.1, x)
  have hG' (r : ℝ × Space) : Gc (z.1 + b, r) = Gc (z.1, r) := by
    simpa only [Prod.mk_add_mk, add_zero] using hG (z.1, r)
  unfold graphTrialGluedBase seedSimilarityGraph interiorSimilarityGraph outerSimilarityGraph
  simp only [Prod.fst_add, Prod.snd_add, add_zero, seedBallGraph, hf', hG']

/-- A centered slice of the glued base reads both charts at the moving angle
`a • rate + θ`. -/
theorem graphTrialGluedBase_slice (α L K ε : ℝ) (rate θ : Angles) (gb : Space → ℝ)
    (fb : Slow → ℝ) (Gc : Angles × ℝ × Space → ℝ) :
    graphTrialBallSlowSlice rate θ (graphTrialGluedBase α L K ε gb fb Gc) =
      seedSimilarityGraph α L K
        (seedBallGraph α ε gb (fun w : ℝ × Space ↦ fb (w.1 • rate + θ, w.2)))
        (fun q : ℝ × ℝ × Space ↦ Gc (q.1 • rate + θ, q.2)) := by
  funext z
  rfl

/-- Chart regularity gives ambient regularity of the glued base; the overlap
identity identifies the two branches near the seam. -/
theorem graphTrialGluedBase_contDiff {n : ℕ∞ω} {α L K ε : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2)
    {gb : Space → ℝ} {fb : Slow → ℝ} {Gc : Angles × ℝ × Space → ℝ}
    (hmatch : ∀ θ : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (ang : Space)) +
          (α * ε / 2) * fb (θ, Real.sinh (radialXi α L κ) • (ang : Space)) =
        radialXi α L κ + α * Gc (θ, κ, (ang : Space)))
    (hu : ∀ z : Slow, ‖z.2‖ ≤ interiorSimilarityRadius α L K →
      ContDiffAt ℝ n (fun z : Slow ↦ interiorSimilarityGraph
        (seedBallGraph α ε gb (fun w : ℝ × Space ↦ fb (z.1, w.2))) (0, z.2)) z)
    (hv : ∀ z : Slow, interiorSimilarityRadius α L K < ‖z.2‖ →
      ContDiffAt ℝ n (fun z : Slow ↦ outerSimilarityGraph α L
        (fun q : ℝ × ℝ × Space ↦ Gc (z.1, q.2)) (0, z.2)) z) :
    ContDiff ℝ n (graphTrialGluedBase α L K ε gb fb Gc) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let r := interiorSimilarityRadius α L K
  let κ : Slow → ℝ := fun w ↦ (nullPlaneCoords (α * L) 1 ‖w.2‖).2
  have hn : Continuous (fun w : Slow ↦ ‖w.2‖) := continuous_snd.norm
  have hκ : Continuous κ := by
    change Continuous (fun w : Slow ↦ (1 - ‖w.2‖) / (α * L * (1 + ‖w.2‖)))
    exact (continuous_const.sub hn).div (continuous_const.mul (continuous_const.add hn))
      (fun w ↦ (by positivity : 0 < α * L * (1 + ‖w.2‖)).ne')
  rcases lt_trichotomy ‖z.2‖ r with hl | he | hg
  · refine (hu z hl.le).congr_of_eventuallyEq ?_
    filter_upwards [hn.continuousAt.eventually_lt_const hl] with w hw
    exact ite_eq_left hw.le
  · have hκz : κ z = K := by
      have hd : 0 < 1 + α * L * K := by positivity
      change (1 - ‖z.2‖) / (α * L * (1 + ‖z.2‖)) = K
      rw [he, show r = (1 - α * L * K) / (1 + α * L * K) from rfl]
      have hh : 1 + (1 - α * L * K) / (1 + α * L * K) = 2 / (1 + α * L * K) := by
        field_simp [hd.ne']
        ring
      rw [hh]
      field_simp [hα.ne', hL.ne', hd.ne']
      ring
    have hov : κ z ∈ Ioo (K / 2) (2 * K) := by
      rw [hκz]
      exact ⟨by linarith only [hK], by linarith only [hK]⟩
    refine (hu z he.le).congr_of_eventuallyEq ?_
    filter_upwards [hκ.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hov.1 hov.2)] with w hw
    have hm := ballGraph_eq_outerGraph_on_overlap (a := 0) hα hL hK hscale
      (f := fun v : ℝ × Space ↦ fb (w.1, v.2)) (G := fun q : ℝ × ℝ × Space ↦ Gc (w.1, q.2))
      (hmatch w.1) hw
    change (if ‖w.2‖ ≤ r then _ else _) = _
    rw [← hm, ite_self]
  · refine (hv z hg).congr_of_eventuallyEq ?_
    filter_upwards [hn.continuousAt.eventually_const_lt hg] with w hw
    exact ite_eq_right (not_le.mpr hw)

private theorem gluedBase_interior_differentiable {g : ℝ × Space → ℝ}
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

private theorem gluedBase_outer_differentiable {α L a : ℝ} {y : Space}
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

/-- The glued graph inherits the full-cone timelike margin from the regular
interior budget on the ball field and the outer phase estimates on the outer
profile, given that the two graphs agree on the overlap. -/
theorem gluedGraph_full_cone_margin {a₀ α L K ε B c m M A : ℝ}
    {gb : Space → ℝ} {f : ℝ × Space → ℝ} {G : ℝ × ℝ × Space → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hK : 0 < K)
    (hscale : α * L * K ≤ 1 / 2)
    (hε : 0 ≤ ε) (hB : 0 ≤ B) (hc : 0 < c)
    (hsmall : ε * B ≤ c / 3) (hbudget : α * ε * B ≤ 1)
    (hm : 0 < m) (houterSmall : α * (K * M ^ 2 + 4 * A ^ 2) ≤ m) (hM : 0 ≤ M)
    (hmatch : ∀ z : ℝ × Space, (nullPlaneCoords (α * L) 1 ‖z.2‖).2 ∈ Ioo (K / 2) (2 * K) →
      interiorSimilarityGraph (seedBallGraph α ε gb f) z = outerSimilarityGraph α L G z)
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
    let ψ := seedSimilarityGraph α L K (seedBallGraph α ε gb f) G
    let R := fullConeSimilarityRadius α L
    let η := min (c * α / 8) (m / (L * (1 + R) ^ 2 * (2 * (1 + M / L))))
    1 < R ∧ 0 < η ∧ ∀ z ∈ Ioi a₀ ×ˢ Metric.ball (0 : Space) R,
      (let p := gradient (fun u => ψ (z.1, u)) z.2
       ‖p‖ + η ≤ 1 - ⟪p, z.2⟫) ∧
      1 / 2 ≤ phaseGraphSlope 1 ψ z ∧ phaseGraphSlope 1 ψ z ≤ 3 / 2 := by
  intro ψ R η
  have hin {a : ℝ} {y : Space} (hy : ‖y‖ ≤ interiorSimilarityRadius α L K) :
      ψ =ᶠ[𝓝 (a, y)] interiorSimilarityGraph (seedBallGraph α ε gb f) :=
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
      have hg : DifferentiableAt ℝ (seedBallGraph α ε gb f) (a, similarityToHyperboloid y) :=
        (hgb.comp (a, similarityToHyperboloid y) differentiableAt_snd).add
          (hf.const_mul (α * ε / 2))
      exact (hin h).differentiableAt_iff.mpr
        (gluedBase_interior_differentiable (h.trans_lt hr₁) hg)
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
      exact (seed_similarity_graph_eventuallyEq_outer (ballProfile := seedBallGraph α ε gb f)
        (outerProfile := G) (a := a) (lt_of_not_ge h)).differentiableAt_iff.mpr
        (gluedBase_outer_differentiable hy₀ (mul_ne_zero hα.ne' hL.ne') hG)
  refine graph_full_cone_margin_of_phase_bounds (gb := gb) (v := f)
    hα hL hαL hK hscale hε hB hc hsmall hbudget hm houterSmall hM hdψ ?_ ?_ houter
  · intro a ha y hy
    obtain ⟨hgb, hf, hw, hs, ht⟩ := hinterior a ha y hy
    exact ⟨hgb, hf, hw, hs, ht, hin hy⟩
  · intro a _ y hy _
    exact seed_similarity_graph_eventuallyEq_outer hy

private theorem gluedBase_acoustic_congr {α δ : ℝ} {u v : ST → ℝ} {z : ST}
    (h : u =ᶠ[𝓝 z] v) :
    graphTrialAcoustic α δ (fun w : Point ↦ u w.1) (z, 0) =
      graphTrialAcoustic α δ (fun w : Point ↦ v w.1) (z, 0) :=
  graphTrialAcoustic_congr
    ((continuous_fst.continuousAt : Tendsto (Prod.fst : Point → ST) (𝓝 (z, 0)) (𝓝 z)).eventually h)

private theorem gluedBase_seam_radius_lt_one {α L K : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) :
    interiorSimilarityRadius α L K < 1 := by
  unfold interiorSimilarityRadius
  have hp : 0 < α * L * K := by positivity
  have hd : 0 < 1 + α * L * K := by positivity
  exact (div_lt_iff₀ hd).2 (by linarith only [hp])

private theorem gluedBase_chart_signs {α L : ℝ} {u : ST → ℝ}
    {V : ℝ × ℝ × Space → ℝ} {a : ℝ} {y : Space}
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hy : y ≠ 0)
    (h : u =ᶠ[𝓝 (a, y)] outerSimilarityGraph α L V)
    (hV : DifferentiableAt ℝ V
      (a, (nullPlaneCoords (α * L) 1 ‖y‖).2, (sphereNormalize y : Space)))
    (hs : 0 < phaseGraphSlope 1 u (a, y))
    (hr : 0 < physicalGraphRadicand u (a, y)) :
    0 < phaseGraphSlope α V
      (a, (nullPlaneCoords (α * L) 1 ‖y‖).2, (sphereNormalize y : Space)) ∧
    0 < phaseGraphMetricNumerator α L V a
      (nullPlaneCoords (α * L) 1 ‖y‖).2 (sphereNormalize y) := by
  have hs' : phaseGraphSlope 1 u (a, y) = phaseGraphSlope 1
      (outerSimilarityGraph α L V) (a, y) := by
    unfold phaseGraphSlope
    rw [h.fderiv_eq (𝕜 := ℝ)]
  have hsnd : Tendsto (fun x : Space ↦ (a, x)) (𝓝 y) (𝓝 (a, y)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hg : (fun x ↦ u (a, x)) =ᶠ[𝓝 y] fun x ↦ outerSimilarityGraph α L V (a, x) :=
    hsnd.eventually h
  have hr' : physicalGraphRadicand u (a, y) =
      physicalGraphRadicand (outerSimilarityGraph α L V) (a, y) := by
    unfold physicalGraphRadicand
    rw [hg.gradient_eq]
  rw [hs', phaseGraphSlope_one_outerSimilarityGraph hy (mul_pos hα hL).ne' hV] at hs
  rw [hr', physicalGraphRadicand_outerSimilarityGraph hy hα hL hαL hV] at hr
  exact ⟨hs, by
    have hn := (lt_div_iff₀ (by positivity : 0 < L * (1 + ‖y‖) ^ 2)).mp hr
    simpa only [zero_mul] using hn⟩

/-- Realize the frozen equation on one time orbit of the glued graph from the
interior chirped fixed-point jets of the ball field and the continued regular
null equation for the outer profile. -/
theorem gluedGraph_frozen_closedBall {α L K ε δ a a₀ B c m M A : ℝ}
    {gb : Space → ℝ} {f : ℝ × Space → ℝ} {G : ℝ × ℝ × Space → ℝ}
    (ha : a₀ < a)
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hK : 0 < K)
    (hscale : α * L * K ≤ 1 / 2)
    (hε : 0 < ε) (hB : 0 ≤ B) (hc : 0 < c)
    (hsmall : ε * B ≤ c / 3) (hbudget : α * ε * B ≤ 1)
    (hm : 0 < m) (houterSmall : α * (K * M ^ 2 + 4 * A ^ 2) ≤ m) (hM : 0 ≤ M)
    (hmatch : ∀ z : ℝ × Space, (nullPlaneCoords (α * L) 1 ‖z.2‖).2 ∈ Ioo (K / 2) (2 * K) →
      interiorSimilarityGraph (seedBallGraph α ε gb f) z = outerSimilarityGraph α L G z)
    (hinterior : ∀ t > a₀, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L K →
      let x := similarityToHyperboloid y
      DifferentiableAt ℝ gb x ∧ DifferentiableAt ℝ f (t, x) ∧
      c * α ≤ 1 - ‖hyperboloidDualVector x (gradient gb x)‖ ^ 2 ∧
      ‖hyperboloidDualVector x (gradient (fun u ↦ f (t, u)) x)‖ ≤ B ∧
      |fderiv ℝ f (t, x) (1, 0)| ≤ B)
    (houter : ∀ t > a₀, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
      DifferentiableAt ℝ G (t, κ, (ang : Space)) ∧
      m ≤ phaseGraphRadial G (t, κ, (ang : Space)) ∧
      phaseGraphRadial G (t, κ, (ang : Space)) ≤ M ∧
      ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G t κ ang‖ ≤ A ∧
      α * |fderiv ℝ G (t, κ, (ang : Space)) (1, 0, 0)| ≤ 1 / 2)
    (hreg : ∀ y ∈ closedBall (0 : Space) (fullConeSimilarityRadius α L),
      ContDiffAt ℝ 2 (seedSimilarityGraph α L K (seedBallGraph α ε gb f) G) (a, y))
    (hfix : ∀ y : Space, y ≠ 0 → ‖y‖ ≤ interiorSimilarityRadius α L K →
      let V := acousticInteriorPolarProfile α L (seedBallGraph α ε gb f)
      let κ := (nullPlaneCoords (α * L) 1 ‖y‖).2
      let ang := sphereNormalize y
      let t := α * ε / 2
      ContDiffAt ℝ 2 V (a, κ, (ang : Space)) ∧
      ∃ (e : OrthonormalBasis (Fin 3) ℝ Space) (σ C : ℝ)
        (p v : SeedFirstJet 3) (J U : SeedHessianJet 3) (w₀ W₀ : ℝ),
        let j := scaledAcousticGraphJet (nullSphereRadius (α * L)) V a κ ang e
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
            -acousticInteriorResidual α δ p J / t)
    (hcontinued : ∀ κ ∈ Ioo (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
      ContDiffAt ℝ 2 G (a, κ, (ang : Space)) ∧
      scaledAcousticGraphRhs α L δ G a κ ang = 0) :
    let ψ := seedSimilarityGraph α L K (seedBallGraph α ε gb f) G
    ∀ y ∈ ball (0 : Space) (fullConeSimilarityRadius α L), y ≠ 0 →
      graphTrialAcoustic α δ (fun w : Point ↦ ψ w.1) ((a, y), 0) = 0 := by
  intro ψ y hy hy₀
  obtain ⟨_, hη, hmargin⟩ := gluedGraph_full_cone_margin hα hL hαL hK hscale hε.le hB hc
    hsmall hbudget hm houterSmall hM hmatch hinterior houter
  let z : ST := (a, y)
  have hd := hreg y (ball_subset_closedBall hy)
  obtain ⟨hgap, hs, _⟩ := hmargin (a, y) ⟨ha, hy⟩
  let p := gradient (fun u ↦ ψ (a, u)) y
  have hp : ‖p‖ < 1 - ⟪p, y⟫ := (lt_add_of_pos_right _ hη).trans_le hgap
  have hrad : 0 < physicalGraphRadicand ψ z :=
    sub_pos.mpr (pow_lt_pow_left₀ hp (norm_nonneg _) (by decide))
  have hspos := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hs
  have hr₁ := gluedBase_seam_radius_lt_one hα hL hK
  by_cases hi : ‖y‖ ≤ interiorSimilarityRadius α L K
  · have hr := hi.trans_lt hr₁
    have hgi := seed_similarity_graph_eventuallyEq_interior (a := a) hα hL hK hi hmatch
    have hpolar : interiorSimilarityGraph (seedBallGraph α ε gb f) =ᶠ[𝓝 z]
        outerSimilarityGraph α L
          (acousticInteriorPolarProfile α L (seedBallGraph α ε gb f)) := by
      have hn : ContinuousAt (fun w : ST ↦ ‖w.2‖) z := continuous_snd.norm.continuousAt
      filter_upwards [continuous_snd.continuousAt.eventually_ne hy₀,
        hn.eventually_lt continuousAt_const hr] with w hw hwr
      exact interiorSimilarityGraph_eq_outerSimilarityGraph_polar hα hL _ hw hwr
    obtain ⟨hV, e, σ, C, p₀, v, J, U, w₀, W₀, he, hσ, hC, hj, hJ, hw₀, hW₀,
      hwpos, hWpos, htime, hspace, hwb, hWb, hfp⟩ := hfix y hy₀ hi
    obtain ⟨hw, hN⟩ := gluedBase_chart_signs hα hL hαL hy₀ (hgi.trans hpolar)
      (hV.differentiableAt (by decide)) hspos hrad
    have hden : 0 < α * L * (1 + ‖y‖) := by positivity
    have hκ : 0 < (nullPlaneCoords (α * L) 1 ‖y‖).2 :=
      div_pos (sub_pos.mpr hr) hden
    have hchart : 0 < ScaledAcousticJet.chartDenom α L (nullPlaneCoords (α * L) 1 ‖y‖).2 := by
      change 0 < 1 - α * L * ((1 - ‖y‖) / (α * L * (1 + ‖y‖)))
      rw [← mul_div_assoc, sub_pos, div_lt_iff₀ hden]
      nlinarith only [mul_pos (mul_pos hα hL) (norm_pos_iff.mpr hy₀)]
    rw [gluedBase_acoustic_congr (α := α) (δ := δ) hgi]
    have hc' : α * ε / 2 ≠ 0 := (by positivity : 0 < α * ε / 2).ne'
    exact graphTrialAcoustic_eq_zero_of_interior_chirp (α := α) (L := L) (δ := δ)
      (c := α * ε / 2) (σ := σ) (C := C) (g := seedBallGraph α ε gb f) (z := (a, y)) (e := e)
      (p := p₀) (v := v) he hα hL hαL hy₀ hr J U
      hc' hw₀ hW₀ hwpos hWpos hB htime hspace hwb hWb hfp
      hV (hd.congr_of_eventuallyEq hgi.symm) hw hN hκ.ne' hchart.ne' hσ hC hj hJ
  · have hout := seed_similarity_graph_eventuallyEq_outer (a := a)
      (ballProfile := seedBallGraph α ε gb f) (outerProfile := G) (lt_of_not_ge hi)
    have hyR : ‖y‖ < (1 + α * L / 4) / (1 - α * L / 4) := mem_ball_zero_iff.mp hy
    have hlo := lt_of_not_ge hi
    rw [interiorSimilarityRadius, div_lt_iff₀ (by positivity : 0 < 1 + α * L * K)] at hlo
    rw [lt_div_iff₀ (by linarith only [hαL] : 0 < 1 - α * L / 4)] at hyR
    have hκ : (nullPlaneCoords (α * L) 1 ‖y‖).2 ∈ Ioo (-(1 / 4 : ℝ)) K := by
      have hden : 0 < α * L * (1 + ‖y‖) := by positivity
      change -(1 / 4 : ℝ) < (1 - ‖y‖) / (α * L * (1 + ‖y‖)) ∧
        (1 - ‖y‖) / (α * L * (1 + ‖y‖)) < K
      rw [lt_div_iff₀ hden, div_lt_iff₀ hden]
      exact ⟨by linarith only [hyR], by linarith only [hlo]⟩
    obtain ⟨hG, hzero⟩ := hcontinued _ hκ (sphereNormalize y)
    obtain ⟨hw, hN⟩ := gluedBase_chart_signs hα hL hαL hy₀ hout
      (hG.differentiableAt (by decide)) hspos hrad
    rw [gluedBase_acoustic_congr (α := α) (δ := δ) hout]
    exact graphTrialAcoustic_eq_zero_of_outer_continuation (G := G) (z := (a, y)) hα hL hαL hy₀
      hG (hd.congr_of_eventuallyEq hout.symm) hw hN hzero

/-- The interior budget for a field at time `t` is the budget at time zero for
the field translated by `t`. -/
private theorem gluedBase_interior_shift {gb : Space → ℝ} {v w : ℝ × Space → ℝ}
    {c α B t : ℝ} {x : Space} (hvw : w = fun z ↦ v (z + (t, 0)))
    (h : DifferentiableAt ℝ gb x ∧ DifferentiableAt ℝ w (0, x) ∧
      c * α ≤ 1 - ‖hyperboloidDualVector x (gradient gb x)‖ ^ 2 ∧
      ‖hyperboloidDualVector x (gradient (fun u ↦ w (0, u)) x)‖ ≤ B ∧
      |fderiv ℝ w (0, x) (1, 0)| ≤ B) :
    DifferentiableAt ℝ gb x ∧ DifferentiableAt ℝ v (t, x) ∧
      c * α ≤ 1 - ‖hyperboloidDualVector x (gradient gb x)‖ ^ 2 ∧
      ‖hyperboloidDualVector x (gradient (fun u ↦ v (t, u)) x)‖ ≤ B ∧
      |fderiv ℝ v (t, x) (1, 0)| ≤ B := by
  subst hvw
  simp only [differentiableAt_comp_add_right, fderiv_comp_add_right, Prod.mk_add_mk,
    zero_add, add_zero] at h
  exact h

/-- The outer budget for a profile at time `t` is the budget at time zero for
the profile translated by `t`. -/
private theorem gluedBase_outer_shift {α L m M A t κ : ℝ} {ang : UnitSphere}
    {V W : ℝ × ℝ × Space → ℝ} (hVW : W = fun q ↦ V (q + (t, 0)))
    (h : DifferentiableAt ℝ W (0, κ, (ang : Space)) ∧
      m ≤ phaseGraphRadial W (0, κ, (ang : Space)) ∧
      phaseGraphRadial W (0, κ, (ang : Space)) ≤ M ∧
      ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) W 0 κ ang‖ ≤ A ∧
      α * |fderiv ℝ W (0, κ, (ang : Space)) (1, 0, 0)| ≤ 1 / 2) :
    DifferentiableAt ℝ V (t, κ, (ang : Space)) ∧
      m ≤ phaseGraphRadial V (t, κ, (ang : Space)) ∧
      phaseGraphRadial V (t, κ, (ang : Space)) ≤ M ∧
      ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) V t κ ang‖ ≤ A ∧
      α * |fderiv ℝ V (t, κ, (ang : Space)) (1, 0, 0)| ≤ 1 / 2 := by
  subst hVW
  simp only [phaseGraphRadial, phaseGraphAngularGradient, differentiableAt_comp_add_right,
    fderiv_comp_add_right, Prod.mk_add_mk, zero_add, add_zero] at h ⊢
  exact h

/-- **Endpoint base from the glued seed charts, time-zero budgets** (Proposition 6.1 and Corollary
6.4). The analogue of `graphTrialFrozenBase_endpoint_inputs_of_timeZero` for the glued base: the
ball carries its own regular field `fb` and the outer chart its own profile `Gc`; they are tied to
the conjugated outer field `(d κ)⁻¹ F` and to the background only on the overlap `K / 2 < κ < 2 K`
(`hGb`, `hglue`, `hGc`). The glued base is then a doubly periodic function of class `n ≥ 2` with the
strict timelike margin, slope at least `1 / 2` on the ball of radius `fullConeSimilarityRadius α L >
1`, and the frozen phase equation on the punctured ball, on every centered orbit.

The hypothesis `hcontinued` is the outer part of the frozen equation in
equivalent null coordinates, and `hfix` is the interior equation in jet form.
The theorem therefore transports the seed equation to the glued base; it does
not solve it. Double periodicity is claimed only for the two stated periods
`(L₁, 0)` and `(0, L₂)`, which are not required to be nonzero. -/
theorem graphTrialGluedBase_endpoint_inputs_of_timeZero {n : ℕ∞ω} (hn : 2 ≤ n)
    {α L K ε δ B c m M A L₁ L₂ : ℝ} {Ω : Angles} {H d Gb : ℝ → ℝ}
    {gb : Space → ℝ} {fb : Slow → ℝ} {Gc F : Angles × ℝ × Space → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hK : 0 < K)
    (hscale : α * L * K ≤ 1 / 2)
    (hε : 0 < ε) (hB : 0 ≤ B) (hc : 0 < c)
    (hsmall : ε * B ≤ c / 3) (hbudget : α * ε * B ≤ 1)
    (hm : 0 < m) (houterSmall : α * (K * M ^ 2 + 4 * A ^ 2) ≤ m) (hM : 0 ≤ M)
    (hGb : ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (ang : Space)) = radialXi α L κ + α * Gb κ)
    (hglue : ∀ θ : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
      fb (θ, Real.sinh (radialXi α L κ) • (ang : Space)) =
        (d κ)⁻¹ * F (θ + (H κ / ε) • Ω, κ, (ang : Space)))
    (hGc : ∀ θ : Angles, ∀ κ : ℝ, ∀ ang : UnitSphere, κ ∈ Ioo (K / 2) (2 * K) →
      Gc (θ, κ, (ang : Space)) =
        Gb κ + (ε / 2) * (d κ)⁻¹ * F (θ + (H κ / ε) • Ω, κ, (ang : Space)))
    (hfb₁ : Periodic fb ((L₁, 0), 0)) (hfb₂ : Periodic fb ((0, L₂), 0))
    (hGc₁ : Periodic Gc ((L₁, 0), 0)) (hGc₂ : Periodic Gc ((0, L₂), 0))
    (hu : ∀ z : Slow, ‖z.2‖ ≤ interiorSimilarityRadius α L K →
      ContDiffAt ℝ n (fun z : Slow ↦ interiorSimilarityGraph
        (seedBallGraph α ε gb (fun w : ℝ × Space ↦ fb (z.1, w.2))) (0, z.2)) z)
    (hv : ∀ z : Slow, interiorSimilarityRadius α L K < ‖z.2‖ →
      ContDiffAt ℝ n (fun z : Slow ↦ outerSimilarityGraph α L
        (fun q : ℝ × ℝ × Space ↦ Gc (z.1, q.2)) (0, z.2)) z)
    (hinterior : ∀ θ : Angles, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L K →
      let corr := fun z : ℝ × Space ↦ fb (z.1 • (ε⁻¹ • Ω) + θ, z.2)
      let x := similarityToHyperboloid y
      DifferentiableAt ℝ gb x ∧ DifferentiableAt ℝ corr (0, x) ∧
      c * α ≤ 1 - ‖hyperboloidDualVector x (gradient gb x)‖ ^ 2 ∧
      ‖hyperboloidDualVector x (gradient (fun u ↦ corr (0, u)) x)‖ ≤ B ∧
      |fderiv ℝ corr (0, x) (1, 0)| ≤ B)
    (houter : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
      let G := fun q : ℝ × ℝ × Space ↦ Gc (q.1 • (ε⁻¹ • Ω) + θ, q.2)
      DifferentiableAt ℝ G (0, κ, (ang : Space)) ∧
      m ≤ phaseGraphRadial G (0, κ, (ang : Space)) ∧
      phaseGraphRadial G (0, κ, (ang : Space)) ≤ M ∧
      ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G 0 κ ang‖ ≤ A ∧
      α * |fderiv ℝ G (0, κ, (ang : Space)) (1, 0, 0)| ≤ 1 / 2)
    (hfix : ∀ θ : Angles, ∀ y : Space, y ≠ 0 → ‖y‖ ≤ interiorSimilarityRadius α L K →
      let corr := fun z : ℝ × Space ↦ fb (z.1 • (ε⁻¹ • Ω) + θ, z.2)
      let V := acousticInteriorPolarProfile α L (seedBallGraph α ε gb corr)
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
            -acousticInteriorResidual α δ p J / t)
    (hcontinued : ∀ θ : Angles, ∀ κ ∈ Ioo (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
      let G := fun q : ℝ × ℝ × Space ↦ Gc (q.1 • (ε⁻¹ • Ω) + θ, q.2)
      ContDiffAt ℝ 2 G (0, κ, (ang : Space)) ∧
      scaledAcousticGraphRhs α L δ G 0 κ ang = 0) :
    let base := graphTrialGluedBase α L K ε gb fb Gc
    let baseAt := fun θ ↦ graphTrialBallSlowSlice (ε⁻¹ • Ω) θ base
    let R := fullConeSimilarityRadius α L
    ∃ η > 0, 1 < R ∧ ContDiff ℝ n base ∧
      (∀ θ ∈ ({(L₁, 0), (0, L₂)} : Set Angles), Periodic base (θ, 0)) ∧
      (∀ θ y, y ∈ ball (0 : Space) R →
        (let u := gradient (fun x ↦ base (θ, x)) y
         ‖u‖ + η ≤ 1 - ⟪u, y⟫) ∧ 1 / 2 ≤ phaseGraphSlope 1 (baseAt θ) (0, y)) ∧
      (∀ θ y, y ∈ ball (0 : Space) R → y ≠ 0 →
        graphTrialAcoustic α δ (fun q : Point ↦ baseAt θ q.1) ((0, y), 0) = 0) := by
  intro base baseAt R
  have hid := graphTrialGluedBase_overlap_identity (α := α) (L := L) (ε := ε) hGb hglue hGc
  have hb : ContDiff ℝ n base := graphTrialGluedBase_contDiff hα hL hK hscale hid hu hv
  have h₂ : ContDiff ℝ 2 base := hb.of_le hn
  let r : Angles := ε⁻¹ • Ω
  have hmatch (θ : Angles) (z : ℝ × Space)
      (hz : (nullPlaneCoords (α * L) 1 ‖z.2‖).2 ∈ Ioo (K / 2) (2 * K)) :
      interiorSimilarityGraph
          (seedBallGraph α ε gb (fun w : ℝ × Space ↦ fb (w.1 • r + θ, w.2))) z =
        outerSimilarityGraph α L (fun q : ℝ × ℝ × Space ↦ Gc (q.1 • r + θ, q.2)) z :=
    ballGraph_eq_outerGraph_on_overlap (a := z.1) (y := z.2) hα hL hK hscale
      (hid (z.1 • r + θ)) hz
  have hint (θ : Angles) (t : ℝ) (_ : t > -1) (y : Space)
      (hy : ‖y‖ ≤ interiorSimilarityRadius α L K) :=
    gluedBase_interior_shift (gb := gb) (c := c) (α := α) (B := B) (t := t)
      (x := similarityToHyperboloid y)
      (v := fun z : ℝ × Space ↦ fb (z.1 • r + θ, z.2))
      (w := fun z : ℝ × Space ↦ fb (z.1 • r + (t • r + θ), z.2))
      (by funext z; simp only [Prod.fst_add, Prod.snd_add, add_zero, add_smul, add_assoc])
      (hinterior (t • r + θ) y hy)
  have hout (θ : Angles) (t : ℝ) (_ : t > -1) (κ : ℝ) (hκ : κ ∈ Icc (-(1 / 4 : ℝ)) K)
      (ang : UnitSphere) :=
    gluedBase_outer_shift (α := α) (L := L) (m := m) (M := M) (A := A) (t := t)
      (κ := κ) (ang := ang)
      (V := fun q : ℝ × ℝ × Space ↦ Gc (q.1 • r + θ, q.2))
      (W := fun q : ℝ × ℝ × Space ↦ Gc (q.1 • r + (t • r + θ), q.2))
      (by funext q; simp only [Prod.fst_add, Prod.snd_add, add_zero, add_smul, add_assoc])
      (houter (t • r + θ) κ hκ ang)
  have hslice (θ : Angles) := graphTrialGluedBase_slice α L K ε r θ gb fb Gc
  have hreg (θ : Angles) : ContDiff ℝ 2 (baseAt θ) :=
    h₂.comp (((contDiff_fst.smul contDiff_const).add contDiff_const).prodMk contDiff_snd)
  have hmargin (θ : Angles) := gluedGraph_full_cone_margin (a₀ := -1) hα hL hαL hK hscale
    hε.le hB hc hsmall hbudget hm houterSmall hM (hmatch θ) (hint θ) (hout θ)
  obtain ⟨hR, hη, _⟩ := hmargin 0
  refine ⟨_, hη, hR, hb, ?_, ?_, ?_⟩
  · rintro θ (rfl | rfl)
    · exact graphTrialGluedBase_periodic α L K ε gb hfb₁ hGc₁
    · exact graphTrialGluedBase_periodic α L K ε gb hfb₂ hGc₂
  · intro θ y hy
    obtain ⟨hgap, hs, _⟩ := (hmargin θ).2.2 (0, y) ⟨by norm_num, hy⟩
    have hfun : (fun x ↦ base (θ, x)) = fun u ↦ seedSimilarityGraph α L K
        (seedBallGraph α ε gb (fun w : ℝ × Space ↦ fb (w.1 • r + θ, w.2)))
        (fun q : ℝ × ℝ × Space ↦ Gc (q.1 • r + θ, q.2)) (0, u) := by
      funext x
      rw [← hslice θ]
      show graphTrialGluedBase α L K ε gb fb Gc (θ, x) = _
      simp only [graphTrialBallSlowSlice, zero_smul, zero_add]
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [hfun]
      exact hgap
    · change 1 / 2 ≤ phaseGraphSlope 1 (graphTrialBallSlowSlice r θ base) (0, y)
      rw [hslice θ]
      exact hs
  · intro θ y hy hy₀
    have hregθ := hreg θ
    change ContDiff ℝ 2 (graphTrialBallSlowSlice r θ base) at hregθ
    rw [hslice θ] at hregθ
    change graphTrialAcoustic α δ
      (fun q : Point ↦ graphTrialBallSlowSlice r θ base q.1) ((0, y), 0) = 0
    rw [hslice θ]
    exact gluedGraph_frozen_closedBall (a₀ := -1) (by norm_num) hα hL hαL hK hscale hε hB hc
      hsmall hbudget hm houterSmall hM (hmatch θ) (hint θ) (hout θ)
      (fun _ _ ↦ hregθ.contDiffAt) (hfix θ) (hcontinued θ) y hy hy₀

end NLW
