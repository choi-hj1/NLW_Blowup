module

public import NLW.Acoustic.VanishCloseRayGeomFrozen
public import NLW.Scalar.OuterGraphRayEquations

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The ray coefficients of an outer profile

(7.10). Where the phase is the outer graph of a profile `G`, the coefficients `b`, `U`, `C` of the
jets of the phase are the coefficients `outerGraphCoefficients` of the profile at `(a, κ, y)`, in a
neighborhood of each point. The round sphere has the radius `nullSphereRadius (α L)`.

* `rayGeom_coefficients_of_graph`: the algebra at one point.
* `rayGeom_coefficients_eventuallyEq`: the identity along the orbits of the torus rotation.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Base" => TorusPhase × Space
local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space

/-- The null coordinate `κ` as a function of the similarity variable. -/
@[expose] def rayGeomKappa (α L : ℝ) (y : Space) : ℝ := (nullPlaneCoords (α * L) 1 ‖y‖).2

theorem rayGeomKappa_eq (α L : ℝ) (y : Space) :
    rayGeomKappa α L y = (1 - ‖y‖) / (α * L * (1 + ‖y‖)) := rfl

theorem one_sub_rayGeomKappa {α L : ℝ} (hα : α ≠ 0) (hL : L ≠ 0) (y : Space) :
    1 - α * L * rayGeomKappa α L y = 2 * ‖y‖ / (1 + ‖y‖) := by
  have hs : (1 + ‖y‖ : ℝ) ≠ 0 := by positivity
  rw [rayGeomKappa_eq]
  field_simp
  ring

/-- (7.10) at one point: the coefficients of the jet of an outer graph. -/
theorem rayGeom_coefficients_of_graph {α L a : ℝ} {y : Space} {G : Profile → ℝ} (hy : y ≠ 0)
    (hα : 0 < α) (hL : 0 < L) (hlam : α * L < 1)
    (hG : DifferentiableAt ℝ G (a, rayGeomKappa α L y, (sphereNormalize y : Space)))
    (hH : phaseGraphMetricNumerator α L G a (rayGeomKappa α L y) (sphereNormalize y) ≠ 0) :
    let ψ := outerSimilarityGraph α L G
    let g := gradient (fun u ↦ ψ (a, u)) y
    let w := phaseGraphSlope 1 ψ (a, y)
    let c := outerGraphCoefficients α L G a (rayGeomKappa α L y) (sphereNormalize y)
    let J := nullSphereRadius (α * L)
    rayGeomClock w g y = c.1 ∧ rayGeomDrift J w g y = c.2.1 ∧ rayGeomSpeed α J w g y = c.2.2 := by
  intro ψ g w c J
  have hαL := mul_pos hα hL
  have hρ : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hρ' := hρ.ne'
  have hs : (1 + ‖y‖ : ℝ) ≠ 0 := by positivity
  have hα' := hα.ne'
  have hL' := hL.ne'
  have hJ : 0 < J := div_pos (sub_pos.mpr hlam) (mul_pos two_pos (Real.sqrt_pos.2 hαL))
  set κ := rayGeomKappa α L y with hκ
  set H := phaseGraphMetricNumerator α L G a κ (sphereNormalize y) with hHdef
  set R := phaseGraphRadial G (a, κ, (sphereNormalize y : Space)) with hRdef
  set V := phaseGraphAngularGradient J G a κ (sphereNormalize y) with hVdef
  have hw : w = phaseGraphSlope α G (a, κ, (sphereNormalize y : Space)) :=
    phaseGraphSlope_one_outerSimilarityGraph hy hαL.ne' hG
  have hN : pathJetRadicand g y = H / (L * (1 + ‖y‖) ^ 2) :=
    physicalGraphRadicand_outerSimilarityGraph hy hα hL hlam hG
  have h1 : 1 - ⟪g, y⟫_ℝ = 1 / (1 + ‖y‖) + ‖y‖ * R / (L * (1 + ‖y‖) ^ 2) :=
    one_sub_inner_gradient_outerSimilarityGraph hy hα' hL' hG
  have hgy : ⟪g, y⟫_ℝ / ‖y‖ = (1 + ‖y‖)⁻¹ - R / (L * (1 + ‖y‖) ^ 2) := by
    have e : ⟪g, y⟫_ℝ = 1 - (1 / (1 + ‖y‖) + ‖y‖ * R / (L * (1 + ‖y‖) ^ 2)) := by
      linarith only [h1]
    rw [e]
    field_simp
    ring
  have hg : g = ((1 + ‖y‖)⁻¹ - R / (L * (1 + ‖y‖) ^ 2)) • (sphereNormalize y : Space) +
      (α * (J / ‖y‖)) • V := gradient_outerSimilarityGraph hy hα' hL' hJ.ne' hG
  have hn : (sphereNormalize y : Space) = ‖y‖⁻¹ • y := coe_sphereNormalize_of_ne_zero hy
  have hT : rayGeomTangent y g = (α * (J / ‖y‖)) • V := by
    have e : rayGeomTangent y g = g - (⟪g, y⟫_ℝ / ‖y‖) • (sphereNormalize y : Space) := by
      rw [rayGeomTangent, hn, smul_smul, real_inner_comm g y]
      congr 2
      field_simp
    rw [e, hgy]
    conv_lhs => rw [hg]
    rw [add_sub_cancel_left]
  have hbJ : α * J ^ 2 * (L * (1 + ‖y‖) ^ 2) / ‖y‖ ^ 2 = nullAngularCoefficient (α * L) κ := by
    have hq := Real.sq_sqrt hαL.le
    have hq' := (Real.sqrt_pos.2 hαL).ne'
    change α * ((1 - α * L) / (2 * √(α * L))) ^ 2 * (L * (1 + ‖y‖) ^ 2) / ‖y‖ ^ 2 =
      (1 - α * L) ^ 2 / (1 - α * L * κ) ^ 2
    rw [hκ, one_sub_rayGeomKappa hα' hL', div_pow, mul_pow, hq]
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · change 2 - 2 * w * (1 - (1 + ‖y‖) * (⟪g, y⟫_ℝ / ‖y‖)) / ((1 + ‖y‖) * pathJetRadicand g y) =
      2 - 2 * phaseGraphSlope α G (a, κ, (sphereNormalize y : Space)) * R / H
    rw [hN, hgy, ← hw]
    field_simp
    ring
  · change (J * w / (‖y‖ * pathJetRadicand g y)) • rayGeomTangent y g =
      (phaseGraphSlope α G (a, κ, (sphereNormalize y : Space)) *
        nullAngularCoefficient (α * L) κ / H) • V
    rw [hN, hT, smul_smul, ← hw, ← hbJ]
    congr 1
    field_simp
  · change α * J ^ 2 * w ^ 2 / (‖y‖ ^ 2 * pathJetRadicand g y) =
      nullAngularCoefficient (α * L) κ *
        phaseGraphSlope α G (a, κ, (sphereNormalize y : Space)) ^ 2 / H
    rw [hN, ← hw, ← hbJ]
    field_simp

/-- The orbit of a point under the torus rotation, with the position free. -/
@[expose] def rayGeomOrbit (Ω : Angles) (p : TorusPhase) (z : ST) : Base :=
  (graphSignedTorusOrbit Ω p z.1, z.2)

theorem hasFDerivAt_rayGeomOrbit (Ω : Angles) (p : TorusPhase) (z : ST) :
    HasFDerivAt (rayGeomOrbit Ω p)
      (((ContinuousLinearMap.toSpanSingleton ℝ
        (torusAngularVelocity Ω (graphSignedTorusOrbit Ω p z.1))).comp
          (ContinuousLinearMap.fst ℝ ℝ Space)).prod (ContinuousLinearMap.snd ℝ ℝ Space)) z :=
  ((hasDerivAt_graph_signed_torus_orbit Ω p z.1).hasFDerivAt.comp z hasFDerivAt_fst).prodMk
    hasFDerivAt_snd

/-- The jet of a phase at a point of an orbit from the phase along the orbit. -/
theorem rayGeom_jet_of_orbit {Ω : Angles} {p : TorusPhase} {f : Base → ℝ} {ψ : ST → ℝ} {z : ST}
    (hf : DifferentiableAt ℝ f (rayGeomOrbit Ω p z))
    (h : (fun z ↦ f (rayGeomOrbit Ω p z)) =ᶠ[𝓝 z] ψ) :
    rayGeomSlope Ω f (rayGeomOrbit Ω p z) = phaseGraphSlope 1 ψ z ∧
      rayGeomJet f (rayGeomOrbit Ω p z) = gradient (fun u ↦ ψ (z.1, u)) z.2 := by
  have hc := (hf.hasFDerivAt.comp z (hasFDerivAt_rayGeomOrbit Ω p z)).congr_of_eventuallyEq h.symm
  have hd (v : ST) : fderiv ℝ ψ z v = fderiv ℝ f (rayGeomOrbit Ω p z)
      (v.1 • torusAngularVelocity Ω (graphSignedTorusOrbit Ω p z.1), v.2) := by
    rw [hc.fderiv]
    rfl
  constructor
  · rw [phaseGraphSlope, hd, one_mul, one_smul]
    rfl
  · refine ext_inner_right ℝ fun u ↦ ?_
    have hs : HasFDerivAt (fun u ↦ ψ (z.1, u))
        ((fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ ℝ Space)) z.2 :=
      hc.differentiableAt.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)
    rw [inner_rayGeomJet, inner_gradient_left, hs.fderiv]
    change _ = fderiv ℝ ψ z (0, u)
    rw [hd, zero_smul]

/-- (7.10) near a point of the outer region: along an orbit the coefficients of the phase are those
of the profile. -/
theorem rayGeom_coefficients_eventuallyEq {Ω : Angles} {p : TorusPhase} {f : Base → ℝ}
    {α L : ℝ} {G : Profile → ℝ} {z : ST} (hf : ContDiff ℝ 3 f) (hα : 0 < α) (hL : 0 < L)
    (hlam : α * L < 1) (hz : z.2 ≠ 0)
    (h : (fun z ↦ f (rayGeomOrbit Ω p z)) =ᶠ[𝓝 z] outerSimilarityGraph α L G)
    (hG : ∀ᶠ z in 𝓝 z, DifferentiableAt ℝ G
      (z.1, rayGeomKappa α L z.2, (sphereNormalize z.2 : Space)))
    (hH : ∀ᶠ z in 𝓝 z, phaseGraphMetricNumerator α L G z.1 (rayGeomKappa α L z.2)
      (sphereNormalize z.2) ≠ 0) :
    let c := fun z : ST ↦
      outerGraphCoefficients α L G z.1 (rayGeomKappa α L z.2) (sphereNormalize z.2)
    let J := nullSphereRadius (α * L)
    ((fun z ↦ rayGeomB Ω f (rayGeomOrbit Ω p z)) =ᶠ[𝓝 z] fun z ↦ (c z).1) ∧
      ((fun z ↦ rayGeomU J Ω f (rayGeomOrbit Ω p z)) =ᶠ[𝓝 z] fun z ↦ (c z).2.1) ∧
      ((fun z ↦ rayGeomC α J Ω f (rayGeomOrbit Ω p z)) =ᶠ[𝓝 z] fun z ↦ (c z).2.2) := by
  intro c J
  have hne : ∀ᶠ z' : ST in 𝓝 z, z'.2 ≠ 0 :=
    continuous_snd.continuousAt.eventually_ne hz
  have key : ∀ᶠ z' : ST in 𝓝 z, rayGeomB Ω f (rayGeomOrbit Ω p z') = (c z').1 ∧
      rayGeomU J Ω f (rayGeomOrbit Ω p z') = (c z').2.1 ∧
        rayGeomC α J Ω f (rayGeomOrbit Ω p z') = (c z').2.2 := by
    filter_upwards [hne, h.eventuallyEq_nhds, hG, hH] with z' h₀ h₁ h₂ h₃
    obtain ⟨hw, hg⟩ := rayGeom_jet_of_orbit (hf.differentiable (by norm_num) _) h₁
    have hc := rayGeom_coefficients_of_graph h₀ hα hL hlam h₂ h₃
    dsimp only at hc
    rw [rayGeomB, rayGeomU, rayGeomC, hw, hg]
    exact hc
  exact ⟨key.mono fun _ h ↦ h.1, key.mono fun _ h ↦ h.2.1, key.mono fun _ h ↦ h.2.2⟩

end NLW
