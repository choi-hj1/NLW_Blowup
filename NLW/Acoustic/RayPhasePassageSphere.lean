module

public import NLW.Acoustic.RayPhasePassageJet

import NLW.Acoustic.OuterPhaseJet
import NLW.Acoustic.OuterPhysicalPhaseBounds
import Mathlib.Tactic.Linarith

/-! # The quantities of the phase bounds and the values on the unit sphere

Theorem 2 (Section 6.4). A profile of the angles, of `κ` and of the position is used at unit
directions. Let two profiles be twice continuously differentiable at a point with a unit direction,
and let them agree near this point at all points with unit directions. Then the quantities of (2.7),
(2.8) and (2.9) of the two profiles are the same at this point.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space

/-- Two functions which are differentiable at a point with unit direction, and which agree near this
point at unit directions, have the same derivative there in the directions tangent to the sphere. -/
theorem rayPhasePassage_fderiv_eq {F G : Profile → ℝ} {p : Profile} (hp : ‖p.2.2‖ = 1)
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p)
    (h : ∀ᶠ q : Profile in 𝓝 p, ‖q.2.2‖ = 1 → F q = G q) {v : Profile} (hv : ⟪p.2.2, v.2.2⟫_ℝ = 0) :
    fderiv ℝ F p v = fderiv ℝ G p v := by
  have hp0 : p.2.2 ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; exact one_ne_zero)
  -- The curve `p + t v` moved to the unit sphere.
  let ν : ℝ → ℝ := fun t ↦ ‖p.2.2 + t • v.2.2‖⁻¹
  let c : ℝ → Profile := fun t ↦ (p.1 + t • v.1, p.2.1 + t • v.2.1, ν t • (p.2.2 + t • v.2.2))
  have hline (x w : Space) : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add x).congr_deriv (one_smul ℝ w)
  have hlineR (x w : ℝ) : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add x).congr_deriv (one_smul ℝ w)
  have hsq : HasDerivAt (fun t : ℝ ↦ ‖p.2.2 + t • v.2.2‖ ^ 2) 0 0 := by
    have := (hline p.2.2 v.2.2).norm_sq
    simpa only [zero_smul, add_zero, hv, mul_zero] using this
  have h0 : ‖p.2.2 + (0 : ℝ) • v.2.2‖ = 1 := by rw [zero_smul, add_zero, hp]
  have hν : HasDerivAt ν 0 0 := by
    have h₁ := (hsq.sqrt (by rw [h0]; norm_num)).inv (by rw [h0]; norm_num)
    have h₂ : ν = fun t : ℝ ↦ (√(‖p.2.2 + t • v.2.2‖ ^ 2))⁻¹ := by
      funext t
      rw [Real.sqrt_sq (norm_nonneg _)]
    rw [h₂]
    exact h₁.congr_deriv (by simp)
  have hν0 : ν 0 = 1 := by
    change ‖p.2.2 + (0 : ℝ) • v.2.2‖⁻¹ = 1
    rw [h0, inv_one]
  have hc : HasDerivAt c v 0 := by
    have h₁ := hν.smul (hline p.2.2 v.2.2)
    rw [hν0, one_smul, zero_smul, add_zero] at h₁
    exact (hlineR p.1 v.1).prodMk ((hlineR p.2.1 v.2.1).prodMk h₁)
  have hc0 : c 0 = p := by
    change (p.1 + (0 : ℝ) • v.1, p.2.1 + (0 : ℝ) • v.2.1, ν 0 • (p.2.2 + (0 : ℝ) • v.2.2)) = p
    rw [hν0, zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero, one_smul]
  have hunit : ∀ᶠ t : ℝ in 𝓝 0, ‖(c t).2.2‖ = 1 := by
    have h₁ : ContinuousAt (fun t : ℝ ↦ p.2.2 + t • v.2.2) 0 := (hline p.2.2 v.2.2).continuousAt
    have h₂ : (fun t : ℝ ↦ p.2.2 + t • v.2.2) 0 ≠ 0 := by simpa using hp0
    filter_upwards [h₁.eventually_ne h₂] with t ht
    change ‖‖p.2.2 + t • v.2.2‖⁻¹ • (p.2.2 + t • v.2.2)‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht)]
  have hto : Tendsto c (𝓝 0) (𝓝 p) := by
    have := hc.continuousAt.tendsto
    rwa [hc0] at this
  have he : (fun t ↦ F (c t)) =ᶠ[𝓝 0] fun t ↦ G (c t) := by
    filter_upwards [hto.eventually h, hunit] with t ht hu
    exact ht hu
  have d₁ : HasDerivAt (fun t ↦ F (c t)) (fderiv ℝ F p v) 0 := by
    have hF' : HasFDerivAt F (fderiv ℝ F p) (c 0) := hc0.symm ▸ hF.hasFDerivAt
    exact hF'.comp_hasDerivAt 0 hc
  have d₂ : HasDerivAt (fun t ↦ G (c t)) (fderiv ℝ G p v) 0 := by
    have hG' : HasFDerivAt G (fderiv ℝ G p) (c 0) := hc0.symm ▸ hG.hasFDerivAt
    exact hG'.comp_hasDerivAt 0 hc
  exact d₁.unique (d₂.congr_of_eventuallyEq he)

/-- The derivative in the position of a function with fixed time angle and `κ`. -/
private theorem fderiv_position {F : Profile → ℝ} {a κ : ℝ} {y : Space}
    (hF : DifferentiableAt ℝ F (a, κ, y)) (v : Space) :
    fderiv ℝ (fun y : Space ↦ F (a, κ, y)) y v = fderiv ℝ F (a, κ, y) (0, 0, v) := by
  have hi : HasFDerivAt (fun y : Space ↦ ((a, κ, y) : Profile))
      ((0 : Space →L[ℝ] ℝ).prod ((0 : Space →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space))) y :=
    (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  exact DFunLike.congr_fun (HasFDerivAt.comp y hF.hasFDerivAt hi).fderiv v

/-- The pairing of the angular gradient with a vector, by the derivative of the profile. -/
theorem rayPhasePassage_inner_angularGradient {F : Profile → ℝ} {J a κ : ℝ} {n : UnitSphere}
    (hF : DifferentiableAt ℝ F (a, κ, (n : Space))) (v : Space) :
    ⟪phaseGraphAngularGradient J F a κ n, v⟫_ℝ =
      J⁻¹ * fderiv ℝ F (a, κ, (n : Space)) (0, 0, v - ⟪(n : Space), v⟫_ℝ • (n : Space)) := by
  rw [phaseGraphAngularGradient, sphericalGradientAtRadius, real_inner_smul_left,
    inner_sphericalGradientAt, fderiv_position hF]

/-- The tangential part of a vector is tangent to the unit sphere. -/
private theorem inner_tangential (n : UnitSphere) (v : Space) :
    ⟪(n : Space), v - ⟪(n : Space), v⟫_ℝ • (n : Space)⟫_ℝ = 0 := by
  have hn : ‖(n : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
  ring

/-- Two functions as in `rayPhasePassage_fderiv_eq` have the same angular gradient at the point. -/
theorem rayPhasePassage_angularGradient_eq {F G : Profile → ℝ} {J a κ : ℝ} {n : UnitSphere}
    (hF : DifferentiableAt ℝ F (a, κ, (n : Space))) (hG : DifferentiableAt ℝ G (a, κ, (n : Space)))
    (h : ∀ᶠ q : Profile in 𝓝 (a, κ, (n : Space)), ‖q.2.2‖ = 1 → F q = G q) :
    phaseGraphAngularGradient J F a κ n = phaseGraphAngularGradient J G a κ n := by
  have hn : ‖(n : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  refine ext_inner_right ℝ fun v ↦ ?_
  have ht := inner_tangential n v
  set w : Space := v - ⟪(n : Space), v⟫_ℝ • (n : Space) with hw
  have he : fderiv ℝ F (a, κ, (n : Space)) (0, 0, w) = fderiv ℝ G (a, κ, (n : Space)) (0, 0, w) :=
    rayPhasePassage_fderiv_eq (p := (a, κ, (n : Space))) (v := (0, 0, w)) hn hF hG h ht
  rw [rayPhasePassage_inner_angularGradient hF, rayPhasePassage_inner_angularGradient hG, ← hw, he]

variable {F G : Profile → ℝ} {J κ : ℝ} {n : UnitSphere}

/-- Near a point where two profiles are `C²` and agree at unit directions, they are differentiable
and agree near every point at unit directions. -/
private theorem eventually_agree {p : Profile} (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p)
    (h : ∀ᶠ q : Profile in 𝓝 p, ‖q.2.2‖ = 1 → F q = G q) :
    ∀ᶠ q : Profile in 𝓝 p, DifferentiableAt ℝ F q ∧ DifferentiableAt ℝ G q ∧
      ∀ᶠ z : Profile in 𝓝 q, ‖z.2.2‖ = 1 → F z = G z := by
  filter_upwards [hF.eventually (by simp), hG.eventually (by simp), h.eventually_nhds]
    with q q₁ q₂ q₃
  exact ⟨q₁.differentiableAt (by simp), q₂.differentiableAt (by simp), q₃⟩

/-- A derivative in the direction of the time angles or of `κ` of two profiles which are `C²` at a
point and agree near it at unit directions. -/
private theorem eventually_partial {p : Profile} (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p)
    (h : ∀ᶠ q : Profile in 𝓝 p, ‖q.2.2‖ = 1 → F q = G q) (s k : ℝ) :
    ∀ᶠ q : Profile in 𝓝 p, ‖q.2.2‖ = 1 → fderiv ℝ F q (s, k, 0) = fderiv ℝ G q (s, k, 0) := by
  filter_upwards [eventually_agree hF hG h] with q hq hn
  exact rayPhasePassage_fderiv_eq hn hq.1 hq.2.1 hq.2.2 (inner_zero_right _)

/-- **The quantities of the phase bounds depend on the values at unit directions.** Let `F` and `G`
be twice continuously differentiable at the point `(0, κ, n)`, and let `F = G` near this point at
unit directions. Then the radial coefficients, their derivatives in the time angle and in `κ` and
their angular gradients, the angular gradients of the profiles, the derivatives in the time angle
with their derivatives of first order, and the angular Hessians of `F` and `G` are the same at this
point. -/
theorem rayPhasePassage_quantities_eq (hF : ContDiffAt ℝ 2 F (0, κ, (n : Space)))
    (hG : ContDiffAt ℝ 2 G (0, κ, (n : Space)))
    (h : ∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), ‖q.2.2‖ = 1 → F q = G q) :
    let q : Profile := (0, κ, (n : Space))
    let Fa := fun q ↦ fderiv ℝ F q (1, 0, 0)
    let Ga := fun q ↦ fderiv ℝ G q (1, 0, 0)
    (phaseGraphRadial F q = phaseGraphRadial G q ∧
      fderiv ℝ (phaseGraphRadial F) q (0, 1, 0) = fderiv ℝ (phaseGraphRadial G) q (0, 1, 0) ∧
      fderiv ℝ (phaseGraphRadial F) q (1, 0, 0) = fderiv ℝ (phaseGraphRadial G) q (1, 0, 0) ∧
      phaseGraphAngularGradient J (phaseGraphRadial F) 0 κ n =
        phaseGraphAngularGradient J (phaseGraphRadial G) 0 κ n) ∧
    Fa q = Ga q ∧ phaseGraphAngularGradient J F 0 κ n = phaseGraphAngularGradient J G 0 κ n ∧
    fderiv ℝ Fa q (1, 0, 0) = fderiv ℝ Ga q (1, 0, 0) ∧
    phaseGraphAngularGradient J Fa 0 κ n = phaseGraphAngularGradient J Ga 0 κ n ∧
    rayGeomHess J F 0 κ n = rayGeomHess J G 0 κ n := by
  intro q Fa Ga
  have hn : ‖(n : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hq : ‖q.2.2‖ = 1 := hn
  obtain ⟨dF₁, dF₂⟩ := differentiableAt_profile_first hF
  obtain ⟨dG₁, dG₂⟩ := differentiableAt_profile_first hG
  have hR : ∀ᶠ z : Profile in 𝓝 q, ‖z.2.2‖ = 1 → phaseGraphRadial F z = phaseGraphRadial G z :=
    (eventually_partial hF hG h 0 1).mono fun z hz h₁ ↦ congrArg (2 * ·) (hz h₁)
  have hA : ∀ᶠ z : Profile in 𝓝 q, ‖z.2.2‖ = 1 → Fa z = Ga z := eventually_partial hF hG h 1 0
  refine ⟨⟨hR.self_of_nhds hq, rayPhasePassage_fderiv_eq hq dF₂ dG₂ hR (inner_zero_right _),
    rayPhasePassage_fderiv_eq hq dF₂ dG₂ hR (inner_zero_right _),
    rayPhasePassage_angularGradient_eq dF₂ dG₂ hR⟩, hA.self_of_nhds hq,
    rayPhasePassage_angularGradient_eq (hF.differentiableAt (by simp))
      (hG.differentiableAt (by simp)) h,
    rayPhasePassage_fderiv_eq hq dF₁ dG₁ hA (inner_zero_right _),
    rayPhasePassage_angularGradient_eq dF₁ dG₁ hA, ?_⟩
  have hn0 : (n : Space) ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have hc : ContinuousAt (fun y : Space ↦ ((0, κ, (sphereNormalize y : Space)) : Profile)) n :=
    continuousAt_const.prodMk (continuousAt_const.prodMk
      (contDiffAt_sphereNormalize hn0).continuousAt)
  have ht : Tendsto (fun y : Space ↦ ((0, κ, (sphereNormalize y : Space)) : Profile))
      (𝓝 (n : Space)) (𝓝 q) := by
    have := hc.tendsto
    rwa [sphereNormalize_coe] at this
  have he : (fun y ↦ phaseGraphAngularGradient J F 0 κ (sphereNormalize y)) =ᶠ[𝓝 (n : Space)]
      fun y ↦ phaseGraphAngularGradient J G 0 κ (sphereNormalize y) := by
    filter_upwards [ht.eventually (eventually_agree hF hG h)] with y hy
    exact rayPhasePassage_angularGradient_eq hy.1 hy.2.1 hy.2.2
  rw [rayGeomHess, rayGeomHess, he.fderiv_eq]

end NLW
