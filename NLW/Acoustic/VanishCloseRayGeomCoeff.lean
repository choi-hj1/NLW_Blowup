module

public import NLW.Acoustic.VanishCloseRayGeomRates

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficients of the phase and their differentials

(7.18): the differentials of `b`, `C`, `U` on the torus times the ball are expressed by the rate of
the outer coordinate `r`, the slow rate and the angular rate, with constants given by powers of the
bound `P` of `RayProfileBounds`.

* `RayGeomChartAt`: the hypotheses at one point of the outer region.
* `RayGeomChartAt.values`, `RayGeomChartAt.rates`: values and differentials.
* `RayGeomChartAt.kappaRate_eq`: the rate of `κ`.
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

/-- At the point `(p, y)` the phase `f` is the outer graph of the profile `G`, whose jets at
`(0, κ, y / ‖y‖)` are bounded by `P`, and `α` is small against `P`. -/
structure RayGeomChartAt (Ω : Angles) (f : Base → ℝ) (α L P : ℝ) (G : Profile → ℝ)
    (p : TorusPhase) (y : Space) : Prop where
  smooth : ContDiff ℝ 3 f
  α_pos : 0 < α
  L_pos : 0 < L
  L_le : L ≤ 1
  α_lt : α < 1
  one_le_radius : 1 ≤ nullSphereRadius (α * L)
  one_le : 1 ≤ P
  small : 100 * (α * P ^ 6) ≤ 1
  ne_zero : y ≠ 0
  germ : (fun z ↦ f (rayGeomOrbit Ω p z)) =ᶠ[𝓝 ((0 : ℝ), y)] outerSimilarityGraph α L G
  bounds : RayProfileBounds (nullSphereRadius (α * L)) P G (rayGeomKappa α L y) (sphereNormalize y)

namespace RayGeomChartAt

variable {Ω : Angles} {f : Base → ℝ} {α L P : ℝ} {G : Profile → ℝ} {p : TorusPhase} {y : Space}
  (h : RayGeomChartAt Ω f α L P G p y)
include h

theorem lam_lt_one : α * L < 1 :=
  (mul_le_of_le_one_right h.α_pos.le h.L_le).trans_lt h.α_lt

private theorem numerator_pos : 0 < phaseGraphMetricNumerator α L G 0 (rayGeomKappa α L y)
    (sphereNormalize y) :=
  (h.bounds.curve h.α_pos h.L_pos h.L_le h.one_le_radius h.one_le h.small h.ne_zero 0 0).1

private theorem point_continuousAt : ContinuousAt (rayGeomPoint α L) ((0 : ℝ), y) := by
  have hαL := mul_pos h.α_pos h.L_pos
  have hn := (hasFDerivAt_sphereNormalize h.ne_zero).continuousAt
  have hκ : ContinuousAt (rayGeomKappa α L) y := by
    have h₁ : ContinuousAt (fun y : Space ↦ (1 - ‖y‖) / (α * L * (1 + ‖y‖))) y :=
      (continuous_const.sub continuous_norm).continuousAt.div
        (continuous_const.mul (continuous_const.add continuous_norm)).continuousAt (by positivity)
    exact h₁
  have h₂ : ContinuousAt (fun z : ST ↦ rayGeomKappa α L z.2) ((0 : ℝ), y) :=
    ContinuousAt.comp (g := rayGeomKappa α L) (f := (Prod.snd : ST → Space)) hκ continuousAt_snd
  have h₃ : ContinuousAt (fun z : ST ↦ (sphereNormalize z.2 : Space)) ((0 : ℝ), y) :=
    ContinuousAt.comp (g := fun y : Space ↦ (sphereNormalize y : Space))
      (f := (Prod.snd : ST → Space)) hn continuousAt_snd
  exact continuousAt_fst.prodMk (h₂.prodMk h₃)

/-- Near the point the coefficients of the phase are those of the profile. -/
theorem eventuallyEq :
    let c := fun z : ST ↦
      outerGraphCoefficients α L G z.1 (rayGeomKappa α L z.2) (sphereNormalize z.2)
    let J := nullSphereRadius (α * L)
    ((fun z ↦ rayGeomB Ω f (rayGeomOrbit Ω p z)) =ᶠ[𝓝 ((0 : ℝ), y)] fun z ↦ (c z).1) ∧
      ((fun z ↦ rayGeomU J Ω f (rayGeomOrbit Ω p z)) =ᶠ[𝓝 ((0 : ℝ), y)] fun z ↦ (c z).2.1) ∧
      ((fun z ↦ rayGeomC α J Ω f (rayGeomOrbit Ω p z)) =ᶠ[𝓝 ((0 : ℝ), y)]
        fun z ↦ (c z).2.2) := by
  have hαL := mul_pos h.α_pos h.L_pos
  set J := nullSphereRadius (α * L)
  have hc := h.point_continuousAt
  have hreg : ContDiffAt ℝ 2 G (rayGeomPoint α L ((0 : ℝ), y)) := h.bounds.regular
  have hG : ∀ᶠ z in 𝓝 ((0 : ℝ), y), DifferentiableAt ℝ G
      (z.1, rayGeomKappa α L z.2, (sphereNormalize z.2 : Space)) :=
    hc.eventually ((hreg.eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by norm_num))
  refine rayGeom_coefficients_eventuallyEq h.smooth h.α_pos h.L_pos h.lam_lt_one h.ne_zero h.germ
    hG ?_
  have hR : ContinuousAt (fun z ↦ phaseGraphRadial G (rayGeomPoint α L z)) ((0 : ℝ), y) :=
    ContinuousAt.comp (g := phaseGraphRadial G) (f := rayGeomPoint α L)
      (differentiableAt_profile_first hreg).2.continuousAt hc
  have hn : (sphereNormalize y : Space) ≠ 0 := ne_zero_of_mem_unit_sphere _
  have hV : ContinuousAt (fun z : ST ↦ phaseGraphAngularGradient J G z.1 (rayGeomKappa α L z.2)
      (sphereNormalize z.2)) ((0 : ℝ), y) := by
    have h₁ := (differentiableAt_phaseGraphAngular (J := J) (a := 0) (κ := rayGeomKappa α L y) hn
      (by rw [sphereNormalize_coe]; exact h.bounds.regular)).continuousAt
    have h₂ := ContinuousAt.comp (x := ((0 : ℝ), y)) (f := rayGeomPoint α L) h₁ hc
    refine h₂.congr (Eventually.of_forall fun z ↦ ?_)
    change phaseGraphAngularGradient J G _ _ (sphereNormalize (sphereNormalize _ : Space)) = _
    rw [sphereNormalize_coe]
    rfl
  have hκ : ContinuousAt (fun z : ST ↦ rayGeomKappa α L z.2) ((0 : ℝ), y) := hc.snd.fst
  have hβ : ContinuousAt (fun z : ST ↦ nullAngularCoefficient (α * L) (rayGeomKappa α L z.2))
      ((0 : ℝ), y) := by
    refine continuousAt_const.div ((continuousAt_const.sub (continuousAt_const.mul hκ)).pow 2) ?_
    change (1 - α * L * rayGeomKappa α L y) ^ 2 ≠ 0
    rw [one_sub_rayGeomKappa h.α_pos.ne' h.L_pos.ne']
    have := norm_pos_iff.mpr h.ne_zero
    positivity
  have hH : ContinuousAt (fun z : ST ↦ phaseGraphMetricNumerator α L G z.1 (rayGeomKappa α L z.2)
      (sphereNormalize z.2)) ((0 : ℝ), y) :=
    ((continuousAt_const.mul hR).sub ((continuousAt_const.mul hκ).mul (hR.pow 2))).sub
      ((continuousAt_const.mul hβ).mul (hV.norm.pow 2))
  exact hH.eventually_ne h.numerator_pos.ne'

/-- The coefficients of the phase are differentiable at the point. -/
theorem differentiableAt :
    DifferentiableAt ℝ (rayGeomB Ω f) (p, y) ∧
      DifferentiableAt ℝ (rayGeomU (nullSphereRadius (α * L)) Ω f) (p, y) ∧
      DifferentiableAt ℝ (rayGeomC α (nullSphereRadius (α * L)) Ω f) (p, y) := by
  have hN : pathJetRadicand (rayGeomJet f (p, y)) y ≠ 0 := by
    have h₁ := (rayGeom_jet_of_orbit (h.smooth.differentiable (by norm_num) _) h.germ).2
    rw [rayGeomOrbit_zero] at h₁
    have h₂ := physicalGraphRadicand_outerSimilarityGraph h.ne_zero h.α_pos h.L_pos h.lam_lt_one
      (h.bounds.regular.differentiableAt (by norm_num))
    rw [h₁]
    refine (h₂.trans_ne ?_)
    have h₃ := h.L_pos
    exact (div_pos h.numerator_pos (by positivity)).ne'
  obtain ⟨h₁, h₂, h₃⟩ := contDiffAt_rayGeom_coefficients α (nullSphereRadius (α * L)) Ω h.smooth
    (z := (p, y)) h.ne_zero hN
  exact ⟨h₁.differentiableAt (by norm_num), h₂.differentiableAt (by norm_num),
    h₃.differentiableAt (by norm_num)⟩

/-- (7.18), the values: `b = 1 + O(α)`, `C = 1 / (2 R) + O(α)`, `U = O(‖∇G‖)`. -/
theorem values :
    let J := nullSphereRadius (α * L)
    let κ := rayGeomKappa α L y
    |rayGeomB Ω f (p, y) - 1| ≤ 10 * α * P ^ 3 ∧
      |rayGeomC α J Ω f (p, y) -
        1 / (2 * phaseGraphRadial G (0, κ, (sphereNormalize y : Space)))| ≤ 40 * α * P ^ 4 ∧
      ‖rayGeomU J Ω f (p, y)‖ ≤
        2 * P * ‖phaseGraphAngularGradient J G 0 κ (sphereNormalize y)‖ := by
  obtain ⟨-, h₁, h₂, h₃, -⟩ := h.bounds.curve h.α_pos h.L_pos h.L_le h.one_le_radius h.one_le
    h.small h.ne_zero 0 0
  obtain ⟨e₁, e₂, e₃⟩ := h.eventuallyEq
  have e₁' := e₁.self_of_nhds
  have e₂' := e₂.self_of_nhds
  have e₃' := e₃.self_of_nhds
  simp only [rayGeomOrbit_zero] at e₁' e₂' e₃'
  intro J κ
  rw [e₁', e₂', e₃']
  exact ⟨h₁, h₂, h₃⟩

/-- (7.18), the differentials in the direction with slow rate `c` and spatial velocity `u`; here
`κ'`, `Y` are the rates of `κ` and of the angular position. -/
theorem rates (c : ℝ) (u : Space) :
    let J := nullSphereRadius (α * L)
    let κ := rayGeomKappa α L y
    let n := sphereNormalize y
    let κ' := rayGeomKappaRate α L y u
    let Y := rayGeomAngleRate J y u
    let q : Profile := (0, κ, (n : Space))
    let R' := c * fderiv ℝ (phaseGraphRadial G) q (1, 0, 0) +
      κ' * fderiv ℝ (phaseGraphRadial G) q (0, 1, 0) +
        ⟪phaseGraphAngularGradient J (phaseGraphRadial G) 0 κ n, Y⟫_ℝ
    let W : Base := (c • torusAngularVelocity Ω p, u)
    let σ := |c| + |κ'| + ‖Y‖
    |fderiv ℝ (rayGeomB Ω f) (p, y) W| ≤ 120 * α * P ^ 5 * σ ∧
      |fderiv ℝ (rayGeomC α J Ω f) (p, y) W + R' / (2 * phaseGraphRadial G q ^ 2)| ≤
        400 * α * P ^ 6 * σ ∧
      ‖fderiv ℝ (rayGeomU J Ω f) (p, y) W‖ ≤ 20 * P ^ 4 * σ := by
  intro J κ n κ' Y q R' W σ
  obtain ⟨-, -, -, -, b', C', U', d₁, d₂, d₃, h₁, h₂, h₃⟩ := h.bounds.curve h.α_pos h.L_pos h.L_le
    h.one_le_radius h.one_le h.small h.ne_zero c u
  obtain ⟨e₁, e₂, e₃⟩ := h.eventuallyEq
  obtain ⟨D₁, D₂, D₃⟩ := h.differentiableAt
  have ht := tendsto_along y c u
  have key {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : Base → X} {c' : ST → X}
      {x' : X} (hF : DifferentiableAt ℝ F (p, y))
      (he : (fun z ↦ F (rayGeomOrbit Ω p z)) =ᶠ[𝓝 ((0 : ℝ), y)] c')
      (hd : HasDerivAt (fun s : ℝ ↦ c' (0 + s * c, y + s • u)) x' 0) :
      fderiv ℝ F (p, y) W = x' := by
    have hF' : DifferentiableAt ℝ F (rayGeomOrbit Ω p (0, y)) := by rwa [rayGeomOrbit_zero]
    have d := hasDerivAt_along (F := F ∘ rayGeomOrbit Ω p)
      (hF'.comp ((0 : ℝ), y) (hasFDerivAt_rayGeomOrbit Ω p (0, y)).differentiableAt) c u
    rw [fderiv_comp_rayGeomOrbit hF'] at d
    exact (d.congr_of_eventuallyEq ((ht.eventually he).mono fun _ h ↦ h.symm)).unique hd
  rw [key D₁ e₁ d₁, key D₂ e₂ d₃, key D₃ e₃ d₂]
  exact ⟨h₁, h₂, h₃⟩

/-- The rate of `κ`: `κ̇ = -(ṙ / α + 2 G_a ȧ + 2 ⟨∇G, ẏ⟩) / R`. -/
theorem kappaRate_eq (c : ℝ) (u : Space) :
    let J := nullSphereRadius (α * L)
    let κ := rayGeomKappa α L y
    let q : Profile := (0, κ, (sphereNormalize y : Space))
    let r' := fderiv ℝ (pathOuterCoordinate f) (p, y) (c • torusAngularVelocity Ω p, u)
    rayGeomKappaRate α L y u = -(r' / α + 2 * (c * fderiv ℝ G q (1, 0, 0)) +
      2 * ⟪phaseGraphAngularGradient J G 0 κ (sphereNormalize y), rayGeomAngleRate J y u⟫_ℝ) /
        phaseGraphRadial G q := by
  intro J κ q r'
  have hJ := (one_pos.trans_le h.one_le_radius).ne'
  have hr := rayGeom_radial_rate (h.smooth.differentiable (by norm_num) _)
    (mul_pos h.α_pos h.L_pos).ne' hJ h.ne_zero h.germ
    (h.bounds.regular.differentiableAt (by norm_num)) c u
  have hP : 0 < P := one_pos.trans_le h.one_le
  have hR : phaseGraphRadial G q ≠ 0 :=
    ((div_pos one_pos hP).trans_le h.bounds.radial_lower).ne'
  have hα := h.α_pos.ne'
  have e : r' = -2 * α * (c * fderiv ℝ G q (1, 0, 0) +
      rayGeomKappaRate α L y u / 2 * phaseGraphRadial G q +
        ⟪phaseGraphAngularGradient J G 0 κ (sphereNormalize y), rayGeomAngleRate J y u⟫_ℝ) := hr
  rw [e, eq_div_iff hR]
  field_simp
  ring

/-- The size of the rate of `κ`. -/
theorem abs_kappaRate_le (c : ℝ) (u : Space) :
    let J := nullSphereRadius (α * L)
    let r' := fderiv ℝ (pathOuterCoordinate f) (p, y) (c • torusAngularVelocity Ω p, u)
    |rayGeomKappaRate α L y u| ≤ P * (|r'| / α + 2 * P * |c| +
      2 * ‖phaseGraphAngularGradient J G 0 (rayGeomKappa α L y) (sphereNormalize y)‖ *
        ‖rayGeomAngleRate J y u‖) := by
  intro J r'
  have hP : 0 < P := one_pos.trans_le h.one_le
  have hR₁ := h.bounds.radial_lower
  have hR : 0 < phaseGraphRadial G (0, rayGeomKappa α L y, (sphereNormalize y : Space)) :=
    (div_pos one_pos hP).trans_le hR₁
  have hRi : (phaseGraphRadial G (0, rayGeomKappa α L y, (sphereNormalize y : Space)))⁻¹ ≤ P := by
    rw [one_div] at hR₁
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hP) hR₁
  have hV := abs_real_inner_le_norm (phaseGraphAngularGradient J G 0 (rayGeomKappa α L y)
    (sphereNormalize y)) (rayGeomAngleRate J y u)
  rw [h.kappaRate_eq c u, div_eq_mul_inv, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hR), mul_comm]
  gcongr
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_div, abs_of_pos h.α_pos, abs_mul, abs_mul, abs_mul, abs_two]
  have h₁ := mul_le_mul_of_nonneg_left h.bounds.slow (abs_nonneg c)
  linarith only [h₁, hV]

end RayGeomChartAt

end NLW
