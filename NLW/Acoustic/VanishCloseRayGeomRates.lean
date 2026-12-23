module

public import NLW.Acoustic.VanishCloseRayGeomCurve
public import NLW.Acoustic.VanishCloseRayGeomPoint

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rates of the ray coefficients in a direction of the base

(7.18).

* `RayProfileBounds`: at one point `G` is `C²`, `κ` and the listed first and second derivatives of
  the profile are at most `P`, and `1 / P ≤ R ≤ P`.
* `RayProfileBounds.curve`: the three coefficients along a displacement of `(a, y)`.
* `rayGeom_radial_rate`: the derivative of the outer coordinate in terms of the rates of `a`, `κ`
  and of the angular position.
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

/-- One bound `P` for the profile jets used in (7.18), at the point `(0, κ, n)`. The derivatives on
the sphere are those of radius `J`. -/
structure RayProfileBounds (J P : ℝ) (G : Profile → ℝ) (κ : ℝ) (n : UnitSphere) : Prop where
  regular : ContDiffAt ℝ 2 G (0, κ, (n : Space))
  kappa : |κ| ≤ P
  radial_lower : 1 / P ≤ phaseGraphRadial G (0, κ, (n : Space))
  radial_upper : phaseGraphRadial G (0, κ, (n : Space)) ≤ P
  slow : |fderiv ℝ G (0, κ, (n : Space)) (1, 0, 0)| ≤ P
  angular : ‖phaseGraphAngularGradient J G 0 κ n‖ ≤ P
  slow_slow : |fderiv ℝ (fun q ↦ fderiv ℝ G q (1, 0, 0)) (0, κ, (n : Space)) (1, 0, 0)| ≤ P
  angular_slow : ‖phaseGraphAngularGradient J (fun q ↦ fderiv ℝ G q (1, 0, 0)) 0 κ n‖ ≤ P
  hess : ∀ Y e : Space, ⟪(n : Space), Y⟫_ℝ = 0 → ⟪(n : Space), e⟫_ℝ = 0 →
    |⟪rayGeomHess J G 0 κ n Y, e⟫_ℝ| ≤ P * ‖Y‖ * ‖e‖
  radial_slow : |fderiv ℝ (phaseGraphRadial G) (0, κ, (n : Space)) (1, 0, 0)| ≤ P
  radial_radial : |fderiv ℝ (phaseGraphRadial G) (0, κ, (n : Space)) (0, 1, 0)| ≤ P
  angular_radial : ‖phaseGraphAngularGradient J (phaseGraphRadial G) 0 κ n‖ ≤ P

namespace RayProfileBounds

variable {α L J P c : ℝ} {y u : Space} {G : Profile → ℝ}

private theorem abs_rate_le {P c κ' x₁ x₂ x₃ : ℝ} {V Y : Space}
    (h₁ : |x₁| ≤ P) (h₂ : |x₂| ≤ P) (hV : ‖V‖ ≤ P) (hx : x₃ = c * x₁ + κ' * x₂ + ⟪V, Y⟫_ℝ) :
    |x₃| ≤ P * (|c| + |κ'| + ‖Y‖) := by
  rw [hx]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul, abs_mul]
  have := (abs_real_inner_le_norm V Y).trans (mul_le_mul_of_nonneg_right hV (norm_nonneg Y))
  calc |c| * |x₁| + |κ'| * |x₂| + |⟪V, Y⟫_ℝ| ≤ |c| * P + |κ'| * P + P * ‖Y‖ := by gcongr
    _ = _ := by ring

/-- The coefficients of the profile along a displacement `(c, u)` of `(a, y)`. -/
theorem curve (h : RayProfileBounds (nullSphereRadius (α * L)) P G (rayGeomKappa α L y)
      (sphereNormalize y)) (hα : 0 < α) (hL : 0 < L) (hL₁ : L ≤ 1)
    (hJ : 1 ≤ nullSphereRadius (α * L)) (hP : 1 ≤ P) (hs : 100 * (α * P ^ 6) ≤ 1) (hy : y ≠ 0)
    (c : ℝ) (u : Space) :
    let κ := rayGeomKappa α L y
    let n := sphereNormalize y
    let κ' := rayGeomKappaRate α L y u
    let Y := rayGeomAngleRate (nullSphereRadius (α * L)) y u
    let p : Profile := (0, κ, (n : Space))
    let R' := c * fderiv ℝ (phaseGraphRadial G) p (1, 0, 0) +
      κ' * fderiv ℝ (phaseGraphRadial G) p (0, 1, 0) +
        ⟪phaseGraphAngularGradient (nullSphereRadius (α * L)) (phaseGraphRadial G) 0 κ n, Y⟫_ℝ
    let c₀ := outerGraphCoefficients α L G 0 κ n
    let c₁ := fun s : ℝ ↦ outerGraphCoefficients α L G (0 + s * c) (rayGeomKappa α L (y + s • u))
      (sphereNormalize (y + s • u))
    let σ := |c| + |κ'| + ‖Y‖
    0 < phaseGraphMetricNumerator α L G 0 κ n ∧ |c₀.1 - 1| ≤ 10 * α * P ^ 3 ∧
      |c₀.2.2 - 1 / (2 * phaseGraphRadial G p)| ≤ 40 * α * P ^ 4 ∧
      ‖c₀.2.1‖ ≤ 2 * P * ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G 0 κ n‖ ∧
      ∃ (b' C' : ℝ) (U' : Space), HasDerivAt (fun s ↦ (c₁ s).1) b' 0 ∧
        HasDerivAt (fun s ↦ (c₁ s).2.2) C' 0 ∧ HasDerivAt (fun s ↦ (c₁ s).2.1) U' 0 ∧
        |b'| ≤ 120 * α * P ^ 5 * σ ∧
        |C' + R' / (2 * phaseGraphRadial G p ^ 2)| ≤ 400 * α * P ^ 6 * σ ∧
        ‖U'‖ ≤ 20 * P ^ 4 * σ := by
  intro κ n κ' Y p R' c₀ c₁ σ
  set J := nullSphereRadius (α * L) with hJdef
  have hαL := mul_pos hα hL
  have hJ₀ : 0 < J := one_pos.trans_le hJ
  have hσ : 0 ≤ σ := by positivity
  obtain ⟨hg₁, hR₁⟩ := differentiableAt_profile_first h.regular
  have z₀ : (0 : ℝ) + 0 * c = 0 := by ring
  have z₁ : y + (0 : ℝ) • u = y := by rw [zero_smul, add_zero]
  have z₂ : rayGeomPoint α L (0 + 0 * c, y + (0 : ℝ) • u) = p := by rw [z₀, z₁]; rfl
  have dg := hasDerivAt_rayGeomPoint_scalar (α := α) (L := L) (a := 0) hαL.ne' hJ₀.ne' hy c u hg₁
  have dR := hasDerivAt_rayGeomPoint_scalar (α := α) (L := L) (a := 0) hαL.ne' hJ₀.ne' hy c u hR₁
  have dV := hasDerivAt_rayGeomPoint_angular (α := α) (L := L) (a := 0) hαL.ne' hJ₀.ne' hy c u
    h.regular
  have dκ : HasDerivAt (fun s : ℝ ↦ rayGeomKappa α L (y + s • u)) κ' 0 :=
    (hasDerivAt_rayGeomPoint (α := α) (L := L) hαL.ne' hJ₀.ne' hy 0 c u).snd.fst
  have hYn : ⟪(n : Space), Y⟫_ℝ = 0 := inner_rayGeomAngleRate hy
  have hS : P * σ ≤ 2 * P * σ := by
    have := mul_nonneg (zero_le_one.trans hP) hσ
    linarith only [this]
  have hP₀ : 0 < P := one_pos.trans_le hP
  have bV : ‖c • phaseGraphAngularGradient J (fun q ↦ fderiv ℝ G q (1, 0, 0)) 0 κ n +
      (κ' / 2) • phaseGraphAngularGradient J (phaseGraphRadial G) 0 κ n +
        rayGeomHess J G 0 κ n Y‖ ≤ 2 * P * σ := by
    have hH := norm_rayGeomHess_le hJ₀ hP₀.le h.regular h.hess hYn
    have hq : ‖phaseGraphAngularGradient J G 0 κ n‖ / J ≤ P :=
      (div_le_self (norm_nonneg _) hJ).trans h.angular
    have hH' : ‖rayGeomHess J G 0 κ n Y‖ ≤ 2 * P * ‖Y‖ := hH.trans (by
      gcongr
      linarith only [hq])
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) hH').trans ?_)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_two]
    have e₁ := mul_le_mul_of_nonneg_left h.angular_slow (abs_nonneg c)
    have e₂ := mul_le_mul_of_nonneg_left h.angular_radial (by positivity : 0 ≤ |κ'| / 2)
    have e₃ := mul_nonneg hP₀.le (abs_nonneg c)
    have e₄ := mul_nonneg hP₀.le (abs_nonneg κ')
    change _ ≤ 2 * P * (|c| + |κ'| + ‖Y‖)
    linarith only [e₁, e₂, e₃, e₄]
  have hbase : |κ'| ≤ 2 * P * σ := by
    have e₁ : |κ'| ≤ σ := by
      change |κ'| ≤ |c| + |κ'| + ‖Y‖
      linarith only [abs_nonneg c, norm_nonneg Y]
    have e₂ : σ ≤ P * σ := le_mul_of_one_le_left hσ hP
    linarith only [e₁, e₂, hS]
  have hsr : |fderiv ℝ (fun q ↦ fderiv ℝ G q (1, 0, 0)) p (0, 1, 0)| ≤ P := by
    rw [fderiv_slow_radial h.regular, abs_div, abs_two]
    have := h.radial_slow
    linarith only [this, hP₀]
  have key := ray_coefficients_curve (lam := α * L) (P := P) (S := 2 * P * σ) (t := 0) hα hαL
    (mul_le_of_le_one_right hα.le hL₁) hP hs
    (by rw [z₂]; exact h.slow) (by rw [z₂]; exact h.radial_lower)
    (by rw [z₂]; exact h.radial_upper) (by rw [z₁]; exact h.kappa)
    (by rw [z₀, z₁]; exact h.angular)
    ((abs_rate_le h.slow_slow hsr h.angular_slow rfl).trans hS)
    ((abs_rate_le h.radial_slow h.radial_radial h.angular_radial rfl).trans hS) hbase bV
    dg dR dκ dV
  dsimp only at key
  obtain ⟨k₁, k₂, k₃, k₄, b', C', U', d₁, d₂, d₃, k₅, k₆, k₇⟩ := key
  rw [z₀, z₁] at k₁ k₂ k₃ k₄ k₆
  refine ⟨k₁, k₂, k₃, k₄, b', C', U', d₁, d₂, d₃, ?_, ?_, ?_⟩
  · exact k₅.trans_eq (by ring)
  · exact k₆.trans_eq (by ring)
  · exact k₇.trans_eq (by ring)

end RayProfileBounds

private theorem hasDerivAt_line (y : Space) (c : ℝ) (u : Space) :
    HasDerivAt (fun s : ℝ ↦ ((0 : ℝ) + s * c, y + s • u)) (c, u) 0 := by
  have h₁ := ((hasDerivAt_id' (0 : ℝ)).mul_const c).const_add (0 : ℝ)
  have h₂ := ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add y
  rw [one_mul] at h₁
  rw [one_smul] at h₂
  exact h₁.prodMk h₂

private theorem line_zero (y : Space) (c : ℝ) (u : Space) :
    ((0 : ℝ) + 0 * c, y + (0 : ℝ) • u) = (0, y) := by
  simp only [zero_mul, zero_smul, add_zero]

/-- The displaced points converge. -/
theorem tendsto_along (y : Space) (c : ℝ) (u : Space) :
    Tendsto (fun s : ℝ ↦ ((0 : ℝ) + s * c, y + s • u)) (𝓝 0) (𝓝 (0, y)) := by
  have h : ContinuousAt (fun s : ℝ ↦ ((0 : ℝ) + s * c, y + s • u)) 0 :=
    HasDerivAt.continuousAt (hasDerivAt_line y c u)
  have h' := h.tendsto
  simp only [line_zero] at h'
  exact h'

/-- The derivative along a displacement. -/
theorem hasDerivAt_along {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : ST → X}
    {y : Space} (hF : DifferentiableAt ℝ F ((0 : ℝ), y)) (c : ℝ) (u : Space) :
    HasDerivAt (fun s : ℝ ↦ F (0 + s * c, y + s • u)) (fderiv ℝ F ((0 : ℝ), y) (c, u)) 0 := by
  have h : HasFDerivAt F (fderiv ℝ F ((0 : ℝ), y)) ((0 : ℝ) + 0 * c, y + (0 : ℝ) • u) := by
    rw [line_zero]
    exact hF.hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) h (hasDerivAt_line y c u)

theorem rayGeomOrbit_zero (Ω : Angles) (p : TorusPhase) (y : Space) :
    rayGeomOrbit Ω p (0, y) = (p, y) := by
  rw [rayGeomOrbit, graph_signed_torus_orbit_zero]

/-- The differential along an orbit is the differential on the base. -/
theorem fderiv_comp_rayGeomOrbit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Base → X} {Ω : Angles} {p : TorusPhase} {y : Space}
    (hF : DifferentiableAt ℝ F (rayGeomOrbit Ω p (0, y))) (c : ℝ) (u : Space) :
    fderiv ℝ (F ∘ rayGeomOrbit Ω p) ((0 : ℝ), y) (c, u) =
      fderiv ℝ F (p, y) (c • torusAngularVelocity Ω p, u) := by
  rw [(hF.hasFDerivAt.comp ((0 : ℝ), y) (hasFDerivAt_rayGeomOrbit Ω p (0, y))).fderiv]
  change fderiv ℝ F (rayGeomOrbit Ω p (0, y))
    (c • torusAngularVelocity Ω (graphSignedTorusOrbit Ω p 0), u) = _
  rw [rayGeomOrbit_zero, graph_signed_torus_orbit_zero]

/-- The rates of `κ` and of the outer coordinate: `ṙ = -2 α (G_a ȧ + (R / 2) κ̇ + ⟨∇G, ẏ⟩)`. -/
theorem rayGeom_radial_rate {Ω : Angles} {p : TorusPhase} {f : Base → ℝ} {α L J : ℝ}
    {G : Profile → ℝ} {y : Space} (hf : DifferentiableAt ℝ f (p, y)) (hαL : α * L ≠ 0)
    (hJ : J ≠ 0) (hy : y ≠ 0)
    (h : (fun z ↦ f (rayGeomOrbit Ω p z)) =ᶠ[𝓝 ((0 : ℝ), y)] outerSimilarityGraph α L G)
    (hG : DifferentiableAt ℝ G (rayGeomPoint α L (0, y))) (c : ℝ) (u : Space) :
    let q := rayGeomPoint α L (0, y)
    fderiv ℝ (pathOuterCoordinate f) (p, y) (c • torusAngularVelocity Ω p, u) =
      -2 * α * (c * fderiv ℝ G q (1, 0, 0) + rayGeomKappaRate α L y u / 2 * phaseGraphRadial G q +
        ⟪phaseGraphAngularGradient J G 0 (rayGeomKappa α L y) (sphereNormalize y),
          rayGeomAngleRate J y u⟫_ℝ) := by
  intro q
  have dG := hasDerivAt_rayGeomPoint_scalar (a := 0) hαL hJ hy c u hG
  have hO := rayGeomOrbit_zero Ω p y
  have hn : DifferentiableAt ℝ (fun z : Base ↦ ‖z.2‖) (p, y) :=
    (contDiffAt_snd.norm ℝ hy : ContDiffAt ℝ 1 (fun z : Base ↦ ‖z.2‖) (p, y)).differentiableAt
      one_ne_zero
  have hr : DifferentiableAt ℝ (pathOuterCoordinate f) (rayGeomOrbit Ω p (0, y)) := by
    rw [hO]
    exact (((hn.const_add 1).log (by positivity)).sub hf).const_mul 2
  have d₁ := hasDerivAt_along (F := pathOuterCoordinate f ∘ rayGeomOrbit Ω p)
    (hr.comp ((0 : ℝ), y) (hasFDerivAt_rayGeomOrbit Ω p (0, y)).differentiableAt) c u
  have hev : (fun s : ℝ ↦ pathOuterCoordinate f (rayGeomOrbit Ω p (0 + s * c, y + s • u)))
      =ᶠ[𝓝 0] fun s ↦ -2 * α * G (rayGeomPoint α L (0 + s * c, y + s • u)) := by
    filter_upwards [(tendsto_along y c u).eventually h] with s hs
    change 2 * (Real.log (1 + ‖y + s • u‖) - f (rayGeomOrbit Ω p (0 + s * c, y + s • u))) = _
    rw [hs]
    change 2 * (Real.log (1 + ‖y + s • u‖) - (α * G (rayGeomPoint α L (0 + s * c, y + s • u)) +
      Real.log (1 + ‖y + s • u‖))) = _
    ring
  have e := (d₁.congr_of_eventuallyEq hev.symm).unique (dG.const_mul (-2 * α))
  rw [fderiv_comp_rayGeomOrbit hr] at e
  refine Eq.trans ?_ (e.trans ?_)
  · rfl
  · change -2 * α * (_ + _ + _) = -2 * α * (_ + _ + _)
    rw [show rayGeomKappaRate α L y u / 2 * phaseGraphRadial G q =
      rayGeomKappaRate α L y u * fderiv ℝ G q (0, 1, 0) by rw [phaseGraphRadial]; ring]

end NLW
