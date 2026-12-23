module

public import NLW.Acoustic.VanishCloseRayGeomPrimitive
public import NLW.Acoustic.VanishCloseRayGeomFrozen
import all NLW.Acoustic.GraphJoinBandGeometry

import NLW.Acoustic.VanishCloseRayGeomRates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The function `Z_*` along the rays

Section 7.7: along a displacement of the base with rate `c` of the time angle, `Z_*' = c ∂_τ Z_* +
∂_κ Z_* κ' + ∇_y Z_* · y'`, and the last two terms are bounded by `C₁ (|κ'| + |y'|)` by (2.11). The
time angles over a point of the torus are the same for the phase and for `Z_*`.

* `exists_torus_angle`: the angles over a point of the torus.
* `rayGeomPrimitive_displacement`: the derivative of `Z_*`.
* `rayGeomPrimitive_core`: `Z_*` is zero in the core.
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
local notation "Seed" => Angles × ℝ × Space

/-- The angles over a point of the torus. Along the signed orbit of the point, every function of the
torus which is given in the angles by `b` is the restriction of `b` to the orbit of the angles. -/
theorem exists_torus_angle {ν : Angles} (hν₁ : ν.1 ≠ 0) (hν₂ : ν.2 ≠ 0) {p : TorusPhase}
    (hp : p ∈ torusPhaseSet) : ∃ θ : Angles, ∀ (rate : Angles) (F : Base → ℝ)
      (b : Angles × Space → ℝ),
      (∀ (θ : Angles) (x : Space), F (((Real.sin (ν.1 * θ.1), Real.cos (ν.1 * θ.1)),
        (Real.sin (ν.2 * θ.2), Real.cos (ν.2 * θ.2))), x) = b (θ, x)) →
      ∀ z : ST, F (graphSignedTorusOrbit (ν.1 * rate.1, ν.2 * rate.2) p z.1, z.2) =
        b (z.1 • rate + θ, z.2) := by
  obtain ⟨a, ha⟩ := exists_sin_cos_of_unit_pair hp.1
  obtain ⟨b, hb⟩ := exists_sin_cos_of_unit_pair hp.2
  refine ⟨(a / ν.1, b / ν.2), fun rate F b₀ hLift z ↦ ?_⟩
  rw [← hLift]
  have hrot (v n t : ℝ) (hn : n ≠ 0) (x : ℝ) :
      signedGraphCircleRotate (Real.sin x, Real.cos x) ((n * v) * t) =
        (Real.sin (n * (t * v + x / n)), Real.cos (n * (t * v + x / n))) := by
    rw [show n * (t * v + x / n) = x + (n * v) * t by
      rw [mul_add, mul_div_cancel₀ _ hn]; ring]
    simp only [signedGraphCircleRotate, Real.sin_add, Real.cos_add]
  simp only [graphSignedTorusOrbit, ha, hb, hrot _ _ _ hν₁, hrot _ _ _ hν₂]
  rfl

variable {J K ε η C C₁ L₁ L₂ α L : ℝ} {rate : Angles} {Gc Zs : Seed → ℝ}

/-- The function on the base in the angles. -/
theorem rayGeomPrimitive_sin_cos (hZ : RayPhasePrimitive J K ε η C C₁ L₁ L₂ rate Gc Zs)
    (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) (θ : Angles) (y : Space) :
    rayGeomPrimitive L₁ L₂ α L K Zs (((Real.sin (2 * Real.pi / L₁ * θ.1),
      Real.cos (2 * Real.pi / L₁ * θ.1)), (Real.sin (2 * Real.pi / L₂ * θ.2),
        Real.cos (2 * Real.pi / L₂ * θ.2))), y) = rayGeomCut α L K Zs (θ, y) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  rw [rayGeomPrimitive, torusDescent_sin_cos (fun s t x ↦ ?_) (fun s t x ↦ ?_)]
  · congr 1
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · change L₁ / (2 * Real.pi) * (2 * Real.pi / L₁ * θ.1) = θ.1
      field_simp
    · change L₂ / (2 * Real.pi) * (2 * Real.pi / L₂ * θ.2) = θ.2
      field_simp
  · have h := (rayGeomCut_periodic (α := α) (L := L) hZ
      ((L₁ / (2 * Real.pi) * s, L₂ / (2 * Real.pi) * t), x)).1
    rw [← h]
    congr 1
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · change L₁ / (2 * Real.pi) * (s + 2 * Real.pi) = L₁ / (2 * Real.pi) * s + L₁
      field_simp
    · exact (add_zero _).symm
  · have h := (rayGeomCut_periodic (α := α) (L := L) hZ
      ((L₁ / (2 * Real.pi) * s, L₂ / (2 * Real.pi) * t), x)).2
    rw [← h]
    congr 1
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · exact (add_zero _).symm
    · change L₂ / (2 * Real.pi) * (t + 2 * Real.pi) = L₂ / (2 * Real.pi) * t + L₂
      field_simp

/-- The slices of `Z_*` along an orbit are differentiable. -/
private theorem differentiableAt_slice (hZ : RayPhasePrimitive J K ε η C C₁ L₁ L₂ rate Gc Zs)
    (θ : Angles) {κ : ℝ} (hκ : κ ∈ Icc (-(1 / 4 : ℝ)) K) (n : UnitSphere) :
    DifferentiableAt ℝ (rayGeomSlice rate θ Zs) (0, κ, (n : Space)) := by
  have h : ContDiffAt ℝ 1 Zs (((0, κ, (n : Space)) : Profile).1 • rate + θ,
      ((0, κ, (n : Space)) : Profile).2) := by
    rw [zero_smul, zero_add]
    exact hZ.regular θ κ hκ n
  exact (ContDiffAt.comp (0, κ, (n : Space)) h
    (((contDiffAt_fst.smul contDiffAt_const).add contDiffAt_const).prodMk
      contDiffAt_snd)).differentiableAt (by simp)

/-- The derivative along a displacement of a function given on an orbit. -/
private theorem hasDerivAt_orbit {Ω : Angles} {Zt : Base → ℝ} {p : TorusPhase} {θ : Angles}
    {b : Angles × Space → ℝ}
    (horb : ∀ z : ST, Zt (rayGeomOrbit Ω p z) = b (z.1 • rate + θ, z.2))
    {y : Space} (hreg : DifferentiableAt ℝ Zt (p, y)) (c : ℝ) (u : Space) :
    HasDerivAt (fun s : ℝ ↦ b ((0 + s * c) • rate + θ, y + s • u))
      (fderiv ℝ Zt (p, y) (c • torusAngularVelocity Ω p, u)) 0 := by
  have hF' : DifferentiableAt ℝ Zt (rayGeomOrbit Ω p (0, y)) := by rwa [rayGeomOrbit_zero]
  have d := hasDerivAt_along (F := Zt ∘ rayGeomOrbit Ω p)
    (hF'.comp ((0 : ℝ), y) (hasFDerivAt_rayGeomOrbit Ω p (0, y)).differentiableAt) c u
  rw [fderiv_comp_rayGeomOrbit hF'] at d
  have e : (fun s : ℝ ↦ (Zt ∘ rayGeomOrbit Ω p) (0 + s * c, y + s • u)) =
      fun s : ℝ ↦ b ((0 + s * c) • rate + θ, y + s • u) :=
    funext fun s ↦ horb (0 + s * c, y + s • u)
  rwa [e] at d

/-- **The derivative of `Z_*` along a displacement** (for the proof of (7.28)): at a point with
`-1/4 < κ ≤ K` there is the value `Za` of `∂_τ Z_*`, with the second inequality of (2.11), and the
derivative differs from `c Za` by at most `C₁ (|κ'| + |y'|)`. -/
theorem rayGeomPrimitive_displacement (hZ : RayPhasePrimitive J K ε η C C₁ L₁ L₂ rate Gc Zs)
    (hα : 0 < α) (hL : 0 < L) (hK : 0 ≤ K) (hαLK : α * L * K < 1) (hJ : J ≠ 0) {Ω : Angles}
    {Zt : Base → ℝ} {p : TorusPhase} {θ : Angles}
    (horb : ∀ z : ST, Zt (rayGeomOrbit Ω p z) = rayGeomCut α L K Zs (z.1 • rate + θ, z.2))
    {y : Space} (hreg : DifferentiableAt ℝ Zt (p, y))
    (hy : -(1 / 4 : ℝ) < rayGeomKappa α L y) (hyK : rayGeomKappa α L y ≤ K) :
    let κ := rayGeomKappa α L y
    let R := phaseGraphRadial (rayGeomSlice rate θ Gc)
    let q : Profile := (0, κ, (sphereNormalize y : Space))
    ∃ Za : ℝ, Za - η ≤ 1 + κ * fderiv ℝ R q (0, 1, 0) / R q ∧ ∀ (c : ℝ) (u : Space),
      |fderiv ℝ Zt (p, y) (c • torusAngularVelocity Ω p, u) - c * Za| ≤
        C₁ * (|rayGeomKappaRate α L y u| + ‖rayGeomAngleRate J y u‖) := by
  intro κ R q
  have hαL : α * L ≠ 0 := (mul_pos hα hL).ne'
  have hy₀ : y ≠ 0 := ne_zero_of_rayGeomKappa_le hα hL hK hαLK hyK
  have hκ : κ ∈ Icc (-(1 / 4 : ℝ)) K := ⟨hy.le, hyK⟩
  have hexp := hZ.expansion θ κ hκ (sphereNormalize y)
  have hgrad := hZ.gradient θ κ hκ (sphereNormalize y)
  have hd (c : ℝ) (u : Space) := hasDerivAt_orbit (b := rayGeomCut α L K Zs) horb hreg c u
  have hcont : ContinuousAt (rayGeomKappa α L) y :=
    (contDiffAt_rayGeomKappa (n := 0) hα hL hy₀).continuousAt
  have hline (u : Space) : Tendsto (fun s : ℝ ↦ rayGeomKappa α L (y + s • u)) (𝓝 0) (𝓝 κ) := by
    have h₁ : Tendsto (fun s : ℝ ↦ y + s • u) (𝓝 0) (𝓝 y) := by
      have h : Continuous fun s : ℝ ↦ y + s • u := by fun_prop
      simpa using h.tendsto 0
    exact hcont.tendsto.comp h₁
  rcases hyK.lt_or_eq with hlt | heq
  · refine ⟨_, hexp, fun c u ↦ ?_⟩
    have h₂ := hasDerivAt_rayGeomPoint_scalar (α := α) (L := L) (a := 0) (J := J) hαL hJ hy₀ c u
      (differentiableAt_slice hZ θ hκ (sphereNormalize y))
    have h₃ := (hd c u).unique (h₂.congr_of_eventuallyEq (by
      filter_upwards [(hline u).eventually (Ioo_mem_nhds hy hlt)] with s hs
      exact rayGeomCut_of_mem (z := ((0 + s * c) • rate + θ, y + s • u)) hs))
    rw [h₃]
    set Zκ := fderiv ℝ (rayGeomSlice rate θ Zs) (0, κ, (sphereNormalize y : Space)) (0, 1, 0)
    set Zy := phaseGraphAngularGradient J (rayGeomSlice rate θ Zs) 0 κ (sphereNormalize y)
    set κ' := rayGeomKappaRate α L y u
    set Y := rayGeomAngleRate J y u
    set Za := fderiv ℝ (rayGeomSlice rate θ Zs) (0, κ, (sphereNormalize y : Space)) (1, 0, 0)
    change |c * Za + κ' * Zκ + ⟪Zy, Y⟫_ℝ - c * Za| ≤ _
    rw [add_assoc, add_sub_cancel_left]
    have h₄ : |κ' * Zκ| ≤ |Zκ| * |κ'| := by rw [abs_mul, mul_comm]
    have h₅ := abs_real_inner_le_norm Zy Y
    have h₆ := mul_le_mul_of_nonneg_right hgrad (add_nonneg (abs_nonneg κ') (norm_nonneg Y))
    have h₇ : 0 ≤ |Zκ| * ‖Y‖ := by positivity
    have h₈ : 0 ≤ ‖Zy‖ * |κ'| := by positivity
    change (|Zκ| + ‖Zy‖) * _ ≤ _ at h₆
    refine (abs_add_le _ _).trans ?_
    linarith only [h₄, h₅, h₆, h₇, h₈]
  · obtain ⟨K', hK', hv⟩ := hZ.vanish
    refine ⟨0, ?_, fun c u ↦ ?_⟩
    · -- the derivative in the angles vanishes at `κ = K`
      have hz : fderiv ℝ (rayGeomSlice rate θ Zs) q (1, 0, 0) = 0 := by
        have hs := (differentiableAt_slice hZ θ hκ (sphereNormalize y)).hasFDerivAt
        have hl : HasDerivAt (fun s : ℝ ↦ ((s, κ, (sphereNormalize y : Space)) : Profile))
            (1, 0, 0) 0 := (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ _)
        have h₁ := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hs hl
        refine h₁.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ ?_))
        exact hv (s • rate + θ) κ ⟨hK'.le.trans heq.ge, hyK⟩ _
      have h₂ := hexp
      change fderiv ℝ (rayGeomSlice rate θ Zs) q (1, 0, 0) - η ≤ _ at h₂
      rwa [hz] at h₂
    · have h₁ := (hd c u).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [(hline u).eventually (lt_mem_nhds (hK'.trans_eq heq.symm))] with s hs
        by_cases hm : rayGeomKappa α L (y + s • u) ∈ Ioo (-(1 / 4 : ℝ)) K
        · rw [rayGeomCut_of_mem (z := ((0 + s * c) • rate + θ, y + s • u)) hm]
          exact hv _ _ ⟨hs.le, hm.2.le⟩ _
        · exact rayGeomCut_of_notMem (z := ((0 + s * c) • rate + θ, y + s • u)) hm))
      rw [h₁, mul_zero, sub_zero, abs_zero]
      have h₂ : 0 ≤ C₁ := (add_nonneg (abs_nonneg _) (norm_nonneg _)).trans hgrad
      positivity

/-- In the core `κ > K` the function `Z_*` is zero, so its derivative along every displacement is
zero. -/
theorem rayGeomPrimitive_core (hα : 0 < α) (hL : 0 < L) {Ω : Angles} {Zt : Base → ℝ}
    {p : TorusPhase} {θ : Angles}
    (horb : ∀ z : ST, Zt (rayGeomOrbit Ω p z) = rayGeomCut α L K Zs (z.1 • rate + θ, z.2))
    {y : Space} (hreg : DifferentiableAt ℝ Zt (p, y)) (hy : K < rayGeomKappa α L y) (c : ℝ)
    (u : Space) : fderiv ℝ Zt (p, y) (c • torusAngularVelocity Ω p, u) = 0 := by
  have hcont : Continuous (rayGeomKappa α L) := by
    have e : rayGeomKappa α L = fun y ↦ (1 - ‖y‖) / (α * L * (1 + ‖y‖)) :=
      funext fun y ↦ rayGeomKappa_eq α L y
    rw [e]
    exact (continuous_const.sub continuous_norm).div
      (continuous_const.mul (continuous_const.add continuous_norm)) fun y ↦ by positivity
  have h₁ : Tendsto (fun s : ℝ ↦ y + s • u) (𝓝 0) (𝓝 y) := by
    have h : Continuous fun s : ℝ ↦ y + s • u := by fun_prop
    simpa using h.tendsto 0
  refine (hasDerivAt_orbit (b := rayGeomCut α L K Zs) horb hreg c u).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [(hcont.continuousAt.tendsto.comp h₁).eventually (lt_mem_nhds hy)] with s hs
  exact rayGeomCut_of_notMem (z := ((0 + s * c) • rate + θ, y + s • u)) fun hm ↦ hm.2.not_gt hs

end NLW
