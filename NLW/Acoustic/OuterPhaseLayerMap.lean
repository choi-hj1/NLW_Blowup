module

public import NLW.Acoustic.OuterPhaseLayerBound
public import NLW.Acoustic.SeedInnerLayer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The layer variables along an orbit of the clock

Theorem 2 (Section 6.4): at fixed `κ` the first derivatives of `ŝ` in the slow time and in `ω` are
`O(ε⁻¹)`. The chart position over `ε` and the angles of a chart are, along an orbit of the clock, an
affine function of the time and of the direction, of size `ε⁻¹`. The layer potential with the null
height is `ε⁴` times the layer function of `(κ - 1) / ε²`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Tan" => (ℝ × ℝ) × (ℝ × ℝ)
local notation "Profile" => ℝ × ℝ × Space

/-- The scaled chart position and the angles of the chart along the orbit of the clock with the rate `ε⁻¹ Ω`. -/
@[expose] def outerPhaseLayerMap (ε J s : ℝ) (Ω : Angles) (p : UnitSphere) : Profile →L[ℝ] Tan :=
  let y := (J • frameProjectionCLM p).comp ((ContinuousLinearMap.snd ℝ ℝ Space).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space)))
  (ε⁻¹ • y).prod ((ContinuousLinearMap.fst ℝ ℝ (ℝ × Space)).smulRight (ε⁻¹ • Ω) + (s / ε) • y)

theorem outerPhaseLayerMap_apply (ε J s : ℝ) (Ω : Angles) (p : UnitSphere) (q : Profile) :
    outerPhaseLayerMap ε J s Ω p q = (ε⁻¹ • frameProjection p (J • q.2.2),
      q.1 • (ε⁻¹ • Ω) + (s / ε) • frameProjection p (J • q.2.2)) := by
  have h : J • frameProjectionCLM p q.2.2 = frameProjection p (J • q.2.2) := by
    rw [← map_smul, frameProjectionCLM_apply]
  rw [← h]
  rfl

/-- The size of the linear map in physical directions. -/
theorem norm_outerPhaseLayerMap_le {ε J : ℝ} (hε : 0 < ε) (hJ : J ≠ 0) (s : ℝ) (Ω : Angles) (p : UnitSphere)
    (t r : ℝ) (v : Space) : ‖outerPhaseLayerMap ε J s Ω p (t, r, J⁻¹ • v)‖ ≤
      (1 + ‖Ω‖ + |s|) * ε⁻¹ * (|t| + |r| + ‖v‖) := by
  have hεi : 0 < ε⁻¹ := inv_pos.mpr hε
  have hv : ‖frameProjection p v‖ ≤ ‖v‖ := by
    rw [← frameProjectionCLM_apply]
    exact ((frameProjectionCLM p).le_opNorm v).trans
      (mul_le_of_le_one_left (norm_nonneg v) (norm_frameProjectionCLM_le_one p))
  have h₀ : outerPhaseLayerMap ε J s Ω p (t, r, J⁻¹ • v) =
      (ε⁻¹ • frameProjection p v, t • (ε⁻¹ • Ω) + (s / ε) • frameProjection p v) := by
    rw [outerPhaseLayerMap_apply]
    simp only [smul_inv_smul₀ hJ]
  have hΩ : 0 ≤ ‖Ω‖ := norm_nonneg Ω
  have hs : 0 ≤ |s| := abs_nonneg s
  rw [h₀]
  refine max_le ?_ ?_
  · change ‖ε⁻¹ • frameProjection p v‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hεi]
    have h₁ : ε⁻¹ * ‖frameProjection p v‖ ≤ ε⁻¹ * (|t| + |r| + ‖v‖) := by
      refine mul_le_mul_of_nonneg_left (hv.trans ?_) hεi.le
      linarith only [abs_nonneg t, abs_nonneg r]
    have h₂ : 0 ≤ (‖Ω‖ + |s|) * (ε⁻¹ * (|t| + |r| + ‖v‖)) := by positivity
    linarith only [h₁, h₂]
  · change ‖t • (ε⁻¹ • Ω) + (s / ε) • frameProjection p v‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hεi,
      abs_div, abs_of_pos hε, div_eq_mul_inv]
    have h₁ : |t| * (ε⁻¹ * ‖Ω‖) ≤ (|t| + |r| + ‖v‖) * (ε⁻¹ * ‖Ω‖) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith only [abs_nonneg r, norm_nonneg v]
    have h₂ : |s| * ε⁻¹ * ‖frameProjection p v‖ ≤ |s| * ε⁻¹ * (|t| + |r| + ‖v‖) := by
      refine mul_le_mul_of_nonneg_left (hv.trans ?_) (by positivity)
      linarith only [abs_nonneg t, abs_nonneg r]
    have h₃ : 0 ≤ ε⁻¹ * (|t| + |r| + ‖v‖) := by positivity
    linarith only [h₁, h₂, h₃]

/-- The layer variables of a point, with the angle `θ` at time zero. -/
theorem outerPhaseLayerPoint_map {ε : ℝ} (hε : ε ≠ 0) (J s : ℝ) (Ω θ : Angles) (p : UnitSphere) (q : Profile) :
    outerPhaseLayerPoint ε ((ε ^ 2)⁻¹ * q.2.1 + -(ε ^ 2)⁻¹, outerPhaseLayerMap ε J s Ω p q + (0, θ)) =
      (((ε ^ 2)⁻¹ * (q.2.1 - 1), frameProjection p (J • q.2.2)),
        q.1 • (ε⁻¹ • Ω) + θ + (s / ε) • frameProjection p (J • q.2.2)) := by
  rw [outerPhaseLayerMap_apply, outerPhaseLayerPoint_apply]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · change (ε ^ 2)⁻¹ * q.2.1 + -(ε ^ 2)⁻¹ = (ε ^ 2)⁻¹ * (q.2.1 - 1)
    ring
  · change ε • (ε⁻¹ • frameProjection p (J • q.2.2) + (0 : ℝ × ℝ)) = _
    rw [add_zero, smul_inv_smul₀ hε]
  · exact add_right_comm _ _ _

/-- The function of the null height on the graphs `1 + a ρ` from the function on the graphs `ρ`, for `a ≠ 0`. -/
private theorem lift_affine {lo hi a c : ℝ} (ha : a ≠ 0) {B h : ℝ → ℝ} (hB : InjOn B (Ioo lo hi)) (κ : ℝ) :
    seedTaperLift lo hi (fun r ↦ 1 + a * B r) (fun r ↦ c * h r) κ = c * seedTaperLift lo hi B h (a⁻¹ * (κ - 1)) := by
  have hinj : InjOn (fun r ↦ 1 + a * B r) (Ioo lo hi) := fun x hx y hy hxy ↦
    hB hx hy (mul_left_cancel₀ ha (add_left_cancel hxy))
  by_cases hx : ∃ r ∈ Ioo lo hi, 1 + a * B r = κ
  · obtain ⟨r, hr, rfl⟩ := hx
    have h₁ : a⁻¹ * (1 + a * B r - 1) = B r := by
      rw [add_sub_cancel_left, inv_mul_cancel_left₀ ha]
    rw [h₁, seedTaperLift_eq hB hr]
    exact seedTaperLift_eq (B := fun r ↦ 1 + a * B r) (h := fun r ↦ c * h r) hinj hr
  · have h₁ : seedTaperLift lo hi B h (a⁻¹ * (κ - 1)) = 0 := by
      refine seedTaperLift_eq_zero fun r hr he ↦ absurd ⟨r, hr, ?_⟩ hx
      rw [he, mul_inv_cancel_left₀ ha, add_sub_cancel]
    rw [h₁, mul_zero]
    exact seedTaperLift_eq_zero fun r hr he ↦ absurd ⟨r, hr, he⟩ hx

/-- The layer potential in chart coordinates through the layer function. -/
theorem SeedTaperGraph.outerChartLayerExt_eq_outerPhaseLayerLift {ι K : Type*} {A : SeedTaperAtlas ι K}
    {C : SeedTaperCoeff A} (g : SeedTaperGraph C) (w : K → Lift → ℝ)
    (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q) {k : K} {κ : ℝ} {y : ℝ × ℝ}
    (hy : y ∈ A.disk k) (α : Angles) : g.outerChartLayerExt w k ((κ, y), α) =
      A.eps (A.base k) ^ 4 * g.outerPhaseLayerLift w k (((A.eps (A.base k) ^ 2)⁻¹ * (κ - 1), y), α) := by
  have hinj : InjOn (fun r ↦ g.rise k ((r, y), α)) (Ioo (A.lo k) A.hi) :=
    (SeedTaperAtlas.strictAntiOn_line g.rise_good.reg (outerPhaseLayer_rise_neg (g := g) hd)
      (p := ((κ, y), α)) hy).injOn
  exact lift_affine (c := A.eps (A.base k) ^ 4) (h := fun r ↦ g.outerPhaseLayerValue w k ((r, y), α))
    (pow_pos (A.eps_pos (A.base k)) 2).ne' hinj κ

end NLW
