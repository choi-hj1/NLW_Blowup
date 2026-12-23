module

public import NLW.Acoustic.VanishCloseOrderedLow
public import NLW.Acoustic.VanishCloseRayGeomNullBudget
public import NLW.Scalar.ResolvedGrowth

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Unit directions of the low states

Proposition 7.1, class (ii): at zero magnitude the rays are described by the unit directions. The
coordinates used for the orientation are homogeneous of degree zero in the covector or do not depend
on it, so their derivatives along the resolved field are those along (7.2) at the unit direction.
The unit directions over the closed ball form a compact set, and the magnitudes there lie between
two positive constants.

* `fderiv_comp_resolvedRayUnit`, `fderiv_comp_resolvedRayBase`: the derivatives.
* `exists_unit_mem_box`: the unit directions belong to one box of magnitudes.
* `exists_direction_speed_le`, `exists_resolvedRayError_le`: bounds by compactness.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "RayR" => ResolvedRayPhase Space
local notation "Base" => TorusPhase × Space

variable {R : ℝ}

/-- The derivative along the resolved field of a function of the unit direction which is homogeneous
of degree zero. -/
theorem fderiv_comp_resolvedRayUnit {k m : RayT → ℝ} {Ω : ℝ × ℝ} {δ v : ℝ} {F : RayT → ℝ}
    {q : RayR} (hF : DifferentiableAt ℝ F (resolvedRayUnit q))
    (hh : ∀ r : ℝ, 0 < r → F (torusRayFiberScale r (resolvedRayUnit q)) = F (resolvedRayUnit q)) :
    fderiv ℝ (fun q : RayR ↦ F (resolvedRayUnit q)) q (resolvedRayVelocity k m Ω δ q v) =
      fderiv ℝ F (resolvedRayUnit q) (torusRayVelocity k m Ω δ (resolvedRayUnit q) v) := by
  set x := resolvedRayUnit q with hx
  set Z := torusRayVelocity k m Ω δ x v with hZ
  set a := ⟪q.2.2.2, Z.2.2⟫_ℝ
  have h₁ : fderiv ℝ (fun q : RayR ↦ F (resolvedRayUnit q)) q =
      (fderiv ℝ F x).comp (resolvedRayUnit (E := Space)) :=
    (hF.hasFDerivAt.comp q (resolvedRayUnit (E := Space)).hasFDerivAt).fderiv
  have h₂ : resolvedRayUnit (resolvedRayVelocity k m Ω δ q v) = Z - a • ((0, 0, x.2.2) : RayT) := by
    rw [resolved_rayVelocity_apply, resolved_raySplit_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change Z.1 = Z.1 - a • (0 : TorusPhase)
      rw [smul_zero, sub_zero]
    · change Z.2.1 = Z.2.1 - a • (0 : Space)
      rw [smul_zero, sub_zero]
    · rfl
  have h₃ : fderiv ℝ F x (0, 0, x.2.2) = 0 := by
    have hl : HasDerivAt (fun r : ℝ ↦ torusRayFiberScale r x) (0, 0, x.2.2) 1 := by
      have h := (hasDerivAt_const (1 : ℝ) x.1).prodMk ((hasDerivAt_const (1 : ℝ) x.2.1).prodMk
        ((hasDerivAt_id' (1 : ℝ)).smul_const x.2.2))
      rwa [one_smul] at h
    have hone : torusRayFiberScale 1 x = x := by
      rw [torusRayFiberScale_apply, one_smul]
    have hd := hF.hasFDerivAt
    rw [← hone] at hd
    have h := hd.comp_hasDerivAt (1 : ℝ) hl
    rw [hone] at h
    refine h.unique ((hasDerivAt_const (1 : ℝ) (F x)).congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds one_pos] with r hr
    exact hh r hr
  rw [h₁, ContinuousLinearMap.comp_apply, h₂, map_sub, map_smul, h₃, smul_zero, sub_zero]

/-- The derivative along the resolved field of a function of the phases and the position. -/
theorem fderiv_comp_resolvedRayBase {k m : RayT → ℝ} {Ω : ℝ × ℝ} {δ v : ℝ} {G : Base → ℝ}
    {q : RayR} (hG : DifferentiableAt ℝ G (q.1, q.2.1)) :
    fderiv ℝ (fun q : RayR ↦ G (q.1, q.2.1)) q (resolvedRayVelocity k m Ω δ q v) =
      fderiv ℝ G (q.1, q.2.1) (-v • torusAngularVelocity Ω q.1,
        (torusRayVelocity k m Ω δ (resolvedRayUnit q) v).2.1) := by
  let P : RayR →L[ℝ] Base := (ContinuousLinearMap.fst ℝ TorusPhase (Space × ℝ × Space)).prod
    ((ContinuousLinearMap.fst ℝ Space (ℝ × Space)).comp
      (ContinuousLinearMap.snd ℝ TorusPhase (Space × ℝ × Space)))
  have hG' : HasFDerivAt G (fderiv ℝ G (q.1, q.2.1)) (P q) := hG.hasFDerivAt
  have h₁ : fderiv ℝ (fun q : RayR ↦ G (q.1, q.2.1)) q = (fderiv ℝ G (q.1, q.2.1)).comp P :=
    (hG'.comp q P.hasFDerivAt).fderiv
  rw [h₁, ContinuousLinearMap.comp_apply]
  congr 1
  exact Prod.ext (resolved_rayVelocity_phase k m Ω δ v q) rfl

/-- The unit directions over the closed ball, at radius zero. -/
@[expose] def rayGeomDirections (R : ℝ) : Set RayR :=
  torusPhaseSet ×ˢ closedBall (0 : Space) R ×ˢ {0} ×ˢ sphere (0 : Space) 1

theorem isCompact_rayGeomDirections (R : ℝ) : IsCompact (rayGeomDirections R) :=
  isCompact_torusPhaseSet.prod ((isCompact_closedBall _ _).prod
    (isCompact_singleton.prod (isCompact_sphere _ _)))

variable (S : GraphJoinPlateauLimitSymbols R)

/-- The unit directions are low states. -/
theorem rayGeomDirections_subset : rayGeomDirections R ⊆ vanishCloseLowStates S 0 := by
  rintro q ⟨h₁, h₂, h₃, h₄⟩
  have h₃ : q.2.2.1 = 0 := h₃
  refine ⟨⟨h₁, h₃.ge, mem_sphere_zero_iff_norm.mp h₄⟩, h₂, ?_⟩
  change q.2.2.1 * _ ≤ 0
  rw [h₃, zero_mul]

/-- The direction of a low state. -/
theorem direction_mem {N : ℝ} {q : RayR} (hq : q ∈ vanishCloseLowStates S N) :
    ((q.1, q.2.1, 0, q.2.2.2) : RayR) ∈ rayGeomDirections R :=
  ⟨hq.1.1, hq.2.1, rfl, mem_sphere_zero_iff_norm.mpr hq.1.2.2⟩

/-- The unit directions of the low states belong to one box of positive magnitudes. -/
theorem exists_unit_mem_box : ∃ lo hi : ℝ, 0 < lo ∧ ∀ N : ℝ, ∀ q ∈ vanishCloseLowStates S N,
    resolvedRayUnit q ∈ vanishCloseTorusBox S lo hi := by
  have hc := isCompact_rayGeomDirections R
  have hcont : ContinuousOn (fun q : RayR ↦ S.k (resolvedRayUnit q)) (rayGeomDirections R) :=
    fun q hq ↦ ((S.contDiffAt_magnitude_lowStates (rayGeomDirections_subset S hq)).continuousAt.comp
      (resolvedRayUnit (E := Space)).continuous.continuousAt).continuousWithinAt
  obtain ⟨hi, hhi⟩ := hc.exists_bound_of_continuousOn hcont
  obtain ⟨lo, hlo, hlo'⟩ : ∃ lo > 0, ∀ q ∈ rayGeomDirections R, lo ≤ S.k (resolvedRayUnit q) := by
    rcases (rayGeomDirections R).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun q hq ↦ by rw [he] at hq; exact absurd hq (notMem_empty q)⟩
    · obtain ⟨q₀, hq₀, hmin⟩ := hc.exists_isMinOn hne hcont
      exact ⟨_, S.magnitude_lowStates_pos (rayGeomDirections_subset S hq₀), fun q hq ↦ hmin hq⟩
  refine ⟨lo, hi, hlo, fun N q hq ↦ ?_⟩
  have h₁ := hlo' _ (direction_mem S hq)
  have h₂ := (le_abs_self _).trans (hhi _ (direction_mem S hq))
  exact mem_vanishCloseTorusBox_of_magnitude S hq.1.1 hq.2.1 (S.magnitude_lowStates_pos hq) ⟨h₁, h₂⟩

/-- The angular velocity of the directions is bounded over the closed ball. -/
theorem exists_direction_speed_le (δ C₀ : ℝ) : ∃ F : ℝ, 0 ≤ F ∧ ∀ N : ℝ,
    ∀ q ∈ vanishCloseLowStates S N, ∀ v : ℝ, |v| ≤ C₀ →
      ‖(resolvedRayVelocity S.k S.mom S.Ω δ q v).2.2.2‖ ≤ F := by
  have hc := (isCompact_rayGeomDirections R).prod (isCompact_Icc (a := -C₀) (b := C₀))
  have hcont : ContinuousOn (fun z : RayR × ℝ ↦
      (resolvedRayVelocity S.k S.mom S.Ω δ z.1 z.2).2.2.2)
      (rayGeomDirections R ×ˢ Icc (-C₀) C₀) := by
    intro z hz
    have h := contDiffAt_resolved_rayVelocity (n := 1) S.Ω δ (p := z)
      (S.contDiffAt_magnitude_lowStates (rayGeomDirections_subset S hz.1))
      S.contDiff_momentum_two.contDiffAt
    exact h.continuousAt.snd.snd.snd.continuousWithinAt
  obtain ⟨F, hF⟩ := hc.exists_bound_of_continuousOn hcont
  refine ⟨max F 0, le_max_right _ _, fun N q hq v hv ↦ ?_⟩
  exact (hF ((q.1, q.2.1, 0, q.2.2.2), v) ⟨direction_mem S hq, abs_le.mp hv⟩).trans (le_max_left _ _)

/-- The expansion rate is bounded on the low states. -/
theorem exists_resolvedRayError_le : ∃ D : ℝ, ∀ N : ℝ, ∀ q ∈ vanishCloseLowStates S N,
    |resolvedRayError S.k S.mom S.Ω q| ≤ D := by
  have hcont : ContinuousOn (resolvedRayError S.k S.mom S.Ω) (rayGeomDirections R) := fun q hq ↦
    (contDiffAt_resolved_rayError (n := 1) S.Ω
      (S.contDiffAt_magnitude_lowStates (rayGeomDirections_subset S hq))
      S.contDiff_momentum_two.contDiffAt
      (S.magnitude_lowStates_pos (rayGeomDirections_subset S hq))).continuousAt.continuousWithinAt
  obtain ⟨D, hD⟩ := (isCompact_rayGeomDirections R).exists_bound_of_continuousOn hcont
  exact ⟨D, fun N q hq ↦ hD (q.1, q.2.1, 0, q.2.2.2) (direction_mem S hq)⟩

end NLW
