module

public import NLW.Acoustic.VanishCloseRayGeomPrimitiveState
public import NLW.Acoustic.VanishCloseRayGeomOuterState

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The null coordinate and the radial coefficient on the whole ball

Section 7.7: the integral of the derivative of `min (κ, K)` uses only the values `κ ≤ K`. The null
coordinate is not differentiable at the center of the ball, so it is replaced near the center by a
constant larger than `K`. The radial coefficient `R` of the profile is read from the radial
derivative of the outer coordinate, which is a function of the phases and the position without a
choice of time angles.

* `rayGeomCapKappa`: the modified coordinate.
* `rayGeomRadialRead`: the radial coefficient.
* `RayGeomChartAt.radialRead_eq`: it agrees with the profile.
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

/-- The null coordinate, replaced by `K + 1` near the center. -/
@[expose] def rayGeomCapKappa (α L K : ℝ) (y : Space) : ℝ :=
  let a := interiorSimilarityRadius α L K
  K + 1 + Real.smoothTransition ((‖y‖ - a / 3) / (a / 3)) * (rayGeomKappa α L y - (K + 1))

variable {α L K : ℝ}

/-- The modified coordinate is above `K` exactly where the null coordinate is. -/
theorem lt_rayGeomCapKappa_iff (hα : 0 < α) (hL : 0 < L) (hK : 0 ≤ K) (hαLK : α * L * K < 1)
    (y : Space) : K < rayGeomCapKappa α L K y ↔ K < rayGeomKappa α L y := by
  have ha : 0 < interiorSimilarityRadius α L K := div_pos (sub_pos.2 hαLK) (by positivity)
  set w := Real.smoothTransition ((‖y‖ - interiorSimilarityRadius α L K / 3) /
    (interiorSimilarityRadius α L K / 3)) with hw
  have hw₀ : 0 ≤ w := Real.smoothTransition.nonneg _
  have hw₁ : w ≤ 1 := Real.smoothTransition.le_one _
  have e : rayGeomCapKappa α L K y = K + 1 + w * (rayGeomKappa α L y - (K + 1)) := rfl
  constructor
  · intro h
    by_contra! hle
    have h₁ : interiorSimilarityRadius α L K ≤ ‖y‖ := (interiorSimilarityRadius_le_iff hα hL hK y).2 hle
    have h₂ : w = 1 := Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ (by positivity)]
      linarith only [h₁, ha])
    rw [e, h₂] at h
    linarith only [h, hle]
  · intro h
    rw [e]
    rcases hw₀.eq_or_lt with h₀ | h₀
    · rw [← h₀]
      linarith only
    · have h₁ := mul_pos h₀ (sub_pos.mpr h)
      linarith only [h₁, hw₁]

/-- The modified coordinate agrees with the null coordinate near the points with `κ ≤ K`. -/
theorem rayGeomCapKappa_eventuallyEq (hα : 0 < α) (hL : 0 < L) (hK : 0 ≤ K) (hαLK : α * L * K < 1)
    {y : Space} (hy : rayGeomKappa α L y ≤ K) : rayGeomCapKappa α L K =ᶠ[𝓝 y] rayGeomKappa α L := by
  have ha : 0 < interiorSimilarityRadius α L K := div_pos (sub_pos.2 hαLK) (by positivity)
  have h₁ : interiorSimilarityRadius α L K ≤ ‖y‖ := (interiorSimilarityRadius_le_iff hα hL hK y).2 hy
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (show
    2 * (interiorSimilarityRadius α L K / 3) < ‖y‖ by linarith only [h₁, ha]))] with z hz
  have h₂ : Real.smoothTransition ((‖z‖ - interiorSimilarityRadius α L K / 3) /
      (interiorSimilarityRadius α L K / 3)) = 1 := Real.smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hz])
  change K + 1 + Real.smoothTransition _ * _ = _
  rw [h₂]
  ring

/-- The modified coordinate is continuously differentiable on the whole space. -/
theorem contDiff_rayGeomCapKappa (hα : 0 < α) (hL : 0 < L) (hK : 0 ≤ K) (hαLK : α * L * K < 1) :
    ContDiff ℝ 1 (rayGeomCapKappa α L K) := by
  have ha : 0 < interiorSimilarityRadius α L K := div_pos (sub_pos.2 hαLK) (by positivity)
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · refine (contDiffAt_const (c := K + 1)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds (show
      ‖y‖ < interiorSimilarityRadius α L K / 3 by rw [hy, norm_zero]; positivity))] with z hz
    have h₂ : Real.smoothTransition ((‖z‖ - interiorSimilarityRadius α L K / 3) /
        (interiorSimilarityRadius α L K / 3)) = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith only [hz]) (by positivity))
    change K + 1 + Real.smoothTransition _ * _ = _
    rw [h₂, zero_mul, add_zero]
  · exact contDiffAt_const.add ((Real.smoothTransition.contDiffAt.comp y
      (((contDiffAt_norm ℝ hy).sub contDiffAt_const).div_const _)).mul
        ((contDiffAt_rayGeomKappa hα hL hy).sub contDiffAt_const))

/-- The rate of the null coordinate is its derivative. -/
theorem fderiv_rayGeomKappa (hα : 0 < α) (hL : 0 < L) {y : Space} (hy : y ≠ 0) (u : Space) :
    fderiv ℝ (rayGeomKappa α L) y u = rayGeomKappaRate α L y u := by
  have hd := ((contDiffAt_rayGeomKappa (n := 1) hα hL hy).differentiableAt (by simp)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ ↦ y + s • u) u 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add y
    rwa [one_smul] at h
  have h₁ := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hd hl (by simp)
  exact h₁.unique (hasDerivAt_rayGeomPoint (α := α) (L := L) (J := 1) (mul_pos hα hL).ne'
    one_ne_zero hy 0 0 u).snd.fst

/-- The radial rate of the null coordinate. -/
theorem rayGeomKappaRate_self {y : Space} (hy : y ≠ 0) :
    rayGeomKappaRate α L y y = -(2 * ‖y‖ / (α * L * (1 + ‖y‖) ^ 2)) := by
  have h₁ : ⟪(sphereNormalize y : Space), y⟫_ℝ = ‖y‖ := by
    rw [coe_sphereNormalize_of_ne_zero hy, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have := norm_ne_zero_iff.mpr hy
    field_simp
  rw [rayGeomKappaRate, h₁]
  ring

/-- The radial coefficient of the phase, read from the radial derivative of the outer coordinate. -/
@[expose] def rayGeomRadialRead (α L : ℝ) (f : Base → ℝ) (z : Base) : ℝ :=
  fderiv ℝ (pathOuterCoordinate f) z (0, z.2) * (L * (1 + ‖z.2‖) ^ 2) / (2 * ‖z.2‖)

/-- The radial coefficient is continuous off the center. -/
theorem continuousAt_rayGeomRadialRead {f : Base → ℝ} (hf : ContDiff ℝ 3 f) {z : Base}
    (hz : z.2 ≠ 0) : ContinuousAt (rayGeomRadialRead α L f) z := by
  have h₁ : ContDiffAt ℝ 3 (pathOuterCoordinate f) z := by
    have h := contDiffAt_rayGeomChart (1 : ℝ) hf hz
    exact h.fst
  have h₂ : ContinuousAt (fun z : Base ↦ fderiv ℝ (pathOuterCoordinate f) z (0, z.2)) z :=
    (h₁.fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply
      (continuous_const.prodMk continuous_snd).continuousAt
  exact (h₂.mul (by fun_prop)).div (by fun_prop) (by
    have := norm_ne_zero_iff.mpr hz
    positivity)

/-- The radial coefficient read from the phase is that of the profile. -/
theorem RayGeomChartAt.radialRead_eq {Ω : Angles} {f : Base → ℝ} {P : ℝ} {G : Profile → ℝ}
    {p : TorusPhase} {y : Space} (h : RayGeomChartAt Ω f α L P G p y) :
    rayGeomRadialRead α L f (p, y) =
      phaseGraphRadial G (0, rayGeomKappa α L y, (sphereNormalize y : Space)) := by
  have hy := h.ne_zero
  have hP : 0 < P := one_pos.trans_le h.one_le
  have hR := ((div_pos one_pos hP).trans_le h.bounds.radial_lower).ne'
  have h₁ := h.kappaRate_eq 0 y
  dsimp only at h₁
  have hY : rayGeomAngleRate (nullSphereRadius (α * L)) y y = 0 := by
    rw [rayGeomAngleRate, rayGeomTangent_self hy, smul_zero]
  rw [hY, inner_zero_right, zero_smul, rayGeomKappaRate_self hy] at h₁
  have hα := h.α_pos.ne'
  have hL := h.L_pos.ne'
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hy₁ : 1 + ‖y‖ ≠ 0 := by positivity
  rw [eq_div_iff hR] at h₁
  rw [rayGeomRadialRead]
  field_simp at h₁ ⊢
  linarith only [h₁]

end NLW
