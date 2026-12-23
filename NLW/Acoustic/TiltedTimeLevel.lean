module

public import NLW.Acoustic.TiltedTimeRadii
public import NLW.Acoustic.NullPlane
import all NLW.Acoustic.FinitePhysicalTensorSolution
import NLW.Angular.PolarCalculus
import NLW.Acoustic.NullCoordinates
import NLW.Acoustic.GraphOuterConeMargin
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The parameter of the tilted graph through a point

Section 4.1, (4.8). A section height `B(s, θ, ω)` decreasing strictly in the graph parameter `s`
defines, on the slow variables `z = (θ, y)`, the parameter `s(z)` of the graph `κ = B(s)` through
`z`: the solution of `B(s(z), θ, y / ‖y‖) = κ(y)`, where `κ(y)` is the null height at unit time. The
level domain consists of the points off the axis whose null height lies between the heights of the
graphs with parameters `3 / 2` and `s₁`, the height decreasing in the parameter. This module proves
existence of `s` on this domain, its uniqueness when the height decreases strictly, and its
periodicity when the height is periodic in the angles. Smoothness and the implicit derivative of `s`
are proved in `TiltedTimeLevelSmooth`. No equation for a profile enters.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The null height `κ = (1 - ‖y‖) / (l (1 + ‖y‖))` of a point at unit time. -/
@[expose] def tiltedNullHeight (l : ℝ) (y : Space) : ℝ := (nullPlaneCoords l 1 ‖y‖).2

theorem tiltedNullHeight_eq (l : ℝ) (y : Space) :
    tiltedNullHeight l y = (1 - ‖y‖) / (l * (1 + ‖y‖)) := rfl

theorem tiltedNullHeight_lt {l : ℝ} (hl : 0 < l) {x y : Space} (h : ‖x‖ < ‖y‖) :
    tiltedNullHeight l y < tiltedNullHeight l x := by
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  rw [tiltedNullHeight_eq, tiltedNullHeight_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
  have h₁ : l * ‖x‖ < l * ‖y‖ := mul_lt_mul_of_pos_left h hl
  nlinarith only [h₁]

theorem tiltedNullHeight_le {l : ℝ} (hl : 0 < l) {x y : Space} (h : ‖x‖ ≤ ‖y‖) :
    tiltedNullHeight l y ≤ tiltedNullHeight l x := by
  rcases h.eq_or_lt with h | h
  · rw [tiltedNullHeight_eq, tiltedNullHeight_eq, h]
  · exact (tiltedNullHeight_lt hl h).le

theorem tiltedNullHeight_pos {l : ℝ} (hl : 0 < l) {y : Space} (h : ‖y‖ < 1) :
    0 < tiltedNullHeight l y := by
  rw [tiltedNullHeight_eq]
  exact div_pos (sub_pos.2 h) (by positivity)

theorem contDiffAt_tiltedNullHeight {l : ℝ} (hl : 0 < l) {y : Space} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (tiltedNullHeight l) y := by
  have hn : ContDiffAt ℝ ∞ (fun x : Space ↦ ‖x‖) y := contDiffAt_norm ℝ hy
  change ContDiffAt ℝ ∞ (fun x : Space ↦ (1 - ‖x‖) / (l * (1 + ‖x‖))) y
  exact (contDiffAt_const.sub hn).div (contDiffAt_const.mul (contDiffAt_const.add hn))
    (by positivity)

theorem continuous_tiltedNullHeight {l : ℝ} (hl : 0 < l) : Continuous (tiltedNullHeight l) := by
  change Continuous (fun x : Space ↦ (1 - ‖x‖) / (l * (1 + ‖x‖)))
  exact (continuous_const.sub continuous_norm).div (by fun_prop) fun x ↦ by positivity

/-- The differential of the null height off the axis. -/
theorem fderiv_tiltedNullHeight {l : ℝ} (hl : 0 < l) {y : Space} (hy : y ≠ 0) (v : Space) :
    fderiv ℝ (tiltedNullHeight l) y v =
      -2 / (l * (1 + ‖y‖) ^ 2) * ⟪(sphereNormalize y : Space), v⟫_ℝ := by
  have h := (hasDerivAt_nullPlaneCoords_snd_unit hl.ne'
    (show 1 + ‖y‖ ≠ 0 by positivity)).comp_hasFDerivAt y
      (hasFDerivAt_norm_eq_innerSL_sphereNormalize hy)
  change fderiv ℝ ((fun u ↦ (nullPlaneCoords l 1 u).2) ∘ fun x : Space ↦ ‖x‖) y v = _
  rw [h.fderiv]
  rfl

theorem fderiv_tiltedNullHeight_radial_neg {l : ℝ} (hl : 0 < l) {y : Space} (hy : y ≠ 0) :
    fderiv ℝ (tiltedNullHeight l) y y < 0 := by
  rw [fderiv_tiltedNullHeight hl hy, coe_sphereNormalize_of_ne_zero hy, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  have hn := norm_pos_iff.2 hy
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) (by positivity))
    (by positivity)

/-- The points off the axis whose null height lies strictly between the heights
of the graphs with parameters `3 / 2` and `s₁`. For a smooth height decreasing
strictly in the parameter, these are the points off the axis through which a
graph with parameter in `(s₁, 3 / 2)` passes. -/
@[expose] def tiltedLevelDomain (height : Phys → ℝ) (l s₁ : ℝ) : Set Slow :=
  {z | z.2 ≠ 0 ∧ height (3 / 2, z.1, (sphereNormalize z.2 : Space)) < tiltedNullHeight l z.2 ∧
    tiltedNullHeight l z.2 < height (s₁, z.1, (sphereNormalize z.2 : Space))}

open Classical in
/-- Section 4.1, (4.8): a parameter `t` in the open interval `(s₁, 3 / 2)` whose graph `κ = B(t)`
passes through `z`, if there is one, and `s₁` otherwise. -/
def tiltedLevel (height : Phys → ℝ) (l s₁ : ℝ) (z : Slow) : ℝ :=
  if h : ∃ t ∈ Ioo s₁ (3 / 2), height (t, z.1, (sphereNormalize z.2 : Space)) =
    tiltedNullHeight l z.2 then h.choose else s₁

variable {height : Phys → ℝ} {l s₁ : ℝ} {z : Slow}

private theorem hasDerivAt_height (hsm : ContDiff ℝ ∞ height) (t : ℝ) (θ : Angles) (w : Space) :
    HasDerivAt (fun t ↦ height (t, θ, w)) (fderiv ℝ height (t, θ, w) (1, (0, 0), 0)) t := by
  have h := (hasDerivAt_id' t).prodMk (hasDerivAt_const t ((θ, w) : Angles × Space))
  exact (hsm.differentiable (by simp) (t, θ, w)).hasFDerivAt.comp_hasDerivAt t h

theorem strictAntiOn_tiltedSection (hsm : ContDiff ℝ ∞ height)
    (hsp : ∀ t ∈ Icc s₁ (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
      fderiv ℝ height (t, θ, (y : Space)) (1, (0, 0), 0) < 0) (θ : Angles) (y : UnitSphere) :
    StrictAntiOn (fun t ↦ height (t, θ, (y : Space))) (Icc s₁ (3 / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun t _ ↦ (hasDerivAt_height hsm t θ y).continuousAt.continuousWithinAt) fun t ht ↦ ?_
  rw [(hasDerivAt_height hsm t θ y).deriv]
  exact hsp t (interior_subset ht) θ y

section Level

variable (hsm : ContDiff ℝ ∞ height)
  (hsp : ∀ t ∈ Icc s₁ (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
    fderiv ℝ height (t, θ, (y : Space)) (1, (0, 0), 0) < 0)

include hsm in
/-- Existence of the graph through a point of the domain. -/
theorem tiltedLevel_spec (hs₁ : s₁ ≤ 3 / 2) (hz : z ∈ tiltedLevelDomain height l s₁) :
    tiltedLevel height l s₁ z ∈ Ioo s₁ (3 / 2) ∧
      height (tiltedLevel height l s₁ z, z.1, (sphereNormalize z.2 : Space)) =
        tiltedNullHeight l z.2 := by
  have h : ∃ t ∈ Ioo s₁ (3 / 2), height (t, z.1, (sphereNormalize z.2 : Space)) =
      tiltedNullHeight l z.2 := by
    have hc : ContinuousOn (fun t ↦ height (t, z.1, (sphereNormalize z.2 : Space)))
        (Icc s₁ (3 / 2)) := fun t _ ↦ (hasDerivAt_height hsm t z.1 _).continuousAt.continuousWithinAt
    obtain ⟨t, ht, he⟩ := intermediate_value_Ioo' hs₁ hc hz.2
    exact ⟨t, ht, he⟩
  unfold tiltedLevel
  rw [dite_eq_left h]
  exact h.choose_spec

include hsm hsp in
/-- Uniqueness of the graph through a point. -/
theorem tiltedLevel_eq {t : ℝ} (ht : t ∈ Ioo s₁ (3 / 2))
    (h : height (t, z.1, (sphereNormalize z.2 : Space)) = tiltedNullHeight l z.2) :
    tiltedLevel height l s₁ z = t := by
  have hex : ∃ t ∈ Ioo s₁ (3 / 2), height (t, z.1, (sphereNormalize z.2 : Space)) =
      tiltedNullHeight l z.2 := ⟨t, ht, h⟩
  unfold tiltedLevel
  rw [dite_eq_left hex]
  exact (strictAntiOn_tiltedSection hsm hsp z.1 (sphereNormalize z.2)).injOn
    (Ioo_subset_Icc_self hex.choose_spec.1) (Ioo_subset_Icc_self ht)
      (hex.choose_spec.2.trans h.symm)

include hsm hsp in
theorem tiltedLevel_lt_iff (hz : z ∈ tiltedLevelDomain height l s₁) {t : ℝ}
    (hs₁ : s₁ ≤ 3 / 2) (ht : t ∈ Icc s₁ (3 / 2)) :
    tiltedLevel height l s₁ z < t ↔
      height (t, z.1, (sphereNormalize z.2 : Space)) < tiltedNullHeight l z.2 := by
  obtain ⟨h₁, h₂⟩ := tiltedLevel_spec hsm hs₁ hz
  rw [← h₂]
  exact ((strictAntiOn_tiltedSection hsm hsp z.1 (sphereNormalize z.2)).lt_iff_gt ht
    (Ioo_subset_Icc_self h₁)).symm

include hsm hsp in
theorem lt_tiltedLevel_iff (hz : z ∈ tiltedLevelDomain height l s₁) {t : ℝ}
    (hs₁ : s₁ ≤ 3 / 2) (ht : t ∈ Icc s₁ (3 / 2)) :
    t < tiltedLevel height l s₁ z ↔
      tiltedNullHeight l z.2 < height (t, z.1, (sphereNormalize z.2 : Space)) := by
  obtain ⟨h₁, h₂⟩ := tiltedLevel_spec hsm hs₁ hz
  rw [← h₂]
  exact ((strictAntiOn_tiltedSection hsm hsp z.1 (sphereNormalize z.2)).lt_iff_gt
    (Ioo_subset_Icc_self h₁) ht).symm

include hsm hsp in
/-- For `t ∈ (s₁, 3 / 2]` and a smooth, strictly decreasing height: if the graph
with parameter `t` lies below the point, then `s z < t`, also where no graph
passes. -/
theorem tiltedLevel_lt_of_lt {t : ℝ} (ht : t ∈ Ioc s₁ (3 / 2))
    (h : height (t, z.1, (sphereNormalize z.2 : Space)) < tiltedNullHeight l z.2) :
    tiltedLevel height l s₁ z < t := by
  by_cases hex : ∃ t ∈ Ioo s₁ (3 / 2), height (t, z.1, (sphereNormalize z.2 : Space)) =
      tiltedNullHeight l z.2
  · obtain ⟨u, hu, he⟩ := hex
    rw [tiltedLevel_eq hsm hsp hu he]
    refine ((strictAntiOn_tiltedSection hsm hsp z.1 (sphereNormalize z.2)).lt_iff_gt
      (Ioc_subset_Icc_self ht) (Ioo_subset_Icc_self hu)).1 ?_
    exact h.trans_eq he.symm
  · unfold tiltedLevel
    rw [dite_eq_right hex]
    exact ht.1

omit z in
theorem tiltedLevel_periodic (hper : AcousticPhysicalPeriodic height) :
    Periodic (tiltedLevel height l s₁) ((1, 0), 0) ∧
      Periodic (tiltedLevel height l s₁) ((0, 1), 0) := by
  have h (d : Angles) (i : Fin 2) (hd : acousticPhysicalAnglePeriod i = (0, d, 0)) :
      Periodic (tiltedLevel height l s₁) (d, 0) := by
    intro z
    have hp (t : ℝ) (w : Space) : height (t, z.1 + d, w) = height (t, z.1, w) := by
      have := hper i (t, z.1, w)
      rwa [hd, show ((t, z.1, w) : Phys) + (0, d, 0) = (t, z.1 + d, w) by simp] at this
    have key (g g' : ℝ → ℝ) (c c' : ℝ) (hg : g = g') (hc : c = c') :
        (open Classical in if h : ∃ t ∈ Ioo s₁ (3 / 2), g t = c then h.choose else s₁) =
          open Classical in if h : ∃ t ∈ Ioo s₁ (3 / 2), g' t = c' then h.choose else s₁ := by
      subst hg hc
      rfl
    refine key _ _ _ _ (funext fun t ↦ ?_) ?_
    · rw [Prod.fst_add, Prod.snd_add, add_zero, hp]
    · rw [Prod.snd_add, add_zero]
  exact ⟨h (1, 0) 0 rfl, h (0, 1) 1 rfl⟩

end Level

end NLW
