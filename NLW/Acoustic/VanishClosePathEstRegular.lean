module

public import NLW.Acoustic.VanishClosePathEstOverlap

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Regularity of the two cosines and the cutoff along a ray

Section 7.5. The core cosine is continuously differentiable away from the axis, and the outer cosine
is continuously differentiable where the function `b` of (7.12) satisfies `|b - 1| ≤ 1 / 2`. On the
overlap the cutoff between the two charts moves with speed at most a constant over `α`.

* `frozen_regular_core`, `frozen_regular_outer`: the regularity fields.
* `exists_overlap_cutoff_le`: the cutoff field, from the core motion.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "Base" => TorusPhase × Space

private theorem contDiffAt_pathNorm {z : Base} (hz : z.2 ≠ 0) :
    ContDiffAt ℝ 2 (fun z : Base ↦ ‖z.2‖) z :=
  contDiffAt_snd.norm ℝ hz

theorem contDiffAt_pathCoreCoordinate {z : Base} (hz : z.2 ≠ 0) (hz₁ : ‖z.2‖ < 1) :
    ContDiffAt ℝ 2 pathCoreCoordinate z := by
  have hm : 0 < 1 - ‖z.2‖ := sub_pos.mpr hz₁
  have hp : 0 < 1 + ‖z.2‖ := by positivity
  have hn := contDiffAt_pathNorm hz
  exact (((contDiffAt_const.add hn).div (contDiffAt_const.sub hn) hm.ne').log
    (div_pos hp hm).ne').div_const 2

theorem contDiffAt_pathOuterCoordinate {f : Base → ℝ} {z : Base} (hz : z.2 ≠ 0)
    (hf : ContDiffAt ℝ 2 f z) : ContDiffAt ℝ 2 (pathOuterCoordinate f) z := by
  have hp : 1 + ‖z.2‖ ≠ 0 := by positivity
  exact contDiffAt_const.mul (((contDiffAt_const.add (contDiffAt_pathNorm hz)).log hp).sub hf)

section Frozen

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  (eG : G ≃L[ℝ] (ℝ × ℝ) × Space) (rate : ℝ × ℝ) {L₁ L₂ : ℝ} (δ : ℝ)
  {margin q r : ℝ} {base : G → ℝ} {corr : ℕ → G → ℝ} (hq : 0 < q) (hqr : q < r)
  (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) {ε w₀ : ℝ} (hm : 0 < margin) (hε : 0 ≤ ε)
  (hmε : margin ≤ ε ^ 2) (hw₀ : 0 < w₀)
  (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    ContDiff ℝ (2 + 1 : ℕ) (trialGraphCoefficient base corr i))
  (h₁ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    Periodic (trialGraphCoefficient base corr i) (eG.symm ((L₁, 0), 0)))
  (h₂ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    Periodic (trialGraphCoefficient base corr i) (eG.symm ((0, L₂), 0)))
  (hgeom : ∀ θ y, y ∈ ball (0 : Space) r →
    (let g := gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) y
     ‖g‖ + ε ≤ 1 - ⟪g, y⟫_ℝ) ∧
    w₀ ≤ phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, y))
  (R : ℝ)

/-- The core cosine of the frozen symbols is continuously differentiable off the axis inside the
unit ball. -/
theorem frozen_regular_core {x : RayT} (hp : x.1 ∈ torusPhaseSet)
    (hx : x.2.1 ∈ closedBall (0 : Space) R) (hx₀ : x.2.1 ≠ 0) (hx₁ : ‖x.2.1‖ < 1)
    (hζ : x.2.2 ≠ 0) :
    let L := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hm hε hmε hw₀ hf h₁ h₂ hgeom R
    ContDiffAt ℝ 1 (L.pathCosine pathCoreCoordinate) x := by
  intro L
  refine L.contDiffAt_pathCosine hp hx hζ (contDiffAt_pathCoreCoordinate hx₀ hx₁) fun h ↦ ?_
  have hi := GraphJoinPlateauLimitSymbols.inner_pathGradient pathCoreCoordinate (x.1, x.2.1) x.2.1
  rw [h, inner_zero_left, (hasFDerivAt_pathCoreCoordinate (z := (x.1, x.2.1)) hx₀ hx₁).2,
    real_inner_self_eq_norm_sq] at hi
  have hn : 0 < ‖x.2.1‖ := norm_pos_iff.mpr hx₀
  have hs : 0 < 1 - ‖x.2.1‖ ^ 2 := sub_pos.mpr (pow_lt_one₀ hn.le hx₁ two_ne_zero)
  exact (show (0 : ℝ) < (1 - ‖x.2.1‖ ^ 2)⁻¹ * (‖x.2.1‖⁻¹ * ‖x.2.1‖ ^ 2) by positivity).ne hi

/-- The outer cosine of the frozen symbols is continuously differentiable where the clock of the
outer coordinate is within one half of one. `glued_outer_clock_le` supplies this condition on the
closed outer region of the glued base when `pathOuterError ≤ 1 / 2`. -/
theorem frozen_regular_outer {x : RayT} (hp : x.1 ∈ torusPhaseSet) (hRq : R ≤ q)
    (hx : x.2.1 ∈ closedBall (0 : Space) R) (hx₀ : x.2.1 ≠ 0) (hζ : x.2.2 ≠ 0) :
    let L := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hm hε hmε hw₀ hf h₁ h₂ hgeom R
    let ro := pathOuterCoordinate (pathFrozenPhase eG L₁ L₂ base corr)
    |L.pathClock ro (x.1, x.2.1) - 1| ≤ 1 / 2 → ContDiffAt ℝ 1 (L.pathCosine ro) x := by
  intro L ro hc
  refine L.contDiffAt_pathCosine hp hx hζ (contDiffAt_pathOuterCoordinate hx₀
    (((contDiff_pathFrozenPhase eG hf h₁ h₂).of_le (by norm_num)).contDiffAt)) fun h ↦ ?_
  obtain ⟨θ, h'⟩ := frozen_outer_clock_and_length eG rate δ hq hqr hL₁ hL₂ hm hε hmε hw₀ hf
    h₁ h₂ hgeom R hp
  have hsq : L.pathGradientSq ro (x.1, x.2.1) = (2 - L.pathClock ro (x.1, x.2.1)) ^ 2 :=
    (h' _ (closedBall_subset_closedBall hRq hx) hx₀).2.1
  rw [GraphJoinPlateauLimitSymbols.pathGradientSq, h, inner_zero_right] at hsq
  have hpos : 0 < 2 - L.pathClock ro (x.1, x.2.1) := by linarith only [(abs_le.mp hc).2]
  exact (pow_pos hpos 2).ne hsq

end Frozen

/-- On the overlap between the null coordinates `K` and `3 K / 4` the cutoff moves with speed at
most `Cχ / α`, where `Cχ` depends only on the bound of the controls. The motion hypothesis is the
first equation of (7.25), proved for the glued base in `glued_core_motion_le`, and the lower bound
`α ≤ 1 - v_b²` is the one of the radial background. -/
theorem exists_overlap_cutoff_le {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ Cχ ≥ (0 : ℝ), ∀ {α L K : ℝ}, 0 < α → 0 < L → 0 < K → α * L * K ≤ 1 / 2 →
      let a := interiorSimilarityRadius α L K
      let b := interiorSimilarityRadius α L (3 * K / 4)
      ∀ (q Z : RayT), ‖q.2.1‖ ∈ Icc a b → ∀ {u n v E : ℝ}, u ∈ Icc (0 : ℝ) 1 → α ≤ 1 - u ^ 2 →
        |n| ≤ 1 → |v| ≤ C₀ → E ≤ 1 →
        |(1 - u ^ 2) * fderiv ℝ graphBandHyperbolicRadius q Z - (n - v * u)| ≤ E →
        |fderiv ℝ (graphBandCoreWeight a b) q Z| ≤ Cχ / α := by
  obtain ⟨S, hS₀, hS⟩ := exists_abs_fderiv_coreWeight_le
  refine ⟨S * 8 * (2 + C₀), by positivity, ?_⟩
  intro α L K hα hL hK hscale a b q Z hq u n v E hu hgap hn hv hE hmotion
  obtain ⟨hab, hwidth⟩ := overlap_width_ratio_le hα hL hK
  have ha : 0 < a := div_pos (by linarith only [hscale]) (by positivity)
  have hb : b < 1 := interiorSimilarityRadius_lt_one hα hL (by positivity)
  set D := fderiv ℝ graphBandHyperbolicRadius q Z with hD
  have hvu : |v * u| ≤ C₀ := by
    rw [abs_mul, abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_right (abs_nonneg v) hu.2).trans hv
  have h1 : |(1 - u ^ 2) * D| ≤ 2 + C₀ := by
    have h := abs_add_le ((1 - u ^ 2) * D - (n - v * u)) (n - v * u)
    rw [sub_add_cancel] at h
    linarith only [h, abs_sub n (v * u), hvu, hn, hE, hmotion]
  have h2 : |D| ≤ (2 + C₀) / α := by
    rw [le_div_iff₀ hα]
    rw [abs_mul, abs_of_pos (hα.trans_le hgap)] at h1
    linarith only [h1, mul_le_mul_of_nonneg_right hgap (abs_nonneg D)]
  refine (hS a b hab q Z (norm_pos_iff.mp (ha.trans_le hq.1)) hq.1 ha.le (hq.2.trans_lt hb) _
    h2).trans ?_
  calc _ ≤ S * 8 * ((2 + C₀) / α) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwidth hS₀) (by positivity)
    _ = _ := by ring

end NLW
