module

public import NLW.Acoustic.VanishCloseRayGeomSeed
public import NLW.Acoustic.VanishClosePathEstRegular
public import NLW.Acoustic.VanishClosePathEstOuter
public import NLW.Acoustic.VanishClosePathEstOverlap
public import NLW.Acoustic.VanishCloseReadoutPaths

import NLW.Acoustic.BaseFamilyInteriorEquation
import NLW.Acoustic.VanishCloseSlopeFields
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Outer and overlap fields of the path estimates for the glued seed

(7.12) and (7.17) (of which only `b = 1 + O(α)` is proved here): the fields of
`VanishClosePathEstimates` on the closed outer region and on the overlap, for the frozen symbols of
a glued seed `RayGeomSeed`. All bounds of the profile come from Theorem 2.

* `rayGeomClockError`: the bound for `|b - 1|`.
* `frozen_outer_clock`, `frozen_outer_motion_regular`: `b = 1 + O(α)`, the outer motion and the
  regularity of the outer cosine.
* `frozen_overlap_fields`: comparison of the two cosines and of the two primitives.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

/-- The bound for `|b - 1|` in (7.18) with the constants of Theorem 2. -/
@[expose] def rayGeomClockError (α K C : ℝ) : ℝ := pathOuterError α K (1 / (C * K)) C C C

/-- The length of the overlap in the hyperbolic radius is at most one. -/
theorem rayGeom_overlap_length_le {α L K : ℝ} (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) :
    vanishCloseHyperbolic (interiorSimilarityRadius α L (3 * K / 4)) -
      vanishCloseHyperbolic (interiorSimilarityRadius α L K) ≤ 1 := by
  have hK₃ : 0 < 3 * K / 4 := by positivity
  rw [vanishCloseHyperbolic_interiorSimilarityRadius hα hL hK₃,
    vanishCloseHyperbolic_interiorSimilarityRadius hα hL hK, radialXi_eq_neg_log_div_two hα hL hK₃,
    radialXi_eq_neg_log_div_two hα hL hK]
  have h₁ : 0 < α * L * K := by positivity
  have e : α * L * K = 4 / 3 * (α * L * (3 * K / 4)) := by ring
  have h₂ : Real.log (α * L * K) = Real.log (4 / 3) + Real.log (α * L * (3 * K / 4)) := by
    rw [e, Real.log_mul (by norm_num) (by positivity)]
  have h₃ : Real.log (4 / 3) ≤ 4 / 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  linarith only [h₂, h₃]

section Frozen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  (eG : E ≃L[ℝ] (ℝ × ℝ) × Space) (rate : Angles) {L₁ L₂ : ℝ} (δ : ℝ)
  {margin q r : ℝ} {base : E → ℝ} {corr : ℕ → E → ℝ} (hq : 0 < q) (hqr : q < r)
  (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) {η w₀ : ℝ} (hmar : 0 < margin) (hη : 0 ≤ η)
  (hmη : margin ≤ η ^ 2) (hw₀ : 0 < w₀)
  (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    ContDiff ℝ (2 + 1 : ℕ) (trialGraphCoefficient base corr i))
  (h₁ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    Periodic (trialGraphCoefficient base corr i) (eG.symm ((L₁, 0), 0)))
  (h₂ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    Periodic (trialGraphCoefficient base corr i) (eG.symm ((0, L₂), 0)))
  (hgeom : ∀ θ y, y ∈ ball (0 : Space) r →
    (let g := gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) y
     ‖g‖ + η ≤ 1 - ⟪g, y⟫_ℝ) ∧
    w₀ ≤ phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, y))
  (R : ℝ) {ι : Type*} {n : ℕ} {α L K ε Λ d C c : ℝ}
  {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))} {g : ℝ → ℝ}
  {fb : Angles × Space → ℝ} {Gc : Seed → ℝ}
  (hs : RayGeomSeed n α L K ε Λ d C c rate center g fb Gc)
  (hbase : base ∘ eG.symm = graphTrialGluedBase α L K ε (hyperboloidReferenceHeight g) fb Gc)
  (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2)
  (hC : 1 ≤ C) (hΛ : 1 ≤ Λ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hK₂ : 2 ≤ K) (hαC : α * C ≤ 1 / 2)
  (hcone : q ≤ fullConeSimilarityRadius α L) (hRq : R ≤ q)
  (hsm : α * (K * C ^ 2 + 4 * C ^ 2) ≤ 1 / (C * K))

include hs hbase hα hL hK hscale hC hΛ hε hε₁ hK₂ hαC hcone hRq hsm

/-- (7.18): `b = 1 + O(α)` on the closed outer region. -/
theorem frozen_outer_clock {x : RayT} (hp : x.1 ∈ torusPhaseSet)
    (hx : x.2.1 ∈ closedBall (0 : Space) R) (hxa : interiorSimilarityRadius α L K ≤ ‖x.2.1‖) :
    let Ls := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R
    |Ls.pathClock (pathOuterCoordinate (pathFrozenPhase eG L₁ L₂ base corr)) (x.1, x.2.1) - 1| ≤
      rayGeomClockError α K C := by
  have hC₀ : 0 < C := one_pos.trans_le hC
  have hαL : α * L < 1 := by
    have h := mul_le_mul_of_nonneg_left hK₂ (mul_pos hα hL).le
    linarith only [h, hscale, mul_pos hα hL]
  exact glued_outer_clock_le eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R hRq hbase hα
    hL hαL hscale (by linarith only [hK₂]) (by positivity) hC₀.le hsm hcone hs.matching
    (fun θ κ hκ ang ↦ (hs.outer_budget hC hΛ hε hε₁ hK₂ hα.le hαC θ hκ ang).1)
    (fun θ κ hκ ang ↦ (hs.outer_budget hC hΛ hε hε₁ hK₂ hα.le hαC θ hκ ang).2) hp hx hxa

/-- The first equation of (7.12) over a box of magnitudes, and the regularity of the outer cosine.
-/
theorem frozen_outer_motion_regular (herr : rayGeomClockError α K C ≤ 1 / 2) {C₀ lo hi : ℝ}
    (hlo : 0 < lo) :
    let Ls := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R
    let f := pathFrozenPhase eG L₁ L₂ base corr
    let no := Ls.pathCosine (pathOuterCoordinate f)
    let a := interiorSimilarityRadius α L K
    (∀ x ∈ vanishCloseTorusBox Ls lo hi, a ≤ ‖x.2.1‖ → ContDiffAt ℝ 1 no x) ∧
    ∀ x ∈ vanishCloseTorusBox Ls lo hi, a ≤ ‖x.2.1‖ → ∀ v, |v| ≤ C₀ →
      |fderiv ℝ (graphBandOuterPrimitive f) x (torusRayVelocity Ls.k Ls.mom Ls.Ω δ x v) + v -
        no x| ≤ (1 + C₀) * rayGeomClockError α K C := by
  intro Ls f no a
  have ha : 0 < a := div_pos (by linarith only [hscale]) (by positivity)
  refine ⟨fun x hx hxa ↦ ?_, fun x hx hxa v hv ↦ ?_⟩
  all_goals
    obtain ⟨hp, hxR, hζ⟩ := vanishCloseTorusBox_base hlo hx
    have hx₀ : x.2.1 ≠ 0 := norm_pos_iff.mp (ha.trans_le hxa)
    have hclock := frozen_outer_clock eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R hs
      hbase hα hL hK hscale hC hΛ hε hε₁ hK₂ hαC hcone hRq hsm hp hxR hxa
  · exact frozen_regular_outer eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R hp hRq hxR
      hx₀ hζ (hclock.trans herr)
  · exact frozen_outer_motion_le eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R hp hRq
      hxR hx₀ hζ hclock (herr.trans (by norm_num)) δ v hv

/-- The two cosines and the two primitives on the overlap `3 K / 4 ≤ κ ≤ K`. -/
theorem frozen_overlap_fields (hα₁ : α ≤ 1 / 1028) (herr : rayGeomClockError α K C ≤ 1 / 2)
    {B : ℝ} (hB : ε ^ n ≤ B) (hBr : ε ^ n * ‖rate‖ ≤ B) (hsmall : ε * B ≤ 1 / 6) {c₄ lo hi : ℝ}
    (hlo : 0 < lo) (hc₄ : 0 < c₄) (hc₄' : c₄ ≤ 1 / 2) :
    let Ls := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R
    let f := pathFrozenPhase eG L₁ L₂ base corr
    let a := interiorSimilarityRadius α L K
    let b := interiorSimilarityRadius α L (3 * K / 4)
    let x₀ := vanishCloseHyperbolic a
    ∀ x ∈ vanishCloseTorusBox Ls lo hi, ‖x.2.1‖ ∈ Icc a b →
      |Ls.pathCosine pathCoreCoordinate x - Ls.pathCosine (pathOuterCoordinate f) x| ≤
        8 * (√α * (ε * B)) ∧
      |graphRayCorePrimitive (deriv g) c₄ x₀ (2 * (x₀ - g x₀)) (vanishCloseHyperbolic ‖x.2.1‖) -
        graphBandOuterPrimitive f x| ≤ (2 * 514 ^ 2 + 2) * (α ^ 2 + α * ε / 2) := by
  intro Ls f a b x₀ x hx hxab
  obtain ⟨hp, hxR, hζ⟩ := vanishCloseTorusBox_base hlo hx
  have hB₀ : 0 ≤ B := (pow_nonneg hε n).trans hB
  have hK₃ : 0 < 3 * K / 4 := by positivity
  have hb : b < interiorSimilarityRadius α L (K / 2) :=
    interiorSimilarityRadius_lt hα hL (half_pos hK) (by linarith only [hK])
  have hb₁ : b < 1 := interiorSimilarityRadius_lt_one hα hL hK₃
  have hab : a < b := (overlap_width_ratio_le hα hL hK).1
  have hα' : α ≤ 1 := hα₁.trans (by norm_num)
  have ha : 0 < a := div_pos (by linarith only [hscale]) (by positivity)
  have hx₀ : x.2.1 ≠ 0 := norm_pos_iff.mp (ha.trans_le hxab.1)
  have hg : ContDiff ℝ 2 g := hs.smooth.of_le (by simp)
  have hclock := frozen_outer_clock eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R hs
    hbase hα hL hK hscale hC hΛ hε hε₁ hK₂ hαC hcone hRq hsm hp hxR hxab.1
  have hspeed := hs.speed_overlap hα hα₁ hL hK hscale
  have hmono : x₀ ≤ vanishCloseHyperbolic b := vanishCloseHyperbolic_mono ha.le hab.le hb₁
  refine ⟨glued_overlap_cosine_le eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R hRq
    hbase hα hα' hL hK hscale hε hB₀ hsmall hg (fun ξ hξ ↦ (hs.speed_gap hα hα' hξ).2)
    hs.matching hb
    (fun θ y hy ↦ hs.ball_budget hB hBr θ hy) hp hxR hx₀ hxab.2 hζ (hclock.trans herr), ?_⟩
  have h := glued_overlap_primitive_le eG h₁ h₂ hL₁ hL₂ hbase hα hL hK hscale hε hg hs.matching
    (B₀ := 1) (Bv := 514) ha.le hb hc₄ hc₄' ⟨le_rfl, hmono⟩ (fun ξ hξ ↦ (hspeed ξ hξ.1).1)
    (fun ξ hξ ↦ (hspeed ξ hξ.1).2)
    (fun θ y _ hy ↦ (hs.ball θ y hy).1.trans (pow_le_one₀ hε hε₁)) hp hxab
  refine h.trans ?_
  have hlen := rayGeom_overlap_length_le hα hL hK
  have e₀ : 0 ≤ α ^ 2 + α * ε / 2 := by positivity
  rw [mul_one]
  refine mul_le_mul_of_nonneg_right ?_ e₀
  linarith only [hlen]

end Frozen

end NLW
