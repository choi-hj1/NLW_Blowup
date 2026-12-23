module

public import NLW.Acoustic.VanishCloseRayGeomPathBudget
public import NLW.Acoustic.VanishCloseRayGeomCoreFields
public import NLW.Acoustic.VanishCloseRayGeomBox
public import NLW.Acoustic.VanishCloseRayGeomFields
public import NLW.Acoustic.VanishCloseRayGeomFrozen

import NLW.Acoustic.VanishCloseSlopeFields
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Assembly of the path estimates for the glued seed

Proposition 7.1, class (i): the structure `VanishClosePathEstimates` for the frozen symbols of a
glued seed `RayGeomSeed`, from the smallness conditions `RayGeomPathBudget`, the two slope fields of
the core and the three outer fields (the packet, Lemma 7.5 and the outer slope).

* `RayGeomSeed.phaseData`: the frozen symbols with the outer profile of the seed.
* `rayGeom_pathFields_of_fields`: the pointwise estimates over a box of arbitrary ratio.
* `rayGeom_pathEstimates_of_fields`: the assembly, with the exclusion of tangency over the box.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

section Frozen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  (eG : E ≃L[ℝ] (ℝ × ℝ) × Space) (rate : Angles) {L₁ L₂ : ℝ} (δ : ℝ)
  {margin q r : ℝ} {base : E → ℝ} {corr : ℕ → E → ℝ} (hq : 0 < q) (hqr : q < r)
  (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) {η w₀ : ℝ} (hmar : 0 < margin) (hη : 0 < η)
  (hmη : margin ≤ η ^ 2) (hw₀ : 0 < w₀)
  (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    ContDiff ℝ (2 + 1 : ℕ) (trialGraphCoefficient base corr i))
  (h₁ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    Periodic (trialGraphCoefficient base corr i) (eG.symm ((L₁, 0), 0)))
  (h₂ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    Periodic (trialGraphCoefficient base corr i) (eG.symm ((0, L₂), 0)))
  (hgeom : ∀ θ y, y ∈ Metric.ball (0 : Space) r →
    (let g := gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) y
     ‖g‖ + η ≤ 1 - ⟪g, y⟫_ℝ) ∧
    w₀ ≤ phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, y))
  (R : ℝ) {ι : Type*} {n : ℕ} {α L K ε Λ d C c : ℝ}
  {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))} {g : ℝ → ℝ}
  {fb : Angles × Space → ℝ} {Gc : Seed → ℝ}
  (hs : RayGeomSeed n α L K ε Λ d C c rate center g fb Gc)
  (hbase : base ∘ eG.symm = graphTrialGluedBase α L K ε (hyperboloidReferenceHeight g) fb Gc)

include hs hbase

/-- The frozen symbols of the glued base are the acoustic symbols of the frozen phase, whose outer
profile satisfies Theorem 2. -/
theorem RayGeomSeed.phaseData (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2)
    (hRq : R < q) (hcone : q ≤ fullConeSimilarityRadius α L) :
    RayGeomPhaseData
      (graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη.le hmη hw₀ hf h₁ h₂ hgeom R)
      (pathFrozenPhase eG L₁ L₂ base corr) q α L K ε Λ d C c rate center Gc where
  symbols := graphJoinFrozenSymbols_rayGeomSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂
    hgeom R
  radius_lt := hRq
  cone := hRq.le.trans hcone
  chart := pathFrozenPhase_outerChart eG rate hL₁ hL₂ h₁ h₂ hbase hα hL hscale hK hs.matching
  bounds := hs.phase
  separated := hs.separated

/-- Proposition 7.1, class (i): the pointwise estimates for the frozen symbols of the glued seed on
a box of magnitudes, for controls bounded by `C₀`. The slopes of the two cosines are inputs here;
they are proved in `eventually_core_slope_fields` and `RayGeomPhaseData.outer_slope`. -/
theorem rayGeom_pathFields_of_fields (hα : 0 < α) (hC : 1 ≤ C) (hΛ : 1 ≤ Λ) (hR : 0 ≤ R)
    (hRq : R < q) (hcone : q ≤ fullConeSimilarityRadius α L) {B C₀ n₀ c₄ Cχ lo hi : ℝ}
    (hlo : 0 < lo) (hC₀ : 0 ≤ C₀) (hn₀ : 0 < n₀) (hn₁ : n₀ ≤ 1 / 20) (hn₂ : 20 * C₀ * n₀ ≤ 1)
    (hc₄ : 0 < c₄) (hc₄' : c₄ ≤ 1 / 4) (hc₄n : C₀ * c₄ ≤ n₀ / 4) (hCχ : 0 ≤ Cχ)
    (hB : ε ^ n ≤ B) (hBr : ε ^ n * ‖rate‖ ≤ B)
    (hb : RayGeomPathBudget α L K ε B C C₀ n₀ c₄ Cχ)
    (hcut : ∀ {α L K : ℝ}, 0 < α → 0 < L → 0 < K → α * L * K ≤ 1 / 2 →
      let a := interiorSimilarityRadius α L K
      let b := interiorSimilarityRadius α L (3 * K / 4)
      ∀ (q Z : RayT), ‖q.2.1‖ ∈ Icc a b → ∀ {u n v E : ℝ}, u ∈ Icc (0 : ℝ) 1 → α ≤ 1 - u ^ 2 →
        |n| ≤ 1 → |v| ≤ C₀ → E ≤ 1 →
        |(1 - u ^ 2) * fderiv ℝ graphBandHyperbolicRadius q Z - (n - v * u)| ≤ E →
        |fderiv ℝ (graphBandCoreWeight a b) q Z| ≤ Cχ / α) :
    let Ls := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη.le hmη hw₀ hf h₁ h₂ hgeom R
    let f := pathFrozenPhase eG L₁ L₂ base corr
    let nc := Ls.pathCosine pathCoreCoordinate
    let no := Ls.pathCosine (pathOuterCoordinate f)
    let a := interiorSimilarityRadius α L K
    let b := interiorSimilarityRadius α L (3 * K / 4)
    (∀ x ∈ vanishCloseTorusBox Ls lo hi, x.2.1 ≠ 0 → ‖x.2.1‖ ≤ b → ∀ v, |v| ≤ C₀ →
      |nc x| ≤ 2 * n₀ → 1 / 32 ≤ fderiv ℝ nc x (torusRayVelocity Ls.k Ls.mom Ls.Ω δ x v)) →
    (∀ x ∈ vanishCloseTorusBox Ls lo hi, ‖x.2.1‖ ∈ Icc a b → ∀ v, |v| ≤ C₀ →
      |nc x| ≤ 2 * n₀ → 3 * L * K / (64 * 514 ^ 2) / α ≤
        fderiv ℝ nc x (torusRayVelocity Ls.k Ls.mom Ls.Ω δ x v)) →
    (∀ x ∈ rayGeomPacket α L, b < ‖x.2.1‖) →
    (∀ x ∈ vanishCloseTorusBox Ls lo hi, a ≤ ‖x.2.1‖ → x ∉ rayGeomPacket α L →
      DifferentiableAt ℝ no x → ∀ v, |v| ≤ C₀ → |no x| ≤ 1 / 4 → 6 * C₀ * |no x| ≤ 1 →
        1 / (128 * C ^ 2) / α ≤ fderiv ℝ no x (torusRayVelocity Ls.k Ls.mom Ls.Ω δ x v)) →
    ∃ ξ₀, Nonempty (RayGeomPathFields Ls δ C₀ lo hi f (deriv g) nc no (rayGeomPacket α L)
      α a b c₄ ξ₀ n₀) := by
  intro Ls f nc no a b hslope hslopeα hpacket houter
  have hL := hb.L_pos
  have hK : 0 < K := two_pos.trans_le hb.two_le_K
  have hαL : 0 < α * L := mul_pos hα hL
  have ha : 0 < a := div_pos (by linarith only [hb.scale]) (by positivity)
  have hab : a < b := (overlap_width_ratio_le hα hL hK).1
  have hb₁ : b < 1 := interiorSimilarityRadius_lt_one hα hL (by positivity)
  have hspeed := hs.speed_overlap hα hb.α_le hL hK hb.scale
  have hξa : 0 ≤ vanishCloseHyperbolic a := vanishCloseHyperbolic_nonneg ha.le (hab.trans hb₁)
  obtain ⟨ξ₀, -, hξ₀, hlow, hhigh⟩ := exists_radial_speed_threshold hα
    (by linarith only [hb.α_le]) hs.speed_continuous hs.speed_zero hs.ode hs.range hc₄ hξa
    (lt_of_lt_of_le (by linarith only [hc₄']) (hspeed _ le_rfl).1)
  obtain ⟨hmotion, hweight⟩ := frozen_core_motion_cutoff eG rate δ hq hqr hL₁ hL₂ hmar hη.le hmη hw₀
    hf h₁ h₂ hgeom R hs hbase hα hb.α_le hL hK hb.scale hb.ε_nonneg hB hBr hRq.le hb.correction hlo
    (hi := hi) hb.core hcut
  obtain ⟨hcenter, ρ, hρ, haxis⟩ := frozen_center_fields eG rate δ hq hqr hL₁ hL₂ hmar hη.le hmη hw₀
    hf h₁ h₂ hgeom R hs hbase hα hL hK hb.scale hb.ε_nonneg hB hBr hR hC₀ hb.center
  obtain ⟨hreg, houtmotion⟩ := frozen_outer_motion_regular eG rate δ hq hqr hL₁ hL₂ hmar hη.le hmη
    hw₀ hf h₁ h₂ hgeom R hs hbase hα hL hK hb.scale hC hΛ hb.ε_nonneg hb.ε_le hb.two_le_K hb.slow
    hcone hRq.le hb.clock_small hb.clock (C₀ := C₀) hlo (hi := hi)
  have hoverlap := frozen_overlap_fields eG rate δ hq hqr hL₁ hL₂ hmar hη.le hmη
    hw₀ hf h₁ h₂ hgeom R hs hbase hα hL hK hb.scale hC hΛ hb.ε_nonneg hb.ε_le hb.two_le_K hb.slow
    hcone hRq.le hb.clock_small hb.α_le hb.clock hB hBr hb.correction hlo (hi := hi) hc₄
    (hc₄'.trans (by norm_num))
  have hb₀ : ∀ x ∈ vanishCloseTorusBox Ls lo hi, x.1 ∈ torusPhaseSet ∧
      x.2.1 ∈ closedBall (0 : Space) R ∧ x.2.2 ≠ 0 := fun x hx ↦ vanishCloseTorusBox_base hlo hx
  have hB₀ : 0 ≤ B := (pow_nonneg hb.ε_nonneg n).trans hB
  have hΔ := hb.distance
  have hγ₁ : 0 < 1 / (128 * C ^ 2) := by positivity
  have hγ₂ : 0 < 3 * L * K / (64 * 514 ^ 2) := by positivity
  refine ⟨ξ₀, ⟨
    { E := 7 * (1 + C₀) * (ε * B / 2)
      Eo := (1 + C₀) * rayGeomClockError α K C
      γ₀ := 1 / 32
      γ := min (1 / (128 * C ^ 2)) (3 * L * K / (64 * 514 ^ 2))
      Δ := 8 * (√α * (ε * B))
      Cχ := Cχ
      Cm := 2 * 514 ^ 2 + 2
      B := 514
      e₀ := α * ε / 2
      x₀ := vanishCloseHyperbolic a
      F₀ := 2 * (vanishCloseHyperbolic a - g (vanishCloseHyperbolic a))
      e := 1 / 8
      e' := 1 / 4
      τ := 1 / 4
      ρ := min ρ a
      smooth_phase := (contDiff_pathFrozenPhase eG hf h₁ h₂).of_le (by norm_num)
      continuous_speed := hs.speed_continuous
      α_pos := hα
      a_pos := ha
      a_lt := hab
      b_lt := hb₁
      c_pos := hc₄
      c_lt := by linarith only [hc₄']
      n₀_pos := hn₀
      γ₀_pos := by norm_num
      γ_pos := lt_min hγ₁ hγ₂
      Δ_nonneg := by have := hb.ε_nonneg; positivity
      Cχ_nonneg := hCχ
      threshold := hξ₀
      speed_low := hlow
      speed_high := fun ξ hξ _ ↦ hhigh ξ hξ
      low_budget := by
        have h := hb.core_low
        have h' : n₀ * c₄ ≤ n₀ := mul_le_of_le_one_right hn₀.le (by linarith only [hc₄'])
        linarith only [h, h', hc₄n]
      core_budget := by
        rw [div_le_iff₀ hc₄]
        have h := hb.core_low
        have h' := mul_pos hn₀ hc₄
        linarith only [h, h']
      outer_budget := hb.outer
      patch_budget := hb.patch
      cosine_budget := hb.cutoff
      regular_core := fun x hx hx₀ hxb ↦ frozen_regular_core eG rate δ hq hqr hL₁ hL₂ hmar hη.le hmη
        hw₀ hf h₁ h₂ hgeom R (hb₀ x hx).1 (hb₀ x hx).2.1 hx₀ (hxb.trans_lt hb₁) (hb₀ x hx).2.2
      regular_outer := hreg
      core_motion := hmotion
      outer_motion := houtmotion
      core_slope := fun x hx hx₀ hxb v hv hn ↦
        hslope x hx hx₀ hxb v hv (hn.trans (by linarith only [hΔ]))
      core_slope_overlap := fun x hx hxab v hv hn ↦
        (div_le_div_of_nonneg_right (min_le_right _ _) hα.le).trans
          (hslopeα x hx hxab v hv (hn.trans (by linarith only [hΔ])))
      outer_slope := fun x hx hxa hxp v hv hn ↦ by
        have hn' : |no x| ≤ 2 * n₀ := hn.trans (by linarith only [hΔ])
        have h := mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ 6 * C₀)
        exact (div_le_div_of_nonneg_right (min_le_left _ _) hα.le).trans
          (houter x hx hxa hxp ((hreg x hx hxa).differentiableAt one_ne_zero) v hv
            (hn'.trans (by linarith only [hn₁])) (by linarith only [h, hn₂]))
      overlap_speed := fun x hx hxab ↦ by
        have h := hspeed _ (vanishCloseHyperbolic_mono ha.le hxab.1 (hxab.2.trans_lt hb₁))
        exact ⟨h.1, h.2, Ls.abs_pathCosine_le_one (hb₀ x hx).1 (hb₀ x hx).2.1
          (fun u v ↦ graphJoinFrozenSymbols_metric_symm eG rate δ hq hqr hL₁ hL₂ hmar hη.le hmη hw₀
            hf h₁ h₂ hgeom R (hb₀ x hx).1 (closedBall_subset_closedBall hRq.le (hb₀ x hx).2.1) u v)
          _, (hoverlap x hx hxab).1⟩
      overlap_primitive := fun x hx hxab ↦ (hoverlap x hx hxab).2
      overlap_cutoff := hweight
      packet_outer := hpacket
      ρ_pos := lt_min hρ ha
      ρ_le := min_le_right _ _
      τ_nonneg := by norm_num
      cone_lt := by norm_num
      cone_budget := by linarith only [hn₁]
      cone := hcenter
      axis_cosine := fun x hx hx₀ hxρ ↦ haxis x (hb₀ x hx).1 hx₀ (hb₀ x hx).2.2
        (hxρ.trans_le (min_le_left _ _)) }⟩⟩

/-- Proposition 7.1, class (i): all the fields of `VanishClosePathEstimates` for the frozen symbols
of the glued seed on a box of magnitudes, for controls bounded by `C₀`. The slopes of the two
cosines and the exclusion of tangency are inputs here; they are proved in
`eventually_core_slope_fields` and `exists_eventually_box_outer_fields`. -/
theorem rayGeom_pathEstimates_of_fields (hα : 0 < α) (hC : 1 ≤ C) (hΛ : 1 ≤ Λ) (hR : 0 ≤ R)
    (hRq : R < q) (hcone : q ≤ fullConeSimilarityRadius α L) {B C₀ n₀ c₄ Cχ lo hi : ℝ}
    (hlo : 0 < lo) (hC₀ : 0 ≤ C₀) (hn₀ : 0 < n₀) (hn₁ : n₀ ≤ 1 / 20) (hn₂ : 20 * C₀ * n₀ ≤ 1)
    (hc₄ : 0 < c₄) (hc₄' : c₄ ≤ 1 / 4) (hc₄n : C₀ * c₄ ≤ n₀ / 4) (hCχ : 0 ≤ Cχ)
    (hB : ε ^ n ≤ B) (hBr : ε ^ n * ‖rate‖ ≤ B)
    (hb : RayGeomPathBudget α L K ε B C C₀ n₀ c₄ Cχ)
    (hcut : ∀ {α L K : ℝ}, 0 < α → 0 < L → 0 < K → α * L * K ≤ 1 / 2 →
      let a := interiorSimilarityRadius α L K
      let b := interiorSimilarityRadius α L (3 * K / 4)
      ∀ (q Z : RayT), ‖q.2.1‖ ∈ Icc a b → ∀ {u n v E : ℝ}, u ∈ Icc (0 : ℝ) 1 → α ≤ 1 - u ^ 2 →
        |n| ≤ 1 → |v| ≤ C₀ → E ≤ 1 →
        |(1 - u ^ 2) * fderiv ℝ graphBandHyperbolicRadius q Z - (n - v * u)| ≤ E →
        |fderiv ℝ (graphBandCoreWeight a b) q Z| ≤ Cχ / α) :
    let Ls := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη.le hmη hw₀ hf h₁ h₂ hgeom R
    let f := pathFrozenPhase eG L₁ L₂ base corr
    let nc := Ls.pathCosine pathCoreCoordinate
    let no := Ls.pathCosine (pathOuterCoordinate f)
    let a := interiorSimilarityRadius α L K
    let b := interiorSimilarityRadius α L (3 * K / 4)
    (∀ x ∈ vanishCloseTorusBox Ls lo hi, x.2.1 ≠ 0 → ‖x.2.1‖ ≤ b → ∀ v, |v| ≤ C₀ →
      |nc x| ≤ 2 * n₀ → 1 / 32 ≤ fderiv ℝ nc x (torusRayVelocity Ls.k Ls.mom Ls.Ω δ x v)) →
    (∀ x ∈ vanishCloseTorusBox Ls lo hi, ‖x.2.1‖ ∈ Icc a b → ∀ v, |v| ≤ C₀ →
      |nc x| ≤ 2 * n₀ → 3 * L * K / (64 * 514 ^ 2) / α ≤
        fderiv ℝ nc x (torusRayVelocity Ls.k Ls.mom Ls.Ω δ x v)) →
    (∀ x ∈ rayGeomPacket α L, b < ‖x.2.1‖) →
    (∀ (Cp : ℝ) (y : ℝ → RayT) (v : ℝ → ℝ),
      single_band_admissible_path (vanishCloseTorusBox Ls lo hi) (fun x ↦ Ls.k x / lo) Cp C₀
        (torusRayVelocity Ls.k Ls.mom Ls.Ω δ) y v →
        ∀ t, y t ∈ rayGeomPacket α L → 1 / 2 < |no (y t)|) →
    (∀ x ∈ vanishCloseTorusBox Ls lo hi, a ≤ ‖x.2.1‖ → x ∉ rayGeomPacket α L →
      DifferentiableAt ℝ no x → ∀ v, |v| ≤ C₀ → |no x| ≤ 1 / 4 → 6 * C₀ * |no x| ≤ 1 →
        1 / (128 * C ^ 2) / α ≤ fderiv ℝ no x (torusRayVelocity Ls.k Ls.mom Ls.Ω δ x v)) →
    ∃ ξ₀, Nonempty (VanishClosePathEstimates Ls δ C₀ lo hi f (deriv g) nc no (rayGeomPacket α L)
      α a b c₄ ξ₀ n₀) := by
  intro Ls f nc no a b hslope hslopeα hpacket htan houter
  obtain ⟨ξ₀, ⟨D⟩⟩ := rayGeom_pathFields_of_fields eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁
    h₂ hgeom R hs hbase hα hC hΛ hR hRq hcone hlo hC₀ hn₀ hn₁ hn₂ hc₄ hc₄' hc₄n hCχ hB hBr hb hcut
    hslope hslopeα hpacket houter
  exact ⟨ξ₀, ⟨D.toEstimates fun Cp y v hy t ht ↦
    lt_trans (by linarith only [hn₁]) (htan Cp y v hy t ht)⟩⟩

end Frozen

end NLW
