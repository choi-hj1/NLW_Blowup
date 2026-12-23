module

public import NLW.Acoustic.VanishCloseRayGeomOrient
public import NLW.Acoustic.VanishCloseRayGeomConfined
public import NLW.Acoustic.VanishCloseRayGeomBox
public import NLW.Acoustic.VanishCloseRayGeomWeighted

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Class (ii) states: orientation and weighted geometry from the class (i) fields

Proposition 7.1, class (ii). The orientation of the transversal low states follows from the
pointwise fields over a box of magnitudes and from the axis fields; the weighted geometry follows
from the bounds of Theorem 2 with (2.11). Both are conditional on the hypotheses and smallness
budgets of the theorems.

* `RayGeomPathFields.threshold_pos`: the escape threshold is positive.
* `exists_transverse_orientation`: the orientation.
* `RayGeomPhaseData.transverse_geometry`: the weighted geometry.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "RayR" => ResolvedRayPhase Space
local notation "Base" => TorusPhase × Space
local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

variable {R : ℝ}

/-- The hyperbolic radius is small at small radii. -/
theorem exists_vanishCloseHyperbolic_lt {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) :
    ∃ r₀ > 0, r₀ < 1 ∧ vanishCloseHyperbolic r₀ < ξ₀ := by
  have hc : ContinuousAt vanishCloseHyperbolic 0 := by
    have h₁ : ContinuousAt (fun r : ℝ ↦ (1 + r) / (1 - r)) 0 :=
      (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id)
        (by simp)
    exact (h₁.log (by simp)).div_const 2
  have h₀ : vanishCloseHyperbolic 0 = 0 := by simp [vanishCloseHyperbolic]
  have h₁ := hc.eventually (gt_mem_nhds (by rw [h₀]; exact hξ₀))
  have h₂ : ∀ᶠ r : ℝ in 𝓝[>] 0, vanishCloseHyperbolic r < ξ₀ ∧ r < 1 ∧ 0 < r := by
    filter_upwards [nhdsWithin_le_nhds h₁, nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one' ℝ)),
      self_mem_nhdsWithin] with r h₃ h₄ h₅
    exact ⟨h₃, h₄, h₅⟩
  obtain ⟨r, hr, hr₁, hr₂⟩ := h₂.exists
  exact ⟨r, hr₂, hr₁, hr⟩

/-- The escape threshold of the path estimates is positive, because the radial speed vanishes at the
center. -/
theorem RayGeomPathFields.threshold_pos {L : GraphJoinPlateauLimitSymbols R}
    {δ C₀ lo hi : ℝ} {f : Base → ℝ} {vb : ℝ → ℝ} {nc no : RayT → ℝ} {packet : Set RayT}
    {α a b c ξ₀ n₀ : ℝ} (D : RayGeomPathFields L δ C₀ lo hi f vb nc no packet α a b c ξ₀ n₀)
    (hvb : vb 0 = 0) : 0 < ξ₀ := by
  by_contra! h
  have hb : 0 < vanishCloseHyperbolic b := by
    have h₁ := vanishCloseHyperbolic_mono D.a_pos.le D.a_lt.le D.b_lt
    have h₂ : 0 < vanishCloseHyperbolic a := by
      have ha₁ : a < 1 := D.a_lt.trans D.b_lt
      refine div_pos (Real.log_pos ?_) two_pos
      rw [one_lt_div (by linarith only [ha₁])]
      linarith only [D.a_pos]
    linarith only [h₁, h₂]
  have hev : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), c ≤ vb ξ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hb)] with ξ h₁ h₂
    exact (D.speed_high ξ (h.trans_lt h₁) h₂.le).1
  have hlim := ge_of_tendsto ((D.continuous_speed.tendsto 0).mono_left nhdsWithin_le_nhds) hev
  rw [hvb] at hlim
  exact hlim.not_gt D.c_pos

/-- **The orientation of the transversal low states**, from the pointwise fields over a box which
contains their unit directions and from the axis fields. -/
theorem exists_transverse_orientation : ∃ τ₀ > 0, ∀ {R : ℝ} {L : GraphJoinPlateauLimitSymbols R}
    {δ C₀ lo hi : ℝ} {f : Base → ℝ} {vb : ℝ → ℝ} {α Ln a b c ξ₀ n₀ e τ ρ : ℝ},
    let nc := L.pathCosine pathCoreCoordinate
    let no := L.pathCosine (pathOuterCoordinate f)
    RayGeomPathFields L δ C₀ lo hi f vb nc no (rayGeomPacket α Ln) α a b c ξ₀ n₀ → vb 0 = 0 →
    RayGeomAxisFields L δ C₀ nc e (2 * n₀) τ ρ → 0 ≤ R → 0 < lo →
    (∀ N : ℝ, ∀ q ∈ vanishCloseLowStates L N, resolvedRayUnit q ∈ vanishCloseTorusBox L lo hi) →
    n₀ ≤ 1 / 20 → e < n₀ / 8 → 0 ≤ τ → τ ≤ τ₀ → τ ≤ n₀ / 8 → ∀ N : ℝ,
      Nonempty (ResolvedRayOrientation (rayGeomTransverseStates L f α Ln N (1 / 8))
        (resolvedRayVelocity L.k L.mom L.Ω δ) C₀) := by
  obtain ⟨τ₀, hτ₀, hpatch⟩ := exists_axis_patch
  refine ⟨τ₀, hτ₀, ?_⟩
  intro R L δ C₀ lo hi f vb α Ln a b c ξ₀ n₀ e τ ρ nc no D hvb hA hR hlo hbox hn₀ he hτ hττ hτn N
  have hn := D.n₀_pos
  obtain ⟨r₀, hr₀, hr₁, hr₂⟩ := exists_vanishCloseHyperbolic_lt (D.threshold_pos hvb)
  obtain ⟨ρ₁, hρ₁, -, hρa, hax⟩ := hpatch hA hR (e' := n₀ / 8) (n₀ := n₀) he
    (by linarith only [hn₀]) hτ hττ (by linarith only [hτn, hn]) (by linarith only [hτn, hn₀])
    (min (a / 2) r₀) (lt_min (half_pos D.a_pos) hr₀)
  have hdata : RayGeomOrientData L δ C₀ lo hi f vb nc no (rayGeomPacket α Ln) α a b c ξ₀ n₀ N
      (n₀ / 8) τ ρ₁ (rayGeomTransverseStates L f α Ln N (1 / 8)) :=
    { fields := D
      lo_pos := hlo
      subset := rayGeomTransverseStates_subset L f α Ln N (1 / 8)
      box := hbox N
      transversal := fun q hq hp ↦ lt_trans (by linarith only [hn₀]) (hq.2 hp)
      core_scale := fun r hr x ↦ pathCosine_torusRayFiberScale L pathCoreCoordinate hr x
      outer_scale := fun r hr x ↦ pathCosine_torusRayFiberScale L (pathOuterCoordinate f) hr x
      ρ₁_pos := hρ₁
      ρ₁_lt := (hρa.trans (min_le_left _ _)).trans_lt (half_lt_self D.a_pos)
      ρ₁_escape := (vanishCloseHyperbolic_mono hρ₁.le (hρa.trans (min_le_right _ _)) hr₁).trans_lt
        hr₂
      loss := by linarith only [hτn, hn]
      narrow := by
        have h := mul_le_mul hn₀ hn₀ hn.le (by norm_num)
        linarith only [h, hn₀, hn]
      axis := hax N }
  exact hdata.orientation

variable {ι : Type*} {S : GraphJoinPlateauLimitSymbols R} {f Zt : Base → ℝ}
  {q α L K ε Λ d C c C₁ η L₁ L₂ : ℝ} {rate : Angles}
  {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))} {Gc Zs : Seed → ℝ}

/-- The states over the closed ball lie strictly inside `κ > -1/4`. -/
theorem RayGeomPhaseData.kappa_gt (hd : RayGeomPhaseData S f q α L K ε Λ d C c rate center Gc)
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hcone : q ≤ fullConeSimilarityRadius α L)
    {y : Space} (hy : y ∈ closedBall (0 : Space) R) : -(1 / 4 : ℝ) < rayGeomKappa α L y := by
  have h₁ := (mem_closedBall_zero_iff.mp hy).trans_lt (hd.radius_lt.trans_le hcone)
  have hdo : 0 < 1 - α * L / 4 := by linarith only [hαL]
  have hαL₀ := mul_pos hα hL
  rw [fullConeSimilarityRadius, lt_div_iff₀ hdo] at h₁
  rw [rayGeomKappa_eq, lt_div_iff₀ (by positivity)]
  linarith only [h₁]

/-- **The weighted geometry of the transversal low states**, for every orientation on them, given
the phase data, the class (i) fields, the core loss `hcore` and the budgets `hw`, `hl`, `hb`. -/
theorem RayGeomPhaseData.transverse_geometry
    (hd : RayGeomPhaseData S f q α L K ε Λ d C c rate center Gc)
    (h : RayGeomRange α L K ε Λ C c K) (hcone : q ≤ fullConeSimilarityRadius α L)
    (hBα : 16 * (α * rayOuterConst C K ^ 3) ≤ 1) (hCε : C * ε ≤ 1)
    (hZ : RayPhasePrimitive (nullSphereRadius (α * L)) K ε η C C₁ L₁ L₂ rate Gc Zs)
    (hZt : RayGeomPrimitiveData S.Ω rate f Zt R α L K Gc Zs)
    {lo hi δ C₀ : ℝ} {vb : ℝ → ℝ} {nc : RayT → ℝ} {packet : Set RayT} {b c₄ ξ₀ n₀ : ℝ}
    (D : RayGeomPathFields S δ C₀ lo hi f vb nc (S.pathCosine (pathOuterCoordinate f)) packet α
      (interiorSimilarityRadius α L K) b c₄ ξ₀ n₀)
    (hbox : ∀ N : ℝ, ∀ q ∈ vanishCloseLowStates S N, resolvedRayUnit q ∈ vanishCloseTorusBox S lo hi)
    {N coreLoss b₁ b₂ : ℝ} (hC₁ : 0 ≤ C₁) (hη : 0 ≤ η) (hC₀ : 0 ≤ C₀) (hcoreLoss : 0 ≤ coreLoss)
    (hcore : ∀ x : RayR, x.1 ∈ torusPhaseSet → x.2.1 ∈ closedBall (0 : Space) R →
      ‖x.2.1‖ < interiorSimilarityRadius α L K → x.2.2.2 ≠ 0 →
        -coreLoss ≤ resolvedRayError S.k S.mom S.Ω x)
    (hw : let e₀ := raySmallMotionError α (5 * C * K) (rayOuterConst C K) C (C * ε)
      2 * rayGeomWeightConst C K C₁ * (4 * (2 * (C₁ * ε) + e₀) + √(4 * (2 * (C₁ * ε) + e₀))) +
        (rayGeomRateLoss α ε C K + rayGeomPrimitiveLoss α ε C K C₁ C₀) ≤ b₁)
    (hl : max coreLoss (η + C / Λ ^ 2) ≤ b₂) (hb : max C₀ 1 * b₁ + C₀ * b₂ < 1 / 2)
    (g : ResolvedRayOrientation (rayGeomTransverseStates S f α L N (1 / 8))
      (resolvedRayVelocity S.k S.mom S.Ω δ) C₀) :
    Nonempty (ResolvedRayWeightedGeometry g (√(1 + 2 * α))) := by
  have hsub := rayGeomTransverseStates_subset S f α L N (1 / 8)
  refine hd.weightedGeometry h hBα hCε hZ hZt
    (fun y hy ↦ hd.kappa_gt h.α_pos h.L_pos h.αL_lt hcone hy) (fun x hx ↦ ?_) hsub hC₁ hη hC₀
    hcoreLoss (fun x hx hκ ↦ ?_) ?_ g
  · have hx' : ((x.1, x.2.1, 0, x.2.2.2) : RayR) ∈ vanishCloseLowStates S 0 :=
      rayGeomDirections_subset S ⟨hx.1, hx.2.1, rfl, hx.2.2.1⟩
    exact (D.regular_outer (resolvedRayUnit x) (hbox 0 (x.1, x.2.1, 0, x.2.2.2) hx')
      ((interiorSimilarityRadius_le_iff h.α_pos h.L_pos h.K_nonneg x.2.1).2
        hx.2.2.2)).continuousAt
  · have hx' := hsub hx
    refine hcore x hx'.1.1 hx'.2.1 ?_ (norm_ne_zero_iff.mp (by
      rw [hx'.1.2.2]
      exact one_ne_zero))
    by_contra! hge
    exact ((interiorSimilarityRadius_le_iff h.α_pos h.L_pos h.K_nonneg x.2.1).1 hge).not_gt hκ
  · have h₁ := mul_le_mul_of_nonneg_left hw (le_max_of_le_right zero_le_one : (0 : ℝ) ≤ max C₀ 1)
    have h₂ := mul_le_mul_of_nonneg_left hl hC₀
    dsimp only at h₁ ⊢
    linarith only [h₁, h₂, hb]

end NLW
