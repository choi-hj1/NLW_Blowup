module

public import NLW.Acoustic.VanishClosePathEstSymbols
public import NLW.Acoustic.GraphGluedPathGeometry
public import NLW.Acoustic.GraphFullConeMargin

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The motion of the outer coordinate for the glued base

(7.18) and (7.17). In the outer chart the derivative of the outer coordinate along the unit timelike
direction is `b = 2 - 2 w R / H`, hence `b - 1 = (H - 2 w R) / H`, and

`H - 2 w R = -α (2 R ∂ₐG + κ R² + c(κ) |∇_ω G|²)`.

The radial and angular budgets of the glued seed bound the last two terms. The first term needs
a bound `|∂ₐG| ≤ A₁`; the seed budget `α |∂ₐG| ≤ 1 / 2` only gives `b = O(1)`.

* `outer_clock_sub_one_le`: the estimate at a point of the outer chart.
* `glued_outer_motion_le`: the outer motion field of `VanishClosePathEstimates` for the
  frozen symbols of the glued base, on the closed outer region including the interface.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "RayT" => TorusRayPhase Space

/-- The error `b - 1` of (7.18) in terms of the outer budgets. -/
@[expose] def pathOuterError (α K m M A A₁ : ℝ) : ℝ :=
  α * (2 * A₁ * M + K * M ^ 2 + 4 * A ^ 2) / m

/-- (7.18) and (7.17): at a point of the outer chart the derivative of the outer coordinate along
the unit timelike direction is within `pathOuterError` of one. -/
theorem outer_clock_sub_one_le {α L K m M A A₁ : ℝ} {G : Profile → ℝ} {y : Space}
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hαLK : α * L * K ≤ 1 / 2) (hK : 1 / 4 ≤ K)
    (hm : 0 < m) (hA₁ : 0 ≤ A₁) (hsmall : α * (K * M ^ 2 + 4 * A ^ 2) ≤ m) (hy : y ≠ 0)
    (hκ : (nullPlaneCoords (α * L) 1 ‖y‖).2 ∈ Icc (-(1 / 4 : ℝ)) K)
    (hG : DifferentiableAt ℝ G
      (0, (nullPlaneCoords (α * L) 1 ‖y‖).2, (sphereNormalize y : Space)))
    (hlo : m ≤ phaseGraphRadial G
      (0, (nullPlaneCoords (α * L) 1 ‖y‖).2, (sphereNormalize y : Space)))
    (hhi : phaseGraphRadial G
      (0, (nullPlaneCoords (α * L) 1 ‖y‖).2, (sphereNormalize y : Space)) ≤ M)
    (hangle : ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G 0
      (nullPlaneCoords (α * L) 1 ‖y‖).2 (sphereNormalize y)‖ ≤ A)
    (htime : α * |fderiv ℝ G (0, (nullPlaneCoords (α * L) 1 ‖y‖).2, (sphereNormalize y : Space))
      (1, 0, 0)| ≤ 1 / 2)
    (htime₁ : |fderiv ℝ G (0, (nullPlaneCoords (α * L) 1 ‖y‖).2, (sphereNormalize y : Space))
      (1, 0, 0)| ≤ A₁) :
    let w := phaseGraphSlope 1 (outerSimilarityGraph α L G) (0, y)
    let g := gradient (fun u ↦ outerSimilarityGraph α L G (0, u)) y
    |2 - 2 * w * (1 - (1 + ‖y‖) * (⟪g, y⟫_ℝ / ‖y‖)) / ((1 + ‖y‖) * pathJetRadicand g y) - 1| ≤
      pathOuterError α K m M A A₁ := by
  intro w g
  set κ := (nullPlaneCoords (α * L) 1 ‖y‖).2 with hκdef
  set S := phaseGraphRadial G (0, κ, (sphereNormalize y : Space)) with hS
  set D := fderiv ℝ G (0, κ, (sphereNormalize y : Space)) (1, 0, 0) with hD
  set V := ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G 0 κ (sphereNormalize y)‖
    with hV
  set c := nullAngularCoefficient (α * L) κ with hc
  let H := phaseGraphMetricNumerator α L G 0 κ (sphereNormalize y)
  have hHm : m ≤ H := (phaseGraphMetricNumerator_slope_of_bounds hα hL (by linarith only [hK])
    hαLK hαL hm hκ.2 hlo hhi hangle htime hsmall).1
  have hH : 0 < H := hm.trans_le hHm
  have hH₁ : H = 2 * S - α * κ * S ^ 2 - α * c * V ^ 2 := rfl
  have hw : w = 1 + α * D := by
    change phaseGraphSlope 1 (outerSimilarityGraph α L G) (0, y) = _
    rw [phaseGraphSlope_one_outerSimilarityGraph hy (mul_ne_zero hα.ne' hL.ne') hG]
    rfl
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hp : (1 + ‖y‖ : ℝ) ≠ 0 := by positivity
  have hinner : 1 - ⟪g, y⟫_ℝ = 1 / (1 + ‖y‖) + ‖y‖ * S / (L * (1 + ‖y‖) ^ 2) :=
    one_sub_inner_gradient_outerSimilarityGraph hy hα.ne' hL.ne' hG
  have hrad : pathJetRadicand g y = H / (L * (1 + ‖y‖) ^ 2) :=
    physicalGraphRadicand_outerSimilarityGraph hy hα hL hαL hG
  have hb : 2 - 2 * w * (1 - (1 + ‖y‖) * (⟪g, y⟫_ℝ / ‖y‖)) /
      ((1 + ‖y‖) * pathJetRadicand g y) - 1 = (H - 2 * w * S) / H := by
    have hi : ⟪g, y⟫_ℝ = 1 - (1 / (1 + ‖y‖) + ‖y‖ * S / (L * (1 + ‖y‖) ^ 2)) := by
      linarith only [hinner]
    rw [hrad, hi]
    have hL' := hL.ne'
    have hH' := hH.ne'
    field_simp
    ring
  have hM : 0 ≤ M := hm.le.trans (hlo.trans hhi)
  have hS₀ : 0 ≤ S := hm.le.trans hlo
  have hcoef : 0 ≤ c ∧ c ≤ 4 := by
    have hd : 1 / 2 ≤ 1 - α * L * κ := by
      have h := mul_le_mul_of_nonneg_left hκ.2 (mul_pos hα hL).le
      linarith only [h, hαLK]
    refine ⟨div_nonneg (sq_nonneg _) (sq_nonneg _), ?_⟩
    change (1 - α * L) ^ 2 / (1 - α * L * κ) ^ 2 ≤ 4
    apply (div_le_iff₀ (by positivity)).2
    have h₁ := (sq_le_sq₀ (sub_pos.mpr hαL).le zero_le_one).2
      (sub_le_self 1 (mul_pos hα hL).le)
    have h₂ := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith only [hd])).2 hd
    linarith only [h₁, h₂]
  have hS₂ : S ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hS₀ hhi 2
  have h1 : |2 * D * S| ≤ 2 * A₁ * M := by
    rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hS₀]
    exact mul_le_mul (mul_le_mul_of_nonneg_left htime₁ zero_le_two) hhi hS₀
      (mul_nonneg zero_le_two hA₁)
  have h2 : |κ * S ^ 2| ≤ K * M ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg S)]
    exact mul_le_mul (abs_le.mpr ⟨by linarith only [hκ.1, hK], hκ.2⟩) hS₂ (sq_nonneg _)
      (by linarith only [hK])
  have h3 : |c * V ^ 2| ≤ 4 * A ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg hcoef.1 (sq_nonneg _))]
    exact mul_le_mul hcoef.2 (pow_le_pow_left₀ (norm_nonneg _) hangle 2) (sq_nonneg _)
      (by norm_num)
  have hnum : |H - 2 * w * S| ≤ α * (2 * A₁ * M + K * M ^ 2 + 4 * A ^ 2) := by
    have e : H - 2 * w * S = -(α * (2 * D * S + κ * S ^ 2 + c * V ^ 2)) := by
      rw [hH₁, hw]
      ring
    rw [e, abs_neg, abs_mul, abs_of_pos hα]
    exact mul_le_mul_of_nonneg_left ((abs_add_three _ _ _).trans (by linarith only [h1, h2, h3]))
      hα.le
  rw [hb, abs_div, abs_of_pos hH, pathOuterError]
  exact div_le_div₀ ((abs_nonneg _).trans hnum) hnum hm hHm

/-- The null coordinate of a point between the interface and the full cone radius. -/
theorem nullPlaneCoords_mem_Icc_of_radii {α L K r : ℝ} (hα : 0 < α) (hL : 0 < L)
    (hαL : α * L < 1) (hK : 0 ≤ K) (hr : 0 ≤ r) (hlo : interiorSimilarityRadius α L K ≤ r)
    (hhi : r ≤ fullConeSimilarityRadius α L) :
    (nullPlaneCoords (α * L) 1 r).2 ∈ Icc (-(1 / 4 : ℝ)) K := by
  have hd : 0 < α * L * (1 + r) := by positivity
  have hdc : 0 < 1 + α * L * K := by positivity
  have hdo : 0 < 1 - α * L / 4 := by linarith only [hαL]
  rw [interiorSimilarityRadius, div_le_iff₀ hdc] at hlo
  rw [fullConeSimilarityRadius, le_div_iff₀ hdo] at hhi
  change -(1 / 4 : ℝ) ≤ (1 - r) / (α * L * (1 + r)) ∧ (1 - r) / (α * L * (1 + r)) ≤ K
  rw [le_div_iff₀ hd, div_le_iff₀ hd]
  exact ⟨by linarith only [hhi], by linarith only [hlo]⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- (7.18) for the frozen symbols of the glued base: the function `b` is within `pathOuterError` of
one. The outer budget is the one of the glued seed, with the additional bound `A₁` on the slow
derivative. The region is `a ≤ ‖y‖`, where `a` is the interface radius. -/
theorem glued_outer_clock_le (eG : E ≃L[ℝ] (ℝ × ℝ) × Space) (rate : Angles) {L₁ L₂ : ℝ} (δ : ℝ)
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
    (R : ℝ) (hRq : R ≤ q)
    {α L K ε m M A A₁ : ℝ} {gb : Space → ℝ} {fb : Angles × Space → ℝ}
    {Gc : Angles × ℝ × Space → ℝ}
    (hbase : base ∘ eG.symm = graphTrialGluedBase α L K ε gb fb Gc)
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hαLK : α * L * K ≤ 1 / 2) (hK : 1 / 4 ≤ K)
    (hm : 0 < m) (hA₁ : 0 ≤ A₁) (hsmall : α * (K * M ^ 2 + 4 * A ^ 2) ≤ m)
    (hcone : q ≤ fullConeSimilarityRadius α L)
    (hmatch : ∀ θ' : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (y : Space)) +
          (α * ε / 2) * fb (θ', Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc (θ', κ, (y : Space)))
    (hbudget : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
      let G := fun q : Profile ↦ Gc (q.1 • rate + θ, q.2)
      DifferentiableAt ℝ G (0, κ, (ang : Space)) ∧
      m ≤ phaseGraphRadial G (0, κ, (ang : Space)) ∧
      phaseGraphRadial G (0, κ, (ang : Space)) ≤ M ∧
      ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G 0 κ ang‖ ≤ A ∧
      α * |fderiv ℝ G (0, κ, (ang : Space)) (1, 0, 0)| ≤ 1 / 2)
    (hslow : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
      |fderiv ℝ (fun q : Profile ↦ Gc (q.1 • rate + θ, q.2)) (0, κ, (ang : Space)) (1, 0, 0)| ≤
        A₁)
    {x : RayT} (hp : x.1 ∈ torusPhaseSet)
    (hx : x.2.1 ∈ closedBall (0 : Space) R) (hxa : interiorSimilarityRadius α L K ≤ ‖x.2.1‖) :
    let Ls := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R
    let f := pathFrozenPhase eG L₁ L₂ base corr
    |Ls.pathClock (pathOuterCoordinate f) (x.1, x.2.1) - 1| ≤ pathOuterError α K m M A A₁ := by
  intro Ls f
  have hK₀ : 0 < K := by linarith only [hK]
  have ha₀ : 0 < interiorSimilarityRadius α L K :=
    div_pos (by linarith only [hαLK]) (by positivity)
  have hx₀ : x.2.1 ≠ 0 := norm_pos_iff.mp (ha₀.trans_le hxa)
  have hxq : x.2.1 ∈ closedBall (0 : Space) q := closedBall_subset_closedBall hRq hx
  have hκ : (nullPlaneCoords (α * L) 1 ‖x.2.1‖).2 ∈ Icc (-(1 / 4 : ℝ)) K :=
    nullPlaneCoords_mem_Icc_of_radii hα hL hαL hK₀.le (norm_nonneg _) hxa
      ((mem_closedBall_zero_iff.mp hxq).trans hcone)
  have hout : interiorSimilarityRadius α L K < ‖x.2.1‖ ∨
      (nullPlaneCoords (α * L) 1 ‖x.2.1‖).2 ∈ Ioo (K / 2) (2 * K) := by
    rcases hxa.lt_or_eq with h | h
    · exact .inl h
    · refine .inr ?_
      have e : (nullPlaneCoords (α * L) 1 ‖x.2.1‖).2 = K := by
        rw [← h]
        change (1 - interiorSimilarityRadius α L K) /
          (α * L * (1 + interiorSimilarityRadius α L K)) = K
        rw [interiorSimilarityRadius]
        have hd : (1 + α * L * K : ℝ) ≠ 0 := by positivity
        have hα' := hα.ne'
        have hL' := hL.ne'
        field_simp
        ring_nf
      rw [e]
      exact ⟨by linarith only [hK₀], by linarith only [hK₀]⟩
  obtain ⟨θ, h⟩ := frozen_outer_clock_and_length eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf
    h₁ h₂ hgeom R hp
  obtain ⟨hclock, -, -⟩ := h _ hxq hx₀
  let G : Profile → ℝ := fun q ↦ Gc (q.1 • rate + θ, q.2)
  have hgerm : graphTrialBallSlowSlice rate θ (base ∘ eG.symm) =ᶠ[𝓝 ((0 : ℝ), x.2.1)]
      outerSimilarityGraph α L G := by
    rw [hbase]
    exact graphTrialGluedBase_slice_eventuallyEq_outer hα hL hK₀ hαLK rate θ hmatch hout
  have hslope : phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, x.2.1) =
      phaseGraphSlope 1 (outerSimilarityGraph α L G) (0, x.2.1) := by
    unfold phaseGraphSlope
    rw [hgerm.fderiv_eq]
  have hgrad : gradient (fun z ↦ (base ∘ eG.symm) (θ, z)) x.2.1 =
      gradient (fun u ↦ outerSimilarityGraph α L G (0, u)) x.2.1 := by
    have h := hgerm.comp_tendsto
      ((continuous_const.prodMk continuous_id).continuousAt (x := x.2.1))
    have e : (fun z ↦ (base ∘ eG.symm) (θ, z)) =
        graphTrialBallSlowSlice rate θ (base ∘ eG.symm) ∘ fun z ↦ ((0 : ℝ), id z) := by
      funext z
      simp only [comp_apply, graphTrialBallSlowSlice, zero_smul, zero_add, id_eq]
    rw [e]
    exact h.gradient_eq
  rw [hclock, hslope, hgrad]
  obtain ⟨hG, hlo, hhi, hang, ht⟩ := hbudget θ _ hκ (sphereNormalize x.2.1)
  exact outer_clock_sub_one_le hα hL hαL hαLK hK hm hA₁ hsmall hx₀ hκ hG hlo hhi hang ht
    (hslow θ _ hκ (sphereNormalize x.2.1))

/-- The outer motion of (7.12) for the frozen symbols of the glued base, on the closed outer region
and for every control bounded by `C₀`. -/
theorem glued_outer_motion_le (eG : E ≃L[ℝ] (ℝ × ℝ) × Space) (rate : Angles) {L₁ L₂ : ℝ} (δ : ℝ)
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
    (R : ℝ) (hRq : R ≤ q)
    {α L K ε m M A A₁ C₀ : ℝ} {gb : Space → ℝ} {fb : Angles × Space → ℝ}
    {Gc : Angles × ℝ × Space → ℝ}
    (hbase : base ∘ eG.symm = graphTrialGluedBase α L K ε gb fb Gc)
    (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hαLK : α * L * K ≤ 1 / 2) (hK : 1 / 4 ≤ K)
    (hm : 0 < m) (hA₁ : 0 ≤ A₁) (hsmall : α * (K * M ^ 2 + 4 * A ^ 2) ≤ m)
    (hcone : q ≤ fullConeSimilarityRadius α L)
    (hmatch : ∀ θ' : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (y : Space)) +
          (α * ε / 2) * fb (θ', Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc (θ', κ, (y : Space)))
    (hbudget : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
      let G := fun q : Profile ↦ Gc (q.1 • rate + θ, q.2)
      DifferentiableAt ℝ G (0, κ, (ang : Space)) ∧
      m ≤ phaseGraphRadial G (0, κ, (ang : Space)) ∧
      phaseGraphRadial G (0, κ, (ang : Space)) ≤ M ∧
      ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G 0 κ ang‖ ≤ A ∧
      α * |fderiv ℝ G (0, κ, (ang : Space)) (1, 0, 0)| ≤ 1 / 2)
    (hslow : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
      |fderiv ℝ (fun q : Profile ↦ Gc (q.1 • rate + θ, q.2)) (0, κ, (ang : Space)) (1, 0, 0)| ≤
        A₁)
    (herr : pathOuterError α K m M A A₁ ≤ 1) {x : RayT} (hp : x.1 ∈ torusPhaseSet)
    (hx : x.2.1 ∈ closedBall (0 : Space) R) (hxa : interiorSimilarityRadius α L K ≤ ‖x.2.1‖)
    (hζ : x.2.2 ≠ 0) (δ' v : ℝ) (hv : |v| ≤ C₀) :
    let Ls := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R
    let f := pathFrozenPhase eG L₁ L₂ base corr
    |fderiv ℝ (graphBandOuterPrimitive f) x (torusRayVelocity Ls.k Ls.mom Ls.Ω δ' x v) + v -
        Ls.pathCosine (pathOuterCoordinate f) x| ≤ (1 + C₀) * pathOuterError α K m M A A₁ :=
  frozen_outer_motion_le eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R hp hRq hx
    (norm_pos_iff.mp (lt_of_lt_of_le (div_pos (by linarith only [hαLK])
      (add_pos one_pos (mul_pos (mul_pos hα hL) (by linarith only [hK])))) hxa)) hζ
    (glued_outer_clock_le eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R hRq hbase hα hL
      hαL hαLK hK hm hA₁ hsmall hcone hmatch hbudget hslow hp hx hxa) herr δ' v hv

end NLW
