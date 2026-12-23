module

public import NLW.Acoustic.ShiftedOrderInputsFurtherNext
import all NLW.Acoustic.ShiftedOrderInputs
import all NLW.Acoustic.ShiftedOrderInputsNext
import all NLW.Acoustic.ShiftedPeriodicEnergySpace
import all NLW.Acoustic.ShiftedPointwiseEquation
import all NLW.Acoustic.ShiftedWeakToClassical
import NLW.Acoustic.SeedCartesianAxisEquation
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.Algebra.Support

/-! # Actual coefficients and weighted sources for the shifted interior chart

Theorem 3(i). The slow base gives joint Cartesian jets by differentiation along the orbit. The
actual extended coefficients and the weighted source descend to the periodic energy space.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set ContinuousLinearMap
open scoped BigOperators ContDiff ENNReal RealInnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "ST" => ℝ × Space
local notation "Index" => Option (Fin 3)
local notation "Order" => {n : ℕ // 3 ≤ n ∧ n ≤ 200}
local notation "Domain" => OuterTorus × Space

private theorem shiftedOrderChart_sliceDerivs (rate : Angles) {g₀ : Slow → ℝ}
    (hg : ContDiff ℝ 2 g₀) :
    ContDiff ℝ 1 (fun z : Angles × ST ↦
      fderiv ℝ (graphTrialBallSlowSlice rate z.1 g₀) z.2) ∧
    ContDiff ℝ 0 (fun z : Angles × ST ↦
      fderiv ℝ (fderiv ℝ (graphTrialBallSlowSlice rate z.1 g₀)) z.2) := by
  have hF : ContDiff ℝ 2 (Function.uncurry
      (fun z : Angles × ST ↦ graphTrialBallSlowSlice rate z.1 g₀)) :=
    hg.comp (((contDiff_snd.fst.smul contDiff_const).add contDiff_fst.fst).prodMk
      contDiff_snd.snd)
  have hD : ContDiff ℝ 1 (fun z : Angles × ST ↦
      fderiv ℝ (graphTrialBallSlowSlice rate z.1 g₀) z.2) :=
    ContDiff.fderiv hF contDiff_snd (by decide)
  have hF' : ContDiff ℝ 1 (Function.uncurry
      (fun z : Angles × ST ↦ fderiv ℝ (graphTrialBallSlowSlice rate z.1 g₀))) :=
    hD.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact ⟨hD, ContDiff.fderiv hF' contDiff_snd (by decide)⟩

private theorem shiftedOrderChart_frame (e : OrthonormalBasis (Fin 3) ℝ Space)
    (i : Fin 3) :
    ContDiff ℝ 1 (fun z : Slow ↦ interiorHyperbolicFrameMap z.2 (e i)) :=
  (contDiff_interiorHyperbolicFrameMap.comp contDiff_snd).clm_apply contDiff_const

private theorem shiftedOrderChart_connection (e : OrthonormalBasis (Fin 3) ℝ Space)
    (i j : Fin 3) :
    Continuous (fun z : Slow ↦ ((0, interiorHyperbolicConnection z.2
      (interiorHyperbolicFrameMap z.2 (e i))
      (interiorHyperbolicFrameMap z.2 (e j))) : ST)) := by
  have hi := (shiftedOrderChart_frame e i).continuous
  have hj := (shiftedOrderChart_frame e j).continuous
  have hx : Continuous (fun z : Slow ↦ z.2) := continuous_snd
  have hd (z : Slow) : 1 + ‖z.2‖ ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne'
  unfold interiorHyperbolicConnection interiorHyperbolicMetric
  exact continuous_const.prodMk ((((hi.inner hj).sub
    (((hx.inner hi).mul (hx.inner hj)).div
      (continuous_const.add (hx.norm.pow 2)) hd)).neg).smul hx)

/-- Theorem 3(i). The actual orbit slices of a joint `C²` base have jointly regular first and second
Cartesian jets. -/
theorem shiftedOrderChartActual_jets (rate : Angles)
    (e : OrthonormalBasis (Fin 3) ℝ Space) {g₀ : Slow → ℝ} (hg : ContDiff ℝ 2 g₀) :
    (∀ η, ContDiff ℝ 2 (graphTrialBallSlowSlice rate η g₀)) ∧
    ContDiff ℝ 1
      (shiftedInteriorChartGraphFirst e (fun η ↦ graphTrialBallSlowSlice rate η g₀)) ∧
    Continuous
      (shiftedInteriorChartGraphSecond e (fun η ↦ graphTrialBallSlowSlice rate η g₀)) := by
  obtain ⟨hD, hB⟩ := shiftedOrderChart_sliceDerivs rate hg
  have hcenter : ContDiff ℝ 1 (fun z : Slow ↦ (z.1, ((0 : ℝ), z.2))) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  have hD' := hD.comp hcenter
  have hB' := hB.continuous.comp hcenter.continuous
  have hE (i : Fin 3) :
      ContDiff ℝ 1 (fun z : Slow ↦ ((0, interiorHyperbolicFrameMap z.2 (e i)) : ST)) :=
    contDiff_const.prodMk (shiftedOrderChart_frame e i)
  refine ⟨contDiff_graphTrialBallSlowSlice hg rate, ?_, ?_⟩
  · unfold shiftedInteriorChartGraphFirst acousticInteriorCartesianFirst
    exact (hD'.clm_apply contDiff_const).prodMk
      (contDiff_pi.2 fun i ↦ hD'.clm_apply (hE i))
  · unfold shiftedInteriorChartGraphSecond acousticInteriorCartesianSecond
    exact (continuous_pi fun i ↦ continuous_pi fun j ↦
      ((hB'.clm_apply (hE i).continuous).clm_apply (hE j).continuous).sub
        (hD'.continuous.clm_apply (shiftedOrderChart_connection e i j))).prodMk
      ((continuous_pi fun i ↦
        (hB'.clm_apply continuous_const).clm_apply (hE i).continuous).prodMk
        ((hB'.clm_apply continuous_const).clm_apply continuous_const))

private theorem shiftedOrderChart_seedFactors {U : Set Slow} {P : Slow → SeedFirstJet 3}
    (hP : ContDiffOn ℝ 1 P U) :
    ContDiffOn ℝ 1 (fun z ↦ seedSlope (P z)) U ∧
    ContDiffOn ℝ 1 (fun z ↦ seedSpacelike (P z)) U := by
  exact ⟨contDiffOn_const.add hP.fst,
    contDiffOn_const.sub (ContDiffOn.sum fun i _ ↦ (contDiffOn_pi.1 hP.snd i).pow 2)⟩

private theorem shiftedOrderChart_seedTensor (α : ℝ) {U : Set Slow}
    {P : Slow → SeedFirstJet 3} (hP : ContDiffOn ℝ 1 P U)
    (hw : ∀ z ∈ U, seedSlope (P z) ≠ 0)
    (hW : ∀ z ∈ U, seedSpacelike (P z) ≠ 0) :
    ContDiffOn ℝ 1 (fun z ↦ seedTensor α (P z)) U := by
  obtain ⟨hws, hWs⟩ := shiftedOrderChart_seedFactors hP
  have h (i : Fin 3) := contDiffOn_pi.1 hP.snd i
  unfold seedTensor
  refine (contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦ ?_).prodMk
    ((contDiffOn_pi.2 fun i ↦ ?_).prodMk ?_)
  · exact contDiffOn_const.sub ((contDiffOn_const.mul ((h i).mul (h j))).div hWs hW)
  · exact (contDiffOn_const.mul (h i)).div hws hw
  · exact (contDiffOn_const.mul hWs).div (hws.pow 2)
      (fun z hz ↦ pow_ne_zero _ (hw z hz))

/-- The radial gap and first-jet bounds give strict signs on the actual
corrected base, uniformly throughout a positive interval of correction sizes. -/
theorem shiftedOrderChartActual_signs
    {p : ℕ} (_hpOdd : Odd p) (hp : conditionalBlowupThreshold ≤ p)
    (rate : Angles) (e : OrthonormalBasis (Fin 3) ℝ Space)
    {g f : Slow → ℝ} (hg : ContDiff ℝ 1 g) (hf : ContDiff ℝ 1 f)
    {U : Set Slow} {κ w₀ B : ℝ} (hκ : 0 < κ) (hw₀ : 0 < w₀) (hB : 0 ≤ B) :
    let α : ℝ := 2 / ((p : ℝ) - 1)
    let P := fun b : Slow → ℝ ↦
      shiftedInteriorChartGraphFirst e (fun η ↦ graphTrialBallSlowSlice rate η b)
    ∀ (hw : ∀ z ∈ U, w₀ ≤ seedSlope (P g z))
      (hW : ∀ z ∈ U, κ * α ≤ seedSpacelike (P g z))
      (ht : ∀ z ∈ U, |(P f z).1| ≤ B)
      (hs : ∀ z ∈ U, ∑ i, (P f z).2 i ^ 2 ≤ B ^ 2),
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ z ∈ U,
      let q := P (fun x ↦ g x + (α * ε / 2) * f x) z
      0 < seedSlope q ∧ 0 < seedSpacelike q := by
  intro α P hw hW ht hs
  have hp₁ : 1 < p := lt_of_lt_of_le (by decide : 1 < 7)
    (seven_le_conditionalBlowupThreshold.trans hp)
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp₁
  have hα : 0 < α := div_pos two_pos (sub_pos.mpr hpR)
  have hB₁ : 0 < B + 1 := by linarith only [hB]
  refine ⟨min ((κ / 3) / (B + 1)) (min w₀ 2 / (α * (B + 1))),
    lt_min (div_pos (by positivity) hB₁)
      (div_pos (lt_min hw₀ (by norm_num)) (mul_pos hα hB₁)), ?_⟩
  intro ε hε z hz
  have hs₁ := (lt_div_iff₀ hB₁).mp (lt_min_iff.mp hε.2).1
  have hs₂ := (lt_div_iff₀ (mul_pos hα hB₁)).mp (lt_min_iff.mp hε.2).2
  have hb : B ≤ B + 1 := by linarith
  have hsmall : ε * B ≤ κ / 3 :=
    (mul_le_mul_of_nonneg_left hb hε.1.le).trans hs₁.le
  have hbudget : α * ε * B ≤ min w₀ 2 := by
    calc
      α * ε * B ≤ α * ε * (B + 1) :=
        mul_le_mul_of_nonneg_left hb (mul_pos hα hε.1).le
      _ = ε * (α * (B + 1)) := by ring
      _ ≤ min w₀ 2 := hs₂.le
  have hjet := acousticInteriorCartesianFirst_seed_segment e
    ((contDiff_graphTrialBallSlowSlice hg rate z.1).differentiable (by simp) (0, z.2))
    ((contDiff_graphTrialBallSlowSlice hf rate z.1).differentiable (by simp) (0, z.2))
    (α * ε / 2) 1
  have he : P (fun x ↦ g x + (α * ε / 2) * f x) z =
      seedJetSegment (P g z) (P f z) (α * ε / 2) 1 := by
    change acousticInteriorCartesianFirst e
      (fun q : ST ↦ graphTrialBallSlowSlice rate z.1 g q +
        (α * ε / 2) * graphTrialBallSlowSlice rate z.1 f q) (0, z.2) =
      seedJetSegment
        (acousticInteriorCartesianFirst e (graphTrialBallSlowSlice rate z.1 g) (0, z.2))
        (acousticInteriorCartesianFirst e (graphTrialBallSlowSlice rate z.1 f) (0, z.2))
        (α * ε / 2) 1
    simpa only [one_mul] using hjet
  change 0 < seedSlope (P (fun x ↦ g x + (α * ε / 2) * f x) z) ∧
    0 < seedSpacelike (P (fun x ↦ g x + (α * ε / 2) * f x) z)
  rw [he]
  obtain ⟨hpos, _, hgap⟩ := seed_cartesian_segment_positive_denominators
    hα hε.1 hB hκ hw₀ (hw z hz) (hW z hz) (ht z hz) (hs z hz) hsmall hbudget
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  exact ⟨hpos, hgap⟩

/-- The normalized physical load, evaluated in the regular hyperboloid chart. -/
def shiftedOrderChartWeightedSource (rate : Angles)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (g₀ b : Slow → ℝ) (z : Slow) : ℝ :=
  let P := shiftedInteriorChartGraphFirst e (fun η ↦ graphTrialBallSlowSlice rate η g₀) z
  (seedSpacelike P / seedSlope P) * b (z.1, acousticHyperboloidToSimilarity z.2)

private theorem shiftedOrderChartWeightedSource_continuousOn (rate : Angles)
    (e : OrthonormalBasis (Fin 3) ℝ Space) {g₀ b : Slow → ℝ} {U : Set Slow}
    (hg : ContDiff ℝ 2 g₀) (hb : Continuous b)
    (hw : ∀ z ∈ U, seedSlope (shiftedInteriorChartGraphFirst e
      (fun η ↦ graphTrialBallSlowSlice rate η g₀) z) ≠ 0) :
    ContinuousOn (shiftedOrderChartWeightedSource rate e g₀ b) U := by
  obtain ⟨hS, hW⟩ := shiftedOrderChart_seedFactors
    ((shiftedOrderChartActual_jets rate e hg).2.1.contDiffOn (s := U))
  have hmap : Continuous (fun z : Slow ↦ (z.1, acousticHyperboloidToSimilarity z.2)) :=
    continuous_fst.prodMk
      ((contDiff_acousticHyperboloidToSimilarity (m := 0)).continuous.comp continuous_snd)
  exact (hW.continuousOn.div hS.continuousOn hw).mul (hb.comp hmap).continuousOn

/-- Theorem 3(i). The weighted physical load supplies the order-indexed source continuity and
normalization premise. -/
theorem shiftedOrderChartActual_weightedSource (rate : Angles)
    (e : OrthonormalBasis (Fin 3) ℝ Space) {g₀ : Slow → ℝ} (hg : ContDiff ℝ 2 g₀)
    {periods : Set Slow} {r ρ : ℝ} (hr : r < 1)
    (hw : ∀ z : Slow, ‖z.2‖ < ρ → seedSlope (shiftedInteriorChartGraphFirst e
      (fun η ↦ graphTrialBallSlowSlice rate η g₀) z) ≠ 0)
    (n : Order) (b : Slow → ℝ) (B : ℝ)
    (hb : TrialSlowJets periods (trialWaveBallOrder n.val) b B) :
    ContinuousOn (shiftedOrderChartWeightedSource rate e g₀ b)
      ((univ : Set Angles) ×ˢ ball (0 : Space) ρ) ∧
    ∀ η y, ‖y‖ ≤ r →
      shiftedOrderChartWeightedSource rate e g₀ b (η, similarityToHyperboloid y) =
        shiftedInteriorSourceWeight e (graphTrialBallSlowSlice rate η g₀) y * b (η, y) := by
  refine ⟨shiftedOrderChartWeightedSource_continuousOn rate e hg hb.contDiff.continuous
    (fun z hz ↦ hw z (mem_ball_zero_iff.mp hz.2)), ?_⟩
  intro η y hy
  simp only [shiftedOrderChartWeightedSource, shiftedInteriorChartGraphFirst,
    shiftedInteriorSourceWeight, acousticHyperboloidToSimilarity_similarityToHyperboloid (hy.trans_lt hr)]

private theorem shiftedOrderChartActual_coefficient_continuousOn
    (α δ γ : ℝ) (rate : Angles) (e : OrthonormalBasis (Fin 3) ℝ Space)
    {g₀ : Slow → ℝ} (hg : ContDiff ℝ 2 g₀) {U : Set Slow} (hU : IsOpen U)
    (hw : ∀ z ∈ U, seedSlope (shiftedInteriorChartGraphFirst e
      (fun η ↦ graphTrialBallSlowSlice rate η g₀) z) ≠ 0)
    (hW : ∀ z ∈ U, seedSpacelike (shiftedInteriorChartGraphFirst e
      (fun η ↦ graphTrialBallSlowSlice rate η g₀) z) ≠ 0)
    (i j : Option Index) :
    ContinuousOn (shiftedActualCoefficient α δ γ e rate g₀ i j) U := by
  let g := fun η ↦ graphTrialBallSlowSlice rate η g₀
  obtain ⟨_, hp, hH⟩ := shiftedOrderChartActual_jets rate e hg
  have hM := shiftedOrderChart_seedTensor α hp.contDiffOn hw hW
  have hF := chartFlux_contDiffOn α rate e g₀ hM
  have hDf (k l : Index) : ContinuousOn (fun z : Slow ↦
      fderiv ℝ (shiftedInteriorCartesianFluxMatrix α e (g z.1) k l) (0, z.2)
        (shiftedInteriorCartesianDirection e k)) U := by
    have hc : ContinuousOn (fun z : Slow ↦ fderiv ℝ (chartFlux α rate e g₀ k l) z
        (shiftedPeriodicEnergyDirection rate e k)) U :=
      ((hF k l).fderiv_of_isOpen hU (m := 0) (by decide)).continuousOn.clm_apply
        (continuousOn_const (c := shiftedPeriodicEnergyDirection rate e k))
    refine hc.congr ?_
    intro z hz
    have hdiff : DifferentiableAt ℝ (chartFlux α rate e g₀ k l)
        (sliceChart rate z.1 (0, z.2)) := by
      rw [sliceChart_zero]
      exact ((hF k l).contDiffAt (hU.mem_nhds hz)).differentiableAt_one
    have he : shiftedInteriorCartesianFluxMatrix α e (g z.1) k l =
        chartFlux α rate e g₀ k l ∘ sliceChart rate z.1 :=
      funext (chartFlux_slice α rate z.1 e g₀ k l)
    change fderiv ℝ (shiftedInteriorCartesianFluxMatrix α e (g z.1) k l) (0, z.2)
        (shiftedInteriorCartesianDirection e k) =
      fderiv ℝ (chartFlux α rate e g₀ k l) z (shiftedPeriodicEnergyDirection rate e k)
    rw [he, slice_fderiv rate z.1 e hdiff k, sliceChart_zero]
  have hlower (J : ℝ × (ST →L[ℝ] ℝ)) :
      ContinuousOn (fun z : Slow ↦ shiftedActualLowerForm α δ γ e (g z.1) (0, z.2) J) U := by
    have hE (l : Fin 3) : Continuous (fun z : Slow ↦ J.2
        (0, interiorHyperbolicFrameMap z.2 (e l))) :=
      J.2.continuous.comp (continuous_const.prodMk (shiftedOrderChart_frame e l).continuous)
    have hV : Continuous (fun z : Slow ↦ shiftedActualLowerFirst γ e z.2 J) :=
      continuous_const.prodMk (continuous_pi hE)
    have hK : Continuous (fun z : Slow ↦ shiftedActualLowerSecond γ e z.2 J) :=
      continuous_const.prodMk ((continuous_pi fun l ↦
        continuous_const.mul (hE l)).prodMk continuous_const)
    have hvar := chart_variation_continuousOn (δ := δ) hp.continuous.continuousOn
      hV.continuousOn hH.continuousOn hK.continuousOn hM.continuousOn hW hw
    have hprincipal (k l : Fin 3) : ContinuousOn (fun z : Slow ↦
        shiftedInteriorFluxMatrix α e (g z.1) (some k) (some l) (0, z.2)) U :=
      (contDiffOn_pi.1 (contDiffOn_pi.1 hM.fst k) l).continuousOn
    have hdiv := continuousOn_finsetSum Finset.univ fun k _ ↦
      continuousOn_finsetSum Finset.univ fun l _ ↦
        (hDf k l).mul (continuousOn_const (c := J.2 (shiftedInteriorCartesianDirection e l)))
    have hconn := continuousOn_finsetSum Finset.univ fun k _ ↦
      continuousOn_finsetSum Finset.univ fun l _ ↦
        (hprincipal k l).mul
          (J.2.continuous.comp (shiftedOrderChart_connection e k l)).continuousOn
    unfold shiftedActualLowerForm
    exact (hdiv.neg.sub hconn).add hvar
  cases i with
  | none =>
    cases j with
    | none => exact hlower (1, 0)
    | some j => exact continuousOn_const
  | some i =>
    cases j with
    | none => exact hlower (0, shiftedCartesianDual e i)
    | some j => exact (hF j i).continuousOn.neg

private def shiftedOrderChartDescend (L₁ L₂ : ℝ) (c : Slow → ℝ) (z : Domain) : ℝ :=
  descendOuterTorus (fun t ↦ c ((L₁ * t.1, L₂ * t.2), z.2)) z.1

private theorem shiftedOrderChartDescend_cover {L₁ L₂ : ℝ} {c : Slow → ℝ}
    (h₁ : Periodic c ((L₁, 0), (0 : Space))) (h₂ : Periodic c ((0, L₂), (0 : Space)))
    (z : Slow) :
    shiftedOrderChartDescend L₁ L₂ c (periodicEnergyCover z) =
      c ((L₁ * z.1.1, L₂ * z.1.2), z.2) := by
  change descendOuterTorus (fun t ↦ c ((L₁ * t.1, L₂ * t.2), z.2))
    ((z.1.1 : UnitAddCircle), (z.1.2 : UnitAddCircle)) =
      c ((L₁ * z.1.1, L₂ * z.1.2), z.2)
  refine descendOuterTorus_coe ?_ ?_ z.1
  · intro t
    simpa [mul_add] using h₁ ((L₁ * t.1, L₂ * t.2), z.2)
  · intro t
    simpa [mul_add] using h₂ ((L₁ * t.1, L₂ * t.2), z.2)

private theorem shiftedOrderChartDescend_continuous {L₁ L₂ : ℝ} {c : Slow → ℝ}
    (hc : Continuous c) (h₁ : Periodic c ((L₁, 0), (0 : Space)))
    (h₂ : Periodic c ((0, L₂), (0 : Space))) :
    Continuous (shiftedOrderChartDescend L₁ L₂ c) := by
  apply isOpenQuotientMap_periodicEnergyCover.continuous_comp_iff.mp
  have h : shiftedOrderChartDescend L₁ L₂ c ∘ periodicEnergyCover =
      fun z : Slow ↦ c ((L₁ * z.1.1, L₂ * z.1.2), z.2) :=
    funext (shiftedOrderChartDescend_cover h₁ h₂)
  rw [h]
  exact hc.comp (((continuous_const.mul continuous_fst.fst).prodMk
    (continuous_const.mul continuous_fst.snd)).prodMk continuous_snd)

private theorem shiftedOrderChart_memLp_top {c : Domain → ℝ} (hc : Continuous c) (R₀ : ℝ) :
    MemLp c ∞ (periodicEnergyMeasure R₀) := by
  have hk : IsCompact ((univ : Set OuterTorus) ×ˢ closedBall (0 : Space) R₀) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  apply memLp_top_of_bound hc.aestronglyMeasurable C
  have hμ : periodicEnergyMeasure R₀ = (outerTorusMeasure.prod volume).restrict
      (univ ×ˢ closedBall (0 : Space) R₀) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    rfl
  rw [hμ]
  exact (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_closedBall)).mono hC

/-- Theorem 3(i). Cutting off the actual array inside the regular chart gives the essential bounds
on the exact array used by `graphJoinShiftedSolves_of_periodicBaseGraph_pos_periodic`. -/
theorem shiftedOrderChartActual_memLp (α δ L₁ L₂ ρ R₀ : ℝ) (rate : Angles)
    (e : OrthonormalBasis (Fin 3) ℝ Space) {g₀ : Slow → ℝ} (hg : ContDiff ℝ 2 g₀)
    (hg₁ : Periodic g₀ ((L₁, 0), (0 : Space))) (hg₂ : Periodic g₀ ((0, L₂), (0 : Space)))
    {U : Set Slow} (hU : IsOpen U)
    (hχ : Prod.snd ⁻¹' tsupport (shiftedOrderSpatialCutoff ρ) ⊆ U)
    (hw : ∀ z ∈ U, seedSlope (shiftedInteriorChartGraphFirst e
      (fun η ↦ graphTrialBallSlowSlice rate η g₀) z) ≠ 0)
    (hW : ∀ z ∈ U, seedSpacelike (shiftedInteriorChartGraphFirst e
      (fun η ↦ graphTrialBallSlowSlice rate η g₀) z) ≠ 0)
    (n : Order) (i j : Option Index) :
    MemLp (shiftedOrderPeriodicArray L₁ L₂ (fun n i j z ↦
      shiftedActualExtendedCoefficient (shiftedOrderSpatialCutoff ρ)
        shiftedOrderZeroRefArray α δ (((n.val - 1 : ℕ) : ℝ) * δ) e rate g₀ i j z) n i j)
      ∞ (periodicEnergyMeasure R₀) := by
  let γ : ℝ := ((n.val - 1 : ℕ) : ℝ) * δ
  let χ := shiftedOrderSpatialCutoff ρ
  let c := shiftedActualExtendedCoefficient χ shiftedOrderZeroRefArray α δ γ e rate g₀ i j
  have hc : Continuous c := by
    have hh := shiftedOrderChartActual_coefficient_continuousOn α δ γ rate e hg hU hw hW i j
    have ht : tsupport (fun z : Slow ↦ χ z.2 *
        shiftedActualCoefficient α δ γ e rate g₀ i j z) ⊆ U :=
      tsupport_mul_subset_left.trans ((tsupport_comp_subset_preimage χ continuous_snd).trans hχ)
    have hprod : Continuous (fun z : Slow ↦ χ z.2 *
        shiftedActualCoefficient α δ γ e rate g₀ i j z) :=
      ContinuousOn.continuous_of_tsupport_subset
        (((shiftedOrderSpatialCutoff_continuous ρ).comp continuous_snd).continuousOn.mul hh) hU ht
    have he : c = fun z : Slow ↦ χ z.2 *
        shiftedActualCoefficient α δ γ e rate g₀ i j z := by
      funext z
      change χ z.2 * shiftedActualCoefficient α δ γ e rate g₀ i j z +
          (1 - χ z.2) * 0 = _
      rw [mul_zero, add_zero]
    rw [he]
    exact hprod
  have h₁ : Periodic c ((L₁, 0), (0 : Space)) :=
    (periodic_angle_first_iff L₁ c).mpr
      (shiftedActualExtendedCoefficient_add_angle χ α δ γ e
        ((periodic_angle_first_iff L₁ g₀).mp hg₁)
        (shiftedOrderZeroRefArray_add_first L₁) i j)
  have h₂ : Periodic c ((0, L₂), (0 : Space)) :=
    (periodic_angle_second_iff L₂ c).mpr
      (shiftedActualExtendedCoefficient_add_angle χ α δ γ e
        ((periodic_angle_second_iff L₂ g₀).mp hg₂)
        (shiftedOrderZeroRefArray_add_second L₂) i j)
  change MemLp (shiftedOrderChartDescend L₁ L₂ c) ∞ (periodicEnergyMeasure R₀)
  exact shiftedOrderChart_memLp_top (shiftedOrderChartDescend_continuous hc h₁ h₂) R₀

/-- The weighted load cut off on the auxiliary chart has a periodic `L²`
realization with the prescribed values on the interior ball. -/
theorem shiftedOrderChartActual_exists_source (L₁ L₂ ρ R₀ : ℝ) (rate : Angles)
    (e : OrthonormalBasis (Fin 3) ℝ Space) {g₀ b : Slow → ℝ}
    (hg : ContDiff ℝ 2 g₀) (hb : Continuous b)
    (hg₁ : Periodic g₀ ((L₁, 0), (0 : Space))) (hg₂ : Periodic g₀ ((0, L₂), (0 : Space)))
    (hb₁ : Periodic b ((L₁, 0), (0 : Space))) (hb₂ : Periodic b ((0, L₂), (0 : Space)))
    (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0)
    {U : Set Slow} (hU : IsOpen U)
    (hχ : Prod.snd ⁻¹' tsupport (shiftedOrderSpatialCutoff ρ) ⊆ U)
    (hw : ∀ z ∈ U, seedSlope (shiftedInteriorChartGraphFirst e
      (fun η ↦ graphTrialBallSlowSlice rate η g₀) z) ≠ 0) :
    ∃ F : Domain → ℝ, MemLp F 2 (periodicEnergyMeasure R₀) ∧
      ∀ z : Slow, ‖z.2‖ < ρ →
        F (periodicEnergyCover ((z.1.1 / L₁, z.1.2 / L₂), z.2)) =
          shiftedOrderChartWeightedSource rate e g₀ b z := by
  let χ := shiftedOrderSpatialCutoff ρ
  let c : Slow → ℝ := fun z ↦ χ z.2 * shiftedOrderChartWeightedSource rate e g₀ b z
  have hc : Continuous c := by
    have hh := shiftedOrderChartWeightedSource_continuousOn rate e hg hb hw
    have ht : tsupport c ⊆ U :=
      tsupport_mul_subset_left.trans ((tsupport_comp_subset_preimage χ continuous_snd).trans hχ)
    exact ContinuousOn.continuous_of_tsupport_subset
      (((shiftedOrderSpatialCutoff_continuous ρ).comp continuous_snd).continuousOn.mul hh) hU ht
  have hper {τ : Angles} (hgτ : Periodic g₀ (τ, (0 : Space)))
      (hbτ : Periodic b (τ, (0 : Space))) : Periodic c (τ, (0 : Space)) := by
    have hgg : ∀ z : Slow, g₀ (z.1 + τ, z.2) = g₀ z := by
      intro z
      simpa only [Prod.mk_add_mk, add_zero] using hgτ (z.1, z.2)
    intro z
    rcases z with ⟨η, x⟩
    simpa only [c, Prod.mk_add_mk, add_zero, shiftedOrderChartWeightedSource,
      shiftedInteriorChartGraphFirst, graphTrialBallSlowSlice_add_angle hgg] using
      congrArg (fun t : ℝ ↦ χ x *
        ((seedSpacelike (acousticInteriorCartesianFirst e (graphTrialBallSlowSlice rate η g₀)
          (0, x)) / seedSlope (acousticInteriorCartesianFirst e
            (graphTrialBallSlowSlice rate η g₀) (0, x))) * t))
        (hbτ (η, acousticHyperboloidToSimilarity x))
  have h₁ := hper hg₁ hb₁
  have h₂ := hper hg₂ hb₂
  have htop := shiftedOrderChart_memLp_top (shiftedOrderChartDescend_continuous hc h₁ h₂) R₀
  refine ⟨shiftedOrderChartDescend L₁ L₂ c, MemLp.mono_exponent htop le_top, ?_⟩
  rintro ⟨⟨η₁, η₂⟩, x⟩ hx
  rw [shiftedOrderChartDescend_cover h₁ h₂, mul_div_cancel₀ _ hL₁, mul_div_cancel₀ _ hL₂]
  change shiftedOrderSpatialCutoff ρ x *
      shiftedOrderChartWeightedSource rate e g₀ b ((η₁, η₂), x) =
    shiftedOrderChartWeightedSource rate e g₀ b ((η₁, η₂), x)
  rw [shiftedOrderSpatialCutoff_eq_one_on_ball ρ x (mem_ball_zero_iff.mpr hx), one_mul]

end NLW
