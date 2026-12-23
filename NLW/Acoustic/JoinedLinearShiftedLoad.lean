module

public import NLW.Acoustic.ShiftedCloseGraphActual
import all NLW.Acoustic.ShiftedOrderChartActual
import all NLW.Acoustic.ShiftedCloseGraphActual

/-! # Regularity of the weighted load in the hyperboloidal coordinates

Section 6.5, Theorem 3(i). The load of the shifted equation, multiplied by the ratio of the two
geometric quantities of the graph, is of class `C^k` when the source is of class `C^k`, the graph of
class `C^(k+1)` and the slope of the graph does not vanish. For a base with `GraphJoinBaseInputs`
the file also gives the regularity, periodicity and non-degeneracy of the hyperboloid graph and
identifies the coefficient array on the cylinder. -/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "ST" => ℝ × Space
local notation "Index" => Option (Fin 3)
local notation "Order" => {n : ℕ // 3 ≤ n ∧ n ≤ 200}

variable {rate : Angles} (e : OrthonormalBasis (Fin 3) ℝ Space)

/-- The first jet of the graph in the interior chart loses one derivative. -/
theorem contDiff_chartGraphFirst {k : ℕ} {g : Slow → ℝ} (hg : ContDiff ℝ (k + 1 : ℕ) g) :
    ContDiff ℝ k (shiftedInteriorChartGraphFirst e fun η => graphTrialBallSlowSlice rate η g) := by
  have hF : ContDiff ℝ (k + 1 : ℕ) (Function.uncurry
      (fun z : Angles × ST => graphTrialBallSlowSlice rate z.1 g)) :=
    hg.comp (((contDiff_snd.fst.smul contDiff_const).add contDiff_fst.fst).prodMk contDiff_snd.snd)
  have hD : ContDiff ℝ k (fun z : Angles × ST =>
      fderiv ℝ (graphTrialBallSlowSlice rate z.1 g) z.2) :=
    ContDiff.fderiv hF contDiff_snd (by exact_mod_cast le_rfl)
  have hD' := hD.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd) :
    ContDiff ℝ k fun z : Slow => (z.1, ((0 : ℝ), z.2)))
  have hE (i : Fin 3) : ContDiff ℝ k
      (fun z : Slow => ((0, interiorHyperbolicFrameMap z.2 (e i)) : ST)) :=
    contDiff_const.prodMk ((contDiff_interiorHyperbolicFrameMap.comp contDiff_snd).clm_apply
      contDiff_const)
  unfold shiftedInteriorChartGraphFirst acousticInteriorCartesianFirst
  exact (hD'.clm_apply contDiff_const).prodMk (contDiff_pi.2 fun i => hD'.clm_apply (hE i))

/-- If the slope of the graph does not vanish, the weighted load has the regularity of the source
and of the first jet of the graph. -/
theorem contDiff_weightedSource {k : ℕ} {g b : Slow → ℝ} (hg : ContDiff ℝ (k + 1 : ℕ) g)
    (hb : ContDiff ℝ k b) (hw : ∀ z, seedSlope (shiftedInteriorChartGraphFirst e
      (fun η => graphTrialBallSlowSlice rate η g) z) ≠ 0) :
    ContDiff ℝ k (shiftedOrderChartWeightedSource rate e g b) := by
  have hP := contDiff_chartGraphFirst (rate := rate) e hg
  have h₁ : ContDiff ℝ k fun z => seedSlope (shiftedInteriorChartGraphFirst e
      (fun η => graphTrialBallSlowSlice rate η g) z) := contDiff_const.add hP.fst
  have h₂ : ContDiff ℝ k fun z => seedSpacelike (shiftedInteriorChartGraphFirst e
      (fun η => graphTrialBallSlowSlice rate η g) z) :=
    contDiff_const.sub (ContDiff.sum fun i _ => (contDiff_pi.1 hP.snd i).pow 2)
  exact (h₂.div h₁ hw).mul (hb.comp (contDiff_fst.prodMk
    (contDiff_acousticHyperboloidToSimilarity.comp contDiff_snd)))

theorem weightedSource_periodic {g b : Slow → ℝ} {c : Angles} (hg : Periodic g (c, (0 : Space)))
    (hb : Periodic b (c, (0 : Space))) :
    Periodic (shiftedOrderChartWeightedSource rate e g b) (c, (0 : Space)) :=
  shiftedCloseGraph_source_periodic rate e hg hb

/-- The properties of the hyperboloid graph of a base with `GraphJoinBaseInputs` used by the local
solver. -/
theorem GraphJoinBaseInputs.hyperboloidGraph {p : ℕ} {δ R εb : ℝ} {base : Slow → ℝ}
    (h : GraphJoinBaseInputs p rate 1 1 δ R εb base) :
    let g₀ := hyperboloidBaseGraph base
    let J := shiftedInteriorChartGraphFirst e fun η => graphTrialBallSlowSlice rate η g₀
    ContDiff ℝ (trialWaveBallOrder 2 + 3 : ℕ) g₀ ∧ Periodic g₀ ((1, 0), (0 : Space)) ∧
      Periodic g₀ ((0, 1), (0 : Space)) ∧ (∀ z, seedSpacelike (J z) ≠ 0) ∧
        ∀ z, seedSlope (J z) ≠ 0 := by
  intro g₀ J
  have hR1 : 1 < R := h.one_lt_radius
  obtain ⟨-, -, -, -, hε, hbC, hper, hgeom, -⟩ := h
  have hb1 : ContDiff ℝ 1 base := hbC.of_le
    (by exact_mod_cast (show 1 ≤ trialWaveBallOrder 2 + 3 by omega))
  have hslope := seedSlope_hyperboloidBaseGraph_pos e hb1 hR1 (fun θ y hy => (hgeom θ y hy).2)
  have hspacelike := seedSpacelike_hyperboloidBaseGraph_pos e hb1 hR1 hε
    (rate := rate) (fun θ y hy => (hgeom θ y hy).1)
  exact ⟨ContDiff.hyperboloidBaseGraph hbC,
    Function.Periodic.hyperboloidBaseGraph (hper _ (by simp)),
    Function.Periodic.hyperboloidBaseGraph (hper _ (by simp)), fun z => (hspacelike z.1 z.2).ne',
      fun z => (hslope z.1 z.2).ne'⟩

/-- On the cylinder of radius `ρ ≤ R₀` the coefficient array of the periodic problem is almost
everywhere the one of the hyperboloid graph of the base. -/
theorem GraphJoinBaseInputs.array_cover {p : ℕ} {δ R εb : ℝ} {base : Slow → ℝ}
    (h : GraphJoinBaseInputs p rate 1 1 δ R εb base) {ρ R₀ : ℝ} (hρ : ρ ≤ R₀) (n : Order)
    (i j : Option Index) :
    (fun z => (h.memLp_shiftedCloseGraphArray e ρ R₀ n i j).toLp _ (periodicEnergyCover z))
      =ᵐ[(volume : Measure Slow).restrict (univ ×ˢ Metric.ball (0 : Space) ρ)]
        shiftedActualCoefficient (2 / ((p : ℝ) - 1)) δ (((n.val - 1 : ℕ) : ℝ) * δ) e rate
          (hyperboloidBaseGraph base) i j := by
  obtain ⟨-, hg₁, hg₂, -⟩ := h.hyperboloidGraph e
  have h₀ := ae_restrict_of_ae_restrict_of_subset
    (prod_mono subset_rfl (Metric.ball_subset_ball hρ))
      (ae_eq_cylinder_of_ae_eq_periodicEnergyMeasure
        (h.memLp_shiftedCloseGraphArray e ρ R₀ n i j).coeFn_toLp)
  filter_upwards [h₀, ae_restrict_mem (MeasurableSet.univ.prod measurableSet_ball)] with z hz hzW
  exact hz.trans (shiftedCloseGraph_array_cover rate e hg₁ hg₂ n i j z hzW)

end NLW
