module

public import NLW.Acoustic.JoinedLinearShiftedPush
public import NLW.Acoustic.JoinedLinearShiftedSource
import all NLW.Acoustic.JoinedLinearShiftedCell
import NLW.Radial.JoinedLinearBallVolume
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The transfer of square integrable functions to joined sources

Section 6.5. A smooth periodic function of the ball coordinates supported in `|Y| < R` defines a
joined source, also if `R` is beyond the interface. The norm of order zero with weight one of this
source is bounded by the `L²` norm of the function on the periodic cell, with a constant which
depends on `ε` and `R`. Hence the map extends to all square integrable functions on the cell. The
function read from the joined source is the given function. -/

public section

open Filter Finset MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The square integral of the lift over a period cell is the square of the norm of the class. -/
theorem lintegral_cover_eq_norm_sq {R : ℝ} {F : OuterTorus × Space → ℝ}
    (hF : MemLp F 2 (periodicEnergyMeasure R)) {f : Cell → ℝ}
    (h : ∀ y, F (periodicEnergyCover y) = f y) :
    ∫⁻ y in cellBall R, ENNReal.ofReal (f y ^ 2) ∂joinedCellVolume =
      ENNReal.ofReal (‖hF.toLp F‖ ^ 2) := by
  have hmp := measurePreserving_cellCover R
  have hc := eLpNorm_comp_measurePreserving hF.aestronglyMeasurable hmp (p := 2)
  have h₁ (y : Cell) : ‖(F ∘ periodicEnergyCover) y‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (f y ^ 2) := by
    rw [Function.comp_apply, h, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
      zero_le_two, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp)
    (hF.aestronglyMeasurable.comp_measurePreserving hmp), ENNReal.toReal_ofNat] at hc
  simp only [h₁] at hc
  have hfin := hF.eLpNorm_ne_top
  rw [Lp.norm_toLp, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin, ← hc,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

namespace JoinedParams

variable (q : JoinedParams)

section Slots

/-- Bounds of the square integrals of the derivatives of the two components bound the norm of a
joined source with weight one. -/
theorem exists_norm_sourceJet_le_of_lintegral (j : ℕ) : ∃ N : ℝ, 0 ≤ N ∧ ∀ (h : Ball × Smooth)
    (M : ℝ), 0 ≤ M →
      ∫⁻ y, ENNReal.ofReal (smallJet (joinedLinearPoint y) joinedLinearBallLetter j h.1 ^ 2)
        ∂q.ballMeasure none ≤ ENNReal.ofReal (M ^ 2) →
      ∫⁻ z, ENNReal.ofReal (smallJet (joinedLinearPoint z) q.outerLetter j h.2 ^ 2)
        ∂q.outerMeasure none ≤ ENNReal.ofReal (M ^ 2) →
      ‖q.sourceJet j none h‖ ≤ N * M := by
  have key {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [MeasurableSpace E]
      (D : I → Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)) {μ : Measure E}
      (hμ : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 μ) (f : joinedSmoothAlgebra E) {M : ℝ}
      (hM : 0 ≤ M) (h : ∫⁻ z, ENNReal.ofReal (smallJet (joinedLinearPoint z) D j f ^ 2) ∂μ ≤
        ENNReal.ofReal (M ^ 2)) (w : JoinedLinearWord I j) :
      ‖joinedSmoothToLp hμ (w.map D f)‖ ≤ M := by
    have h₁ : ENNReal.ofReal (‖joinedSmoothToLp hμ (w.map D f)‖ ^ 2) ≤ ENNReal.ofReal (M ^ 2) := by
      rw [← lintegral_smooth_sq hμ]
      refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_).trans h
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (w.abs_map_le D z f) 2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hM two_ne_zero).1
      ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg M)).1 h₁)
  refine ⟨∑ _w : JoinedLinearWord (Fin 2 ⊕ Fin 3) j, 1 +
    ∑ _w : JoinedLinearWord (Option (Fin 2 ⊕ Fin 3)) j, 1, by positivity, fun h M hM h₁ h₂ => ?_⟩
  refine (norm_slots_le_sum _).trans ?_
  rw [add_mul, sum_mul, sum_mul, one_mul]
  exact add_le_add
    (sum_le_sum fun w _ => key joinedLinearBallLetter (q.ballMeasure_memLp none) h.1 hM h₁ w)
    (sum_le_sum fun w _ => key q.outerLetter (q.outerMeasure_memLp none) h.2 hM h₂ w)

/-- The measure of the ball slots with weight one is at most Lebesgue measure of the period cell. -/
theorem lintegral_ballMeasure_le {h : Cell → ℝ≥0∞} (hm : Measurable h) :
    ∫⁻ y, h y ∂q.ballMeasure none ≤ ∫⁻ y, h y ∂joinedCellVolume := by
  let B : Set Space := hyperbolicChartClosedBall 0 q.xiCut
  have hB : MeasurableSet B := measurableSet_hyperbolicChartClosedBall _ _
  let G := fun Y : Space => ∫⁻ Θ, h (Θ, Y) ∂smallTorusMeasure
  have hG : Measurable G := hm.lintegral_prod_left'
  have hS : SFinite (hyperbolicChartVolume.restrict B) := by
    unfold hyperbolicChartVolume
    infer_instance
  have hT : Measurable fun x : Space => ENNReal.ofReal (joinedHyperboloidTime x)⁻¹ := by
    have h : Continuous joinedHyperboloidTime := by
      unfold joinedHyperboloidTime
      exact Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))
    exact h.measurable.inv.ennreal_ofReal
  have h₃ : q.ballMeasure none = q.ballBaseMeasure := by
    change Measure.withDensity _ (fun _ => ENNReal.ofReal (1 : ℝ)) = _
    rw [ENNReal.ofReal_one]
    exact withDensity_one
  have h₂ : ∫⁻ y, h y ∂q.ballMeasure none =
      ∫⁻ Y in B, ENNReal.ofReal (joinedHyperboloidTime Y)⁻¹ * G Y := by
    rw [h₃]
    refine (lintegral_prod_symm' _ hm).trans ?_
    change ∫⁻ Y in B, G Y ∂hyperbolicChartVolume = _
    rw [hyperbolicChartVolume, restrict_withDensity hB,
      lintegral_withDensity_eq_lintegral_mul _ hT hG]
    rfl
  rw [h₂, joinedCellVolume, lintegral_prod_symm' _ hm]
  refine (lintegral_mono fun Y => ?_).trans (setLIntegral_le_lintegral _ _)
  refine mul_le_of_le_one_left' ?_
  rw [ENNReal.ofReal_le_one]
  refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)
  linarith [sq_nonneg ‖Y‖]

end Slots

section Level

/-- The level of `κ` below which the outer component of the transferred source is modified. -/
noncomputable def transferLevel (R : ℝ) : ℝ :=
  min (q.K / 4) (radialKappa q.α q.L (Real.arsinh R) / 2)

theorem transferLevel_pos (R : ℝ) : 0 < q.transferLevel R :=
  lt_min (div_pos q.K_pos four_pos)
    (half_pos (div_pos (Real.exp_pos _) (mul_pos q.alpha_pos q.L_pos)))

theorem transferLevel_le (R : ℝ) : q.transferLevel R ≤ q.K / 4 := min_le_left _ _

theorem transferLevel_le_K (R : ℝ) : q.transferLevel R ≤ q.K :=
  (q.transferLevel_le R).trans (by linarith [q.K_pos])

theorem two_mul_transferLevel_le {R : ℝ} {Y : Space} (hY : ‖Y‖ ≤ R) :
    2 * q.transferLevel R ≤ q.ballKappa Y := by
  have h₁ : q.transferLevel R ≤ radialKappa q.α q.L (Real.arsinh R) / 2 := min_le_right _ _
  have h₂ : radialKappa q.α q.L (Real.arsinh R) ≤ q.ballKappa Y :=
    div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by
      linarith [Real.arsinh_le_arsinh.2 hY])) (mul_pos q.alpha_pos q.L_pos).le
  linarith

end Level

variable (R : ℝ)

/-- The outer component of the transferred source. -/
noncomputable def transferOuter : Ball →ₗ[ℝ] Smooth :=
  q.push (q.transferLevel_pos R) (q.transferLevel_le_K R)

/-- The joined source of a smooth periodic function supported in `|Y| < R`. -/
noncomputable def transferSmooth : cellCore R →ₗ[ℝ] q.sourceSpace where
  toFun g := ⟨((g : Ball), q.transferOuter R g), q.pair_mem_sourceSpace (q.transferLevel_pos R)
    (q.transferLevel_le_K R) (by linarith [q.transferLevel_le R, q.K_pos]) g.2.1⟩
  map_add' g g' := Subtype.ext <| Prod.ext rfl (map_add (q.transferOuter R) (g : Ball) g')
  map_smul' c g := Subtype.ext <| Prod.ext rfl (map_smul (q.transferOuter R) c (g : Ball))

theorem coe_transferSmooth (g : cellCore R) : (q.transferSmooth R g : Ball × Smooth) =
    ((g : Ball), q.transferOuter R g) := by
  rfl

/-- The function read from the transferred source is the given function on `|Y| ≤ R`. -/
theorem readSource_transferSmooth (g : cellCore R) {y : Cell} (hy : ‖y.2‖ ≤ R) :
    q.readSource (q.transferSmooth R g).1 y = ((g : Ball) : Cell → ℝ) y := by
  rw [q.coe_transferSmooth, readSource]
  split_ifs with hκ
  · rfl
  · have h₁ := (q.ballKappa_lt_iff y.2).1 (not_le.1 hκ)
    have hY : y.2 ≠ 0 := norm_pos_iff.1 (q.interfaceRadius_pos.trans h₁)
    have h₂ : (q.transferOuter R g : Outer → ℝ) (q.readPoint y) =
        q.sourceFactorAt y.2 * ((g : Ball) : Cell → ℝ) y :=
      q.push_readPoint (q.transferLevel_pos R) (q.transferLevel_le_K R) (g : Ball) hY
        (q.two_mul_transferLevel_le hy) (by linarith [not_le.1 hκ, q.K_pos])
    rw [h₂, inv_mul_cancel_left₀ (q.sourceFactorAt_pos _).ne']

private theorem exists_factor_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Cell,
    ‖y.2‖ ∈ Ioc q.interfaceRadius R → |q.sourceFactorAt y.2| ≤ C := by
  let S : Set Space := {Y | q.interfaceRadius ≤ ‖Y‖ ∧ ‖Y‖ ≤ R}
  have hS : IsCompact S := by
    have h := isCompact_closedBall (0 : Space) R
    rw [show Metric.closedBall (0 : Space) R = {Y : Space | ‖Y‖ ≤ R} from
      Set.ext fun Y => mem_closedBall_zero_iff] at h
    exact h.inter_left (isClosed_le continuous_const continuous_norm)
  have hc : ContinuousOn q.sourceFactorAt S := fun Y hY =>
    (q.contDiffAt_sourceFactorAt (norm_pos_iff.1
      (q.interfaceRadius_pos.trans_le hY.1))).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hc
  exact ⟨|C|, abs_nonneg _, fun y hy => (hC y.2 ⟨hy.1.le, hy.2⟩).trans (le_abs_self C)⟩

/-- The norm of order zero of the transferred source is at most a constant times the `L²` norm. -/
theorem exists_norm_transferSmooth_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ g : cellCore R,
    ‖q.smoothSourceJet 0 none (q.transferSmooth R g)‖ ≤ C * ‖coreToLp R (cellCoreEquiv R g)‖ := by
  obtain ⟨N, hN, hslots⟩ := q.exists_norm_sourceJet_le_of_lintegral 0
  obtain ⟨C, hC, hfac⟩ := q.exists_factor_le R
  obtain ⟨D, hD, hout⟩ := q.exists_lintegral_outer_le R
  refine ⟨N * (1 + Real.sqrt (D * C ^ 2)), by positivity, fun g => ?_⟩
  set M := ‖coreToLp R (cellCoreEquiv R g)‖ with hM
  have hcell : ∫⁻ y in cellBall R, ENNReal.ofReal (((g : Ball) : Cell → ℝ) y ^ 2)
      ∂joinedCellVolume = ENNReal.ofReal (M ^ 2) :=
    lintegral_cover_eq_norm_sq (memLp_dirichletCore (cellCoreEquiv R g))
      fun y => cellCoreEquiv_cover g y
  obtain ⟨r, hr, hzero⟩ := g.2.2
  have hg : Continuous ((g : Ball) : Cell → ℝ) :=
    (joinedSmoothAlgebra_contDiff (g : Ball)).continuous
  have hgm : Measurable fun y : Cell => ENNReal.ofReal (((g : Ball) : Cell → ℝ) y ^ 2) :=
    (hg.pow 2).measurable.ennreal_ofReal
  have hfull : ∫⁻ y, ENNReal.ofReal (((g : Ball) : Cell → ℝ) y ^ 2) ∂joinedCellVolume =
      ENNReal.ofReal (M ^ 2) := by
    rw [← hcell, ← lintegral_indicator (measurableSet_cellBall R)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ cellBall R
    · exact (indicator_of_mem hy fun y => ENNReal.ofReal (((g : Ball) : Cell → ℝ) y ^ 2)).symm
    · rw [indicator_of_notMem hy, hzero y (hr.le.trans (not_le.1 hy).le), zero_pow two_ne_zero,
        ENNReal.ofReal_zero]
  have hle : M ≤ (1 + Real.sqrt (D * C ^ 2)) * M :=
    le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  rw [mul_assoc]
  refine hslots (q.transferSmooth R g).1 _ (by positivity) ?_ ?_
  · refine le_trans (le_of_eq ?_) (((q.lintegral_ballMeasure_le hgm).trans_eq hfull).trans
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hle 2)))
    refine lintegral_congr fun y => congrArg ENNReal.ofReal ?_
    exact sq_abs (((g : Ball) : Cell → ℝ) y)
  · have hH : Continuous (q.transferOuter R g : Outer → ℝ) :=
      (joinedSmoothAlgebra_contDiff _).continuous
    have hper := q.push_mem_periodic (q.transferLevel_pos R) (q.transferLevel_le_K R) g.2.1
    have h₁ := hout (fun z => ENNReal.ofReal ((q.transferOuter R g : Outer → ℝ) z ^ 2))
      (fun y => ENNReal.ofReal (C ^ 2) * ENNReal.ofReal (((g : Ball) : Cell → ℝ) y ^ 2))
      (hH.pow 2).measurable.ennreal_ofReal (hgm.const_mul _)
      (isCellPeriodic_outer (g := fun z => ENNReal.ofReal ((q.transferOuter R g : Outer → ℝ) z ^ 2))
        fun i z => congrArg (fun t : ℝ => ENNReal.ofReal (t ^ 2)) (hper i z))
      (fun y hy => by
        have hκ := (q.ballKappa_lt_iff y.2).2 hy.1
        have h₂ : (q.transferOuter R g : Outer → ℝ) (q.readPoint y) =
            q.sourceFactorAt y.2 * ((g : Ball) : Cell → ℝ) y :=
          q.push_readPoint (q.transferLevel_pos R) (q.transferLevel_le_K R) (g : Ball)
            (norm_pos_iff.1 (q.interfaceRadius_pos.trans hy.1)) (q.two_mul_transferLevel_le hy.2)
              (by linarith [q.K_pos])
        rw [h₂, mul_pow, ← ENNReal.ofReal_mul (sq_nonneg C)]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hfac y hy) 2)
      (fun z hz hx hnot => by
        have h₂ : (q.transferOuter R g : Outer → ℝ) z = 0 :=
          q.push_eq_zero (q.transferLevel_pos R) (q.transferLevel_le_K R)
            (fun y hy => hzero y (hr.le.trans hy.le)) (fun Y hY => q.two_mul_transferLevel_le hY)
              hz hx fun Y hY hκ heq => hnot ⟨‖Y‖, ⟨(q.ballKappa_lt_iff Y).1 hκ, hY⟩, heq⟩
        rw [h₂, zero_pow two_ne_zero, ENNReal.ofReal_zero])
    have h₃ : ∫⁻ z, ENNReal.ofReal
        (smallJet (joinedLinearPoint z) q.outerLetter 0 (q.transferOuter R g) ^ 2)
          ∂q.outerMeasure none =
        ∫⁻ z, ENNReal.ofReal ((q.transferOuter R g : Outer → ℝ) z ^ 2) ∂q.outerMeasure none :=
      lintegral_congr fun z => congrArg ENNReal.ofReal
        (sq_abs ((q.transferOuter R g : Outer → ℝ) z))
    refine h₃.trans_le (h₁.trans ?_)
    calc
      _ ≤ ENNReal.ofReal D * ∫⁻ y, ENNReal.ofReal (C ^ 2) *
          ENNReal.ofReal (((g : Ball) : Cell → ℝ) y ^ 2) ∂joinedCellVolume :=
        mul_le_mul_right (setLIntegral_le_lintegral _ _) _
      _ = ENNReal.ofReal (D * C ^ 2 * M ^ 2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hfull,
          ← ENNReal.ofReal_mul (sq_nonneg C), ← ENNReal.ofReal_mul hD.le, mul_assoc]
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg M)
        have h₄ : 0 ≤ D * C ^ 2 := by positivity
        nlinarith [Real.sq_sqrt h₄, Real.sqrt_nonneg (D * C ^ 2)]

/-- The space of the joined sources is complete, as a closed subspace. -/
noncomputable instance _root_.NLW.JoinedLinearShiftedTransfer.completeSource (j : ℕ) :
    CompleteSpace (q.Source j none) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private noncomputable def transferCore : periodicDirichletCore R →ₗ[ℝ] q.Source 0 none :=
  joinedHigherSourceOf (V := q.sourceSpace) (q.smoothSourceJet 0 none) ∘ₗ q.transferSmooth R ∘ₗ
    (cellCoreEquiv R).symm.toLinearMap

/-- The joined source of order zero of a square integrable function on the periodic cell with
`|Y| ≤ R`. -/
noncomputable def transfer : Lp ℝ 2 (periodicEnergyMeasure R) →L[ℝ] q.Source 0 none :=
  (q.transferCore R).extendOfNorm (coreToLp R)

theorem transfer_core (g : cellCore R) : q.transfer R (coreToLp R (cellCoreEquiv R g)) =
    joinedHigherSourceOf (V := q.sourceSpace) (q.smoothSourceJet 0 none)
      (q.transferSmooth R g) := by
  obtain ⟨C, -, hC⟩ := q.exists_norm_transferSmooth_le R
  have h := LinearMap.extendOfNorm_eq (f := q.transferCore R) (denseRange_coreToLp R)
    ⟨C, fun f => by
      have h₁ := hC ((cellCoreEquiv R).symm f)
      rw [LinearEquiv.apply_symm_apply] at h₁
      exact h₁⟩ (cellCoreEquiv R g)
  refine h.trans ?_
  change joinedHigherSourceOf (V := q.sourceSpace) (q.smoothSourceJet 0 none)
    (q.transferSmooth R ((cellCoreEquiv R).symm (cellCoreEquiv R g))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The function read from the transferred source is the given function. -/
theorem sourceRead_transfer (s : Lp ℝ 2 (periodicEnergyMeasure R)) :
    q.sourceRead R (q.transfer R s) = s := by
  refine congrFun ((denseRange_coreToLp R).equalizer
    ((q.sourceRead R).continuous.comp (q.transfer R).continuous) continuous_id
      (funext fun f => ?_)) s
  obtain ⟨g, rfl⟩ := (cellCoreEquiv R).surjective f
  change q.sourceRead R (q.transfer R (coreToLp R (cellCoreEquiv R g))) =
    coreToLp R (cellCoreEquiv R g)
  rw [q.transfer_core, q.sourceRead_jet]
  refine Lp.ext ?_
  have hball : ∀ᵐ z ∂periodicEnergyMeasure R, ‖z.2‖ ≤ R := by
    refine Measure.quasiMeasurePreserving_snd.ae (p := fun Y : Space => ‖Y‖ ≤ R) ?_
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with Y hY
    exact mem_closedBall_zero_iff.1 hY
  filter_upwards [q.sourceReadSmooth_cover R (q.transferSmooth R g), hball,
    coeFn_coreToLp (cellCoreEquiv R g)] with z hz hz' hz''
  obtain ⟨y, hy⟩ : ∃ y : Cell, periodicEnergyCover y = z :=
    ⟨((shiftedCloseCircleRep z.1.1, shiftedCloseCircleRep z.1.2), z.2),
      Prod.ext (Prod.ext (coe_shiftedCloseCircleRep _) (coe_shiftedCloseCircleRep _)) rfl⟩
  have hy' : ‖y.2‖ ≤ R := by rw [← hy] at hz'; exact hz'
  rw [hz y hy, hz'', q.readSource_transferSmooth R g hy', ← hy, cellCoreEquiv_cover]

end JoinedParams

end NLW
