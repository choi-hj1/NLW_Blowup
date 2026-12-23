module

public import NLW.Acoustic.JoinedLinearShiftedDivergence
public import NLW.Acoustic.ShiftedCloseSolverReadPoint
import all NLW.Acoustic.ShiftedPeriodicEnergySpace
import all NLW.Acoustic.ShiftedPointwiseEquation
import NLW.Acoustic.ShiftedCloseInterior
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The weak equation of a smooth periodic field

Section 6.5, Theorem 3(i). Let `u` be a smooth periodic function in the core of the energy space and
let `f` be the shifted operator of `u` on the cylinder of radius `ρ`. The energy form of `u` against
a smooth periodic test which vanishes near and beyond the cylinder of radius `ρ` is the pairing of
`f` with the test. The test is periodic, not compactly supported in the angles. The theorem assumes
`α ≠ 0`, a regular periodic non-degenerate graph, and a coefficient array equal on the cylinder to
the one of the graph. The coefficient and source identities are required only inside `ρ`. The array
and source retain their global `L^∞` and `L²` assumptions. -/

public section

open Filter Finset Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Domain" => OuterTorus × Space
local notation "Index" => Option (Fin 3)

private theorem cellVolume_eq : joinedCellVolume =
    (volume : Measure Cell).restrict ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ univ) := by
  change _ = ((volume : Measure (ℝ × ℝ)).prod (volume : Measure Space)).restrict _
  rw [joinedCellVolume, smallTorusMeasure, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.prod_restrict]
  rfl

/-- A property which holds almost everywhere on the cylinder holds almost everywhere on its part in
the period cell. -/
theorem ae_cellVolume_of_cylinder {ρ : ℝ} {P : Cell → Prop}
    (h : ∀ᵐ y ∂(volume : Measure Cell).restrict (univ ×ˢ Metric.ball (0 : Space) ρ), P y) :
    ∀ᵐ y ∂joinedCellVolume, ‖y.2‖ < ρ → P y := by
  have h₁ : ∀ᵐ y ∂(volume : Measure Cell), y ∈ univ ×ˢ Metric.ball (0 : Space) ρ → P y :=
    (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_ball)).1 h
  rw [cellVolume_eq]
  filter_upwards [ae_restrict_of_ae h₁] with y hy hy'
  exact hy ⟨mem_univ _, mem_ball_zero_iff.2 hy'⟩

section Flux

variable {α ρ : ℝ} {rate : ℝ × ℝ} {e : OrthonormalBasis (Fin 3) ℝ Space} {g : Cell → ℝ}

private theorem chartFlux_periodic {c : ℝ × ℝ} (hg : Periodic g (c, 0)) (k l : Index) :
    Periodic (chartFlux α rate e g k l) (c, 0) := fun z => by
  have h : ∀ q : Cell, g (q.1 + c, q.2) = g q := fun q => by
    simpa only [Prod.mk_add_mk, add_zero] using hg (q.1, q.2)
  change shiftedInteriorCartesianFluxMatrix α e (graphTrialBallSlowSlice rate (z.1 + c) g) k l
    (0, z.2 + 0) = _
  rw [graphTrialBallSlowSlice_add_angle h, add_zero]
  rfl

private theorem fderiv_periodic {u : Cell → ℝ} {c : Cell} (hu : Periodic u c) :
    Periodic (fderiv ℝ u) c := fun z => by
  have h : (fun y => u (y + c)) = u := funext hu
  have h₁ := fderiv_comp_add_right (𝕜 := ℝ) (f := u) (x := z) c
  rw [← h₁, h]

end Flux

section Weak

variable {α δ γ ρ R : ℝ} {rate : ℝ × ℝ} {e : OrthonormalBasis (Fin 3) ℝ Space} {g : Cell → ℝ}

/-- The integral over the period cell of the energy form minus the pairing with the operator. -/
private theorem integral_form_sub_operator (hα : α ≠ 0) (hg : ContDiff ℝ 2 g)
    (hg₀ : Periodic g ((1, 0), 0)) (hg₁ : Periodic g ((0, 1), 0))
    (hM : ContDiff ℝ 1 fun z => seedTensor α (shiftedInteriorChartGraphFirst e
      (fun η => graphTrialBallSlowSlice rate η g) z))
    (hW : ∀ z, seedSpacelike (shiftedInteriorChartGraphFirst e
      (fun η => graphTrialBallSlowSlice rate η g) z) ≠ 0)
    (hw : ∀ z, seedSlope (shiftedInteriorChartGraphFirst e
      (fun η => graphTrialBallSlowSlice rate η g) z) ≠ 0)
    {u φ : Cell → ℝ} (hu : ContDiff ℝ ∞ u) (hu₀ : Periodic u ((1, 0), 0))
    (hu₁ : Periodic u ((0, 1), 0)) (hφ : ContDiff ℝ ∞ φ) (hφ₀ : Periodic φ ((1, 0), 0))
    (hφ₁ : Periodic φ ((0, 1), 0)) {s : ℝ} (hs : ∀ y : Cell, s ≤ ‖y.2‖ → φ y = 0) :
    let d := shiftedPeriodicEnergyDirection rate e
    ∫ z, ((∑ i, ∑ j, shiftedActualCoefficient α δ γ e rate g i j z * chartJet d u z i *
      chartJet d φ z j) - shiftedInteriorChartOperator α δ γ rate e
        (fun η => graphTrialBallSlowSlice rate η g) u z * φ z) ∂joinedCellVolume = 0 := by
  intro d
  let H (k l : Index) : Cell → ℝ := fun z => chartFlux α rate e g k l z * fderiv ℝ u z (d l) * φ z
  have hB (k l : Index) : ContDiff ℝ 1 (chartFlux α rate e g k l) :=
    contDiffOn_univ.1 (chartFlux_contDiffOn α rate e g hM.contDiffOn k l)
  have hH (k l : Index) : ContDiff ℝ 1 (H k l) :=
    ((hB k l).mul (((hu.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const))).mul
      (hφ.of_le (by simp))
  have hHper {c : ℝ × ℝ} (h₁ : Periodic g (c, 0)) (h₂ : Periodic u (c, 0))
      (h₃ : Periodic φ (c, 0)) (k l : Index) : Periodic (H k l) (c, 0) := fun z => by
    change chartFlux α rate e g k l (z + (c, 0)) * fderiv ℝ u (z + (c, 0)) (d l) *
      φ (z + (c, 0)) = _
    rw [chartFlux_periodic h₁ k l z, fderiv_periodic h₂ z, h₃ z]
  have hHs (k l : Index) (y : Cell) (hy : s ≤ ‖y.2‖) : H k l y = 0 :=
    mul_eq_zero_of_right _ (hs y hy)
  have hpoint (z : Cell) : (∑ i, ∑ j, shiftedActualCoefficient α δ γ e rate g i j z *
      chartJet d u z i * chartJet d φ z j) - shiftedInteriorChartOperator α δ γ rate e
        (fun η => graphTrialBallSlowSlice rate η g) u z * φ z =
      -∑ k, ∑ l, fderiv ℝ (H k l) z (d k) := by
    obtain ⟨y, hy⟩ := similarity_chart_surjective z.2
    have h := chartOperator_mul_eq_actual_add_divergence (δ := δ) (γ := γ) (ε := 1) isOpen_univ hα
      one_ne_zero rate e hg.contDiffOn (hu.of_le (by simp)).contDiffOn hφ
      (fun k l => (hB k l).contDiffOn) (fun z _ => hW z) (fun z _ => hw z)
      (mem_univ (z.1, similarityToHyperboloid y))
    dsimp only at h
    rw [hy] at h
    change shiftedInteriorChartOperator α δ γ rate e
      (fun η => graphTrialBallSlowSlice rate η g) u z * φ z = (∑ k, ∑ l, fderiv ℝ (H k l) z (d k)) +
        ∑ i, ∑ j, shiftedActualCoefficient α δ γ e rate g i j z * chartJet d u z i *
          chartJet d φ z j at h
    rw [h, sub_add_cancel_right]
  have hint (k l : Index) : Integrable (fun z => fderiv ℝ (H k l) z (d k)) joinedCellVolume := by
    refine integrable_cellVolume (s := s + 1)
      (((hH k l).continuous_fderiv one_ne_zero).clm_apply continuous_const) fun y hy => ?_
    have h : H k l =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(continuous_snd.norm).continuousAt.eventually
        (lt_mem_nhds (show s < ‖y.2‖ by linarith))] with z hz
      exact hHs k l z hz.le
    rw [h.fderiv_eq, fderiv_const_apply, _root_.zero_apply]
  simp only [hpoint]
  rw [integral_neg, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint k l]
  refine neg_eq_zero.2 (sum_eq_zero fun k _ => ?_)
  rw [integral_finsetSum _ fun l _ => hint k l]
  exact sum_eq_zero fun l _ => integral_cellVolume_fderiv (hH k l) (hHper hg₀ hu₀ hφ₀ k l)
    (hHper hg₁ hu₁ hφ₁ k l) (hHs k l) (d k)

private theorem periodic_core (w : periodicDirichletCore R) :
    Periodic (w.val ∘ periodicEnergyCover) ((1, 0), 0) ∧
      Periodic (w.val ∘ periodicEnergyCover) ((0, 1), 0) := by
  constructor <;> intro z <;> exact congrArg w.val (by simp [periodicEnergyCover])

/-- The pairing of a source with an element of the energy space. -/
theorem sourceTest_eq_inner {I : Type*} [Fintype I] (d : I → Cell) (R : ℝ)
    (f : Lp ℝ 2 (periodicEnergyMeasure R)) (v : periodicDirichletEnergy d R) :
    periodicEnergySourceTest d R f v = inner ℝ f (v.val none) := by
  rfl

/-- The field slot of an element of the smooth core. -/
theorem coreInclusion_none {I : Type*} [Fintype I] (d : I → Cell) (v : periodicDirichletCore R) :
    ((periodicDirichletCoreInclusion d R v).val none : Domain → ℝ) =ᵐ[periodicEnergyMeasure R]
      v.val := (memLp_periodicEnergyJet d v none).coeFn_toLp

/-- Section 6.5, Theorem 3(i): the weak equation of a smooth periodic field `u` against the smooth
periodic tests which vanish near and beyond the cylinder of radius `ρ`. The coefficient array is the
one of the graph `g` on this cylinder, and `f` is the operator of `u` there. Further hypotheses are
`α ≠ 0` and the regularity, periodicity and non-degeneracy of `g`. -/
theorem periodicEnergyForm_core_eq_sourceTest (hα : α ≠ 0) (hg : ContDiff ℝ 2 g)
    (hg₀ : Periodic g ((1, 0), 0)) (hg₁ : Periodic g ((0, 1), 0))
    (hM : ContDiff ℝ 1 fun z => seedTensor α (shiftedInteriorChartGraphFirst e
      (fun η => graphTrialBallSlowSlice rate η g) z))
    (hW : ∀ z, seedSpacelike (shiftedInteriorChartGraphFirst e
      (fun η => graphTrialBallSlowSlice rate η g) z) ≠ 0)
    (hw : ∀ z, seedSlope (shiftedInteriorChartGraphFirst e
      (fun η => graphTrialBallSlowSlice rate η g) z) ≠ 0)
    (A : PeriodicEnergyCoefficients Index R)
    (hA : ∀ i j, (fun z => A i j (periodicEnergyCover z)) =ᵐ[(volume : Measure Cell).restrict
      (univ ×ˢ Metric.ball (0 : Space) ρ)] shiftedActualCoefficient α δ γ e rate g i j)
    (u : periodicDirichletCore R) (f : Lp ℝ 2 (periodicEnergyMeasure R))
    (hf : (fun z => f (periodicEnergyCover z)) =ᵐ[(volume : Measure Cell).restrict
      (univ ×ˢ Metric.ball (0 : Space) ρ)] shiftedInteriorChartOperator α δ γ rate e
        (fun η => graphTrialBallSlowSlice rate η g) (u.val ∘ periodicEnergyCover))
    {v : periodicDirichletCore R} (hv : v ∈ periodicLocalTests ρ R) :
    let d := shiftedPeriodicEnergyDirection rate e
    periodicEnergyForm d R A (periodicDirichletCoreInclusion d R u)
      (periodicDirichletCoreInclusion d R v) =
        periodicEnergySourceTest d R f (periodicDirichletCoreInclusion d R v) := by
  intro d
  obtain ⟨s, hsρ, hs⟩ := hv
  obtain ⟨r, hr, hr'⟩ := v.2.2
  let μ := periodicEnergyMeasure R
  let φ : Cell → ℝ := v.val ∘ periodicEnergyCover
  -- both sides as integrals over the periodic cell
  have hjet (w : periodicDirichletCore R) (i : Option Index) :
      ((periodicDirichletCoreInclusion d R w).val i : Domain → ℝ) =ᵐ[μ]
        fun z => periodicEnergyJet d w.val z i := (memLp_periodicEnergyJet d w i).coeFn_toLp
  have hAint (i j : Option Index) : Integrable (fun z => A i j z *
      periodicEnergyJet d u.val z i * periodicEnergyJet d v.val z j) μ := by
    have h₁ : MemLp (fun z => A i j z * periodicEnergyJet d u.val z i) 2 μ :=
      MemLp.fun_mul (p := ⊤) (q := 2) (r := 2) (Lp.memLp (A i j)) (memLp_periodicEnergyJet d u i)
    exact h₁.integrable_mul (memLp_periodicEnergyJet d v j)
  have hfint : Integrable (fun z => f z * v.val z) μ :=
    (Lp.memLp f).integrable_mul (memLp_periodicEnergyJet d v none)
  let G : Domain → ℝ := fun z => (∑ i, ∑ j, A i j z * periodicEnergyJet d u.val z i *
    periodicEnergyJet d v.val z j) - f z * v.val z
  have hGint : Integrable G μ := (integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => hAint i j).sub hfint
  have hL : periodicEnergyForm d R A (periodicDirichletCoreInclusion d R u)
      (periodicDirichletCoreInclusion d R v) = ∫ z, ∑ i, ∑ j, A i j z *
        periodicEnergyJet d u.val z i * periodicEnergyJet d v.val z j ∂μ := by
    rw [periodicEnergyForm_apply, integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => hAint i j]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hAint i j]
    refine sum_congr rfl fun j _ => integral_congr_ae ?_
    filter_upwards [hjet u i, hjet v j] with z h₁ h₂
    rw [h₁, h₂]
  have hS : periodicEnergySourceTest d R f (periodicDirichletCoreInclusion d R v) =
      ∫ z, f z * v.val z ∂μ := by
    change inner ℝ f ((periodicDirichletCoreInclusion d R v).val none) = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hjet v none] with z h₁
    rw [h₁, RCLike.inner_apply, conj_trivial, mul_comm]
    rfl
  have hsub : (∫ z, ∑ i, ∑ j, A i j z * periodicEnergyJet d u.val z i *
      periodicEnergyJet d v.val z j ∂μ) - ∫ z, f z * v.val z ∂μ = ∫ z, G z ∂μ :=
    (integral_sub (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hAint i j)
      hfint).symm
  rw [hL, hS, ← sub_eq_zero, hsub]
  -- the integral on the cover
  have hmp := measurePreserving_cellCover R
  have hcover : ∫ z, G z ∂μ = ∫ y in cellBall R, G (periodicEnergyCover y) ∂joinedCellVolume := by
    change ∫ z, G z ∂periodicEnergyMeasure R = _
    rw [← hmp.map_eq]
    refine integral_map hmp.measurable.aemeasurable ?_
    rw [hmp.map_eq]
    exact hGint.aestronglyMeasurable
  let T : Cell → ℝ := fun y => (∑ i, ∑ j, shiftedActualCoefficient α δ γ e rate g i j y *
    chartJet d (u.val ∘ periodicEnergyCover) y i * chartJet d φ y j) -
      shiftedInteriorChartOperator α δ γ rate e (fun η => graphTrialBallSlowSlice rate η g)
        (u.val ∘ periodicEnergyCover) y * φ y
  have hae : ∀ᵐ y ∂joinedCellVolume, G (periodicEnergyCover y) = T y := by
    filter_upwards [ae_cellVolume_of_cylinder hf, ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
      ae_cellVolume_of_cylinder (hA i j)] with y h₁ h₂
    rcases lt_or_ge ‖y.2‖ ρ with hy | hy
    · change (∑ i, ∑ j, A i j (periodicEnergyCover y) * _ * _) - f (periodicEnergyCover y) * φ y = _
      rw [h₁ hy]
      refine congrArg (· - _) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
      rw [h₂ i j hy, core_jet_cover, core_jet_cover]
    · have hy' : s < ‖y.2‖ := hsρ.trans_le hy
      have h0 (j : Option Index) : chartJet d φ y j = 0 := by
        refine chartJet_zero d (notMem_tsupport_iff_eventuallyEq.2 ?_) j
        filter_upwards [(continuous_snd.norm).continuousAt.eventually (lt_mem_nhds hy')] with z hz
        exact hs (periodicEnergyCover z) hz.le
      have h : φ y = 0 := h0 none
      change (∑ i, ∑ j, _ * _ * periodicEnergyJet d v.val (periodicEnergyCover y) j) -
        f (periodicEnergyCover y) * φ y = (∑ i, ∑ j, _ * chartJet d φ y j) - _ * φ y
      simp only [core_jet_cover, h, mul_zero]
      refine congrArg (· - (0 : ℝ)) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
      change _ * chartJet d φ y j = _ * chartJet d φ y j
      rw [h0 j, mul_zero, mul_zero]
  rw [hcover, integral_congr_ae (ae_restrict_of_ae hae)]
  have hball : ∫ y in cellBall R, T y ∂joinedCellVolume = ∫ y, T y ∂joinedCellVolume := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    have h₁ : R < ‖y.2‖ := not_le.1 hy
    have h₂ : φ y = 0 := hr' (periodicEnergyCover y) (hr.le.trans h₁.le)
    have h0 (j : Option Index) : chartJet d φ y j = 0 := by
      refine chartJet_zero d (notMem_tsupport_iff_eventuallyEq.2 ?_) j
      filter_upwards [(continuous_snd.norm).continuousAt.eventually
        (lt_mem_nhds (hr.trans h₁))] with z hz
      exact hr' (periodicEnergyCover z) hz.le
    change (∑ i, ∑ j, _ * chartJet d φ y j) - _ * φ y = 0
    simp only [h0, mul_zero, sum_const_zero, h₂, sub_zero]
  rw [hball]
  exact integral_form_sub_operator hα hg hg₀ hg₁ hM hW hw u.2.1 (periodic_core u).1
    (periodic_core u).2 v.2.1 (periodic_core v).1 (periodic_core v).2 (s := s)
      fun y hy => hs (periodicEnergyCover y) hy

end Weak

end NLW
