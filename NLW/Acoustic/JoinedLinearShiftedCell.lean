module

public import NLW.Acoustic.JoinedLinearShiftedVolume
public import NLW.Acoustic.ShiftedPeriodicEnergySpace
import all NLW.Acoustic.ShiftedPeriodicEnergySpace
import all NLW.Acoustic.ShiftedPointwiseEquation
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Square integrable functions on the periodic cell

Section 6.5, Theorem 3(i). The measure of the periodic energy space on a ball of the hyperboloidal
coordinates is the image of Lebesgue measure on a period cell of the cover. The file bounds a square
integrable class by the integral of its lift, and proves that the smooth periodic functions
supported inside the ball are dense in the square integrable functions.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Domain" => OuterTorus × Space

/-- The part `|Y| ≤ R` of the cover. -/
@[expose] def cellBall (R : ℝ) : Set Cell := {y | ‖y.2‖ ≤ R}

theorem measurableSet_cellBall (R : ℝ) : MeasurableSet (cellBall R) :=
  measurable_snd.norm measurableSet_Iic

/-- The covering projection maps Lebesgue measure on a period cell and a ball to the measure of
the periodic energy space. -/
theorem measurePreserving_cellCover (R : ℝ) : MeasurePreserving periodicEnergyCover
    (joinedCellVolume.restrict (cellBall R)) (periodicEnergyMeasure R) := by
  have h : MeasurePreserving (fun t : ℝ => (t : UnitAddCircle)) (volume.restrict (Icc (0 : ℝ) 1))
      (volume : Measure UnitAddCircle) := by
    have h := AddCircle.measurePreserving_mk (T := (1 : ℝ)) 0
    rwa [zero_add, ← Measure.restrict_congr_set Ioc_ae_eq_Icc.symm] at h
  have hset : cellBall R = (univ : Set (ℝ × ℝ)) ×ˢ closedBall (0 : Space) R := by
    ext y
    simp [cellBall]
  rw [hset, joinedCellVolume, ← Measure.prod_restrict, Measure.restrict_univ]
  exact (h.prod h).prod (MeasurePreserving.id _)

/-- The norm of a square integrable class is controlled by the square integral of its lift. -/
theorem norm_toLp_le_of_cover {R M : ℝ} {F : Domain → ℝ} (hF : MemLp F 2 (periodicEnergyMeasure R))
    {f : Cell → ℝ} (h : ∀ y, F (periodicEnergyCover y) = f y) (hM : 0 ≤ M)
    (hb : ∫⁻ y in cellBall R, ENNReal.ofReal (f y ^ 2) ∂joinedCellVolume ≤ ENNReal.ofReal (M ^ 2)) :
    ‖hF.toLp F‖ ≤ M := by
  have hc := eLpNorm_comp_measurePreserving hF.aestronglyMeasurable (measurePreserving_cellCover R)
    (p := 2)
  rw [Lp.norm_toLp, ← hc]
  refine ENNReal.toReal_le_of_le_ofReal hM ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp)
    (hF.aestronglyMeasurable.comp_measurePreserving (measurePreserving_cellCover R)),
    ENNReal.toReal_ofNat]
  have h₁ (y : Cell) : ‖(F ∘ periodicEnergyCover) y‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (f y ^ 2) := by
    rw [Function.comp_apply, h, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
      zero_le_two, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  simp only [h₁]
  refine (ENNReal.rpow_le_rpow hb (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq hM]

/-- A smooth periodic function supported inside the ball is square integrable. -/
theorem memLp_dirichletCore {R : ℝ} (f : periodicDirichletCore R) :
    MemLp f.val 2 (periodicEnergyMeasure R) :=
  memLp_periodicEnergyJet (I := Empty) Empty.elim f none

/-- The class of a smooth periodic function supported inside the ball. -/
noncomputable def coreToLp (R : ℝ) :
    periodicDirichletCore R →ₗ[ℝ] Lp ℝ 2 (periodicEnergyMeasure R) where
  toFun f := (memLp_dirichletCore f).toLp f.val
  map_add' f g := MemLp.toLp_add (memLp_dirichletCore f) (memLp_dirichletCore g)
  map_smul' c f := MemLp.toLp_const_smul c (memLp_dirichletCore f)

theorem coeFn_coreToLp {R : ℝ} (f : periodicDirichletCore R) :
    (coreToLp R f : Domain → ℝ) =ᵐ[periodicEnergyMeasure R] f.val :=
  (memLp_dirichletCore f).coeFn_toLp

private theorem closedBall_ae_eq_ball (R : ℝ) :
    closedBall (0 : Space) R =ᵐ[volume] ball (0 : Space) R := by
  refine (ae_eq_set.2 ⟨?_, ?_⟩)
  · rw [closedBall_sdiff_ball]
    exact Measure.addHaar_sphere volume 0 R
  · rw [sdiff_eq_empty.2 ball_subset_closedBall, measure_empty]

/-- The smooth periodic functions supported inside the ball are dense in `L²`. -/
theorem denseRange_coreToLp (R : ℝ) : DenseRange (coreToLp R) := by
  have h : (LinearMap.range (coreToLp R))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    have hV : IsOpen (openBox 0 R) := isOpen_openBox 0 R
    have hsub : openBox 0 R ⊆ energyBox 0 R := prod_mono Subset.rfl ball_subset_closedBall
    have hmp := measurePreserving_energyBox 0 R
    have hint : IntegrableOn (fun z => u (periodicEnergyCover z)) (openBox 0 R)
        (volume : Measure Cell) :=
      (show IntegrableOn _ (energyBox 0 R) (volume : Measure Cell) from
        hmp.integrable_comp_of_integrable ((Lp.memLp u).integrable one_le_two)).mono_set hsub
    have hzero := hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := (volume : Measure Cell))
      hint.locallyIntegrableOn fun φ hφ hc hs => by
        have h₁ := inner_testCore (fun _ : Option (Fin 3) => (0 : Cell)) 0 hV.measurableSet
          Subset.rfl hφ hc hs none u (P := fun z => u (periodicEnergyCover z)) EventuallyEq.rfl
        have h₂ : inner ℝ u (coreToLp R (testCore 0 hφ hc hs)) = 0 := by
          rw [real_inner_comm]
          exact hu _ ⟨_, rfl⟩
        have h₃ : (∫ z, u (periodicEnergyCover z) * φ z) = 0 := h₁.2.symm.trans h₂
        rw [← h₃]
        exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
    have hae : ∀ᵐ z ∂(volume : Measure Cell).restrict (energyBox 0 R),
        u (periodicEnergyCover z) = 0 := by
      have hset : (volume : Measure Cell).restrict (energyBox 0 R) =
          (volume : Measure Cell).restrict (openBox 0 R) := by
        change ((volume : Measure (ℝ × ℝ)).prod (volume : Measure Space)).restrict _ =
          ((volume : Measure (ℝ × ℝ)).prod (volume : Measure Space)).restrict _
        rw [← Measure.prod_restrict, ← Measure.prod_restrict,
          Measure.restrict_congr_set (closedBall_ae_eq_ball R)]
      rw [hset]
      exact (ae_restrict_iff' hV.measurableSet).2 hzero
    have hnorm : eLpNorm u 2 (periodicEnergyMeasure R) = 0 := by
      rw [← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable u) hmp]
      exact (eLpNorm_congr_ae hae).trans eLpNorm_zero
    exact Lp.eq_zero_iff_ae_eq_zero.2
      ((eLpNorm_eq_zero_iff two_ne_zero).1 hnorm)
  have h' := (Submodule.topologicalClosure_eq_top_iff).2 h
  exact (Submodule.dense_iff_topologicalClosure_eq_top).2 h'

end NLW
