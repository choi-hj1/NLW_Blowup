module

public import NLW.Acoustic.JoinedLinearShiftedCell
public import NLW.Acoustic.ShiftedCloseTransfer
import Mathlib.MeasureTheory.Function.Holder

/-! # Multiplication by a bounded function on the periodic cell

Section 6.5, Theorem 3(i). The multiplication by the descent of a measurable function on the cover
which is bounded on the period cell and the ball `|Y| ≤ R`, as a bounded map on the square
integrable functions of the periodic cell. -/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Domain" => OuterTorus × Space

/-- The closed period cell with the closed ball of radius `R`. -/
@[expose] noncomputable def closedCell (R : ℝ) : Set Cell :=
  (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ closedBall (0 : Space) R

theorem isCompact_closedCell (R : ℝ) : IsCompact (closedCell R) :=
  (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)

/-- Almost every point of the periodic cell has its representative in the closed cell. -/
theorem ae_representative_mem (R : ℝ) : ∀ᵐ z ∂periodicEnergyMeasure R,
    (((shiftedCloseCircleRep z.1.1, shiftedCloseCircleRep z.1.2), z.2) : Cell) ∈ closedCell R := by
  have hball : ∀ᵐ z ∂periodicEnergyMeasure R, z.2 ∈ closedBall (0 : Space) R :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_closedBall)
  filter_upwards [hball] with z hz
  exact ⟨⟨Ico_subset_Icc_self (shiftedCloseCircleRep_mem _),
    Ico_subset_Icc_self (shiftedCloseCircleRep_mem _)⟩, hz⟩

theorem memLp_top_descent {R C : ℝ} {m : Cell → ℝ} (hm : Measurable m)
    (hC : ∀ y ∈ closedCell R, |m y| ≤ C) :
    MemLp (shiftedClosePeriodicDescent m) ∞ (periodicEnergyMeasure R) := by
  refine memLp_top_of_bound (measurable_shiftedClosePeriodicDescent hm).aestronglyMeasurable C ?_
  filter_upwards [ae_representative_mem R] with z hz
  exact hC _ hz

/-- The multiplication by the descent of a measurable function bounded on the closed cell. -/
noncomputable def cellMultiplier {R C : ℝ} {m : Cell → ℝ} (hm : Measurable m)
    (hC : ∀ y ∈ closedCell R, |m y| ≤ C) :
    Lp ℝ 2 (periodicEnergyMeasure R) →L[ℝ] Lp ℝ 2 (periodicEnergyMeasure R) :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (periodicEnergyMeasure R) ∞ 2 2
    ((memLp_top_descent hm hC).toLp _)

theorem cellMultiplier_ae {R C : ℝ} {m : Cell → ℝ} (hm : Measurable m)
    (hC : ∀ y ∈ closedCell R, |m y| ≤ C) (s : Lp ℝ 2 (periodicEnergyMeasure R)) :
    (cellMultiplier hm hC s : Domain → ℝ) =ᵐ[periodicEnergyMeasure R]
      fun z => shiftedClosePeriodicDescent m z * s z := by
  have h := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2)
    ((memLp_top_descent hm hC).toLp _) s
  filter_upwards [h, (memLp_top_descent hm hC).coeFn_toLp] with z hz hz'
  change ((ContinuousLinearMap.mul ℝ ℝ).holder 2 ((memLp_top_descent hm hC).toLp _) s) z = _
  rw [hz, hz']
  rfl

/-- Multiplying the class on the cell of a continuous function `F` by a continuous multiplier `m`
bounded on the closed cell gives the class of the product. -/
theorem cellMultiplier_source {R C : ℝ} {m : Cell → ℝ} (hm : Continuous m)
    (hC : ∀ y ∈ closedCell R, |m y| ≤ C) {F : Cell → ℝ} (hF : Continuous F) :
    cellMultiplier hm.measurable hC (shiftedCloseSource R F) =
      shiftedCloseSource R fun y => m y * F y := by
  have h (F : Cell → ℝ) (hF : Continuous F) : (shiftedCloseSource R F : Domain → ℝ)
      =ᵐ[periodicEnergyMeasure R] shiftedClosePeriodicDescent F := by
    have hmem := memLp_shiftedClosePeriodicDescent hF R
    unfold shiftedCloseSource
    rw [dite_eq_left hmem]
    exact hmem.coeFn_toLp
  refine Lp.ext ?_
  filter_upwards [cellMultiplier_ae hm.measurable hC (shiftedCloseSource R F), h F hF,
    h (fun y => m y * F y) (hm.mul hF)] with z h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  rfl

end NLW
