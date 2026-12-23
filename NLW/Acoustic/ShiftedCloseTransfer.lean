module

public import NLW.Acoustic.ShiftedPointwiseEquation
public import NLW.Acoustic.ConditionalFiniteTimeBlowup
import all NLW.Acoustic.ShiftedPointwiseEquation
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Transfer between the periodic energy domain and its covering cylinder

Theorem 3(i). Almost-everywhere identities on the periodic energy domain lift to the covering
cylinder `univ ×ˢ ball 0 R` through `periodicEnergyCover`, and almost-everywhere identities in the
Euclidean coordinates of `conditionalBlowupSlowEquiv` descend to the slow variables. A continuous
function with unit angle periods descends to the periodic energy domain and gives a square
integrable source whose lift is the function itself.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Domain" => OuterTorus × Space
local notation "Coord" => EuclideanSpace ℝ (Fin 5)

local instance shiftedCloseTransferHaar : (volume : Measure Slow).IsAddHaarMeasure := by
  change (((volume : Measure ℝ).prod (volume : Measure ℝ)).prod
    (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

/-- Theorem 3(i). A property holding almost everywhere on the periodic energy domain holds almost
everywhere on the covering cylinder. -/
theorem ae_cylinder_of_ae_periodicEnergyMeasure {R : ℝ} {P : Domain → Prop}
    (h : ∀ᵐ p ∂periodicEnergyMeasure R, P p) :
    ∀ᵐ z ∂(volume : Measure Slow).restrict (univ ×ˢ ball (0 : Space) R),
      P (periodicEnergyCover z) := by
  let a : ℤ × ℤ → Angles := fun k ↦ ((k.1 : ℝ) / 2, (k.2 : ℝ) / 2)
  have hint (t : ℝ) : t ∈ Ioo (((⌊2 * t⌋ - 1 : ℤ) : ℝ) / 2) (((⌊2 * t⌋ - 1 : ℤ) : ℝ) / 2 + 1) := by
    have h₁ := Int.floor_le (2 * t)
    have h₂ := Int.lt_floor_add_one (2 * t)
    push_cast
    constructor <;> linarith
  have hcov : univ ×ˢ ball (0 : Space) R ⊆ ⋃ k, openBox (a k) R := by
    rintro z ⟨-, hz⟩
    refine mem_iUnion.2 ⟨(⌊2 * z.1.1⌋ - 1, ⌊2 * z.1.2⌋ - 1), ⟨⟨hint _, hint _⟩, hz⟩⟩
  have hbox (k : ℤ × ℤ) : ∀ᵐ z ∂(volume : Measure Slow).restrict (openBox (a k) R),
      P (periodicEnergyCover z) := by
    have h' := (measurePreserving_energyBox (a k) R).quasiMeasurePreserving.ae h
    exact ae_restrict_of_ae_restrict_of_subset
      (prod_mono subset_rfl ball_subset_closedBall) h'
  exact ae_restrict_of_ae_restrict_of_subset hcov ((ae_restrict_iUnion_iff _ _).2 hbox)

/-- Theorem 3(i). Almost-everywhere equality of two functions in the periodic energy space lifts to
the covering cylinder. -/
theorem ae_eq_cylinder_of_ae_eq_periodicEnergyMeasure {R : ℝ} {f g : Domain → ℝ}
    (h : f =ᵐ[periodicEnergyMeasure R] g) :
    (fun z ↦ f (periodicEnergyCover z)) =ᵐ[(volume : Measure Slow).restrict
      (univ ×ˢ ball (0 : Space) R)] fun z ↦ g (periodicEnergyCover z) :=
  ae_cylinder_of_ae_periodicEnergyMeasure h

/-- The coordinate change `conditionalBlowupSlowEquiv` pulls null sets of the slow
variables back to null sets. -/
theorem quasiMeasurePreserving_conditionalBlowupSlowEquiv_symm :
    QuasiMeasurePreserving conditionalBlowupSlowEquiv.symm (volume : Measure Slow)
      (volume : Measure Coord) := by
  refine ⟨conditionalBlowupSlowEquiv.symm.continuous.aemeasurable, ?_⟩
  exact MeasureTheory.Measure.absolutelyContinuous_isAddHaarMeasure _ _

/-- Theorem 3(i). An almost-everywhere identity in the Euclidean coordinates of
`conditionalBlowupSlowEquiv` on the preimage of `W` holds almost everywhere on `W`. -/
theorem ae_restrict_of_comp_conditionalBlowupSlowEquiv {W : Set Slow} {f g : Slow → ℝ}
    (h : (f ∘ conditionalBlowupSlowEquiv) =ᵐ[(volume : Measure Coord).restrict
      (conditionalBlowupSlowEquiv ⁻¹' W)] (g ∘ conditionalBlowupSlowEquiv))
    (hW : MeasurableSet W) :
    f =ᵐ[(volume : Measure Slow).restrict W] g := by
  let e := conditionalBlowupSlowEquiv
  have h' : ∀ᵐ x ∂(volume : Measure Coord), e x ∈ W → f (e x) = g (e x) :=
    (ae_restrict_iff' (hW.preimage e.continuous.measurable)).1 h
  have h'' := quasiMeasurePreserving_conditionalBlowupSlowEquiv_symm.ae h'
  refine (ae_restrict_iff' hW).2 ?_
  filter_upwards [h''] with z hz
  simpa only [e, ContinuousLinearEquiv.apply_symm_apply] using hz

/-- The coordinate change `conditionalBlowupSlowEquiv` maps null sets of the
Euclidean coordinates to null sets of the slow variables. -/
theorem quasiMeasurePreserving_conditionalBlowupSlowEquiv :
    QuasiMeasurePreserving conditionalBlowupSlowEquiv (volume : Measure Coord)
      (volume : Measure Slow) := by
  refine ⟨conditionalBlowupSlowEquiv.continuous.aemeasurable, ?_⟩
  exact MeasureTheory.Measure.absolutelyContinuous_isAddHaarMeasure _ _

/-- Theorem 3(i). Converse of `ae_restrict_of_comp_conditionalBlowupSlowEquiv`: an almost-everywhere
identity on `W` holds in the Euclidean coordinates on the preimage of `W`. -/
theorem comp_conditionalBlowupSlowEquiv_of_ae_restrict {W : Set Slow} {f g : Slow → ℝ}
    (h : f =ᵐ[(volume : Measure Slow).restrict W] g) (hW : MeasurableSet W) :
    (f ∘ conditionalBlowupSlowEquiv) =ᵐ[(volume : Measure Coord).restrict
      (conditionalBlowupSlowEquiv ⁻¹' W)] (g ∘ conditionalBlowupSlowEquiv) := by
  have h' : ∀ᵐ z ∂(volume : Measure Slow), z ∈ W → f z = g z := (ae_restrict_iff' hW).1 h
  exact (ae_restrict_iff' (hW.preimage conditionalBlowupSlowEquiv.continuous.measurable)).2
    (quasiMeasurePreserving_conditionalBlowupSlowEquiv.ae h')

/-! ### Descent of unit-periodic functions -/

/-- The representative in `[0, 1)` of a point of the unit circle. -/
@[expose] noncomputable def shiftedCloseCircleRep (t : UnitAddCircle) : ℝ :=
  (AddCircle.measurableEquivIco 1 0 t).val

theorem measurable_shiftedCloseCircleRep : Measurable shiftedCloseCircleRep :=
  measurable_subtypeVal.comp (AddCircle.measurableEquivIco 1 0).measurable

theorem shiftedCloseCircleRep_mem (t : UnitAddCircle) : shiftedCloseCircleRep t ∈ Ico 0 1 := by
  have h := (AddCircle.measurableEquivIco 1 0 t).property
  unfold shiftedCloseCircleRep
  exact ⟨h.1, by simpa using h.2⟩

theorem coe_shiftedCloseCircleRep (t : UnitAddCircle) :
    ((shiftedCloseCircleRep t : ℝ) : UnitAddCircle) = t :=
  (AddCircle.measurableEquivIco 1 0).symm_apply_apply t

/-- A unit-periodic function takes the same value at a real number and at the
representative of its class. -/
theorem periodic_eq_shiftedCloseCircleRep {β : Type*} {f : ℝ → β}
    (hf : Periodic f 1) (t : ℝ) : f (shiftedCloseCircleRep (t : UnitAddCircle)) = f t := by
  have hc : ((shiftedCloseCircleRep (t : UnitAddCircle) - t : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, coe_shiftedCloseCircleRep, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 hc
  have hrep : shiftedCloseCircleRep (t : UnitAddCircle) = t + (k : ℝ) * 1 := by
    rw [zsmul_eq_mul] at hk
    linarith
  rw [hrep]
  exact hf.int_mul k t

/-- The descent of a function on the slow variables to the periodic energy
domain through the representatives in `[0, 1)²`. -/
@[expose] noncomputable def shiftedClosePeriodicDescent (q : Slow → ℝ) (p : Domain) : ℝ :=
  q ((shiftedCloseCircleRep p.1.1, shiftedCloseCircleRep p.1.2), p.2)

theorem shiftedClosePeriodicDescent_cover {q : Slow → ℝ} (h₁ : Periodic q ((1, 0), 0))
    (h₂ : Periodic q ((0, 1), 0)) (z : Slow) :
    shiftedClosePeriodicDescent q (periodicEnergyCover z) = q z := by
  have hp₁ (y : ℝ) (x : Space) : Periodic (fun t : ℝ ↦ q ((t, y), x)) 1 := fun t ↦ by
    simpa using h₁ ((t, y), x)
  have hp₂ (t : ℝ) (x : Space) : Periodic (fun y : ℝ ↦ q ((t, y), x)) 1 := fun y ↦ by
    simpa using h₂ ((t, y), x)
  change q ((shiftedCloseCircleRep (z.1.1 : UnitAddCircle),
    shiftedCloseCircleRep (z.1.2 : UnitAddCircle)), z.2) = q z
  rw [periodic_eq_shiftedCloseCircleRep (hp₂ _ z.2) z.1.2,
    periodic_eq_shiftedCloseCircleRep (hp₁ z.1.2 z.2) z.1.1]

theorem measurable_shiftedClosePeriodicDescent {q : Slow → ℝ} (hq : Measurable q) :
    Measurable (shiftedClosePeriodicDescent q) :=
  hq.comp (((measurable_shiftedCloseCircleRep.comp (measurable_fst.comp measurable_fst)).prodMk
    (measurable_shiftedCloseCircleRep.comp (measurable_snd.comp measurable_fst))).prodMk
    measurable_snd)

/-- The descent of a continuous function is square integrable on the periodic
energy domain. -/
theorem memLp_shiftedClosePeriodicDescent {q : Slow → ℝ} (hq : Continuous q) (R : ℝ) :
    MemLp (shiftedClosePeriodicDescent q) 2 (periodicEnergyMeasure R) := by
  let K : Set Slow := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ closedBall (0 : Space) R
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hq.continuousOn
  have hball : ∀ᵐ p ∂periodicEnergyMeasure R, p.2 ∈ closedBall (0 : Space) R :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_closedBall)
  refine MemLp.of_bound (measurable_shiftedClosePeriodicDescent hq.measurable).aestronglyMeasurable
    C ?_
  filter_upwards [hball] with p hp
  apply hC
  exact ⟨⟨Ico_subset_Icc_self (shiftedCloseCircleRep_mem _),
    Ico_subset_Icc_self (shiftedCloseCircleRep_mem _)⟩, hp⟩

/-- Theorem 3(i). The source in the periodic energy space attached to a function on the slow
variables: the class of its descent when this is square integrable, and zero otherwise. -/
@[expose] noncomputable def shiftedCloseSource (R : ℝ) (q : Slow → ℝ) :
    Lp ℝ 2 (periodicEnergyMeasure R) := by
  classical
  exact if h : MemLp (shiftedClosePeriodicDescent q) 2 (periodicEnergyMeasure R) then
    h.toLp _ else 0

/-- Theorem 3(i). The lift of the source of a continuous function with unit angle periods is the
function itself, almost everywhere on the covering cylinder. -/
theorem shiftedCloseSource_cover {q : Slow → ℝ} (hq : Continuous q)
    (h₁ : Periodic q ((1, 0), 0)) (h₂ : Periodic q ((0, 1), 0)) (R : ℝ) :
    (fun z ↦ shiftedCloseSource R q (periodicEnergyCover z)) =ᵐ[(volume : Measure Slow).restrict
      (univ ×ˢ ball (0 : Space) R)] q := by
  have hm := memLp_shiftedClosePeriodicDescent hq R
  have hs : shiftedCloseSource R q = hm.toLp _ := by
    unfold shiftedCloseSource
    simp only [hm, dite_true]
  filter_upwards [ae_eq_cylinder_of_ae_eq_periodicEnergyMeasure (hs ▸ hm.coeFn_toLp)] with z hz
  rw [hz, shiftedClosePeriodicDescent_cover h₁ h₂]

end NLW
