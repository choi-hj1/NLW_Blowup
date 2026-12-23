module

public import NLW.Radial.JoinPairings
public import NLW.Radial.JoinedLinearBridgeTorus
public import NLW.Radial.JoinedLinearDefsMeasure
import NLW.Angular.ConeSurface
import NLW.Radial.SmallProductPeriod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-! # Integrals over the torus and the measures of the joined norms

Sections 5.1 and 5.2. The energy inequality uses the normalized measure of the torus times the area
`R_*² dω`, where `dω` is the area of the unit sphere, and the joined norms use a period cell of the
torus. The file proves that the two integrals agree for periodic functions, first in the transverse
variables and then on the outer interval with a weight.
-/

public section

open Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Z" => OuterTorus × UnitSphere

/-- The measure of the torus and the sphere, with the surface area scaled by `S²`, is the product
of the measure of the torus and the area measure of the sphere of radius `S`. -/
theorem joinedAngularArea_smul_eq_prod (S : ℝ) :
    joinedAngularArea S • outerTransverseMeasure = outerTorusMeasure.prod (physicalSphereArea S) := by
  have h : (volume : Measure Space).toSphere univ = ENNReal.ofReal (4 * Real.pi) := by
    rw [Measure.toSphere_apply_univ, volume_space_unitBall, finrank_euclideanSpace,
      Fintype.card_fin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg 3)]
    congr 1
    push_cast
    ring
  have h₁ : (joinedAngularArea S : ℝ≥0∞) = ENNReal.ofReal (4 * Real.pi * S ^ 2) := by
    rw [joinedAngularArea, ENNReal.coe_mul, ENNReal.coe_toNNReal (measure_ne_top _ _), h,
      ENNReal.ofReal_mul (p := 4 * Real.pi) (by positivity)]
    rfl
  change (joinedAngularArea S : ℝ≥0∞) • outerTorusMeasure.prod sphereProb = _
  rw [physicalSphereArea, Measure.prod_smul_right, h₁]

private theorem measurePreserving_mk :
    MeasurePreserving joinedLinearTorusMk smallTorusMeasure outerTorusMeasure := by
  have h : MeasurePreserving (fun r : ℝ => (r : UnitAddCircle)) (volume.restrict (Icc (0 : ℝ) 1)) := by
    have h := AddCircle.measurePreserving_mk (1 : ℝ) 0
    rwa [zero_add, restrict_Ioc_eq_restrict_Icc] at h
  exact h.prod h

/-- The integral over the torus and the sphere of a continuous function, periodic in the angles,
is the integral over a period cell. -/
theorem integral_joinedLinear_transverse (S : ℝ) {g : Cell → ℝ} (hg : Continuous g)
    (hper : ∀ (Θ Θ' : ℝ × ℝ) (y : Space), joinedLinearTorusMk Θ = joinedLinearTorusMk Θ' →
      g (Θ, y) = g (Θ', y)) :
    ∫ z : Z, g (joinedLinearTorusRep z.1, z.2) ∂(joinedAngularArea S • outerTransverseMeasure) =
      ∫ y, g y ∂smallCellMeasure S := by
  have : IsFiniteMeasure (physicalSphereArea S) := by
    unfold physicalSphereArea
    exact ⟨by
      rw [_root_.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hrep : Measurable joinedLinearTorusRep := by
    have h : Measurable fun x : UnitAddCircle => (↑(AddCircle.equivIco 1 0 x) : ℝ) :=
      measurable_subtypeVal.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable
    exact (h.comp measurable_fst).prodMk (h.comp measurable_snd)
  have hm : Measurable fun z : Z => g (joinedLinearTorusRep z.1, (z.2 : Space)) :=
    hg.measurable.comp ((hrep.comp measurable_fst).prodMk (measurable_subtypeVal.comp measurable_snd))
  have h₁ : MeasurePreserving (Prod.map joinedLinearTorusMk (id : UnitSphere → UnitSphere))
      (smallTorusMeasure.prod (physicalSphereArea S)) (outerTorusMeasure.prod (physicalSphereArea S)) :=
    measurePreserving_mk.prod (MeasurePreserving.id _)
  have h₂ : MeasurePreserving (Prod.map (id : ℝ × ℝ → ℝ × ℝ) (Subtype.val : UnitSphere → Space))
      (smallTorusMeasure.prod (physicalSphereArea S)) (smallCellMeasure S) :=
    (MeasurePreserving.id _).prod ⟨measurable_subtypeVal, rfl⟩
  rw [joinedAngularArea_smul_eq_prod, ← h₁.map_eq, ← h₂.map_eq,
    integral_map h₁.measurable.aemeasurable hm.aestronglyMeasurable,
    integral_map h₂.measurable.aemeasurable hg.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p =>
    hper _ _ _ (joinedLinearTorusMk_rep _))

section Interval

variable {a b : ℝ} {w : Cell → ℝ} {φ : Smooth}

/-- For `a ≤ b`, the integral over the outer interval, the torus and the sphere of a periodic
smooth function times a continuous nonnegative weight which does not depend on the angles is
the integral in the measure of the joined norms. -/
theorem integral_joinedLinear_outer (S : ℝ) (hab : a ≤ b) (hw : Continuous w) (hw₀ : ∀ y, 0 ≤ w y)
    (hwΘ : ∀ Θ Θ' y, w (Θ, y) = w (Θ', y)) (hφ : φ ∈ smallPeriodic) :
    ∫ z : Z, (∫ x in a..b, w (joinedLinearTorusRep z.1, z.2) *
        joinedLinearDescent φ x z.1 z.2) ∂(joinedAngularArea S • outerTransverseMeasure) =
      ∫ z, (φ : Outer → ℝ) z ∂joinedOuterMeasure a b (smallCellMeasure S) fun z => w z.2 := by
  have hc : Continuous fun z : Outer => w z.2 * (φ : Outer → ℝ) z :=
    (hw.comp continuous_snd).mul (joinedSmoothAlgebra_contDiff φ).continuous
  have hg : Continuous fun y : Cell => ∫ x in a..b, w y * (φ : Outer → ℝ) (x, y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (y : Cell) x => w y * (φ : Outer → ℝ) (x, y)) (hc.comp continuous_swap) a b
  have h := integral_joinedLinear_transverse S hg fun Θ Θ' y h => by
    simp only [hwΘ Θ Θ' y, smallPeriodic_eq_of_mk_eq hφ _ y h]
  refine h.trans ?_
  have hwm : Measurable fun z : Outer => ENNReal.ofReal (w z.2) :=
    (hw.comp continuous_snd).measurable.ennreal_ofReal
  rw [joinedOuterMeasure, integral_withDensity_eq_integral_toReal_smul hwm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hw₀ _), smul_eq_mul]
  have hprod : ((volume : Measure ℝ).prod (smallCellMeasure S)).restrict (Icc a b ×ˢ univ) =
      (volume.restrict (Icc a b)).prod (smallCellMeasure S) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hi : Integrable (fun z : Outer => w z.2 * (φ : Outer → ℝ) z)
      ((volume.restrict (Icc a b)).prod (smallCellMeasure S)) := by
    have hK := (isCompact_Icc (a := a) (b := b)).prod isCompact_smallCellSet
    have h₁ : ∀ᵐ z ∂(volume.restrict (Icc a b)).prod (smallCellMeasure S),
        z ∈ Icc a b ×ˢ smallCellSet := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
        Measure.quasiMeasurePreserving_snd.ae (ae_smallCellMeasure S)] with z h h'
      exact ⟨h, h'⟩
    rw [← Measure.restrict_eq_self_of_ae_mem h₁]
    exact hc.continuousOn.integrableOn_compact hK
  rw [hprod, integral_prod_symm _ hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change ∫ x in a..b, w y * (φ : Outer → ℝ) (x, y) = _
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]

end Interval

namespace JoinedParams

variable (q : JoinedParams)

/-- The integral in the measure of the outer interval with the weight of a center. -/
theorem integral_outerMeasure (i : Option UnitSphere) {φ : Smooth} (hφ : φ ∈ smallPeriodic) :
    ∫ z : Z, (∫ x in q.left..q.right, q.outerWeight i (joinedLinearTorusRep z.1, z.2) *
        joinedLinearDescent φ x z.1 z.2) ∂(joinedAngularArea q.S • outerTransverseMeasure) =
      ∫ z, (φ : Outer → ℝ) z ∂q.outerMeasure i :=
  integral_joinedLinear_outer q.S q.left_lt_right.le (q.continuous_outerWeight i)
    (fun y => (q.outerWeight_pos i y).le) (fun _ _ _ => by cases i <;> rfl) hφ

end JoinedParams

end NLW
