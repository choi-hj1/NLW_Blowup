module

public import NLW.Radial.SmallProductSphere
public import NLW.Radial.SmallProductTonelli
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The local Sobolev bound on the unit boxes of the outer interval

Proposition 5.8, (5.43), and the norms in Section 5.1. The transverse measure is Lebesgue measure on
a period cell of the two torus variables times the physical area of the sphere of radius `S`,
carried by unit directions. The unit box of a point is an interval of length one ending at its
radial coordinate, the whole torus and the unit arc ball on the sphere. The bound of the value of a
smooth function by the square integrals over the box of its derivatives is proved in
`SmallProductBox`. The box does not extend to larger radial coordinates.
-/

public section

open MeasureTheory Set Finset
open scoped ContDiff ENNReal NNReal InnerProductSpace

namespace NLW

local notation "Space₃" => EuclideanSpace ℝ (Fin 3)
local notation "Cell" => (ℝ × ℝ) × Space₃
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- The physical area on the sphere of radius `S`, as a measure on unit vectors. -/
@[expose] noncomputable def smallSphereMeasure (S : ℝ) : Measure Space₃ :=
  (physicalSphereArea S).map (Subtype.val : UnitSphere → Space)

/-- The transverse measure: a period cell of the torus and the sphere of radius `S`. -/
@[expose] noncomputable def smallCellMeasure (S : ℝ) : Measure Cell :=
  ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))).prod
    (smallSphereMeasure S)

/-- The compact set carrying the transverse measure. -/
@[expose] noncomputable def smallCellSet : Set Cell :=
  (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ Metric.sphere (0 : Space₃) 1

/-- The vectors at physical distance less than one from `y` on the sphere of radius `S`. -/
@[expose] def smallArcBall (S : ℝ) (y : Space₃) : Set Space₃ :=
  {v | S * Real.arccos ⟪v, y⟫_ℝ < 1}

/-- The pairs of a point and a point of its unit box. -/
@[expose] def smallBoxRelation (S : ℝ) : Set (Outer × Outer) :=
  {p | p.2.1 ∈ Icc (p.1.1 - 1) p.1.1 ∧ p.2.2.2 ∈ smallArcBall S p.1.2.2}

instance smallProductCell_isFiniteMeasure_sphere (S : ℝ) :
    IsFiniteMeasure (smallSphereMeasure S) := by
  have : IsFiniteMeasure (physicalSphereArea S) := by
    unfold physicalSphereArea
    exact ⟨by
      rw [_root_.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  unfold smallSphereMeasure
  infer_instance

instance smallProductCell_isFiniteMeasure_cell (S : ℝ) : IsFiniteMeasure (smallCellMeasure S) := by
  unfold smallCellMeasure
  infer_instance

theorem isCompact_smallCellSet : IsCompact smallCellSet :=
  (isCompact_Icc.prod isCompact_Icc).prod (isCompact_sphere _ _)

theorem ae_smallSphereMeasure (S : ℝ) :
    ∀ᵐ y ∂smallSphereMeasure S, y ∈ Metric.sphere (0 : Space₃) 1 := by
  have hm : MeasurableSet {y : Space₃ | y ∈ Metric.sphere (0 : Space₃) 1} :=
    Metric.isClosed_sphere.measurableSet
  exact (ae_map_iff measurable_subtypeVal.aemeasurable hm).2 (Filter.Eventually.of_forall fun v => v.2)

theorem ae_smallCellMeasure (S : ℝ) : ∀ᵐ q ∂smallCellMeasure S, q ∈ smallCellSet := by
  have h₁ : ∀ᵐ q ∂smallCellMeasure S, q.2 ∈ Metric.sphere (0 : Space₃) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_smallSphereMeasure S)
  have h₂ : ∀ᵐ q ∂smallCellMeasure S, q.1 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    refine Measure.quasiMeasurePreserving_fst.ae ?_
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  filter_upwards [h₁, h₂] with q h h'
  exact ⟨h', h⟩

theorem measurableSet_smallArcBall (S : ℝ) (y : Space₃) : MeasurableSet (smallArcBall S y) :=
  measurableSet_lt (measurable_const.mul (Real.continuous_arccos.comp
    (continuous_id.inner continuous_const)).measurable) measurable_const

theorem measurableSet_smallBoxRelation (S : ℝ) : MeasurableSet (smallBoxRelation S) := by
  have h₁ : Continuous fun p : Outer × Outer => p.2.1 := by fun_prop
  have h₂ : Continuous fun p : Outer × Outer => p.1.1 := by fun_prop
  have h₃ : Continuous fun p : Outer × Outer => S * Real.arccos ⟪p.2.2.2, p.1.2.2⟫_ℝ :=
    continuous_const.mul (Real.continuous_arccos.comp (by fun_prop))
  exact ((measurableSet_le (h₂.sub continuous_const).measurable h₁.measurable).inter
    (measurableSet_le h₁.measurable h₂.measurable)).inter
      (measurableSet_lt h₃.measurable measurable_const)

/-- Integration over the arc ball for the measure on unit vectors. -/
theorem setLIntegral_smallSphereMeasure (S : ℝ) (y : UnitSphere) {φ : Space₃ → ℝ≥0∞}
    (hφ : Measurable φ) : ∫⁻ v in smallArcBall S y, φ v ∂smallSphereMeasure S =
      ∫⁻ v in {v : UnitSphere | S * sphericalArc v y < 1}, φ v ∂physicalSphereArea S := by
  rw [smallSphereMeasure, setLIntegral_map (measurableSet_smallArcBall S y) hφ
    measurable_subtypeVal]
  rfl

/-- The integral over the unit box as an iterated integral. -/
theorem setLIntegral_smallBox (S x : ℝ) (Θ : ℝ × ℝ) (y : Space₃) {φ : Outer → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ z in {z | ((x, Θ, y), z) ∈ smallBoxRelation S}, φ z
        ∂(volume : Measure ℝ).prod (smallCellMeasure S) =
      ∫⁻ t in Icc (x - 1) x, ∫⁻ r in Icc (0 : ℝ) 1, ∫⁻ s in Icc (0 : ℝ) 1,
        ∫⁻ v in smallArcBall S y, φ (t, (r, s), v) ∂smallSphereMeasure S := by
  have hset : {z : Outer | ((x, Θ, y), z) ∈ smallBoxRelation S} =
      Icc (x - 1) x ×ˢ ((univ : Set (ℝ × ℝ)) ×ˢ smallArcBall S y) := by
    ext z
    simp [smallBoxRelation, and_assoc]
  rw [hset, ← Measure.prod_restrict, smallCellMeasure, ← Measure.prod_restrict,
    Measure.restrict_univ, lintegral_prod _ hφ.aemeasurable]
  refine lintegral_congr fun t => ?_
  have h₁ : Measurable fun q : Cell => φ (t, q) := hφ.comp measurable_prodMk_left
  rw [lintegral_prod _ h₁.aemeasurable]
  have h₂ : Measurable fun q : ℝ × ℝ => ∫⁻ v in smallArcBall S y, φ (t, q, v)
      ∂smallSphereMeasure S := h₁.lintegral_prod_right'
  rw [lintegral_prod _ h₂.aemeasurable]

/-- The squares of the derivatives `∂_x^i Y^b` with `i ≤ 1` and `|b| ≤ 4`. -/
@[expose] noncomputable def smallDensity (S : ℝ) (f : Smooth) (z : Outer) : ℝ≥0∞ :=
  ∑ i : Fin 2, ∑ n : Fin 5, ∑ b : Fin n → Letters,
    ‖(derivationPower joinedSmoothRadial i
      (derivationWord (joinedSmoothLetter S) (List.ofFn b) f) : Outer → ℝ) z‖ₑ ^ (2 : ℝ)

theorem measurable_smooth_sq (f : Smooth) :
    Measurable fun z => ‖(f : Outer → ℝ) z‖ₑ ^ (2 : ℝ) :=
  (joinedSmoothAlgebra_contDiff f).continuous.measurable.eNorm.pow_const _

theorem measurable_smallDensity (S : ℝ) (f : Smooth) : Measurable (smallDensity S f) := by
  unfold smallDensity
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun n _ =>
    Finset.measurable_sum _ fun b _ => measurable_smooth_sq _

private theorem le_words_sum (B : ℕ → List Letters → ℝ≥0∞) {i : ℕ} {b : List Letters} (hi : i < 2)
    (hb : b.length < 5) :
    B i b ≤ ∑ i : Fin 2, ∑ n : Fin 5, ∑ b : Fin n → Letters, B i (List.ofFn b) := by
  have h₁ : B i b ≤ ∑ c : Fin b.length → Letters, B i (List.ofFn c) := by
    have h := single_le_sum (f := fun c : Fin b.length → Letters => B i (List.ofFn c))
      (fun _ _ => zero_le) (Finset.mem_univ b.get)
    rwa [List.ofFn_get] at h
  have h₂ : ∑ c : Fin b.length → Letters, B i (List.ofFn c) ≤
      ∑ n : Fin 5, ∑ c : Fin n → Letters, B i (List.ofFn c) :=
    single_le_sum (f := fun n : Fin 5 => ∑ c : Fin n → Letters, B i (List.ofFn c))
      (fun _ _ => zero_le) (Finset.mem_univ (⟨b.length, hb⟩ : Fin 5))
  exact h₁.trans (h₂.trans
    (single_le_sum (f := fun i : Fin 2 => ∑ n : Fin 5, ∑ c : Fin n → Letters, B i (List.ofFn c))
      (fun _ _ => zero_le) (Finset.mem_univ (⟨i, hi⟩ : Fin 2))))

theorem le_smallDensity (S : ℝ) (f : Smooth) (z : Outer) {i : ℕ} {b : List Letters} (hi : i ≤ 1)
    (hb : b.length ≤ 4) :
    ‖(derivationPower joinedSmoothRadial i (derivationWord (joinedSmoothLetter S) b f) :
      Outer → ℝ) z‖ₑ ^ (2 : ℝ) ≤ smallDensity S f z :=
  le_words_sum (fun i b => ‖(derivationPower joinedSmoothRadial i
    (derivationWord (joinedSmoothLetter S) b f) : Outer → ℝ) z‖ₑ ^ (2 : ℝ))
    (Nat.lt_succ_of_le hi) (Nat.lt_succ_of_le hb)

end NLW
