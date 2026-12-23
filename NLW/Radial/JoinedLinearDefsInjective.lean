module

public import NLW.Radial.JoinedLinearDefsAdjoint
public import NLW.Radial.JoinedLinearDefsSpace
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The maps to lower orders are injective

Section 5.1 (the fields and sources of order `j`). A field or a source of order `j` is determined by
its slots of lower order, because the slots of the derivatives are weak derivatives of the slots of
order zero. Hence the bounded maps `lowerField` and `lowerSource` are injective.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

variable (q : JoinedParams)

section BallMeasure

/-- The interior of the region of the ball. -/
private noncomputable def ballInterior : Set Cell :=
  (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ×ˢ Metric.ball (0 : Space) (Real.sinh q.xiCut)

private theorem closedBall_eq :
    hyperbolicChartClosedBall 0 q.xiCut = Metric.closedBall (0 : Space) (Real.sinh q.xiCut) := by
  ext Y
  rw [mem_closedBall_zero_iff]
  change hyperbolicChartDist Y 0 ≤ _ ↔ _
  rw [hyperbolicChartDist, joinedHyperboloidBoost_zero, ← Real.sinh_le_sinh, Real.sinh_arsinh]

private theorem ballInterior_ae : (q.ballInterior : Set Cell) =ᵐ[volume]
    ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ hyperbolicChartClosedBall 0 q.xiCut : Set Cell) := by
  have h₁ : (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  have h₂ : (Metric.ball (0 : Space) (Real.sinh q.xiCut) : Set Space) =ᵐ[volume]
      hyperbolicChartClosedBall 0 q.xiCut := by
    rw [closedBall_eq, ← Metric.ball_union_sphere]
    exact (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2
      (Measure.addHaar_sphere volume (0 : Space) _))).symm
  exact Measure.set_prod_ae_eq h₁ h₂

private theorem ballBase_eq : q.ballBaseMeasure = ((volume : Measure (ℝ × ℝ)).prod
    hyperbolicChartVolume).restrict ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ
      hyperbolicChartClosedBall 0 q.xiCut) := by
  have : SFinite hyperbolicChartVolume := by
    unfold hyperbolicChartVolume
    infer_instance
  rw [ballBaseMeasure, Measure.prod_restrict]
  exact Measure.prod_restrict _ _

private theorem ballMeasure_none : q.ballMeasure none = q.ballBaseMeasure := by
  have h : q.ballMeasure none = q.ballBaseMeasure.withDensity 1 :=
    congrArg q.ballBaseMeasure.withDensity (funext fun _ => ENNReal.ofReal_one)
  rw [h, withDensity_one]

private theorem le_smul_trans {X : Type*} [MeasurableSpace X] {μ ν ρ : Measure X} {c d : ℝ≥0∞}
    (h : μ ≤ c • ν) (h' : ν ≤ d • ρ) : μ ≤ (c * d) • ρ := fun s => by
  refine (h s).trans ?_
  change c * ν s ≤ c * d * ρ s
  rw [mul_assoc]
  exact mul_le_mul_right (h' s) c

private theorem ball_le (i₀ : Option UnitSphere) : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
    (volume : Measure Cell).restrict q.ballInterior ≤ c • q.ballMeasure i₀ := by
  set B := hyperbolicChartClosedBall 0 q.xiCut with hB
  have hBm : MeasurableSet B := measurableSet_hyperbolicChartClosedBall 0 _
  set C : ℝ := 1 + Real.sinh q.xiCut with hC
  have hC₀ : 0 ≤ C := by
    have := Real.sinh_pos_iff.2 q.xiCut_pos
    positivity
  have h₁ : (volume : Measure Space).restrict B ≤ ENNReal.ofReal C • hyperbolicChartVolume.restrict B := by
    have h := joinedLinear_withDensity_le (μ := (volume : Measure Space).restrict B)
      (w := fun _ => 1) (w' := fun x => (joinedHyperboloidTime x)⁻¹) hC₀ (by
        filter_upwards [ae_restrict_mem hBm] with Y hY
        rw [hB, closedBall_eq, mem_closedBall_zero_iff] at hY
        have hT : 0 < joinedHyperboloidTime Y := Real.sqrt_pos.2 (by positivity)
        rw [← div_eq_mul_inv, one_le_div hT]
        refine Real.sqrt_le_iff.2 ⟨hC₀, ?_⟩
        nlinarith [norm_nonneg Y])
    have e₁ : ((volume : Measure Space).restrict B).withDensity (fun _ => ENNReal.ofReal 1) =
        (volume : Measure Space).restrict B := by
      rw [ENNReal.ofReal_one]
      exact withDensity_one
    rw [e₁] at h
    rwa [hyperbolicChartVolume, restrict_withDensity hBm]
  have hS : SFinite hyperbolicChartVolume := by
    unfold hyperbolicChartVolume
    infer_instance
  have h₂ : (volume : Measure Cell).restrict q.ballInterior ≤
      ENNReal.ofReal C • q.ballBaseMeasure := by
    rw [Measure.restrict_congr_set q.ballInterior_ae]
    change ((volume : Measure (ℝ × ℝ)).prod (volume : Measure Space)).restrict _ ≤ _
    rw [← Measure.prod_restrict, ballBaseMeasure, Measure.prod_restrict (Icc (0 : ℝ) 1),
      ← Measure.prod_smul_right]
    exact Measure.prod_mono le_rfl h₁
  have h₃ := q.ballMeasure_le none i₀
  rw [ballMeasure_none] at h₃
  exact ⟨_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, le_smul_trans h₂ h₃⟩

private theorem ball_ac (i₀ : Option UnitSphere) :
    q.ballMeasure i₀ ≪ (volume : Measure Cell).restrict q.ballInterior := by
  have hS : SFinite hyperbolicChartVolume := by
    unfold hyperbolicChartVolume
    infer_instance
  refine (withDensity_absolutelyContinuous _ _).trans ?_
  rw [Measure.restrict_congr_set q.ballInterior_ae, ballBase_eq]
  exact (Measure.AbsolutelyContinuous.rfl.prod (withDensity_absolutelyContinuous _ _)).restrict _

end BallMeasure

section OuterMeasure

/-- The interior of the region of the outer interval. -/
private noncomputable def outerInterior : Set Outer :=
  Ioo q.left q.right ×ˢ ((Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ×ˢ (univ : Set Space))

private theorem outerBase_eq : ((volume : Measure ℝ).prod (smallCellMeasure q.S)).restrict
    (Icc q.left q.right ×ˢ univ) = (joinedLinearOuterBase q.S).restrict q.outerInterior := by
  have h₁ : (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  have h₂ : (Ioo q.left q.right : Set ℝ) =ᵐ[volume] Icc q.left q.right := Ioo_ae_eq_Icc
  have h₃ : smallCellMeasure q.S = ((volume : Measure (ℝ × ℝ)).prod (smallSphereMeasure q.S)).restrict
      ((Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ×ˢ (univ : Set Space)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_congr_set h₁,
      smallCellMeasure, Measure.prod_restrict]
    rfl
  rw [outerInterior, joinedLinearOuterBase, ← Measure.prod_restrict, ← Measure.prod_restrict,
    Measure.restrict_univ, Measure.restrict_congr_set h₂, h₃]

private theorem outer_le (i₀ : Option UnitSphere) : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
    (joinedLinearOuterBase q.S).restrict q.outerInterior ≤ c • q.outerMeasure i₀ := by
  have h : q.outerMeasure none = (joinedLinearOuterBase q.S).restrict q.outerInterior := by
    rw [← outerBase_eq, outerMeasure, joinedOuterMeasure]
    have h₁ : (fun z : Outer => ENNReal.ofReal (q.outerWeight none z.2)) = 1 :=
      funext fun _ => ENNReal.ofReal_one
    rw [h₁, withDensity_one]
  exact ⟨_, ENNReal.ofReal_ne_top, h ▸ q.outerMeasure_le none i₀⟩

private theorem outer_ac (i₀ : Option UnitSphere) :
    q.outerMeasure i₀ ≪ (joinedLinearOuterBase q.S).restrict q.outerInterior := by
  rw [← outerBase_eq]
  exact withDensity_absolutelyContinuous _ _

end OuterMeasure

section Injective

instance JoinedLinearDefsInjective.isFiniteMeasure_outerMeasure (i₀ : Option UnitSphere) :
    IsFiniteMeasure (q.outerMeasure i₀) := by
  have h := (memLp_two_iff_integrable_sq
    (q.outerMeasure_memLp i₀ 1).aestronglyMeasurable).1 (q.outerMeasure_memLp i₀ 1)
  refine ⟨?_⟩
  have h₁ : Integrable (fun _ : Outer => (1 : ℝ)) (q.outerMeasure i₀) := by
    refine h.congr (Eventually.of_forall fun z => ?_)
    change (1 : ℝ) ^ 2 = 1
    norm_num
  exact ((integrable_const_iff.1 h₁).resolve_left one_ne_zero).1

variable {q} {i₀ : Option UnitSphere}

/-- The slots of words on the ball vanish when the slots of the empty word vanish. -/
private theorem ball_slots {V W : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {jet : V →ₗ[ℝ] W} {j : ℕ} {f : V → Ball}
    (T : JoinedLinearWord (Fin 2 ⊕ Fin 3) j → W →L[ℝ] Lp ℝ 2 (q.ballMeasure i₀))
    (hT : ∀ w v, T w (jet v) = joinedSmoothToLp (q.ballMeasure_memLp i₀)
      (w.map joinedLinearBallLetter (f v))) {u : W} (hu : u ∈ joinedHigherSource jet)
    (hu₀ : ∀ g, T ⟨0, g⟩ u = 0) (w) : T w u = 0 := by
  obtain ⟨c, hc, h⟩ := q.ball_le i₀
  exact joinedLinearWord_slot_eq_zero (joinedLinearAdjoint_ballLetter _)
    ((isOpen_Ioo.prod isOpen_Ioo).prod Metric.isOpen_ball) _ hc h (q.ball_ac i₀) T hT hu hu₀ w

/-- The slots of words on the outer interval vanish when the slots of the empty word vanish. -/
private theorem outer_slots {V W : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {jet : V →ₗ[ℝ] W} {j : ℕ} {f : V → Smooth}
    (T : JoinedLinearWord (Option (Fin 2 ⊕ Fin 3)) j → W →L[ℝ] Lp ℝ 2 (q.outerMeasure i₀))
    (hT : ∀ w v, T w (jet v) = joinedSmoothToLp (q.outerMeasure_memLp i₀)
      (w.map q.outerLetter (f v))) {u : W} (hu : u ∈ joinedHigherSource jet)
    (hu₀ : ∀ g, T ⟨0, g⟩ u = 0) (w) : T w u = 0 := by
  obtain ⟨c, hc, h⟩ := q.outer_le i₀
  have hD (j : Option (Fin 2 ⊕ Fin 3)) : JoinedLinearAdjoint (joinedLinearOuterBase q.S)
      q.outerInterior (q.outerLetter j) := by
    have h := joinedLinearAdjoint_outerLetter q.S q.outerInterior j
    cases j <;> exact h
  exact joinedLinearWord_slot_eq_zero hD
    (isOpen_Ioo.prod ((isOpen_Ioo.prod isOpen_Ioo).prod isOpen_univ)) _ hc h (q.outer_ac i₀) T hT
      hu hu₀ w

/-- One slot of a family of slots as a bounded map. -/
private noncomputable def slotMap {A B : Type*} [Fintype A] [Fintype B] {μ : Measure Cell}
    {ν : Measure Outer} (k : A ⊕ B) : JoinedLinearSlots A B μ ν →L[ℝ] Lp ℝ 2 (joinedLinearMeasure μ ν k) :=
  PiLp.proj 2 (fun k : A ⊕ B => Lp ℝ 2 (joinedLinearMeasure μ ν k)) k

/-- Section 5.1: a field of order `j` is determined by its slots of order `j' ≤ j`. -/
theorem lowerField_injective {j j' : ℕ} (h : j' ≤ j) (i₀ : Option UnitSphere) :
    Function.Injective (q.lowerField h i₀) := by
  refine (injective_iff_map_eq_zero (q.lowerField h i₀)).2 fun u hu => Subtype.ext ?_
  have h₀ (k) : (q.lowerFieldSlots h i₀ (u : q.FieldSlots j i₀)) k = 0 :=
    congrArg (fun v : q.Field j' i₀ => (v : q.FieldSlots j' i₀) k) hu
  refine PiLp.ext fun k => ?_
  match k with
  | Sum.inl (w, c) =>
    exact ball_slots (V := q.fieldSpace) (jet := q.fieldJet j i₀)
      (f := fun z => q.ballComponent c (z : Ball × Smooth).1) (fun w => slotMap (Sum.inl (w, c)))
      (fun _ _ => rfl) u.2 (fun g => h₀ (Sum.inl (⟨0, g⟩, c))) w
  | Sum.inr (w, c) =>
    exact outer_slots (V := q.fieldSpace) (jet := q.fieldJet j i₀)
      (f := fun z => q.outerComponent c (z : Ball × Smooth).2) (fun w => slotMap (Sum.inr (w, c)))
      (fun _ _ => rfl) u.2 (fun g => h₀ (Sum.inr (⟨0, g⟩, c))) w

/-- Section 5.1: a source of order `j` is determined by its slots of order `j' ≤ j`. -/
theorem lowerSource_injective {j j' : ℕ} (h : j' ≤ j) (i₀ : Option UnitSphere) :
    Function.Injective (q.lowerSource h i₀) := by
  refine (injective_iff_map_eq_zero (q.lowerSource h i₀)).2 fun u hu => Subtype.ext ?_
  have h₀ (k) : (q.lowerSourceSlots h i₀ (u : q.SourceSlots j i₀)) k = 0 :=
    congrArg (fun v : q.Source j' i₀ => (v : q.SourceSlots j' i₀) k) hu
  refine PiLp.ext fun k => ?_
  match k with
  | Sum.inl w =>
    exact ball_slots (V := q.sourceSpace) (jet := q.smoothSourceJet j i₀)
      (f := fun z => (z : Ball × Smooth).1) (fun w => slotMap (Sum.inl w))
      (fun _ _ => rfl) u.2 (fun g => h₀ (Sum.inl ⟨0, g⟩)) w
  | Sum.inr w =>
    exact outer_slots (V := q.sourceSpace) (jet := q.smoothSourceJet j i₀)
      (f := fun z => (z : Ball × Smooth).2) (fun w => slotMap (Sum.inr w))
      (fun _ _ => rfl) u.2 (fun g => h₀ (Sum.inr ⟨0, g⟩)) w

end Injective

end JoinedParams

end NLW
