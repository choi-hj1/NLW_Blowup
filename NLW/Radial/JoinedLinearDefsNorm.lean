module

public import NLW.Radial.JoinedLinearDefsOuterField
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From bounds at each point to bounds of the slots

Section 5.1. If at each point of the ball region and of the outer interval the derivatives of order
at most `k` of a pair `T z` are bounded by the derivatives of order at most `j` of the components of
a joined field `z`, then the norm of the slots of order `k` of `T z` is bounded by the norm of the
slots of order `j` of `z`.
-/

public section

open Filter Finset MeasureTheory
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

section Words

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
  (D : I → Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E))

/-- A word of length at most `k` is bounded by the derivatives of order at most `k`. -/
theorem JoinedLinearWord.abs_map_le {k : ℕ} (w : JoinedLinearWord I k) (z : E)
    (f : joinedSmoothAlgebra E) :
    |(w.map D f : E → ℝ) z| ≤ smallJet (joinedLinearPoint z) D k f := by
  have h (b : List I) (k : ℕ) (hb : b.length ≤ k) (f : joinedSmoothAlgebra E) :
      |(derivationWord D b f : E → ℝ) z| ≤ smallJet (joinedLinearPoint z) D k f := by
    induction b using List.reverseRecOn generalizing k f with
    | nil => exact le_smallJet (joinedLinearPoint z) D k f
    | append_singleton b i ih =>
      rw [List.length_append, List.length_singleton] at hb
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have h₁ : derivationWord D (b ++ [i]) f = derivationWord D b (D i f) := by
        clear ih hb
        induction b with
        | nil => rfl
        | cons j b ih => exact congrArg (D j) ih
      rw [h₁]
      exact (ih k (by omega) (D i f)).trans (smallJet_field_le _ D k i f)
  refine h _ k ?_ f
  rw [List.length_ofFn]
  exact Nat.le_of_lt_succ w.1.2

/-- The derivatives of order at most `k` are bounded by the words of length at most `k`. -/
theorem exists_joinedLinearJet_le_words (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : E)
    (f : joinedSmoothAlgebra E), smallJet (joinedLinearPoint z) D k f ≤
      C * ∑ w : JoinedLinearWord I k, |(w.map D f : E → ℝ) z| := by
  have h (z : E) (f : joinedSmoothAlgebra E) {k : ℕ} (b : List I) (hb : b.length ≤ k) :
      |(derivationWord D b f : E → ℝ) z| ≤ ∑ w : JoinedLinearWord I k, |(w.map D f : E → ℝ) z| := by
    have h₁ := single_le_sum (f := fun w : JoinedLinearWord I k => |(w.map D f : E → ℝ) z|)
      (fun _ _ => abs_nonneg _) (mem_univ (⟨⟨b.length, Nat.lt_succ_of_le hb⟩, b.get⟩ :
        JoinedLinearWord I k))
    have h₂ : JoinedLinearWord.map D (⟨⟨b.length, Nat.lt_succ_of_le hb⟩, b.get⟩ :
        JoinedLinearWord I k) f = derivationWord D b f := by
      change derivationWord D (List.ofFn b.get) f = _
      rw [List.ofFn_get]
    rwa [h₂] at h₁
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun z f => ?_⟩
    rw [one_mul]
    exact h z f [] le_rfl
  | succ k ih =>
    obtain ⟨C, hC, ih⟩ := ih
    refine ⟨1 + ∑ _i : I, C * ∑ _w : JoinedLinearWord I k, 1, by positivity, fun z f => ?_⟩
    set S := ∑ w : JoinedLinearWord I (k + 1), |(w.map D f : E → ℝ) z| with hS
    rw [add_mul, one_mul, sum_mul]
    refine add_le_add (h z f [] (Nat.zero_le _)) (sum_le_sum fun i _ => (ih z (D i f)).trans ?_)
    rw [mul_assoc, sum_mul]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => ?_) hC
    rw [one_mul]
    have h₁ (b : List I) : derivationWord D (b ++ [i]) f = derivationWord D b (D i f) := by
      induction b with
      | nil => rfl
      | cons j b ih => exact congrArg (D j) ih
    have h₂ := h z f (k := k + 1) (List.ofFn w.2 ++ [i]) (by
      rw [List.length_append, List.length_ofFn, List.length_singleton]
      exact Nat.succ_le_succ (Nat.le_of_lt_succ w.1.2))
    rwa [h₁] at h₂

end Words

section Lp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {M : Measure E}
  (hM : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 M)

/-- A pointwise bound by finitely many smooth functions bounds the `L²` norms. -/
theorem norm_joinedSmoothToLp_le_sum {A : Type*} [Fintype A] {C : ℝ} (hC : 0 ≤ C)
    {u : joinedSmoothAlgebra E} {v : A → joinedSmoothAlgebra E}
    (h : ∀ᵐ z ∂M, |(u : E → ℝ) z| ≤ C * ∑ a, |(v a : E → ℝ) z|) :
    ‖joinedSmoothToLp hM u‖ ≤ C * ∑ a, ‖joinedSmoothToLp hM (v a)‖ := by
  have h₁ : ‖joinedSmoothToLp hM u‖ ≤ ‖C • ∑ a, |joinedSmoothToLp hM (v a)|‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    have hu : (joinedSmoothToLp hM u : E → ℝ) =ᵐ[M] (u : E → ℝ) := (hM u).coeFn_toLp
    have hv : ∀ᵐ z ∂M, ∀ a, |joinedSmoothToLp hM (v a)| z = |(v a : E → ℝ) z| :=
      ae_all_iff.2 fun a => by
        filter_upwards [Lp.coeFn_abs (joinedSmoothToLp hM (v a)), (hM (v a)).coeFn_toLp]
          with z h₁ h₂
        rw [h₁]
        exact congrArg abs h₂
    filter_upwards [h, hu, hv, Lp.coeFn_smul C (∑ a, |joinedSmoothToLp hM (v a)|),
      Lp.coeFn_finsetSum univ fun a => |joinedSmoothToLp hM (v a)|] with z h hu hv h₁ h₂
    rw [hu, h₁, Pi.smul_apply, h₂, Real.norm_eq_abs, Real.norm_eq_abs, Finset.sum_apply]
    simp only [hv]
    exact h.trans (le_abs_self _)
  refine h₁.trans ?_
  rw [norm_smul, Real.norm_of_nonneg hC]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)) hC
  exact (norm_abs_eq_norm _).le

end Lp

namespace JoinedParams

variable (q : JoinedParams)

/-- The period cell times the ball `ξ ≤ ξ(x_c)`, that is, `κ ≥ K`. -/
@[expose] noncomputable def ballSet : Set Cell :=
  (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ hyperbolicChartClosedBall 0 q.xiCut

/-- The outer interval times the period cell and the unit sphere. -/
@[expose] noncomputable def outerSet : Set Outer := Set.Icc q.left q.right ×ˢ smallCellSet

theorem isCompact_ballSet : IsCompact q.ballSet :=
  (isCompact_Icc.prod isCompact_Icc).prod (isCompact_hyperbolicChartClosedBall 0 q.xiCut)

theorem isCompact_outerSet : IsCompact q.outerSet := isCompact_Icc.prod isCompact_smallCellSet

theorem ae_ballMeasure (i : Option UnitSphere) : ∀ᵐ y ∂q.ballMeasure i, y ∈ q.ballSet :=
  (withDensity_absolutelyContinuous _ _).ae_le q.ballBaseMeasure_ae_mem

theorem ae_outerMeasure (i : Option UnitSphere) : ∀ᵐ z ∂q.outerMeasure i, z ∈ q.outerSet := by
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  have h₁ : ∀ᵐ z ∂(volume : Measure ℝ).prod (smallCellMeasure q.S), z.2 ∈ smallCellSet :=
    Measure.quasiMeasurePreserving_snd.ae (ae_smallCellMeasure q.S)
  filter_upwards [ae_restrict_of_ae h₁, ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)]
    with z hz hz'
  exact ⟨hz'.1, hz⟩

section Slots

variable {A B : Type*} [Fintype A] [Fintype B] {μ : Measure Cell} {ν : Measure Outer}

/-- The norm of a family of slots is at most the sum of the norms of the slots. -/
theorem norm_slots_le_sum (u : JoinedLinearSlots A B μ ν) :
    ‖u‖ ≤ ∑ a, ‖u (Sum.inl a)‖ + ∑ b, ‖u (Sum.inr b)‖ := by
  rw [← Fintype.sum_sum_type fun j => ‖u j‖]
  rw [PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_iff.2 ⟨sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
  rw [sq, sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => ‖u j‖) (fun _ _ => norm_nonneg _)
    (mem_univ j)) (norm_nonneg _)

theorem norm_slot_le (u : JoinedLinearSlots A B μ ν) (j : A ⊕ B) : ‖u j‖ ≤ ‖u‖ :=
  PiLp.norm_apply_le u j

end Slots

/-- Bounds at each point give a bound of the slots of a source by the slots of a field. -/
theorem exists_norm_sourceJet_le {k j : ℕ} (i₀ : Option UnitSphere)
    {T : q.fieldSpace → Ball × Smooth}
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ q.ballSet, ∀ z : q.fieldSpace,
      smallJet (joinedLinearPoint y) joinedLinearBallLetter k (T z).1 ≤
        C * q.ballFieldJet j y (z : Ball × Smooth).1)
    (ho : ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ q.outerSet, ∀ z : q.fieldSpace,
      smallJet (joinedLinearPoint w) q.outerLetter k (T z).2 ≤
        C * q.outerFieldJet j w (z : Ball × Smooth).2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : q.fieldSpace,
      ‖q.sourceJet k i₀ (T z)‖ ≤ C * ‖q.fieldJet j i₀ z‖ := by
  obtain ⟨C₁, hC₁, hb⟩ := hb
  obtain ⟨C₂, hC₂, ho⟩ := ho
  obtain ⟨D₁, hD₁, hb'⟩ := exists_joinedLinearJet_le_words joinedLinearBallLetter j
  obtain ⟨D₂, hD₂, ho'⟩ := exists_joinedLinearJet_le_words q.outerLetter j
  have h₁ (z : q.fieldSpace) (a : JoinedLinearWord (Fin 2 ⊕ Fin 3) k) :
      ‖q.sourceJet k i₀ (T z) (Sum.inl a)‖ ≤ C₁ * D₁ *
        ∑ _a : JoinedLinearBallIndex j, ‖q.fieldJet j i₀ z‖ := by
    refine (norm_joinedSmoothToLp_le_sum (q.ballMeasure_memLp i₀) (mul_nonneg hC₁ hD₁)
      (v := fun b : JoinedLinearBallIndex j => b.1.map joinedLinearBallLetter
        (q.ballComponent b.2 (z : Ball × Smooth).1)) ?_).trans ?_
    · filter_upwards [q.ae_ballMeasure i₀] with y hy
      refine (a.abs_map_le joinedLinearBallLetter y _).trans ((hb y hy z).trans ?_)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC₁
      rw [ballFieldJet, Fintype.sum_prod_type_right, mul_sum]
      exact sum_le_sum fun c _ => hb' y _
    · exact mul_le_mul_of_nonneg_left (sum_le_sum fun b _ =>
        norm_slot_le (q.fieldJet j i₀ z) (Sum.inl b)) (mul_nonneg hC₁ hD₁)
  have h₂ (z : q.fieldSpace) (a : JoinedLinearWord (Option (Fin 2 ⊕ Fin 3)) k) :
      ‖q.sourceJet k i₀ (T z) (Sum.inr a)‖ ≤ C₂ * D₂ *
        ∑ _a : JoinedLinearOuterIndex j, ‖q.fieldJet j i₀ z‖ := by
    refine (norm_joinedSmoothToLp_le_sum (q.outerMeasure_memLp i₀) (mul_nonneg hC₂ hD₂)
      (v := fun b : JoinedLinearOuterIndex j => b.1.map q.outerLetter
        (q.outerComponent b.2 (z : Ball × Smooth).2)) ?_).trans ?_
    · filter_upwards [q.ae_outerMeasure i₀] with y hy
      refine (a.abs_map_le q.outerLetter y _).trans ((ho y hy z).trans ?_)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC₂
      rw [outerFieldJet, Fintype.sum_prod_type_right, mul_sum]
      exact sum_le_sum fun c _ => ho' y _
    · exact mul_le_mul_of_nonneg_left (sum_le_sum fun b _ =>
        norm_slot_le (q.fieldJet j i₀ z) (Sum.inr b)) (mul_nonneg hC₂ hD₂)
  refine ⟨∑ _a : JoinedLinearWord (Fin 2 ⊕ Fin 3) k, C₁ * D₁ * (∑ _a : JoinedLinearBallIndex j, 1) +
    ∑ _a : JoinedLinearWord (Option (Fin 2 ⊕ Fin 3)) k, C₂ * D₂ * (∑ _a : JoinedLinearOuterIndex j, 1),
      by positivity, fun z => (norm_slots_le_sum _).trans ?_⟩
  rw [add_mul, sum_mul, sum_mul]
  refine add_le_add (sum_le_sum fun a _ => (h₁ z a).trans_eq ?_)
    (sum_le_sum fun a _ => (h₂ z a).trans_eq ?_)
  · rw [mul_assoc (C₁ * D₁), sum_mul]
    simp only [one_mul]
  · rw [mul_assoc (C₂ * D₂), sum_mul]
    simp only [one_mul]

end JoinedParams

end NLW
