module

public import NLW.Radial.JoinedLinearDefsLanding
public import NLW.Radial.JoinedLinearDefsPerturbBall
public import NLW.Radial.JoinedLinearDefsScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The bounds of the averaged perturbation at fixed parameters

Proposition 5.3, steps 2 and 3 of the proof. Let `P₁` be periodic with support in `1/2 ≤ κ ≤ K/2`,
and let the coefficients of `E` be periodic and vanish for `κ < 1/4` on the outer interval. For a
fixed width `0 < |τ| ≤ 1/100` the perturbation is bounded from the fields of order `j ≥ 10` to the
sources of the same order `j`: no derivative is lost. For `|τ| ≤ 1/100` the difference of the
perturbations of width `τ` and of width zero is bounded by `C |τ|` from the fields of order `j ≥ 13`
to the sources of order zero. The constants depend on all the parameters and on the coefficients,
and in the first bound on `τ`.
-/

public section

open Filter Finset MeasureTheory
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

namespace JoinedParams

variable (q : JoinedParams)

section Local

/-- The small operator on the outer interval with the partition function. -/
private noncomputable def smallLocal (E : JoinedSmallOperator) : Smooth →ₗ[ℝ] Smooth :=
  LinearMap.mulLeft ℝ q.innerCutoff ∘ₗ q.smallOuter E

/-- The large perturbation without averages. -/
private noncomputable def largeLocal₁ (P₁ : Smooth) : Smooth →ₗ[ℝ] Smooth :=
  joinedSmoothRadial.toLinearMap ∘ₗ LinearMap.mulLeft ℝ P₁ ∘ₗ joinedSmoothRadial.toLinearMap

private noncomputable def largeLocal₂ (P₁ : Smooth) : Smooth →ₗ[ℝ] Smooth :=
  LinearMap.mulLeft ℝ (joinedSmoothRadial P₁) ∘ₗ joinedSmoothRadial.toLinearMap

private theorem eventually_kappa {w : Outer} {P : ℝ → Prop} (h : ∀ᶠ κ in 𝓝 (1 + q.ε * w.1), P κ) :
    ∀ᶠ v in 𝓝 w, P (1 + q.ε * v.1) :=
  (continuous_const.add (continuous_const.mul continuous_fst)).continuousAt.eventually h

private theorem isLocalOuter_small {E : JoinedSmallOperator} (hE : E.OuterForall (· ∈ smallPeriodic))
    (hE' : E.OuterForall fun e => ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0) :
    q.IsLocalOuter (q.smallLocal E) := by
  refine q.isLocalOuter_of_tame (fun u hu => mul_mem (radialFunction_mem_smallPeriodic _)
    (q.smallOuter_periodic hE hu)) (fun u w hw => ?_) fun Q hQ => (q.tame_smallOuter hQ E).mul_left hQ _
  rcases hw with hw | hw
  · filter_upwards [q.eventually_kappa (gt_mem_nhds hw)] with v hv
    change (q.innerCutoff : Outer → ℝ) v * (q.smallOuter E u : Outer → ℝ) v = 0
    have h : (q.smallOuter E u : Outer → ℝ) v = 0 := by
      rw [smallOuter_apply]
      change (∑ k, ∑ n, E.outer₂ k n * q.outerField k (q.outerField n u) : Smooth).1 v +
        (∑ k, E.outer₁ k * q.outerField k u : Smooth).1 v + (E.outer₀ : Outer → ℝ) v * _ = 0
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, MulMemClass.coe_mul, Pi.mul_apply,
        fun k n => hE'.1 k n v hv, fun k => hE'.2.1 k v hv, hE'.2.2 v hv, zero_mul, sum_const_zero,
        add_zero]
    rw [h, mul_zero]
  · filter_upwards [q.eventually_kappa (lt_mem_nhds hw)] with v hv
    change (q.innerCutoff : Outer → ℝ) v * _ = 0
    rw [q.innerCutoff_eq_zero hv.le, zero_mul]

section Large

variable {q} {P₁ : Smooth} (hP : P₁ ∈ smallPeriodic)
  (hP' : ∀ w : Outer, 1 + q.ε * w.1 < 1 / 2 ∨ 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0)

include hP' in
private theorem large_germ {w : Outer} (hw : 1 + q.ε * w.1 < 1 / 4 ∨ 13 / 10 * q.K < 1 + q.ε * w.1) :
    (P₁ : Outer → ℝ) =ᶠ[𝓝 w] ((0 : Smooth) : Outer → ℝ) := by
  have hK := q.K_pos
  rcases hw with hw | hw
  · filter_upwards [q.eventually_kappa (gt_mem_nhds hw)] with v hv
    exact hP' v (Or.inl (by linarith))
  · filter_upwards [q.eventually_kappa (lt_mem_nhds hw)] with v hv
    exact hP' v (Or.inr (by linarith))

include hP hP' in
private theorem isLocalOuter_large₁ : q.IsLocalOuter (largeLocal₁ P₁) := by
  refine q.isLocalOuter_of_tame (fun u hu => radial_mem_smallPeriodic (mul_mem hP
    (radial_mem_smallPeriodic hu))) (fun u w hw => ?_) fun Q hQ => ?_
  · have h : ((P₁ * joinedSmoothRadial u : Smooth) : Outer → ℝ) =ᶠ[𝓝 w] ((0 : Smooth) : Outer → ℝ) := by
      filter_upwards [large_germ hP' hw] with v hv
      change (P₁ : Outer → ℝ) v * _ = 0
      rw [hv]
      exact zero_mul _
    have h₁ := joinedLinearDerivation_congr joinedSmoothRadial h
    rwa [map_zero] at h₁
  · exact ((q.tame_outerComponent (some none)).mul_left hQ P₁).field none

include hP hP' in
private theorem isLocalOuter_large₂ : q.IsLocalOuter (largeLocal₂ P₁) := by
  refine q.isLocalOuter_of_tame (fun u hu => mul_mem (radial_mem_smallPeriodic hP)
    (radial_mem_smallPeriodic hu)) (fun u w hw => ?_) fun Q hQ => ?_
  · have h₁ := joinedLinearDerivation_congr joinedSmoothRadial (large_germ hP' hw)
    rw [map_zero] at h₁
    filter_upwards [h₁] with v hv
    change (joinedSmoothRadial P₁ : Outer → ℝ) v * _ = 0
    rw [hv]
    exact zero_mul _
  · exact ((q.tame_outerComponent (some none)).mul_left hQ _).mono q.outerFieldJet_le_succ zero_le_one

end Large

private theorem outer_eq_local (P₁ : Smooth) (E : JoinedSmallOperator) (τ : ℝ) (j₀ : ℕ) (F : Smooth) :
    q.largeOperator P₁ τ j₀ F + q.averagedOuter E τ F = joinedLinearOuterAverage q.S τ
      ((largeLocal₁ P₁ + j₀ • largeLocal₂ P₁ + q.smallLocal E)
        (joinedLinearOuterAverage q.S τ F)) := by
  have hc (u : Smooth) := joinedLinearOuterAverage_radial q.S_pos τ u
  let av := joinedLinearOuterAverage q.S τ
  have h₁ : q.largeOperator P₁ τ j₀ F = av (joinedSmoothRadial (P₁ * joinedSmoothRadial (av F))) +
      j₀ • av (joinedSmoothRadial P₁ * joinedSmoothRadial (av F)) := by
    change joinedSmoothRadial (av (P₁ * av (joinedSmoothRadial F))) +
      j₀ • av (joinedSmoothRadial P₁ * av (joinedSmoothRadial F)) = _
    rw [hc, hc]
  rw [h₁, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, LinearMap.smul_apply,
    map_nsmul]
  rfl

end Local

section Slots

/-- A bound of the derivatives at all points of the two regions gives a bound of the slots. -/
private theorem exists_norm_sourceJet_le_sup (k : ℕ) (i₀ : Option UnitSphere) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (h : Ball × Smooth) (B : ℝ), 0 ≤ B →
      (∀ y ∈ q.ballSet, smallJet (joinedLinearPoint y) joinedLinearBallLetter k h.1 ≤ B) →
      (∀ w ∈ q.outerSet, smallJet (joinedLinearPoint w) q.outerLetter k h.2 ≤ B) →
        ‖q.sourceJet k i₀ h‖ ≤ C * B := by
  set b := ‖joinedSmoothToLp (q.ballMeasure_memLp i₀) 1‖ with hb
  set o := ‖joinedSmoothToLp (q.outerMeasure_memLp i₀) 1‖ with ho
  refine ⟨∑ _a : JoinedLinearWord Letters k, b + ∑ _a : JoinedLinearWord (Option Letters) k, o,
    add_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _),
      fun h B hB h₁ h₂ => (norm_slots_le_sum _).trans ?_⟩
  rw [add_mul, sum_mul, sum_mul]
  refine add_le_add (sum_le_sum fun a _ => ?_) (sum_le_sum fun a _ => ?_)
  · refine (norm_joinedSmoothToLp_le_sum (q.ballMeasure_memLp i₀) hB (v := fun _ : Unit => 1)
      ?_).trans_eq ?_
    · filter_upwards [q.ae_ballMeasure i₀] with y hy
      refine ((a.abs_map_le joinedLinearBallLetter y _).trans (h₁ y hy)).trans_eq ?_
      rw [sum_const, card_univ, Fintype.card_unit, one_smul]
      change B = B * |(1 : ℝ)|
      rw [abs_one, mul_one]
    · rw [sum_const, card_univ, Fintype.card_unit, one_smul, mul_comm]
  · refine (norm_joinedSmoothToLp_le_sum (q.outerMeasure_memLp i₀) hB (v := fun _ : Unit => 1)
      ?_).trans_eq ?_
    · filter_upwards [q.ae_outerMeasure i₀] with y hy
      refine ((a.abs_map_le q.outerLetter y _).trans (h₂ y hy)).trans_eq ?_
      rw [sum_const, card_univ, Fintype.card_unit, one_smul]
      change B = B * |(1 : ℝ)|
      rw [abs_one, mul_one]
    · rw [sum_const, card_univ, Fintype.card_unit, one_smul, mul_comm]

private theorem exists_fieldJet_mono {j j' : ℕ} (h : j' ≤ j) (i₀ : Option UnitSphere) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : q.fieldSpace, ‖q.fieldJet j' i₀ z‖ ≤ C * ‖q.fieldJet j i₀ z‖ :=
  ⟨‖q.lowerFieldSlots h i₀‖, norm_nonneg _, fun z => by
    rw [← q.lowerFieldSlots_jet h i₀ z]
    exact ContinuousLinearMap.le_opNorm _ _⟩

end Slots

section Bounds

private theorem averagedOuter_eq_local (E : JoinedSmallOperator) (τ : ℝ) (F : Smooth) :
    q.averagedOuter E τ F = joinedLinearOuterAverage q.S τ
      (q.smallLocal E (joinedLinearOuterAverage q.S τ F)) := rfl

/-- For `|τ| ≤ 1/100` the averaged small operator on the outer interval vanishes for `κ > 1.4 K`. -/
private theorem averagedOuter_eq_zero (E : JoinedSmallOperator) {τ : ℝ} (hτ : |τ| ≤ 1 / 100) (F : Smooth)
    {w : Outer} (hw : 7 / 5 * q.K < 1 + q.ε * w.1) : (q.averagedOuter E τ F : Outer → ℝ) w = 0 := by
  rw [averagedOuter_eq_local]
  refine joinedLinearOuterAverage_eq_zero (x := w.1) (fun t ht y => ?_) w.2
  change (q.innerCutoff : Outer → ℝ) (w.1 + t, y) * _ = 0
  have h₁ := abs_le.1 (ht.trans hτ)
  have h₂ : -(1 / 100) ≤ q.ε * t := by nlinarith [q.eps_pos, q.eps_lt_one]
  rw [q.innerCutoff_eq_zero, zero_mul]
  change 13 / 10 * q.K ≤ 1 + q.ε * (w.1 + t)
  rw [mul_add]
  linarith [q.one_le_K]

private theorem sourceTransition_averagedBall (E : JoinedSmallOperator) {τ : ℝ} (hτ : |τ| ≤ 1 / 100)
    (f : Ball) {w : Outer} (hw : w ∈ q.outerSet) :
    (q.sourceTransition (q.averagedBall E τ f) : Outer → ℝ) =ᶠ[𝓝 w] ((0 : Smooth) : Outer → ℝ) :=
  q.sourceTransition_eventually_zero (fun _ hy => q.joinedLinearDefs_averagedBall_eq_zero E hτ f hy) hw

variable {q} {P₁ : Smooth} (hP : P₁ ∈ smallPeriodic)
  (hP' : ∀ w : Outer, 1 + q.ε * w.1 < 1 / 2 ∨ 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0)
  {E : JoinedSmallOperator} (hE : E.OuterForall (· ∈ smallPeriodic))
  (hE' : E.OuterForall fun e => ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0)

include hP hP' hE hE'

/-- Proposition 5.3, step 2 of the proof, `τ > 0`: for a fixed width `0 < |τ| ≤ 1/100` the
perturbation is bounded from the fields of order `j ≥ 10` to the sources of order `j`. -/
theorem exists_coefficientPart_le {τ : ℝ} (hτ : τ ≠ 0) (hτ₁ : |τ| ≤ 1 / 100) (j₀ : ℕ) {j : ℕ}
    (hj : 10 ≤ j) (i₀ : Option UnitSphere) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : q.fieldSpace,
      ‖q.sourceJet j i₀ (q.coefficientPart P₁ E τ j₀ z)‖ ≤ C * ‖q.fieldJet j i₀ z‖ := by
  have hS := q.isLocalOuter_small hE hE'
  have hT := ((isLocalOuter_large₁ hP hP').add ((isLocalOuter_large₂ hP hP').nsmul j₀)).add hS
  obtain ⟨C₁, hC₁, h₁⟩ := q.exists_averagedBall_jet_le E i₀ hτ hτ₁ j
  obtain ⟨C₂, hC₂, h₂⟩ := q.exists_sourceToBall_ball_le j
  obtain ⟨C₃, hC₃, h₃⟩ := hS.exists_average_jet_le i₀ hτ hτ₁ q.isCompact_seamSet
    (fun w hw => (q.seamSet_mem hw).2) j
  obtain ⟨C₄, hC₄, h₄⟩ := hT.exists_average_jet_le i₀ hτ hτ₁ q.isCompact_outerSet
    (fun w hw => mem_sphere_zero_iff_norm.1 hw.2.2) j
  obtain ⟨C₅, hC₅, h₅⟩ := q.exists_norm_sourceJet_le_sup j i₀
  obtain ⟨C₆, hC₆, h₆⟩ := q.exists_fieldJet_mono hj i₀
  refine ⟨C₅ * ((C₁ + C₂ * C₃ + C₄) * C₆), by positivity, fun z => ?_⟩
  set X := ‖q.fieldJet 10 i₀ z‖ with hX
  have hX₀ : 0 ≤ X := norm_nonneg _
  have h := h₅ (q.coefficientPart P₁ E τ j₀ z) ((C₁ + C₂ * C₃ + C₄) * X) (by positivity)
    (fun y hy => ?_) fun w hw => ?_
  · refine h.trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h₆ z) (by positivity)) hC₅
  · rw [coefficientPart_fst]
    refine (smallJet_add_le _ _ _ _ _).trans ((add_le_add (h₁ z y hy) (h₂ _
      (fun w hw => q.averagedOuter_eq_zero E hτ₁ _ hw) y hy (C₃ * X) (by positivity)
        fun hw _ => h₃ z _ hw)).trans ?_)
    have : 0 ≤ C₄ * X := by positivity
    rw [add_mul, add_mul, mul_assoc C₂]
    linarith
  · have hg : ((q.coefficientPart P₁ E τ j₀ z).2 : Outer → ℝ) =ᶠ[𝓝 w]
        ((joinedLinearOuterAverage q.S τ ((largeLocal₁ P₁ + j₀ • largeLocal₂ P₁ + q.smallLocal E)
          (joinedLinearOuterAverage q.S τ (z : Ball × Smooth).2)) : Smooth) : Outer → ℝ) := by
      filter_upwards [q.sourceTransition_averagedBall E hτ₁ (z : Ball × Smooth).1 hw] with v hv
      rw [← outer_eq_local, coefficientPart_snd]
      change _ + (q.sourceTransition _ : Outer → ℝ) v = _
      rw [hv]
      exact add_zero _
    rw [joinedLinearJet_congr _ j hg]
    refine (h₄ z w hw).trans ?_
    have : 0 ≤ (C₁ + C₂ * C₃) * X := by positivity
    rw [add_mul]
    linarith

/-- Proposition 5.3, step 3 of the proof, `τ → 0`: for `|τ| ≤ 1/100` the difference of the
perturbations of width `τ` and of width zero is bounded by `C |τ|` from the fields of order `j ≥ 13`
to the sources of order zero. -/
theorem exists_coefficientPart_sub_le (j₀ : ℕ) {j : ℕ} (hj : 13 ≤ j) (i₀ : Option UnitSphere) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ), |τ| ≤ 1 / 100 → ∀ z : q.fieldSpace,
      ‖q.sourceJet 0 i₀ (q.coefficientPart P₁ E τ j₀ z - q.coefficientPart P₁ E 0 j₀ z)‖ ≤
        C * |τ| * ‖q.fieldJet j i₀ z‖ := by
  have hS := q.isLocalOuter_small hE hE'
  have hT := ((isLocalOuter_large₁ hP hP').add ((isLocalOuter_large₂ hP hP').nsmul j₀)).add hS
  have h₀ (u : Smooth) : joinedLinearOuterAverage q.S 0 u = u :=
    congrArg (fun T : Smooth →ₗ[ℝ] Smooth => T u) (joinedLinearOuterAverage_zero q.S)
  have hz₀ : |(0 : ℝ)| ≤ 1 / 100 := by norm_num
  obtain ⟨C₁, hC₁, h₁⟩ := q.exists_averagedBall_sub_le E i₀
  obtain ⟨C₂, hC₂, h₂⟩ := q.exists_sourceToBall_ball_le 0
  obtain ⟨C₃, hC₃, h₃⟩ := hS.exists_average_sub_le i₀
  obtain ⟨C₄, hC₄, h₄⟩ := hT.exists_average_sub_le i₀
  obtain ⟨C₅, hC₅, h₅⟩ := q.exists_norm_sourceJet_le_sup 0 i₀
  obtain ⟨C₆, hC₆, h₆⟩ := q.exists_fieldJet_mono hj i₀
  refine ⟨C₅ * ((C₁ + C₂ * C₃ + C₄) * C₆), by positivity, fun τ hτ z => ?_⟩
  set X := ‖q.fieldJet 13 i₀ z‖ with hX
  have hX₀ : 0 ≤ X := norm_nonneg _
  have ht := abs_nonneg τ
  have h := h₅ (q.coefficientPart P₁ E τ j₀ z - q.coefficientPart P₁ E 0 j₀ z)
    ((C₁ + C₂ * C₃ + C₄) * |τ| * X) (by positivity) (fun y hy => ?_) fun w hw => ?_
  · refine h.trans ?_
    have h₇ := mul_le_mul_of_nonneg_left (h₆ z)
      (by positivity : 0 ≤ C₅ * ((C₁ + C₂ * C₃ + C₄) * |τ|))
    refine (le_of_eq ?_).trans (h₇.trans_eq ?_) <;> ring
  · have he : (q.coefficientPart P₁ E τ j₀ z - q.coefficientPart P₁ E 0 j₀ z).1 =
        (q.averagedBall E τ (z : Ball × Smooth).1 - q.averagedBall E 0 (z : Ball × Smooth).1) +
          q.sourceToBall (q.averagedOuter E τ (z : Ball × Smooth).2 -
            q.averagedOuter E 0 (z : Ball × Smooth).2) := by
      rw [Prod.fst_sub, coefficientPart_fst, coefficientPart_fst, map_sub]
      exact add_sub_add_comm _ _ _ _
    rw [he]
    have e₂ := h₂ (q.averagedOuter E τ (z : Ball × Smooth).2 -
      q.averagedOuter E 0 (z : Ball × Smooth).2) (fun w hw => by
        change (q.averagedOuter E τ _ : Outer → ℝ) w - (q.averagedOuter E 0 _ : Outer → ℝ) w = 0
        rw [q.averagedOuter_eq_zero E hτ _ hw, q.averagedOuter_eq_zero E hz₀ _ hw, sub_zero])
      y hy (C₃ * |τ| * X) (by positivity) fun hw _ => by
        have h := h₃ z τ hτ (q.ballPoint y) (q.seamSet_mem hw).2
        have h' : q.averagedOuter E 0 (z : Ball × Smooth).2 = q.smallLocal E (z : Ball × Smooth).2 := by
          rw [averagedOuter_eq_local, h₀, h₀]
        rw [h']
        exact h
    refine (smallJet_add_le _ _ _ _ _).trans ((add_le_add (h₁ z τ hτ y hy) e₂).trans ?_)
    have : 0 ≤ C₄ * |τ| * X := by positivity
    linarith
  · have hy := mem_sphere_zero_iff_norm.1 hw.2.2
    have h := h₄ z τ hτ w hy
    have e₀ (τ : ℝ) (hτ : |τ| ≤ 1 / 100) : ((q.coefficientPart P₁ E τ j₀ z).2 : Outer → ℝ) w =
        (joinedLinearOuterAverage q.S τ ((largeLocal₁ P₁ + j₀ • largeLocal₂ P₁ + q.smallLocal E)
          (joinedLinearOuterAverage q.S τ (z : Ball × Smooth).2)) : Outer → ℝ) w := by
      have hv := (q.sourceTransition_averagedBall E hτ (z : Ball × Smooth).1 hw).self_of_nhds
      rw [← outer_eq_local, coefficientPart_snd]
      change _ + (q.sourceTransition _ : Outer → ℝ) w = _
      rw [hv]
      exact add_zero _
    have e₁ := e₀ 0 hz₀
    rw [h₀, h₀] at e₁
    change |((q.coefficientPart P₁ E τ j₀ z).2 : Outer → ℝ) w -
      ((q.coefficientPart P₁ E 0 j₀ z).2 : Outer → ℝ) w| ≤ _
    rw [e₀ τ hτ, e₁]
    refine h.trans ?_
    have : 0 ≤ (C₁ + C₂ * C₃) * |τ| * X := by positivity
    linarith

end Bounds

end JoinedParams

end NLW
