module

public import NLW.Radial.JoinedLinearDefsPerturb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The averaged perturbation as a bounded operator, and its limit

Proposition 5.3, steps 2 and 3 of the proof, at fixed parameters. Let `P₁` be periodic with support
in `1/2 ≤ κ ≤ K/2`, and let the coefficients of `E` be periodic and vanish for `κ < 1/4` on the
outer interval. For a fixed width `0 < |τ| ≤ 1/100` the perturbation is a bounded operator from the
fields of order `j ≥ 10` to the sources of order `j`. As `τ → 0` it converges in operator norm from
the fields of order `j ≥ 13` to the slots of order zero of the sources. The lower orders are not
covered.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

variable {q : JoinedParams} {P₁ : Smooth} (hP : P₁ ∈ smallPeriodic)
  (hP' : ∀ w : Outer, 1 + q.ε * w.1 < 1 / 2 ∨ 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0)
  {E : JoinedSmallOperator} (hE : E.OuterForall (· ∈ smallPeriodic))
  (hE' : E.OuterForall fun e => ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0)
  (hE'' : E.BallForall (· ∈ joinedLinearBallPeriodic))

include hP hP' hE hE'' in
/-- The perturbation maps smooth joined fields to smooth joined sources. -/
theorem coefficientPart_mem_sourceSpace {τ : ℝ} (hτ : |τ| ≤ 1 / 100) (j₀ : ℕ) (z : q.fieldSpace) :
    q.coefficientPart P₁ E τ j₀ z ∈ q.sourceSpace := by
  have hε := q.eps_pos
  have hK := q.one_le_K
  have hτ' : q.ε * |τ| ≤ 2 / 5 * q.K := by nlinarith [q.eps_lt_one, abs_nonneg τ]
  have h₁ := q.smoothOperator_mem_sourceSpace hP (fun w hw => hP' w (Or.inr hw)) hE hE'' hτ' j₀ z
  have h₂ := q.smoothOperator_mem_sourceSpace (P₁ := 0) (zero_mem _) (fun _ _ => rfl)
    (E := 0) ⟨fun _ _ => zero_mem _, fun _ => zero_mem _, zero_mem _⟩
      ⟨fun _ _ => zero_mem _, fun _ => zero_mem _, zero_mem _⟩ (τ := 0)
        (by rw [abs_zero, mul_zero]; positivity) 0 z
  have h := q.sourceSpace.sub_mem h₁ h₂
  rwa [q.smoothOperator_eq_add, add_sub_cancel_left] at h

/-- The perturbation on the fields of order `j`, with values in the slots of order zero: the extension
by density. -/
@[expose] noncomputable def coefficientOperator (q : JoinedParams) (P₁ : Smooth)
    (E : JoinedSmallOperator) (τ : ℝ) (j₀ j : ℕ) (i₀ : Option UnitSphere) :
    q.Field j i₀ →L[ℝ] q.SourceSlots 0 i₀ :=
  joinedLinearExtend (V := q.fieldSpace) (q.fieldJet j i₀)
    (q.sourceJet 0 i₀ ∘ₗ q.coefficientPart P₁ E τ j₀ ∘ₗ q.fieldSpace.subtype)

include hP hP' hE hE' hE'' in
/-- Proposition 5.3, step 2 of the proof, `τ > 0`: for a fixed width `0 < |τ| ≤ 1/100` the
perturbation extends to a bounded operator from the fields of order `j ≥ 10` to the sources of the
same order. -/
theorem exists_coefficientOperator_source {τ : ℝ} (hτ : τ ≠ 0) (hτ₁ : |τ| ≤ 1 / 100) (j₀ : ℕ) {j : ℕ}
    (hj : 10 ≤ j) (i₀ : Option UnitSphere) : ∃ T : q.Field j i₀ →L[ℝ] q.Source j i₀,
      ∀ z : q.fieldSpace,
        (T (joinedHigherSourceOf (V := q.fieldSpace) (q.fieldJet j i₀) z) : q.SourceSlots j i₀) =
          q.sourceJet j i₀ (q.coefficientPart P₁ E τ j₀ z) := by
  obtain ⟨C, -, h⟩ := exists_coefficientPart_le hP hP' hE hE' hτ hτ₁ j₀ hj i₀
  let V : q.fieldSpace →ₗ[ℝ] q.sourceSpace :=
    (q.coefficientPart P₁ E τ j₀ ∘ₗ q.fieldSpace.subtype).codRestrict q.sourceSpace
      fun z => coefficientPart_mem_sourceSpace hP hP' hE hE'' hτ₁ j₀ z
  let f : q.fieldSpace →ₗ[ℝ] q.Source j i₀ :=
    joinedHigherSourceOf (V := q.sourceSpace) (q.smoothSourceJet j i₀) ∘ₗ V
  have : CompleteSpace (q.Source j i₀) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hf (z : q.fieldSpace) : ‖f z‖ ≤ C * ‖q.fieldJet j i₀ z‖ := h z
  exact ⟨joinedLinearExtend (V := q.fieldSpace) (q.fieldJet j i₀) f, fun z =>
    congrArg Subtype.val (joinedLinearExtend_jet (V := q.fieldSpace) hf z)⟩

include hP hP' hE hE' in
/-- The bound with values in the slots of order zero, for `j ≥ 13` and `|τ| ≤ 1/100`, the width zero
included. -/
private theorem exists_coefficientPart_zero_le (j₀ : ℕ) {j : ℕ} (hj : 13 ≤ j) (i₀ : Option UnitSphere)
    {τ : ℝ} (hτ : |τ| ≤ 1 / 100) : ∃ C : ℝ, ∀ z : q.fieldSpace,
      ‖q.sourceJet 0 i₀ (q.coefficientPart P₁ E τ j₀ z)‖ ≤ C * ‖q.fieldJet j i₀ z‖ := by
  have hpos {t : ℝ} (ht : t ≠ 0) (ht₁ : |t| ≤ 1 / 100) : ∃ C : ℝ, ∀ z : q.fieldSpace,
      ‖q.sourceJet 0 i₀ (q.coefficientPart P₁ E t j₀ z)‖ ≤ C * ‖q.fieldJet j i₀ z‖ := by
    obtain ⟨C, hC, h⟩ := exists_coefficientPart_le hP hP' hE hE' ht ht₁ j₀ (by omega : 10 ≤ j) i₀
    refine ⟨‖q.lowerSourceSlots (Nat.zero_le j) i₀‖ * C, fun z => ?_⟩
    rw [← q.lowerSourceSlots_jet (Nat.zero_le j) i₀, mul_assoc]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (h z) (norm_nonneg _))
  by_cases hτ₀ : τ = 0
  · obtain ⟨C₁, h₁⟩ := hpos (t := 1 / 100) (by norm_num) (by norm_num [abs_of_pos])
    obtain ⟨C₂, -, h₂⟩ := exists_coefficientPart_sub_le hP hP' hE hE' j₀ hj i₀
    refine ⟨C₁ + C₂ * |1 / 100|, fun z => ?_⟩
    have h := h₂ (1 / 100) (by norm_num [abs_of_pos]) z
    rw [map_sub] at h
    rw [hτ₀, add_mul]
    have h₃ := norm_sub_norm_le (q.sourceJet 0 i₀ (q.coefficientPart P₁ E 0 j₀ z))
      (q.sourceJet 0 i₀ (q.coefficientPart P₁ E (1 / 100) j₀ z))
    rw [norm_sub_rev] at h₃
    linarith [h₁ z]
  · exact hpos hτ₀ hτ

include hP hP' hE hE' in
/-- The value of the extension on smooth joined fields, for `j ≥ 13` and `|τ| ≤ 1/100`. -/
theorem coefficientOperator_fieldJet (j₀ : ℕ) {j : ℕ} (hj : 13 ≤ j) (i₀ : Option UnitSphere) {τ : ℝ}
    (hτ : |τ| ≤ 1 / 100) (z : q.fieldSpace) : q.coefficientOperator P₁ E τ j₀ j i₀
      (joinedHigherSourceOf (V := q.fieldSpace) (q.fieldJet j i₀) z) =
        q.sourceJet 0 i₀ (q.coefficientPart P₁ E τ j₀ z) := by
  obtain ⟨C, h⟩ := exists_coefficientPart_zero_le hP hP' hE hE' j₀ hj i₀ hτ
  exact joinedLinearExtend_jet (V := q.fieldSpace) h z

include hP hP' hE hE' in
/-- Proposition 5.3, step 3 of the proof, `τ → 0`: the perturbation of width `τ` converges to the
one of width zero, in operator norm from the fields of order `j ≥ 13` to the slots of order zero of
the sources. -/
theorem tendsto_coefficientOperator (j₀ : ℕ) {j : ℕ} (hj : 13 ≤ j) (i₀ : Option UnitSphere) :
    Tendsto (fun τ : ℝ => q.coefficientOperator P₁ E τ j₀ j i₀) (𝓝 0)
      (𝓝 (q.coefficientOperator P₁ E 0 j₀ j i₀)) := by
  obtain ⟨C, hC, h⟩ := exists_coefficientPart_sub_le hP hP' hE hE' j₀ hj i₀
  have hz : |(0 : ℝ)| ≤ 1 / 100 := by norm_num
  have hlim : Tendsto (fun τ : ℝ => C * |τ|) (𝓝 0) (𝓝 0) := by
    have h : Tendsto (fun τ : ℝ => C * |τ|) (𝓝 0) (𝓝 (C * |(0 : ℝ)|)) :=
      (continuous_const.mul continuous_abs).tendsto 0
    rwa [abs_zero, mul_zero] at h
  let A : ℝ → q.Field j i₀ →L[ℝ] q.SourceSlots 0 i₀ := fun τ => q.coefficientOperator P₁ E τ j₀ j i₀
  have hn : ∀ᶠ τ : ℝ in 𝓝 0, |τ| < 1 / 100 :=
    continuous_abs.continuousAt.eventually_lt continuousAt_const (by norm_num)
  have key : ∀ᶠ τ : ℝ in 𝓝 0, ‖A τ - A 0‖ ≤ C * |τ| := by
    filter_upwards [hn] with τ hτ
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    refine (denseRange_joinedHigherSourceOf (V := q.fieldSpace) (q.fieldJet j i₀)).induction_on
      (p := fun u => ‖(q.coefficientOperator P₁ E τ j₀ j i₀ - q.coefficientOperator P₁ E 0 j₀ j i₀) u‖ ≤
        C * |τ| * ‖u‖) u ?_ fun z => ?_
    · exact isClosed_le (ContinuousLinearMap.continuous _).norm (continuous_const.mul continuous_norm)
    · rw [_root_.sub_apply, coefficientOperator_fieldJet hP hP' hE hE' j₀ hj i₀ hτ.le,
        coefficientOperator_fieldJet hP hP' hE hE' j₀ hj i₀ hz, ← map_sub]
      exact h τ hτ.le z
  exact (tendsto_iff_norm_sub_tendsto_zero (f := A) (b := A 0)).2
    (squeeze_zero' (Eventually.of_forall fun τ => norm_nonneg (A τ - A 0)) key hlim)

include hP hP' hE hE' in
/-- The operator without averages is the unperturbed operator plus the perturbation of width zero, on
the fields of order `j ≥ 13` with values in the slots of order zero of the sources. -/
theorem lowerSourceSlots_operator {j : ℕ} (hj : 13 ≤ j) (i₀ : Option UnitSphere) (u : q.Field j i₀) :
    q.lowerSourceSlots (Nat.zero_le (j - 1)) i₀ (q.operator P₁ E j i₀ u) =
      q.lowerSourceSlots (Nat.zero_le (j - 1)) i₀ (q.operator 0 0 j i₀ u) +
        q.coefficientOperator P₁ E 0 0 j i₀ u := by
  have hj₁ : 1 ≤ j := by omega
  let L := q.lowerSourceSlots (Nat.zero_le (j - 1)) i₀
  have h : L ∘L q.operator P₁ E j i₀ = L ∘L q.operator 0 0 j i₀ + q.coefficientOperator P₁ E 0 0 j i₀ := by
    refine ContinuousLinearMap.coeFn_injective ((denseRange_joinedHigherSourceOf (V := q.fieldSpace)
      (q.fieldJet j i₀)).equalizer (ContinuousLinearMap.continuous _)
        (ContinuousLinearMap.continuous _) (funext fun z => ?_))
    change L (q.operator P₁ E j i₀ _) = L (q.operator 0 0 j i₀ _) + q.coefficientOperator P₁ E 0 0 j i₀ _
    rw [q.operator_fieldJet P₁ E hj₁ i₀ z, q.operator_fieldJet 0 0 hj₁ i₀ z,
      coefficientOperator_fieldJet hP hP' hE hE' 0 hj i₀ (by norm_num), q.lowerSourceSlots_jet,
        q.lowerSourceSlots_jet, ← map_add, ← q.smoothOperator_eq_add]
  exact congrArg (fun T : q.Field j i₀ →L[ℝ] q.SourceSlots 0 i₀ => T u) h

end JoinedParams

end NLW
