module

public import NLW.Radial.JoinedLinearDefsSolve
public import NLW.Radial.JoinedLinearMainRegular
import NLW.Radial.JoinedLinearDefsInjective
import NLW.Radial.JoinedLinearDefsLanding
import NLW.Radial.JoinedLinearDefsPerturb
import NLW.Radial.JoinedLinearMainLimit
import Mathlib.Tactic.Linarith

/-! # The solver of the joined operator at fixed parameters

Proposition 5.3 at fixed parameters, steps 2 and 3 of the proof. The a priori estimate on smooth
joined fields, uniform for the coefficients `s P₁`, `s E` and small widths, gives a bounded solver
of the operator without averages, with the same loss. The equation is asserted at the orders `32` to
`m`; on the sources of order zero the solver is the bounded extension by density. For a positive
width the perturbation loses no derivatives, and the equation is solved by the method of continuity.
For widths tending to zero the operators converge in norm with a loss of derivatives, and a weak
limit of the solutions is taken along a finer filter; convergence of the regularized family is not
asserted.

The operator is the partitioned operator `q.operator`. For `κ ≥ K` it is given by the first formula
in (5.8) if the two formulas of `E` agree on the overlap (`JoinedSmallOperator.LineTransition q`;
theorem `lineOperator_ball` in `NLW.Acoustic.JoinedLinearLineOperator`). -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

variable {q : JoinedParams} {i₀ : Option UnitSphere}

/-- The estimate of order zero on smooth joined fields extends to the fields of order `j`. -/
theorem fieldNorm_lowerField_le_of_estimate {j : ℕ} {M : Ball × Smooth →ₗ[ℝ] Ball × Smooth}
    (hM : q.IsJetBounded M j i₀) {C : ℝ} (h : ∀ (i : Option UnitSphere) (z : q.fieldSpace),
      q.fieldNorm i (q.fieldJet 0 i₀ z) ≤ C * q.sourceNorm i (q.sourceJet 0 i₀ (M z)))
    (i : Option UnitSphere) (u : q.Field j i₀) :
    q.fieldNorm i (q.lowerField (Nat.zero_le j) i₀ u : q.FieldSlots 0 i₀) ≤
      C * q.sourceNorm i (q.closedOperator M j i₀ u) := by
  refine (q.denseRange_baseField j i₀).induction_on
    (p := fun u => q.fieldNorm i (q.lowerField (Nat.zero_le j) i₀ u : q.FieldSlots 0 i₀) ≤
      C * q.sourceNorm i (q.closedOperator M j i₀ u)) u (isClosed_le ?_ ?_) fun z => ?_
  · exact (q.continuous_slotNorm i).comp (continuous_subtypeVal.comp
      (q.lowerField (Nat.zero_le j) i₀).continuous)
  · exact continuous_const.mul ((q.continuous_slotNorm i).comp (q.closedOperator M j i₀).continuous)
  · rw [closedOperator_baseField hM]
    change q.fieldNorm i (q.lowerFieldSlots (Nat.zero_le j) i₀ (q.fieldJet j i₀ z)) ≤ _
    rw [q.lowerFieldSlots_jet]
    exact h i z

section Order

variable {P₁ : Smooth} {E : JoinedSmallOperator} {m c : ℕ} {τ₀ : ℝ}

theorem SmoothEstimate.baseInjective (h : q.SmoothEstimate P₁ E m c τ₀) (hτ₀ : 0 < τ₀) :
    q.BaseInjective := by
  refine BaseEstimate.injective (i₀ := none) (C := q.ε⁻¹ ^ c) fun i z => ?_
  have h₁ := h 0 ⟨le_rfl, hτ₀.le⟩ 0 ⟨le_rfl, zero_le_one⟩ none i 0 (Or.inl rfl) (Nat.zero_le m) z
  rwa [smoothOperator_eq_base_add_smul, zero_smul, add_zero] at h₁

theorem SmoothEstimate.zero (h : q.SmoothEstimate P₁ E m c τ₀) (hτ₀ : 0 < τ₀)
    (i₀ i : Option UnitSphere) (z : q.fieldSpace) : q.fieldNorm i (q.fieldJet 0 i₀ z) ≤
      q.ε⁻¹ ^ c * q.sourceNorm i (q.sourceJet 0 i₀ (q.smoothOperator P₁ E 0 0 z)) := by
  have h₁ := h 0 ⟨le_rfl, hτ₀.le⟩ 1 ⟨zero_le_one, le_rfl⟩ i₀ i 0 (Or.inl rfl) (Nat.zero_le m) z
  rwa [smoothOperator_eq_base_add_smul, one_smul, ← LinearMap.add_apply,
    baseOperator_add_coefficientPart] at h₁

private theorem isJetBounded_of_le {j : ℕ} (hj : 1 ≤ j) {τ C : ℝ} (hC : ∀ z : q.fieldSpace,
      ‖q.sourceJet 0 i₀ (q.smoothOperator P₁ E τ 0 z - q.smoothOperator P₁ E 0 0 z)‖ ≤
        C * ‖q.fieldJet j i₀ z‖) : q.IsJetBounded (q.smoothOperator P₁ E τ 0) j i₀ := by
  have h₁ : q.IsJetBounded (q.smoothOperator P₁ E τ 0 - q.smoothOperator P₁ E 0 0) j i₀ := ⟨C, hC⟩
  have h₂ := (q.isJetBounded_smoothOperator P₁ E hj i₀).add h₁
  rwa [add_sub_cancel] at h₂

private theorem tendsto_of_norm_sub_le {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {A : ℝ → X →L[ℝ] Z} {A₀ : X →L[ℝ] Z} {C : ℝ}
    (h : ∀ᶠ τ : ℝ in 𝓝[>] 0, ‖A τ - A₀‖ ≤ C * τ) : Tendsto A (𝓝[>] 0) (𝓝 A₀) := by
  have hlim : Tendsto (fun τ : ℝ => C * τ) (𝓝 0) (𝓝 (C * 0)) :=
    (continuous_const.mul continuous_id).tendsto 0
  rw [mul_zero] at hlim
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun τ =>
    norm_nonneg _) h (hlim.mono_left nhdsWithin_le_nhds))

/-- The regularized operators converge in norm as the width tends to zero. -/
private theorem tendsto_closedOperator {j : ℕ} (hj : 1 ≤ j) {τ₁ C : ℝ} (hτ₁ : 0 < τ₁)
    (hC : ∀ τ ∈ Ioc 0 τ₁, ∀ z : q.fieldSpace,
      ‖q.sourceJet 0 i₀ (q.smoothOperator P₁ E τ 0 z - q.smoothOperator P₁ E 0 0 z)‖ ≤
        C * τ * ‖q.fieldJet j i₀ z‖) :
    Tendsto (fun τ : ℝ => q.closedOperator (q.smoothOperator P₁ E τ 0) j i₀) (𝓝[>] 0)
      (𝓝 (q.closedOperator (q.smoothOperator P₁ E 0 0) j i₀)) := by
  have hle : ∀ᶠ τ : ℝ in 𝓝[>] 0, ‖q.closedOperator (q.smoothOperator P₁ E τ 0) j i₀ -
      q.closedOperator (q.smoothOperator P₁ E 0 0) j i₀‖ ≤ |C| * τ := by
    filter_upwards [Ioc_mem_nhdsGT hτ₁] with τ hτ
    rw [← closedOperator_sub (isJetBounded_of_le hj (hC τ hτ))
      (q.isJetBounded_smoothOperator P₁ E hj i₀)]
    refine norm_closedOperator_le (mul_nonneg (abs_nonneg C) hτ.1.le) fun z => (hC τ hτ z).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hτ.1.le)
      (norm_nonneg _)
  exact tendsto_of_norm_sub_le hle

/-- Proposition 5.3, step 2 of the proof, `τ > 0`, on the sources of one order. -/
private theorem exists_solve_width (h : q.SmoothEstimate P₁ E m c τ₀) (hτ₀ : 0 < τ₀)
    (hP : P₁ ∈ smallPeriodic)
    (hP' : ∀ w : Outer, 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0)
    (hE : E.OuterForall (· ∈ smallPeriodic)) (hE' : E.BallForall (· ∈ joinedLinearBallPeriodic))
    {j : ℕ} (hj : 32 ≤ j) (hjm : j ≤ m) {τ D : ℝ} (hτ : τ ∈ Icc 0 τ₀)
    (hτ' : q.ε * |τ| ≤ 2 / 5 * q.K) (hD : ∀ z : q.fieldSpace,
      ‖q.sourceJet j i₀ (q.coefficientPart P₁ E τ 0 z)‖ ≤ D * ‖q.fieldJet j i₀ z‖)
    (hjet : q.IsJetBounded (q.smoothOperator P₁ E τ 0) j i₀) :
    ∃ S : q.Source j i₀ →L[ℝ] q.Field j i₀,
      (∀ (i : Option UnitSphere) (g : q.Source j i₀), q.fieldNorm i (S g : q.FieldSlots j i₀) ≤
        q.ε⁻¹ ^ c * q.sourceNorm i (g : q.SourceSlots j i₀)) ∧
      ∀ g : q.Source j i₀, q.closedOperator (q.smoothOperator P₁ E τ 0) j i₀ (S g) =
        q.lowerSourceSlots (Nat.zero_le j) i₀ g := by
  have h₁ := exists_solve_perturbed (i₀ := i₀) (j := j) (h.baseInjective hτ₀)
    (V := q.coefficientPart P₁ E τ 0) (C := q.ε⁻¹ ^ c) (D := D) (fun z hz => by
      have h₂ := sub_mem (q.smoothOperator_mem_sourceSpace hP hP' hE hE' hτ' 0 ⟨z, hz⟩)
        (q.baseOperator_mem_sourceSpace hz)
      rw [← baseOperator_add_coefficientPart, LinearMap.add_apply, add_sub_cancel_left] at h₂
      exact h₂) (pow_nonneg (inv_nonneg.2 q.eps_pos.le) c) hD
    (fun s hs i z => by
      rw [← smoothOperator_eq_base_add_smul]
      exact h τ hτ s hs i₀ i j (Or.inr hj) hjm z) (by
    rw [baseOperator_add_coefficientPart]
    exact hjet)
  rwa [baseOperator_add_coefficientPart] at h₁

/-- Proposition 5.3, step 3 of the proof, on the sources of one order `32 ≤ j ≤ m`, for the operator
without averages. -/
private theorem exists_solve_order (h : q.SmoothEstimate P₁ E m c τ₀) (hτ₀ : 0 < τ₀)
    (hP : P₁ ∈ smallPeriodic) (hP' : ∀ w : Outer, 1 + q.ε * w.1 < 1 / 2 ∨
      1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0)
    (hE : E.OuterForall (· ∈ smallPeriodic)) (hE' : E.BallForall (· ∈ joinedLinearBallPeriodic))
    (hE₀ : E.OuterForall fun e => ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0)
    {j : ℕ} (hj : 32 ≤ j) (hjm : j ≤ m) :
    ∃ S : q.Source j i₀ →L[ℝ] q.Field j i₀,
      (∀ (i : Option UnitSphere) (g : q.Source j i₀), q.fieldNorm i (S g : q.FieldSlots j i₀) ≤
        q.ε⁻¹ ^ c * q.sourceNorm i (g : q.SourceSlots j i₀)) ∧
      ∀ g : q.Source j i₀, q.closedOperator (q.smoothOperator P₁ E 0 0) j i₀ (S g) =
        q.lowerSourceSlots (Nat.zero_le j) i₀ g := by
  have habs {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) (1 / 100)) : |τ| = τ := abs_of_pos hτ.1
  obtain ⟨C, -, hC'⟩ := exists_coefficientPart_sub_le hP hP' hE hE₀ 0 (by omega : 13 ≤ j) i₀
  have hC : ∀ τ ∈ Ioc (0 : ℝ) (1 / 100), ∀ z : q.fieldSpace,
      ‖q.sourceJet 0 i₀ (q.smoothOperator P₁ E τ 0 z - q.smoothOperator P₁ E 0 0 z)‖ ≤
        C * τ * ‖q.fieldJet j i₀ z‖ := fun τ hτ z => by
    have h₁ := hC' τ ((habs hτ).trans_le hτ.2) z
    rw [habs hτ] at h₁
    rw [q.smoothOperator_eq_add P₁ E τ, q.smoothOperator_eq_add P₁ E 0, add_sub_add_left_eq_sub]
    exact h₁
  have hj₁ : 1 ≤ j := by omega
  have hsmall : ∀ᶠ τ : ℝ in 𝓝[>] 0, q.ε * |τ| < 2 / 5 * q.K := by
    have h₂ : Tendsto (fun τ : ℝ => q.ε * |τ|) (𝓝 0) (𝓝 (q.ε * |(0 : ℝ)|)) :=
      (continuous_const.mul continuous_abs).tendsto 0
    rw [abs_zero, mul_zero] at h₂
    exact (h₂.mono_left nhdsWithin_le_nhds).eventually_lt_const (by linarith [q.K_pos])
  have hex : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∃ S : q.Source j i₀ →L[ℝ] q.Field j i₀,
      (∀ (i : Option UnitSphere) (g : q.Source j i₀), q.fieldNorm i (S g : q.FieldSlots j i₀) ≤
        q.ε⁻¹ ^ c * q.sourceNorm i (g : q.SourceSlots j i₀)) ∧
      ∀ g : q.Source j i₀, q.closedOperator (q.smoothOperator P₁ E τ 0) j i₀ (S g) =
        q.lowerSourceSlots (Nat.zero_le j) i₀ g := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 100 by norm_num), Ioc_mem_nhdsGT hτ₀,
      hsmall] with τ h₁ h₂ h₃
    obtain ⟨D, -, hD⟩ := exists_coefficientPart_le hP hP' hE hE₀ h₁.1.ne'
      ((habs h₁).trans_le h₁.2) 0 (by omega : 10 ≤ j) i₀
    exact exists_solve_width h hτ₀ hP (fun w hw => hP' w (Or.inr hw)) hE hE' hj hjm
      ⟨h₂.1.le, h₂.2⟩ h₃.le hD (isJetBounded_of_le hj₁ (hC τ h₁))
  obtain ⟨S, hS⟩ := hex.choice
  exact exists_solve_limit (l := 𝓝[>] (0 : ℝ)) (S := S)
    (L := fun τ => q.closedOperator (q.smoothOperator P₁ E τ 0) j i₀)
    (pow_nonneg (inv_nonneg.2 q.eps_pos.le) c) (hS.mono fun τ h => h.1) (hS.mono fun τ h => h.2)
    (tendsto_closedOperator hj₁ (by norm_num) hC)

/-- Proposition 5.3, at fixed parameters. If the a priori estimate on smooth joined fields holds
with the loss `ε ^ (-c)`, uniformly for the coefficients `s P₁`, `s E` and for the widths in `[0,
τ₀]`, then the partitioned operator has a bounded solver with this loss. Its equation is asserted on
the sources of the orders `32 ≤ j ≤ m`; on the sources of order zero it is the bounded extension by
density. The coefficients are periodic, `P₁` is supported in `1/2 ≤ κ ≤ K/2`, and the coefficients
of `E` on the outer interval vanish for `κ < 1/4`. -/
theorem SmoothEstimate.nonempty_joinedLinear (hm : 32 ≤ m) (h : q.SmoothEstimate P₁ E m c τ₀)
    (hτ₀ : 0 < τ₀) (hP : P₁ ∈ smallPeriodic) (hP' : ∀ w : Outer, 1 + q.ε * w.1 < 1 / 2 ∨
      1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0)
    (hE : E.OuterForall (· ∈ smallPeriodic)) (hE' : E.BallForall (· ∈ joinedLinearBallPeriodic))
    (hE₀ : E.OuterForall fun e => ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0)
    (i₀ : Option UnitSphere) :
    Nonempty (JoinedLinear q P₁ E m c i₀) := by
  have hC₀ : 0 ≤ q.ε⁻¹ ^ c := pow_nonneg (inv_nonneg.2 q.eps_pos.le) c
  have hjet {j : ℕ} (hj : 1 ≤ j) := q.isJetBounded_smoothOperator P₁ E hj i₀
  have hap {j : ℕ} (hj : 1 ≤ j) :=
    fieldNorm_lowerField_le_of_estimate (hjet hj) (fun i z => h.zero hτ₀ i₀ i z)
  obtain ⟨solve, h₁, h₂, h₃⟩ := exists_compatible_solve (q := q) (i₀ := i₀) (j₀ := 32)
    (by norm_num) hm hC₀ (L := fun j => q.closedOperator (q.smoothOperator P₁ E 0 0) j i₀)
    (fun j hj _ u => closedOperator_lowerField hj (hjet (by omega)) (hjet (by norm_num)) u)
    (hap (by norm_num))
    (fun j hj hjm => exists_solve_order h hτ₀ hP hP' hE hE' hE₀ hj hjm)
  refine ⟨⟨hm, solve, h₁, fun j hj hjm g => ?_, h₃, fun j hj _ u i => ?_⟩⟩
  · -- the equation among the slots of order `j - 1`, from the one of order zero
    have hj₁ : 1 ≤ j := by omega
    let v : q.Source (j - 1) i₀ := ⟨q.operator P₁ E j i₀ (solve j g),
      q.operator_mem_source hP (fun w hw => hP' w (Or.inr hw)) hE hE' hj₁ i₀ (solve j g)⟩
    have hv : v = q.lowerSource (Nat.sub_le j 1) i₀ g := by
      refine q.lowerSource_injective (Nat.zero_le (j - 1)) i₀ ?_
      rw [lowerSource_lowerSource]
      refine Subtype.ext ?_
      have h₄ := h₂ j hj hjm g
      rwa [closedOperator_smoothOperator q P₁ E hj₁] at h₄
    exact congrArg Subtype.val hv
  · have h₄ := hap hj i u
    rwa [closedOperator_smoothOperator q P₁ E hj] at h₄

end Order

end JoinedParams

end NLW
