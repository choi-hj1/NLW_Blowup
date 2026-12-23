module

public import NLW.Radial.JoinedLinearOrderAverage
public import NLW.Radial.JoinedLinearOrderRestrict
public import NLW.Radial.JoinedLinearDefsOperator

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The large coefficient between two full averages

Section 5.4 (averages), and step 3 of the proof of Proposition 5.8. Let `Π_τ` be a tangential
average followed by the radial average of width `τ`, `|τ| ≤ 1`. For a coefficient `c` supported in
`x₁ ≤ x ≤ x₂` and at most `B` there, the operator `Π_τ c Π_τ` on the periodic functions is bounded
in the weighted norms by `B` times `(κ C_T)²`, where `C_T` is the bound of the tangential average
and `κ` is `smallKernelConstant`, uses the field only on `[x₁ - 1, x₂ + 1]`, and takes values
supported there.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer

variable {S : ℝ} {ρ : Cell → ℝ} {hρ : Continuous ρ} {T : Smooth →ₗ[ℝ] Smooth} {C_T τ x₁ x₂ : ℝ}

private theorem mul_apply (f g : Smooth) (z : Outer) :
    ((f * g : Smooth) : Outer → ℝ) z = (f : Outer → ℝ) z * (g : Outer → ℝ) z := rfl

theorem joinedLinearOrder_support_mul {C : Set ℝ} {f : Smooth} (hf : JoinedRadialSupport C f) (g : Smooth) :
    JoinedRadialSupport C (f * g) := fun z hz => by rw [mul_apply, hf z hz, zero_mul]

/-- The values of the average on an interval depend only on the field on the interval enlarged
by one. -/
theorem smallOuterAverage_congr (h : SmallTangentialAverage S hρ T C_T) (hτ : |τ| ≤ 1) {u u' : Smooth}
    (hu : ∀ z : Outer, z.1 ∈ Icc (x₁ - 1) (x₂ + 1) → (u : Outer → ℝ) z = (u' : Outer → ℝ) z) {z : Outer}
    (hz : z.1 ∈ Icc x₁ x₂) :
    (smallOuterAverage T τ u : Outer → ℝ) z = (smallOuterAverage T τ u' : Outer → ℝ) z := by
  have hs : JoinedRadialSupport (Icc (x₁ - 1) (x₂ + 1))ᶜ (u - u') := fun y hy =>
    sub_eq_zero.2 (hu y (not_not.1 hy))
  have hT := h.support _ _ hs
  refine joinedSmoothAverage_congr fun t ht => ?_
  have h₁ := hT (z + t • joinedRadialUnit) (by
    rw [joinedRadialUnit_shift]
    obtain ⟨h₂, h₃⟩ := abs_le.1 (ht.trans hτ)
    exact fun h => h ⟨by linarith only [hz.1, h₂], by linarith only [hz.2, h₃]⟩)
  rw [map_sub] at h₁
  exact sub_eq_zero.1 h₁

/-- The average enlarges the radial support by at most one. -/
theorem smallOuterAverage_support (h : SmallTangentialAverage S hρ T C_T) (hτ : |τ| ≤ 1) {f : Smooth}
    (hf : JoinedRadialSupport (Icc x₁ x₂) f) :
    JoinedRadialSupport (Icc (x₁ - 1) (x₂ + 1)) (smallOuterAverage T τ f) := by
  intro z hz
  have hT := h.support _ _ hf
  have h₁ : (joinedSmoothAverage joinedRadialUnit τ (T f) : Outer → ℝ) z =
      (joinedSmoothAverage joinedRadialUnit τ 0 : Outer → ℝ) z := by
    refine joinedSmoothAverage_congr fun t ht => ?_
    refine (hT _ fun h => hz ?_).trans rfl
    rw [joinedRadialUnit_shift] at h
    obtain ⟨h₁, h₂⟩ := abs_le.1 (ht.trans hτ)
    exact ⟨by linarith only [h.1, h₂], by linarith only [h.2, h₁]⟩
  refine h₁.trans ?_
  rw [map_zero]
  rfl

/-- The average on an interval is bounded by `smallKernelConstant * C_T` times the field on the
interval enlarged by one. -/
theorem smallOuterAverage_le (h : SmallTangentialAverage S hρ T C_T) (hτ : |τ| ≤ 1)
    {u : Smooth} (hu : u ∈ smallPeriodic) : smallSeminorm S x₁ x₂ hρ (smallOuterAverage T τ u) ≤
      smallKernelConstant * C_T * smallSeminorm S (x₁ - 1) (x₂ + 1) hρ u := by
  have h₁ := smallSeminorm_le_of_translates (S := S) hρ (F := smallOuterAverage T τ u) (u := T u)
    (a := x₁) (b := x₂) (a' := x₁ - 1) (b' := x₂ + 1) zero_le_one hτ
    (fun z hz hz' => absurd hz hz') (enorm_radialAverage_le τ (T u))
  rw [one_mul] at h₁
  rw [mul_assoc]
  exact h₁.trans (mul_le_mul_of_nonneg_left (h.norm_le _ _ u hu) smallKernelConstant_nonneg)

/-- The average of a field supported in `[x₁, x₂]`, on any interval. -/
theorem smallOuterAverage_le_of_support (h : SmallTangentialAverage S hρ T C_T) (hτ : |τ| ≤ 1)
    {u : Smooth} (hu : u ∈ smallPeriodic) (hs : JoinedRadialSupport (Icc x₁ x₂) u) (a b : ℝ) :
    smallSeminorm S a b hρ (smallOuterAverage T τ u) ≤
      smallKernelConstant * C_T * smallSeminorm S x₁ x₂ hρ u := by
  have h₁ := smallSeminorm_le_of_translates (S := S) hρ (F := smallOuterAverage T τ u) (u := T u)
    (a := a) (b := b) (a' := x₁) (b' := x₂) zero_le_one hτ
    (fun z _ hz' => h.support _ _ hs z hz') (enorm_radialAverage_le τ (T u))
  rw [one_mul] at h₁
  rw [mul_assoc]
  exact h₁.trans (mul_le_mul_of_nonneg_left (h.norm_le _ _ u hu) smallKernelConstant_nonneg)

/-- The operator `Π_τ c Π_τ` in the weighted norms. -/
theorem smallOuterAverage_mul_average_le (h : SmallTangentialAverage S hρ T C_T) (hC : 0 ≤ C_T)
    (hτ : |τ| ≤ 1) {c v : Smooth} (hc : c ∈ smallPeriodic) (hv : v ∈ smallPeriodic)
    (hs : JoinedRadialSupport (Icc x₁ x₂) c) {B : ℝ} (hB : 0 ≤ B)
    (hcB : ∀ᵐ z ∂((volume : Measure ℝ).prod (smallCellMeasure S)).restrict (Icc x₁ x₂ ×ˢ univ),
      |(c : Outer → ℝ) z| ≤ B) (a b : ℝ) :
    smallSeminorm S a b hρ (smallOuterAverage T τ (c * smallOuterAverage T τ v)) ≤
      (smallKernelConstant * C_T) ^ 2 * B * smallSeminorm S (x₁ - 1) (x₂ + 1) hρ v := by
  have hq : 0 ≤ smallKernelConstant * C_T := mul_nonneg smallKernelConstant_nonneg hC
  have hQ : smallOuterAverage T τ v ∈ smallPeriodic := average_mem_smallPeriodic _ τ (h.periodic v hv)
  have h₁ := smallOuterAverage_le_of_support h hτ (mul_mem hc hQ)
    (joinedLinearOrder_support_mul hs _) a b
  have h₂ : smallSeminorm S x₁ x₂ hρ (c * smallOuterAverage T τ v) ≤
      B * smallSeminorm S x₁ x₂ hρ (smallOuterAverage T τ v) :=
    joinedWeightedSeminorm_mul_le _ _ _ ((withDensity_absolutelyContinuous _ _).ae_le hcB)
  have h₃ := smallOuterAverage_le (x₁ := x₁) (x₂ := x₂) h hτ hv
  calc
    _ ≤ smallKernelConstant * C_T * (B * (smallKernelConstant * C_T *
        smallSeminorm S (x₁ - 1) (x₂ + 1) hρ v)) :=
      h₁.trans (mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_left h₃ hB)) hq)
    _ = _ := by ring

namespace JoinedParams

variable (q : JoinedParams)

/-- The weighted norm of the outer interval for the center `i`. -/
@[expose] noncomputable def orderOuter (i : Option UnitSphere) : Seminorm ℝ Smooth :=
  joinedWeightedSeminorm (q.outerMeasure_memLp i)

theorem orderOuter_eq (i : Option UnitSphere) :
    q.orderOuter i = smallSeminorm q.S q.left q.right (q.continuous_outerWeight i) := rfl

/-- The calculus of the outer equation preserves the periodic functions. -/
theorem calculus_stable (hq : JoinedLinearOrderRange q) {P₁ : Smooth} (hP₁ : P₁ ∈ smallPeriodic)
    (τ : ℝ) : (q.calculus P₁ τ).Stable smallPeriodic where
  dx _ h := radial_mem_smallPeriodic h
  Y j _ h := letter_mem_smallPeriodic q.S j h
  av u h := average_mem_smallPeriodic _ τ ((hq.tangentialAverage none τ).periodic u h)
  P := radialFunction_mem_smallPeriodic q.contDiff_outerP
  b := radialFunction_mem_smallPeriodic q.contDiff_outerB
  q := radialFunction_mem_smallPeriodic q.contDiff_outerQ
  P₁ := hP₁
  θ := radialFunction_mem_smallPeriodic (contDiff_joinedOuterTheta q.ε)

theorem calculus_av (P₁ : Smooth) (τ : ℝ) : (q.calculus P₁ τ).av =
    smallOuterAverage (joinedLinearTangentialAverage q.S τ) τ := rfl

end JoinedParams

end NLW
