module

public import NLW.Radial.JoinedLinearOrderTangent
import NLW.Acoustic.SeedTrialOpSphere
import all NLW.Radial.JoinedHighOrderCloseModel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Interpolation between derivatives along the fields of the outer representation

Section 6.1: the source of the seed problem is small with fixed derivatives. The fields `∂_x`, the
torus derivatives and the rotations divided by the radius have flows which preserve the unit sphere.
Along a flow the first derivative of a function is bounded by the values of the function and of its
second derivative. So a function whose values are small and whose derivatives through order `m + 1`
are bounded has small derivatives through order `m`.
-/

public section

open Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Letters" => Fin 2 ⊕ Fin 3

section Line

/-- The first derivative of a function on the line from the bounds of the function and of its second
derivative. -/
private theorem abs_deriv_le {u u' u'' : ℝ → ℝ} {a b h : ℝ} (hu : ∀ t, HasDerivAt u (u' t) t)
    (hu' : ∀ t, HasDerivAt u' (u'' t) t) (ha : ∀ t, |u t| ≤ a) (hb : ∀ t, |u'' t| ≤ b) (hh : 0 < h) :
    |u' 0| ≤ 2 * a / h + b * h := by
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope u u' hh
    (fun t _ => (hu t).continuousAt.continuousWithinAt) fun t _ => hu t
  have h₁ : |u' c| ≤ 2 * a / h := by
    rw [hc', sub_zero, abs_div, abs_of_pos hh]
    refine div_le_div_of_nonneg_right ?_ hh.le
    refine (abs_sub _ _).trans ?_
    linarith only [ha h, ha 0]
  have h₂ : ‖u' 0 - u' c‖ ≤ b * ‖(0 : ℝ) - c‖ :=
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hu' t).hasDerivWithinAt) (fun t _ => hb t) (mem_univ c) (mem_univ 0)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, zero_sub, abs_neg, abs_of_pos hc.1] at h₂
  have h₃ : b * c ≤ b * h := mul_le_mul_of_nonneg_left hc.2.le ((abs_nonneg _).trans (hb 0))
  have h₄ := abs_sub_abs_le_abs_sub (u' 0) (u' c)
  linarith only [h₁, h₂, h₃, h₄]

end Line

section Flow

private theorem hasDerivAt_along {v : Outer} {L : Outer →L[ℝ] Outer} {γ : ℝ → Outer}
    (hγ : ∀ t, HasDerivAt γ (v + L (γ t)) t) (F : Smooth) (t : ℝ) :
    HasDerivAt (fun t => (F : Outer → ℝ) (γ t))
      ((joinedAffineDerivation v L F : Outer → ℝ) (γ t)) t :=
  ((joinedSmoothAlgebra_contDiff F).differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)

private theorem hasDerivAt_exp (A : Space →L[ℝ] Space) (y : Space) (t : ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A) y) (A (NormedSpace.exp (t • A) y)) t :=
  (ContinuousLinearMap.apply ℝ Space y).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t)

private theorem exp_zero_apply (A : Space →L[ℝ] Space) (y : Space) :
    NormedSpace.exp ((0 : ℝ) • A) y = y := by
  have h : (0 : ℝ) • A = 0 := zero_smul ℝ A
  rw [h, NormedSpace.exp_zero]
  rfl

private theorem norm_exp_eq {A : Space →L[ℝ] Space} (hA : ∀ y, inner ℝ y (A y) = 0) (y : Space)
    (t : ℝ) : ‖NormedSpace.exp (t • A) y‖ = ‖y‖ := by
  have hf (t : ℝ) : HasDerivAt (fun t : ℝ => ‖NormedSpace.exp (t • A) y‖ ^ 2) 0 t := by
    refine (hasDerivAt_exp A y t).norm_sq.congr_deriv ?_
    rw [hA, mul_zero]
  have h := is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) t 0
  rw [exp_zero_apply] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The flow of a field of the outer representation through a point. It keeps the norm of the space
variable. -/
private theorem exists_flow (S : ℝ) (j : Option Letters) (z : Outer) : ∃ γ : ℝ → Outer, γ 0 = z ∧
    (∀ t, ‖(γ t).2.2‖ = ‖z.2.2‖) ∧ ∀ (F : Smooth) (t : ℝ), HasDerivAt
      (fun t => (F : Outer → ℝ) (γ t)) ((joinedLinearOrderLetter S j F : Outer → ℝ) (γ t)) t := by
  have line (v : Outer) (hv : v.2.2 = 0) : ∃ γ : ℝ → Outer, γ 0 = z ∧
      (∀ t, ‖(γ t).2.2‖ = ‖z.2.2‖) ∧ ∀ (F : Smooth) (t : ℝ), HasDerivAt
        (fun t => (F : Outer → ℝ) (γ t)) ((joinedAffineDerivation v 0 F : Outer → ℝ) (γ t)) t := by
    refine ⟨fun t => z + t • v, ?_, fun t => ?_, fun F t => ?_⟩
    · change z + (0 : ℝ) • v = z
      rw [zero_smul, add_zero]
    · change ‖z.2.2 + t • v.2.2‖ = _
      rw [hv, smul_zero, add_zero]
    · refine hasDerivAt_along (fun t => ?_) F t
      have h := ((hasDerivAt_id' t).smul_const v).const_add z
      rw [one_smul] at h
      refine h.congr_deriv ?_
      rw [zero_apply, add_zero]
  match j with
  | none => exact line (1, 0, 0) rfl
  | some (Sum.inl i) => exact line (0, (if i = 0 then (1, 0) else (0, 1)), 0) rfl
  | some (Sum.inr i) =>
    have hA (y : Space) : inner ℝ y ((S⁻¹ • joinedRotation i) y) = 0 := by
      change inner ℝ y (S⁻¹ • joinedRotation i y) = 0
      rw [inner_smul_right, seedTrialOp_inner_rotation, mul_zero]
    refine ⟨fun t => (z.1, z.2.1, NormedSpace.exp (t • (S⁻¹ • joinedRotation i)) z.2.2), ?_,
      fun t => norm_exp_eq hA _ t, fun F t => ?_⟩
    · exact Prod.ext rfl (Prod.ext rfl (exp_zero_apply _ z.2.2))
    · refine hasDerivAt_along (v := 0) (L := joinedOuterRotation S i) (fun t => ?_) F t
      have h : HasDerivAt (fun t : ℝ => ((z.1, z.2.1,
          NormedSpace.exp (t • (S⁻¹ • joinedRotation i)) z.2.2) : Outer))
          (0, 0, (S⁻¹ • joinedRotation i) (NormedSpace.exp (t • (S⁻¹ • joinedRotation i)) z.2.2)) t :=
        (hasDerivAt_const t z.1).prodMk ((hasDerivAt_const t z.2.1).prodMk
          (hasDerivAt_exp (S⁻¹ • joinedRotation i) z.2.2 t))
      refine h.congr_deriv ?_
      rw [zero_add, joinedOuterRotation_apply]
      rfl

end Flow

/-- Interpolation for the derivatives along the fields of the outer representation. If the values of a
smooth function on the unit sphere are at most `b δ ^ (2 ^ m)` and its derivatives through order
`m + 1` are at most `b`, with `0 < δ ≤ 1`, then its derivatives through order `m` are at most a
constant times `b δ`. The constant depends on `m` only. The bounds are assumed at all points
`(x, Θ, y)` with `|y| = 1`. -/
theorem exists_seedSource_interpolation (m : ℕ) : ∃ C ≥ (0 : ℝ), ∀ (S : ℝ) (F : Smooth) {b δ : ℝ},
    0 < δ → δ ≤ 1 → (∀ z : Outer, ‖z.2.2‖ = 1 → |(F : Outer → ℝ) z| ≤ b * δ ^ 2 ^ m) →
    (∀ z : Outer, ‖z.2.2‖ = 1 →
      smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) (m + 1) F ≤ b) →
    ∀ z : Outer, ‖z.2.2‖ = 1 →
      smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) m F ≤ C * (b * δ) := by
  induction m with
  | zero =>
    refine ⟨1, zero_le_one, fun S F b δ _ _ h _ z hz => ?_⟩
    have h₁ := h z hz
    rw [pow_zero, pow_one] at h₁
    rw [one_mul]
    exact h₁
  | succ m ih =>
    obtain ⟨C, hC, ih⟩ := ih
    refine ⟨1 + Fintype.card (Option Letters) * (3 * C), by positivity,
      fun S F b δ hδ hδ₁ h h' z hz => ?_⟩
    have hb : 0 ≤ b := (smallJet_nonneg _ _ _ _).trans (h' z hz)
    have hδm : 0 < δ ^ 2 ^ m := pow_pos hδ _
    have hle : δ ^ 2 ^ (m + 1) ≤ δ := pow_le_of_le_one hδ.le hδ₁ (by positivity)
    -- the first derivatives
    have key (j : Option Letters) (z : Outer) (hz : ‖z.2.2‖ = 1) :
        |(joinedLinearOrderLetter S j F : Outer → ℝ) z| ≤ 3 * b * δ ^ 2 ^ m := by
      obtain ⟨γ, h₀, hγ, hd⟩ := exists_flow S j z
      have h₁ := abs_deriv_le (hd F) (hd (joinedLinearOrderLetter S j F))
        (fun t => h (γ t) ((hγ t).trans hz)) (b := b) (fun t => ?_) hδm
      · rw [h₀] at h₁
        refine h₁.trans (le_of_eq ?_)
        rw [pow_succ 2 m, pow_mul, sq]
        field_simp
        ring
      · refine le_trans ?_ (h' (γ t) ((hγ t).trans hz))
        have h₂ := le_smallJet (joinedLinearPoint (γ t)) (joinedLinearOrderLetter S) m
          (joinedLinearOrderLetter S j (joinedLinearOrderLetter S j F))
        exact h₂.trans ((smallJet_field_le _ _ m j _).trans (smallJet_field_le _ _ (m + 1) j F))
    rw [smallJet, add_mul, one_mul]
    refine add_le_add ((h z hz).trans (mul_le_mul_of_nonneg_left hle hb)) ?_
    have h₁ (j : Option Letters) : smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) m
        (joinedLinearOrderLetter S j F) ≤ 3 * C * (b * δ) := by
      refine (ih S (joinedLinearOrderLetter S j F) (b := 3 * b) hδ hδ₁ (key j) (fun w hw => ?_)
        z hz).trans (le_of_eq (by ring))
      refine (smallJet_field_le _ _ (m + 1) j F).trans ((h' w hw).trans ?_)
      linarith only [hb]
    refine (sum_le_sum fun j _ => h₁ j).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
    ring

end NLW
