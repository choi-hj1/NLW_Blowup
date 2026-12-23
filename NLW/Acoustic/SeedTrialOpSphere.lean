module

public import NLW.Radial.JoinedLinearDefsSpace
import all NLW.Radial.JoinedHighOrderCloseModel
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outer fields are tangent to the sphere

Section 5.1. The fields `∂_x`, `∂_Ω` and the scaled rotations are tangent to the sphere `|y| = 1`.
Hence their values at a point of the sphere depend only on the values of the function on the sphere.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- A rotation field is tangent to the spheres. -/
theorem seedTrialOp_inner_rotation (i : Fin 3) (y : Space) : inner ℝ y (joinedRotation i y) = 0 := by
  have h : joinedRotation i y = y i • EuclideanSpace.basisFun (Fin 3) ℝ (i + 1) -
      y (i + 1) • EuclideanSpace.basisFun (Fin 3) ℝ i := by
    simp [joinedRotation]
  rw [h, inner_sub_right, inner_smul_right, inner_smul_right]
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, one_mul]
  simp only [conj_trivial]
  ring

/-- The normalized line in a tangent direction. -/
private noncomputable def circle (y a : Space) (t : ℝ) : Space :=
  (√(1 + t ^ 2 * ‖a‖ ^ 2))⁻¹ • (y + t • a)

private theorem norm_circle {y a : Space} (hy : ‖y‖ = 1) (h : inner ℝ y a = 0) (t : ℝ) :
    ‖circle y a t‖ = 1 := by
  have h₁ : ‖y + t • a‖ ^ 2 = 1 + t ^ 2 * ‖a‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, h, hy, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have h₂ : 0 < 1 + t ^ 2 * ‖a‖ ^ 2 := by positivity
  have h₃ : ‖y + t • a‖ = √(1 + t ^ 2 * ‖a‖ ^ 2) := by
    rw [← h₁, Real.sqrt_sq (norm_nonneg _)]
  rw [circle, norm_smul, h₃, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_mul_cancel₀ (Real.sqrt_pos.2 h₂).ne']

private theorem hasDerivAt_circle (y a : Space) : HasDerivAt (circle y a) a 0 := by
  have h₁ : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * ‖a‖ ^ 2) 0 0 := by
    have h := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖a‖ ^ 2)).const_add 1
    refine h.congr_deriv ?_
    simp
  have h₂ : HasDerivAt (fun t : ℝ => (√(1 + t ^ 2 * ‖a‖ ^ 2))⁻¹) 0 0 := by
    have h := (h₁.sqrt (by simp)).inv (by simp)
    refine h.congr_deriv ?_
    simp
  have h₃ : HasDerivAt (fun t : ℝ => y + t • a) a 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add y
    refine h.congr_deriv ?_
    rw [one_smul]
  have h := h₂.smul h₃
  refine h.congr_deriv ?_
  simp

/-- Two functions which agree along a curve have the same derivative along it. -/
private theorem fderiv_eq_of_curve {u w : Smooth} {z V : Outer} {c : ℝ → Outer} (h₀ : c 0 = z)
    (hc : HasDerivAt c V 0) (h : ∀ᶠ t in 𝓝 (0 : ℝ), (u : Outer → ℝ) (c t) = (w : Outer → ℝ) (c t)) :
    fderiv ℝ (u : Outer → ℝ) z V = fderiv ℝ (w : Outer → ℝ) z V := by
  have hd (u : Smooth) : HasDerivAt (fun t => (u : Outer → ℝ) (c t))
      (fderiv ℝ (u : Outer → ℝ) z V) 0 := by
    have hu := ((joinedSmoothAlgebra_contDiff u).differentiable (by simp) z).hasFDerivAt
    rw [← h₀] at hu ⊢
    exact hu.comp_hasDerivAt 0 hc
  exact (hd u).unique ((hd w).congr_of_eventuallyEq h)

variable {S : ℝ} {U : Set ℝ} {u w : Smooth} {z : Outer}

/-- Functions which agree on the sphere have the same radial derivative there. -/
theorem seedTrialOp_radial_eq_of_sphere (hU : IsOpen U) (hz : z.1 ∈ U) (hy : ‖z.2.2‖ = 1)
    (h : ∀ z : Outer, z.1 ∈ U → ‖z.2.2‖ = 1 → (u : Outer → ℝ) z = (w : Outer → ℝ) z) :
    (joinedSmoothRadial u : Outer → ℝ) z = (joinedSmoothRadial w : Outer → ℝ) z := by
  change fderiv ℝ (u : Outer → ℝ) z ((1, 0) + 0) = fderiv ℝ (w : Outer → ℝ) z ((1, 0) + 0)
  rw [add_zero]
  have hc : HasDerivAt (fun t : ℝ => ((z.1 + t, z.2) : Outer)) (1, 0) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_add z.1).prodMk (hasDerivAt_const 0 z.2)
  refine fderiv_eq_of_curve (c := fun t => (z.1 + t, z.2)) (by simp) hc ?_
  have hcont : ContinuousAt (fun t : ℝ => z.1 + t) 0 := by fun_prop
  filter_upwards [hcont.eventually (hU.mem_nhds (by simpa using hz))] with t ht
  exact h _ ht hy

/-- Functions which agree on the sphere have the same torus derivatives and rotations there. -/
theorem seedTrialOp_letter_eq_of_sphere (hz : z.1 ∈ U) (hy : ‖z.2.2‖ = 1)
    (h : ∀ z : Outer, z.1 ∈ U → ‖z.2.2‖ = 1 → (u : Outer → ℝ) z = (w : Outer → ℝ) z)
    (j : Letters) :
    (joinedSmoothLetter S j u : Outer → ℝ) z = (joinedSmoothLetter S j w : Outer → ℝ) z := by
  cases j with
  | inl i =>
    change fderiv ℝ (u : Outer → ℝ) z ((0, (if i = 0 then (1, 0) else (0, 1)), 0) + 0) =
      fderiv ℝ (w : Outer → ℝ) z ((0, (if i = 0 then (1, 0) else (0, 1)), 0) + 0)
    rw [add_zero]
    generalize ((if i = 0 then (1, 0) else (0, 1)) : ℝ × ℝ) = e
    have h₁ : HasDerivAt (fun t : ℝ => z.2.1 + t • e) e 0 := by
      have h := ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add z.2.1
      refine h.congr_deriv ?_
      rw [one_smul]
    have hc : HasDerivAt (fun t : ℝ => ((z.1, z.2.1 + t • e, z.2.2) : Outer)) (0, e, 0) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) z.1)
        (HasDerivAt.prodMk h₁ (hasDerivAt_const (0 : ℝ) z.2.2))
    exact fderiv_eq_of_curve (c := fun t => (z.1, z.2.1 + t • e, z.2.2)) (by simp) hc
      (Eventually.of_forall fun t => h _ hz hy)
  | inr i =>
    change fderiv ℝ (u : Outer → ℝ) z (0 + joinedOuterRotation S i z) =
      fderiv ℝ (w : Outer → ℝ) z (0 + joinedOuterRotation S i z)
    rw [zero_add, joinedOuterRotation_apply]
    set a : Space := S⁻¹ • joinedRotation i z.2.2
    have ha : inner ℝ z.2.2 a = 0 := by
      rw [inner_smul_right, seedTrialOp_inner_rotation, mul_zero]
    have hc : HasDerivAt (fun t : ℝ => ((z.1, z.2.1, circle z.2.2 a t) : Outer)) (0, 0, a) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) z.1)
        (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) z.2.1) (hasDerivAt_circle _ _))
    refine fderiv_eq_of_curve (c := fun t => (z.1, z.2.1, circle z.2.2 a t)) ?_ hc
      (Eventually.of_forall fun t => h _ hz (norm_circle hy ha t))
    simp [circle]

/-- Functions which agree on the sphere have the same outer derivatives there. -/
theorem seedTrialOp_outerField_eq_of_sphere (q : JoinedParams) (hU : IsOpen U) (hz : z.1 ∈ U)
    (hy : ‖z.2.2‖ = 1)
    (h : ∀ z : Outer, z.1 ∈ U → ‖z.2.2‖ = 1 → (u : Outer → ℝ) z = (w : Outer → ℝ) z)
    (n : Option (Option (Fin 3))) :
    (q.outerField n u : Outer → ℝ) z = (q.outerField n w : Outer → ℝ) z := by
  match n with
  | none => exact seedTrialOp_radial_eq_of_sphere hU hz hy h
  | some none =>
    change q.Ω.1 * (joinedSmoothLetter q.S (Sum.inl 0) u : Outer → ℝ) z +
        q.Ω.2 * (joinedSmoothLetter q.S (Sum.inl 1) u : Outer → ℝ) z =
      q.Ω.1 * (joinedSmoothLetter q.S (Sum.inl 0) w : Outer → ℝ) z +
        q.Ω.2 * (joinedSmoothLetter q.S (Sum.inl 1) w : Outer → ℝ) z
    rw [seedTrialOp_letter_eq_of_sphere hz hy h, seedTrialOp_letter_eq_of_sphere hz hy h]
  | some (some i) => exact seedTrialOp_letter_eq_of_sphere hz hy h (Sum.inr i)

end NLW
