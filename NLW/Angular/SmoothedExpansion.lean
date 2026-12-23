module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Analysis.Normed.Group.Basic

import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-! # Derivative-weighted commutators of smoothed operators

All maps act on the same invariant domain, equipped with its inherited norm. The derivative
is an algebraic endomorphism of this domain. The estimates use the norm of the input.
-/

public section

namespace NLW

variable {𝕜 E : Type*} [Ring 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]

/-- The commutator of two linear endomorphisms, with composition in operator order. -/
@[expose] def endCommutator (A B : Module.End 𝕜 E) : Module.End 𝕜 E := A * B - B * A

/-- Evaluating the commutator gives the difference of the two compositions. -/
theorem endCommutator_apply (A B : Module.End 𝕜 E) (u : E) :
    endCommutator A B u = A (B u) - B (A u) := rfl

private theorem norm_end_mul_apply_le {A B : Module.End 𝕜 E} {a b : ℝ}
    (ha : 0 ≤ a) (hA : ∀ u, ‖A u‖ ≤ a * ‖u‖) (hB : ∀ u, ‖B u‖ ≤ b * ‖u‖)
    (u : E) : ‖(A * B) u‖ ≤ (a * b) * ‖u‖ := by
  change ‖A (B u)‖ ≤ _
  exact (hA (B u)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hB u) ha)

private theorem norm_endCommutator_rev (A B : Module.End 𝕜 E) (u : E) :
    ‖endCommutator A B u‖ = ‖endCommutator B A u‖ := by
  change ‖A (B u) - B (A u)‖ = ‖B (A u) - A (B u)‖
  exact norm_sub_rev _ _

private theorem norm_endCommutator_contraction_apply_le {Q B : Module.End 𝕜 E} {b : ℝ}
    (hb : 0 ≤ b) (hQ : ∀ u, ‖Q u‖ ≤ ‖u‖) (hB : ∀ u, ‖B u‖ ≤ b * ‖u‖)
    (u : E) : ‖endCommutator Q B u‖ ≤ (2 * b) * ‖u‖ := by
  change ‖Q (B u) - B (Q u)‖ ≤ _
  calc
    _ ≤ ‖Q (B u)‖ + ‖B (Q u)‖ := norm_sub_le _ _
    _ ≤ b * ‖u‖ + b * ‖u‖ :=
      add_le_add ((hQ _).trans (hB _))
        ((hB _).trans (mul_le_mul_of_nonneg_left (hQ _) hb))
    _ = _ := by ring

/-- Expanding a derivative-weighted commutator with a sandwiched operator gives three
product terms and a correction from commuting the derivative past the middle factor. -/
theorem endCommutator_sandwich_mul {Q A B D : Module.End 𝕜 E} (hQD : Q * D = D * Q) :
    endCommutator (Q * A * Q) B * D =
      Q * A * (endCommutator Q B * D) + Q * (endCommutator A B * D) * Q +
        (endCommutator Q B * D) * A * Q -
          endCommutator Q B * endCommutator D A * Q := by
  calc
    _ = Q * A * (endCommutator Q B * D) + Q * endCommutator A B * (Q * D) +
          endCommutator Q B * A * (Q * D) := by
      unfold endCommutator
      noncomm_ring
    _ = _ := by
      rw [hQD]
      unfold endCommutator
      noncomm_ring

/-- Quantitative form of the sandwich expansion for a contraction commuting with the derivative. -/
theorem norm_endCommutator_sandwich_mul_apply_le
    {Q A B D : Module.End 𝕜 E} {a k l m d : ℝ}
    (ha : 0 ≤ a) (hk : 0 ≤ k) (hl : 0 ≤ l) (hm : 0 ≤ m) (hd : 0 ≤ d)
    (hQD : Q * D = D * Q) (hQ : ∀ u, ‖Q u‖ ≤ ‖u‖)
    (hA : ∀ u, ‖A u‖ ≤ a * ‖u‖)
    (hQB_D : ∀ u, ‖(endCommutator Q B * D) u‖ ≤ k * ‖u‖)
    (hAB_D : ∀ u, ‖(endCommutator A B * D) u‖ ≤ l * ‖u‖)
    (hQB : ∀ u, ‖endCommutator Q B u‖ ≤ m * ‖u‖)
    (hDA : ∀ u, ‖endCommutator D A u‖ ≤ d * ‖u‖) (u : E) :
    ‖(endCommutator (Q * A * Q) B * D) u‖ ≤ (a * k + l + k * a + m * d) * ‖u‖ := by
  have h₁ : ‖(Q * A * (endCommutator Q B * D)) u‖ ≤ (a * k) * ‖u‖ := by
    rw [mul_assoc]
    exact (hQ _).trans (norm_end_mul_apply_le ha hA hQB_D u)
  have h₂ : ‖(Q * (endCommutator A B * D) * Q) u‖ ≤ l * ‖u‖ :=
    (hQ _).trans ((hAB_D _).trans (mul_le_mul_of_nonneg_left (hQ u) hl))
  have h₃ : ‖((endCommutator Q B * D) * A * Q) u‖ ≤ (k * a) * ‖u‖ :=
    (norm_end_mul_apply_le hk hQB_D hA (Q u)).trans
      (mul_le_mul_of_nonneg_left (hQ u) (mul_nonneg hk ha))
  have h₄ : ‖(endCommutator Q B * endCommutator D A * Q) u‖ ≤ (m * d) * ‖u‖ :=
    (norm_end_mul_apply_le hm hQB hDA (Q u)).trans
      (mul_le_mul_of_nonneg_left (hQ u) (mul_nonneg hm hd))
  rw [endCommutator_sandwich_mul hQD]
  simp only [LinearMap.sub_apply, LinearMap.add_apply]
  calc
    _ ≤ (a * k) * ‖u‖ + l * ‖u‖ + (k * a) * ‖u‖ + (m * d) * ‖u‖ := by
      apply (norm_sub_le _ _).trans
      refine add_le_add ((norm_add_le _ _).trans ?_) h₄
      exact add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃
    _ = _ := by ring

/-- The smoothed operator and the bare perturbation satisfy the derivative-weighted commutator
estimate in Section 5.4. The output bound holds on the invariant domain. -/
theorem norm_endCommutator_smoothed_bare_mul_apply_le
    {Q S P D : Module.End 𝕜 E} {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hQD : Q * D = D * Q) (hQ : ∀ u, ‖Q u‖ ≤ ‖u‖)
    (hS : ∀ u, ‖S u‖ ≤ C * ‖u‖) (hP : ∀ u, ‖P u‖ ≤ (C * ε) * ‖u‖)
    (hDS : ∀ u, ‖endCommutator D S u‖ ≤ C * ‖u‖)
    (hQP_D : ∀ u, ‖(endCommutator Q P * D) u‖ ≤ (C * ε) * ‖u‖)
    (hSP_D : ∀ u, ‖(endCommutator S P * D) u‖ ≤ (C * ε) * ‖u‖)
    (u : E) :
    ‖(endCommutator (Q * S * Q) P * D) u‖ ≤ ((1 + 4 * C) * C * ε) * ‖u‖ := by
  have hCε := mul_nonneg hC hε
  exact (norm_endCommutator_sandwich_mul_apply_le hC hCε hCε (mul_nonneg (by norm_num) hCε) hC
    hQD hQ hS hQP_D hSP_D (norm_endCommutator_contraction_apply_le hCε hQ hP)
    hDS u).trans_eq (by ring)

/-- The smoothed operator and smoothed perturbation satisfy the derivative-weighted commutator
estimate in Section 5.4. The constant is uniform in the contraction. -/
theorem norm_endCommutator_smoothed_mul_apply_le
    {Q S P D : Module.End 𝕜 E} {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hQD : Q * D = D * Q) (hQ : ∀ u, ‖Q u‖ ≤ ‖u‖)
    (hS : ∀ u, ‖S u‖ ≤ C * ‖u‖) (hP : ∀ u, ‖P u‖ ≤ (C * ε) * ‖u‖)
    (hDS : ∀ u, ‖endCommutator D S u‖ ≤ C * ‖u‖)
    (hDP : ∀ u, ‖endCommutator D P u‖ ≤ (C * ε) * ‖u‖)
    (hQP_D : ∀ u, ‖(endCommutator Q P * D) u‖ ≤ (C * ε) * ‖u‖)
    (hSP_D : ∀ u, ‖(endCommutator S P * D) u‖ ≤ (C * ε) * ‖u‖)
    (hQS_D : ∀ u, ‖(endCommutator Q S * D) u‖ ≤ C * ‖u‖)
    (u : E) :
    ‖(endCommutator (Q * S * Q) (Q * P * Q) * D) u‖ ≤
      ((1 + 8 * C) * C * ε) * ‖u‖ := by
  have hCε := mul_nonneg hC hε
  have hbare := norm_endCommutator_smoothed_bare_mul_apply_le hC hε hQD hQ hS hP
    hDS hQP_D hSP_D
  have hQs : ∀ v, ‖(Q * S * Q) v‖ ≤ C * ‖v‖ :=
    fun v => (hQ _).trans ((hS _).trans (mul_le_mul_of_nonneg_left (hQ v) hC))
  have hQs_D : ∀ v, ‖(endCommutator Q (Q * S * Q) * D) v‖ ≤ C * ‖v‖ := by
    have heq : endCommutator Q (Q * S * Q) * D = Q * (endCommutator Q S * D) * Q := by
      calc
        _ = Q * endCommutator Q S * (Q * D) := by unfold endCommutator; noncomm_ring
        _ = _ := by rw [hQD]; simp only [mul_assoc]
    intro v
    rw [heq]
    exact (hQ _).trans ((hQS_D _).trans (mul_le_mul_of_nonneg_left (hQ v) hC))
  have hl : 0 ≤ (1 + 4 * C) * C * ε :=
    mul_nonneg (mul_nonneg (add_nonneg zero_le_one (mul_nonneg (by norm_num) hC)) hC) hε
  change ‖endCommutator (Q * S * Q) (Q * P * Q) (D u)‖ ≤ _
  rw [norm_endCommutator_rev]
  exact (norm_endCommutator_sandwich_mul_apply_le hCε hC hl (mul_nonneg (by norm_num) hC) hCε
    hQD hQ hP hQs_D
    (fun v => (norm_endCommutator_rev P (Q * S * Q) (D v)).le.trans (hbare v))
    (norm_endCommutator_contraction_apply_le hC hQ hQs) hDP u).trans_eq (by ring)

/-- Sandwiching by a contraction commuting with the derivative preserves the bound on
the derivative commutator. -/
theorem norm_endCommutator_derivative_smoothed_apply_le
    {Q A D : Module.End 𝕜 E} {a : ℝ} (ha : 0 ≤ a)
    (hQD : Q * D = D * Q) (hQ : ∀ u, ‖Q u‖ ≤ ‖u‖)
    (hDA : ∀ u, ‖endCommutator D A u‖ ≤ a * ‖u‖)
    (u : E) : ‖endCommutator D (Q * A * Q) u‖ ≤ a * ‖u‖ := by
  have heq : endCommutator D (Q * A * Q) = Q * endCommutator D A * Q := by
    calc
      _ = (D * Q) * A * Q - Q * A * (Q * D) := by unfold endCommutator; noncomm_ring
      _ = (Q * D) * A * Q - Q * A * (D * Q) := by nth_rw 1 [← hQD]; rw [hQD]
      _ = _ := by unfold endCommutator; noncomm_ring
  rw [heq]
  exact (hQ _).trans ((hDA _).trans (mul_le_mul_of_nonneg_left (hQ u) ha))

end NLW
