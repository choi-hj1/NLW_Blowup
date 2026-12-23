module

public import NLW.Angular.SmoothedExpansion
public import NLW.Angular.SmoothedAdjoint

import Mathlib.Tactic.NoncommRing

/-! # Differentiating the average commutator of the additional test

The derivatives and operators act on a common invariant domain. A bound on the unsmoothed derivative
commutator and a kernel bound on the unsmoothed average commutator followed by the radial derivative
give a first-order estimate for the smoothed test in Section 5.4.
-/

public section

namespace NLW

section NormedDomain

variable {𝕜 E : Type*} [Ring 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]

/-- A derivative commuting with the average and radial derivative can be passed
through the test commutator at the cost of a nested commutator. -/
theorem mul_endCommutator_mul_of_commute {Y Q T D : Module.End 𝕜 E}
    (hYQ : Commute Y Q) (hYD : Commute Y D) :
    Y * endCommutator Q T * D =
      endCommutator Q T * D * Y + endCommutator Q (endCommutator Y T) * D := by
  have hcomm :
      Y * endCommutator Q T - endCommutator Q T * Y =
        endCommutator Q (endCommutator Y T) := by
    calc
      _ = endCommutator (Y * Q - Q * Y) T + endCommutator Q (endCommutator Y T) := by
        unfold endCommutator
        noncomm_ring
      _ = _ := by
        rw [hYQ.eq, sub_self]
        simp only [endCommutator, zero_mul, mul_zero, sub_zero, zero_add]
  calc
    _ = (endCommutator Q T * Y) * D +
        (Y * endCommutator Q T - endCommutator Q T * Y) * D := by
      noncomm_ring
    _ = _ := by rw [hcomm, mul_assoc (endCommutator Q T), hYD.eq, ← mul_assoc]

/-- The commutator of the average with the smoothed test, followed by the radial
derivative, is the sandwich of the corresponding unsmoothed operator. -/
theorem endCommutator_average_sandwich_mul {Q S D : Module.End 𝕜 E}
    (hQD : Commute Q D) :
    endCommutator Q (Q * S * Q) * D = Q * (endCommutator Q S * D) * Q := by
  calc
    _ = Q * endCommutator Q S * (Q * D) := by unfold endCommutator; noncomm_ring
    _ = _ := by rw [hQD.eq]; simp only [mul_assoc]

/-- The radial derivative bound from the kernel commutator persists after smoothing. -/
theorem norm_endCommutator_average_sandwich_mul_apply_le
    {Q S D : Module.End 𝕜 E} {b : ℝ} (hb : 0 ≤ b)
    (hQD : Commute Q D) (hQ : ∀ u, ‖Q u‖ ≤ ‖u‖)
    (hQS : ∀ u, ‖(endCommutator Q S * D) u‖ ≤ b * ‖u‖) (u : E) :
    ‖(endCommutator Q (Q * S * Q) * D) u‖ ≤ b * ‖u‖ := by
  rw [endCommutator_average_sandwich_mul hQD]
  exact (hQ _).trans ((hQS (Q u)).trans (mul_le_mul_of_nonneg_left (hQ u) hb))

/-- The nested commutator is bounded by twice the unsmoothed derivative
commutator bound when the average is contractive. -/
theorem norm_endCommutator_average_derivative_sandwich_apply_le
    {Q S Y : Module.End 𝕜 E} {c : ℝ} (hc : 0 ≤ c)
    (hYQ : Commute Y Q) (hQ : ∀ u, ‖Q u‖ ≤ ‖u‖)
    (hYS : ∀ u, ‖endCommutator Y S u‖ ≤ c * ‖u‖) (u : E) :
    ‖endCommutator Q (endCommutator Y (Q * S * Q)) u‖ ≤ (2 * c) * ‖u‖ := by
  have hsmoothed := norm_endCommutator_derivative_smoothed_apply_le hc hYQ.symm.eq hQ hYS
  rw [endCommutator_apply]
  calc
    _ ≤ ‖Q (endCommutator Y (Q * S * Q) u)‖ + ‖endCommutator Y (Q * S * Q) (Q u)‖ :=
      norm_sub_le _ _
    _ ≤ c * ‖u‖ + c * ‖u‖ :=
      add_le_add ((hQ _).trans (hsmoothed u))
        ((hsmoothed (Q u)).trans (mul_le_mul_of_nonneg_left (hQ u) hc))
    _ = _ := by rw [two_mul, add_mul]

/-- Differentiating the smoothed average commutator applied to the radial
derivative costs only the two first-derivative norms. -/
theorem norm_mul_endCommutator_average_sandwich_mul_apply_le
    {Q S Y D : Module.End 𝕜 E} {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hYQ : Commute Y Q) (hYD : Commute Y D) (hQD : Commute Q D)
    (hQ : ∀ u, ‖Q u‖ ≤ ‖u‖)
    (hQS : ∀ u, ‖(endCommutator Q S * D) u‖ ≤ b * ‖u‖)
    (hYS : ∀ u, ‖endCommutator Y S u‖ ≤ c * ‖u‖) (F : E) :
    ‖(Y * endCommutator Q (Q * S * Q) * D) F‖ ≤ b * ‖Y F‖ + (2 * c) * ‖D F‖ := by
  rw [mul_endCommutator_mul_of_commute hYQ hYD, LinearMap.add_apply]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_endCommutator_average_sandwich_mul_apply_le hb hQD hQ hQS (Y F))
    (norm_endCommutator_average_derivative_sandwich_apply_le hc hYQ hQ hYS (D F)))

end NormedDomain

section InnerProductDomain

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- After expanding both commutators, the differentiated commutator of the
smoothed test is the sandwich of the two corresponding unsmoothed terms. -/
theorem mul_endCommutator_average_sandwich_mul {Q S Y D : Module.End 𝕜 E}
    (hYQ : Commute Y Q) (hYD : Commute Y D) (hQD : Commute Q D) :
    Y * endCommutator Q (Q * S * Q) * D =
      Q * (endCommutator Q S * D * Y + endCommutator Q (endCommutator Y S) * D) * Q := by
  have hYS : endCommutator Y (Q * S * Q) = Q * endCommutator Y S * Q :=
    commutator_sandwich hYQ
  rw [mul_endCommutator_mul_of_commute hYQ hYD, endCommutator_average_sandwich_mul hQD,
    hYS, endCommutator_average_sandwich_mul hQD, mul_add, add_mul]
  simp only [mul_assoc, hYQ.symm.eq]

/-- Pairing the differentiated error in moving the exterior average through
the additional test costs one derivative of the input and the source norm. -/
theorem abs_re_inner_mul_endCommutator_average_sandwich_mul_apply_le
    {Q S Y D : Module.End 𝕜 E} {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hYQ : Commute Y Q) (hYD : Commute Y D) (hQD : Commute Q D)
    (hQ : ∀ u, ‖Q u‖ ≤ ‖u‖)
    (hQS : ∀ u, ‖(endCommutator Q S * D) u‖ ≤ b * ‖u‖)
    (hYS : ∀ u, ‖endCommutator Y S u‖ ≤ c * ‖u‖) (F G : E) :
    |RCLike.re (inner 𝕜 ((Y * endCommutator Q (Q * S * Q) * D) F) G)| ≤
      (b * ‖Y F‖ + (2 * c) * ‖D F‖) * ‖G‖ :=
  ((RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans
    (mul_le_mul_of_nonneg_right
      (norm_mul_endCommutator_average_sandwich_mul_apply_le hb hc hYQ hYD hQD hQ hQS hYS F)
      (norm_nonneg G))

end InnerProductDomain

end NLW
