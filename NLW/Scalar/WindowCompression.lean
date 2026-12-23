module

public import NLW.Statement
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Midpoint change of variables for physical-frequency windows -/

public section

namespace NLW

open MeasureTheory

/-- Translating and dilating Euclidean volume by a positive scale multiplies the
integral of the composed function by the inverse cube of the scale. -/
theorem integral_comp_add_smul_space {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space → E) (m : Space) {δ : ℝ} (hδ : 0 < δ) :
    (∫ t : Space, f (m + δ • t)) = (δ ^ (3 : ℕ))⁻¹ • ∫ z : Space, f z := by
  rw [Measure.integral_comp_smul_of_nonneg volume (fun y ↦ f (m + y)) δ (hR := hδ.le),
    finrank_euclideanSpace_fin, integral_add_left_eq_self f m]

private theorem window_hasCompactSupport {χ : Space → ℝ}
    (hχsupport : tsupport χ ⊆ Metric.closedBall 0 1) : HasCompactSupport χ :=
  (isCompact_closedBall (0 : Space) 1).of_isClosed_subset (isClosed_tsupport χ) hχsupport

private theorem window_rescale_hasCompactSupport {χ : Space → ℝ}
    (hχsupport : tsupport χ ⊆ Metric.closedBall 0 1) (a : Space) {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (fun z ↦ χ (δ⁻¹ • (a - z))) :=
  ((window_hasCompactSupport hχsupport).comp_smul (inv_ne_zero hδ.ne')).comp_homeomorph
    (Homeomorph.subLeft a)

/-- The product of two rescaled windows times a continuous symbol is integrable in
physical frequency. Compact support of the window suffices for this assertion. -/
theorem integrable_window_compression {χ : Space → ℝ} (hχ : Continuous χ)
    (hχsupport : tsupport χ ⊆ Metric.closedBall 0 1) {q : Space → ℂ} (hq : Continuous q)
    (ξ η : Space) (H : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun z : Space ↦
      (χ (δ⁻¹ • (H • ξ - z)) * χ (δ⁻¹ • (H • η - z))) • q z) := by
  have hprod : HasCompactSupport (fun z : Space ↦
      χ (δ⁻¹ • (H • ξ - z)) * χ (δ⁻¹ • (H • η - z))) :=
    (window_rescale_hasCompactSupport hχsupport (H • ξ) hδ).mul_right
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hprod.smul_right

/-- The centered window product times the resampled continuous symbol is integrable. -/
theorem integrable_window_compression_midpoint {χ : Space → ℝ} (hχ : Continuous χ)
    (hχsupport : tsupport χ ⊆ Metric.closedBall 0 1) {q : Space → ℂ} (hq : Continuous q)
    (r m : Space) (δ : ℝ) :
    Integrable (fun t : Space ↦ (χ (t + r) * χ (t - r)) • q (m + δ • t)) := by
  have hshift : HasCompactSupport (fun t ↦ χ (t + r)) :=
    (window_hasCompactSupport hχsupport).comp_homeomorph (Homeomorph.addRight r)
  have hprod : HasCompactSupport (fun t ↦ χ (t + r) * χ (t - r)) := hshift.mul_right
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hprod.smul_right

/-- The exact physical-frequency compression identity for an even window. The substitution
z = m + δ • t reverses both window arguments, and the Haar factor cancels the
inverse cubic prefactor. -/
theorem integral_window_compression_eq_midpoint (χ : Space → ℝ) (hχeven : Function.Even χ)
    (q : Space → ℂ) (ξ η : Space) (H : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    let r : Space := (H / (2 * δ)) • (ξ - η)
    let m : Space := (H / 2) • (ξ + η)
    (δ ^ (3 : ℕ))⁻¹ •
        (∫ z : Space, (χ (δ⁻¹ • (H • ξ - z)) * χ (δ⁻¹ • (H • η - z))) • q z) =
      ∫ t : Space, (χ (t + r) * χ (t - r)) • q (m + δ • t) := by
  dsimp only
  set r : Space := (H / (2 * δ)) • (ξ - η)
  set m : Space := (H / 2) • (ξ + η)
  rw [← integral_comp_add_smul_space _ m hδ]
  apply integral_congr_ae
  filter_upwards with t
  have hξ : δ⁻¹ • (H • ξ - (m + δ • t)) = -(t - r) := by
    ext i
    simp only [m, r, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul]
    field_simp [hδ.ne']
    ring
  have hη : δ⁻¹ • (H • η - (m + δ • t)) = -(t + r) := by
    ext i
    simp only [m, r, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul]
    field_simp [hδ.ne']
    ring
  rw [hξ, hη, hχeven, hχeven, mul_comm]

/-- The normalized square of a translated and dilated window is integrable. -/
theorem integrable_normalized_window_sq {χ : Space → ℝ} (hχ : Continuous χ)
    (hχsupport : tsupport χ ⊆ Metric.closedBall 0 1)
    (ξ : Space) (H : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun z : Space ↦ (δ ^ (3 : ℕ))⁻¹ * χ (δ⁻¹ • (H • ξ - z)) ^ 2) := by
  have hs := window_rescale_hasCompactSupport hχsupport (H • ξ) hδ
  have hprod : HasCompactSupport (fun z : Space ↦
      χ (δ⁻¹ • (H • ξ - z)) * χ (δ⁻¹ • (H • ξ - z))) := hs.mul_right
  have hsq : HasCompactSupport (fun z : Space ↦ χ (δ⁻¹ • (H • ξ - z)) ^ 2) := by
    simpa only [pow_two] using hprod
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hsq.mul_left

/-- A real window with unit squared L² norm gives a normalized diagonal window of
integral one at every center and positive scale. -/
theorem integral_normalized_window_sq_eq_one (χ : Space → ℝ)
    (hχnorm : (∫ t : Space, χ t ^ 2) = 1)
    (ξ : Space) (H : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∫ z : Space, (δ ^ (3 : ℕ))⁻¹ * χ (δ⁻¹ • (H • ξ - z)) ^ 2) = 1 := by
  rw [integral_const_mul, ← smul_eq_mul ((δ ^ (3 : ℕ))⁻¹),
    ← integral_comp_add_smul_space _ (H • ξ) hδ]
  have harg (t : Space) : δ⁻¹ • (H • ξ - (H • ξ + δ • t)) = (-1 : ℝ) • t := by
    rw [sub_add_eq_sub_sub, sub_self, zero_sub, smul_neg, smul_smul,
      inv_mul_cancel₀ hδ.ne', one_smul, neg_one_smul]
  simp_rw [harg]
  rw [Measure.integral_comp_smul volume (fun t : Space ↦ χ t ^ 2) (-1 : ℝ),
    finrank_euclideanSpace_fin, hχnorm]
  norm_num

end NLW

end
