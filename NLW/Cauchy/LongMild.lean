module

public import NLW.Cauchy.Retarded
public import NLW.Cauchy.ClipMap
public import NLW.Cauchy.FreeWave
public import NLW.Cauchy.Sphere
import NLW.Cauchy.FreeData
import NLW.Cauchy.RetardedBound
import NLW.Cauchy.IntegralForm
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Ring

/-! # Bounded continuous clipped waves on arbitrary finite time slabs -/

public section

open MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff NNReal

namespace NLW

local notation "Field" => (ℝ × Space) →ᵇ ℝ

private theorem exists_clipped_fixedPoint_of_weighted_bound
    (g w wInv : Field) (D : Field →L[ℝ] Field) (clip : Field → Field)
    (hInv : ∀ v : Field, w * (wInv * v) = v) {K : ℝ≥0}
    (hK : K < 1)
    (hweighted : ∀ v v' : Field,
      ‖wInv * D (clip (w * v) - clip (w * v'))‖ ≤ (K : ℝ) * ‖v - v'‖) :
    ∃ u : Field, u = g - D (clip u) := by
  let F : Field → Field := fun v ↦ wInv * (g - D (clip (w * v)))
  have hF : ContractingWith K F := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun v v' ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev, dist_eq_norm]
    dsimp only [F]
    rw [← mul_sub, sub_sub_sub_cancel_left, ← map_sub]
    exact hweighted v v'
  let v := hF.fixedPoint F
  have hv : F v = v := hF.fixedPoint_isFixedPt
  refine ⟨w * v, ?_⟩
  have h := congrArg (w * ·) hv
  change w * (wInv * (g - D (clip (w * v)))) = w * v at h
  rw [hInv] at h
  exact h.symm

private theorem abs_clipped_weighted_difference_le (p : ℕ) {R A : ℝ}
    (hR : 0 ≤ R) (hA : 0 ≤ A) (v v' : Field) (q : ℝ × Space) :
    |clipPower p R (A * v q) - clipPower p R (A * v' q)| ≤
      ((p : ℝ) * R ^ (p - 1) * ‖v - v'‖) * A := by
  let L := (p : ℝ) * R ^ (p - 1)
  have hL : 0 ≤ L := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hR _)
  have hpoint : |v q - v' q| ≤ ‖v - v'‖ := by
    simpa only [sub_apply, Real.norm_eq_abs] using (v - v').norm_coe_le_norm q
  calc
    _ ≤ L * |A * v q - A * v' q| := abs_clipPower_sub_clipPower_le p hR _ _
    _ = L * (A * |v q - v' q|) := by rw [← mul_sub, abs_mul, abs_of_nonneg hA]
    _ ≤ L * (A * ‖v - v'‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpoint hA) hL
    _ = _ := by ring

/-- For any finite positive slab endpoint, the clipped nonlinearity gives a
bounded continuous mild fixed point. The exponential weight is removed from
the fixed point equation. -/
theorem exists_clipped_mild_fixedPoint (p : ℕ) {b R : ℝ} (hb : 0 < b) (hR : 0 ≤ R)
    (g : (ℝ × Space) →ᵇ ℝ) :
    ∃ u : (ℝ × Space) →ᵇ ℝ, u = g -
      retardedDuhamel sphereProb (fun η : UnitSphere ↦ (η : Space))
        continuous_subtypeVal hb.le (clipPowerMap p R hR u) := by
  let D := retardedDuhamel sphereProb (fun η : UnitSphere ↦ (η : Space))
    continuous_subtypeVal hb.le
  let L := (p : ℝ) * R ^ (p - 1)
  have hL : 0 ≤ L := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hR _)
  let c := L * b + 1
  have hc : 0 < c := add_pos_of_nonneg_of_pos (mul_nonneg hL hb.le) zero_lt_one
  let K : ℝ≥0 := ⟨L * (b / c), mul_nonneg hL (div_nonneg hb.le hc.le)⟩
  have hK : K < 1 := by
    change L * (b / c) < 1
    rw [← mul_div_assoc, div_lt_iff₀ hc, one_mul]
    exact lt_add_of_pos_right _ zero_lt_one
  refine exists_clipped_fixedPoint_of_weighted_bound g (expClamp b c) (expClamp b (-c))
    D (clipPowerMap p R hR) (expClamp_mul_expClamp_neg_mul b c) hK ?_
  intro v v'
  let Q := clipPowerMap p R hR (expClamp b c * v) - clipPowerMap p R hR (expClamp b c * v')
  let M := L * ‖v - v'‖
  have hM : 0 ≤ M := mul_nonneg hL (norm_nonneg _)
  have hbound (t : ℝ) (ht : t ∈ Icc 0 b) (x : Space) : |Q (t, x)| ≤ M * Real.exp (c * t) := by
    simpa only [Q, M, L, sub_apply, clipPowerMap_apply, mul_apply,
      expClamp_apply_of_mem_Icc c (z := (t, x)) ht] using
      abs_clipped_weighted_difference_le p hR (Real.exp_pos (c * t)).le v v' (t, x)
  have hret := retarded_exp_bound_clamped Q hb.le hc hM hbound
  refine (BoundedContinuousFunction.norm_le (mul_nonneg K.coe_nonneg (norm_nonneg _))).2 ?_
  rintro ⟨t, x⟩
  change ‖(expClamp b (-c) * D Q) (t, x)‖ ≤ (K : ℝ) * ‖v - v'‖
  rw [mul_apply, Real.norm_eq_abs, abs_mul, expClamp_apply, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ M * (b / c) := hret t x
    _ = _ := by
      change (L * ‖v - v'‖) * (b / c) = (L * (b / c)) * ‖v - v'‖
      ring

/-- Smooth compactly supported data give a bounded continuous clipped mild
wave on any prescribed finite forward slab. It satisfies the retarded
spherical integral formula and attains its initial displacement. -/
theorem exists_bounded_continuous_clipped_mild_wave (p : ℕ) {b R : ℝ}
    (hb : 0 < b) (hR : 0 ≤ R) {u₀ u₁ : Space → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hs₀ : HasCompactSupport u₀) (hs₁ : HasCompactSupport u₁) :
    ∃ u : (ℝ × Space) →ᵇ ℝ,
      (∀ x : Space, u (0, x) = u₀ x) ∧
      ∀ t ∈ Icc 0 b, ∀ x : Space,
        u (t, x) = freeWave u₀ u₁ t x -
          t ^ 2 * ∫ s in Ioc (0 : ℝ) 1, (1 - s) *
            ∫ η : UnitSphere, clipPower p R (u (s * t, x + ((1 - s) * t) • (η : Space)))
              ∂sphereProb := by
  let g := freeData u₀ u₁ hu₀ hu₁ hs₀ hs₁ b
  obtain ⟨u, heq⟩ := exists_clipped_mild_fixedPoint p hb hR g
  have hwave (t : ℝ) (ht : t ∈ Icc 0 b) (x : Space) :
      u (t, x) = freeWave u₀ u₁ t x -
        t ^ 2 * ∫ s in Ioc (0 : ℝ) 1, (1 - s) *
          ∫ η : UnitSphere, clipPower p R (u (s * t, x + ((1 - s) * t) • (η : Space)))
            ∂sphereProb := by
    rw [freeWave_eq_sphere_integral hu₀ hu₁]
    have hval := congrArg (fun w : Field ↦ w (t, x)) heq
    simpa only [g, sub_apply, retardedDuhamel_apply_of_mem_Icc _ _ _ _ _ ht, clipPowerMap_apply,
      freeData_apply_of_mem_Icc hu₀ hu₁ hs₀ hs₁ ht] using hval
  refine ⟨u, ?_, hwave⟩
  intro x
  have hzero := hwave 0 ⟨le_rfl, hb.le⟩ x
  simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero,
    ((freeWave_smooth_wave_data hu₀ hu₁).2.2 x).1] using hzero

end NLW
