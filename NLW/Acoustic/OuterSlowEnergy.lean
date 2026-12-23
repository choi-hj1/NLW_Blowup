module

public import NLW.Acoustic.OuterSlowFrame
public import NLW.Acoustic.OuterExactWeight
import all NLW.Acoustic.FinitePhysicalDiskEnergy
import NLW.Angular.RoundSlowCommonLifespan
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reach and flux estimates for the slow system on shrinking disks

Lemma 4.7 (Section 4.5) with the disks of (4.22) (Section 4.4). For the energy `∫ A |w|² + |∇_y g|²`
over disks about any center, the radius decreases at the speed `s ^ (-1/2)`, which is at least the
characteristic speed if `A ≥ s / 2`. The total decrease up to `s = 3 / 2` is less than `5 / 2`,
independently of `J` and of `ε`. This file proves the pointwise estimate `outerSlow_flux_le` of the
lateral flux and the bound for the rotations of the height. Vanishing for zero data, under an
additional bound on `A_s + 2 c`, is `outerSlow_eq_zero` in `OuterSlowVanish`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "X" => OuterTorus × UnitSphere
local notation "μ" => outerTransverseMeasure
local notation "L" => ShiftedAcousticTangentialLetter
local notation "flow" => finiteAcousticTangentialFlow

local instance instCompactSpaceUnitSphereOuterSlowEnergy : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

local instance instIsOpenPosSphereOuterSlowEnergy : sphereProb.IsOpenPosMeasure := by
  unfold sphereProb
  apply Measure.isOpenPosMeasure_smul
  exact ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)

local instance instIsOpenPosTransverseOuterSlowEnergy : outerTransverseMeasure.IsOpenPosMeasure := by
  unfold outerTransverseMeasure outerTorusMeasure
  infer_instance

/-- The distance by which the radius of the slow disks has decreased at the time `s`, a form of
(4.22) for functions independent of the torus. -/
@[expose] noncomputable def outerSlowReach (a s : ℝ) : ℝ := 2 * (√s - √a)

theorem outerSlowReach_self (a : ℝ) : outerSlowReach a a = 0 := by
  rw [outerSlowReach, sub_self, mul_zero]

theorem outerSlowReach_mono (a : ℝ) {s t : ℝ} (h : s ≤ t) :
    outerSlowReach a s ≤ outerSlowReach a t :=
  mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.sqrt_le_sqrt h) _) zero_le_two

theorem hasDerivAt_outerSlowReach (a : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (outerSlowReach a) (1 / √s) s := by
  refine (((Real.hasDerivAt_sqrt hs.ne').sub_const (√a)).const_mul 2).congr_deriv ?_
  field_simp

/-- The total decrease of the radius is a numerical constant. -/
theorem outerSlowReach_lt {a s : ℝ} (hs : s ≤ 3 / 2) : outerSlowReach a s < 5 / 2 := by
  have h : √s < 5 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    exact hs.trans_lt (by norm_num)
  have := Real.sqrt_nonneg a
  rw [outerSlowReach]
  linarith only [h, this]

/-- Pointwise bound for the lateral flux: for `s > 0`, `A ≥ s / 2` and `|h| ≤ r`,
the flux is at most `r s ^ (-1/2)` times the energy density. -/
theorem outerSlow_flux_le {s A w r : ℝ} {h P : Fin 3 → ℝ} (hs : 0 < s) (hA : s / 2 ≤ A)
    (hr : 0 ≤ r) (hh : ∑ i, h i ^ 2 ≤ r ^ 2) :
    ∑ i, h i * (w * P i) ≤ r * (1 / √s) * (A * w ^ 2 + ∑ i, P i ^ 2) := by
  have hQ : 0 ≤ ∑ i, P i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hA₀ : 0 ≤ A := (half_pos hs).le.trans hA
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ h P
  have hsum : ∑ i, h i * (w * P i) = w * ∑ i, h i * P i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsq : 0 < √s := Real.sqrt_pos.mpr hs
  have hs2 := Real.sq_sqrt hs.le
  rw [hsum]
  refine le_of_sq_le_sq ?_ (by positivity)
  have hAM : s * (w ^ 2 * ∑ i, P i ^ 2) ≤ (A * w ^ 2 + ∑ i, P i ^ 2) ^ 2 := by
    have h₁ := sq_nonneg (A * w ^ 2 - ∑ i, P i ^ 2)
    have h₂ := mul_le_mul_of_nonneg_right hA (mul_nonneg (sq_nonneg w) hQ)
    have h₃ := mul_nonneg hA₀ (mul_nonneg (sq_nonneg w) hQ)
    linarith only [h₁, h₂, h₃]
  calc
    _ = w ^ 2 * (∑ i, h i * P i) ^ 2 := mul_pow _ _ _
    _ ≤ w ^ 2 * (r ^ 2 * ∑ i, P i ^ 2) := mul_le_mul_of_nonneg_left
      (hCS.trans (mul_le_mul_of_nonneg_right hh hQ)) (sq_nonneg _)
    _ = r ^ 2 * (1 / √s) ^ 2 * (s * (w ^ 2 * ∑ i, P i ^ 2)) := by
      rw [div_pow, one_pow, hs2]
      field_simp
    _ ≤ r ^ 2 * (1 / √s) ^ 2 * (A * w ^ 2 + ∑ i, P i ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hAM (by positivity)
    _ = _ := by ring

/-- The sum of squares of the rotations of the height about `p` is at most
`(J ‖y - p‖)²`, for `J > 0`. -/
theorem sum_sq_outerSlow_height_le {J : ℝ} (hJ : 0 < J) (p y : UnitSphere) :
    ∑ i : Fin 3, (J ^ 2 * ⟪(y : Space), outerExactStep J (.inr i) (p : Space)⟫_ℝ) ^ 2 ≤
      (J * ‖(y : Space) - p‖) ^ 2 := by
  have h := norm_sub_sq_real (y : Space) (p : Space)
  have hy := mem_sphere_zero_iff_norm.mp y.property
  have hp := mem_sphere_zero_iff_norm.mp p.property
  rw [hy, hp] at h
  have hstep (i : Fin 3) : J ^ 2 * ⟪(y : Space), outerExactStep J (.inr i) (p : Space)⟫_ℝ =
      J * ((p : Space) (i + 1) * (y : Space) i - (p : Space) i * (y : Space) (i + 1)) := by
    simp only [outerExactStep, outerExactRotation, inner_sub_right, real_inner_smul_right,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    field_simp
  have hyn := EuclideanSpace.real_norm_sq_eq (y : Space)
  have hpn := EuclideanSpace.real_norm_sq_eq (p : Space)
  rw [hy, one_pow, Fin.sum_univ_three] at hyn
  rw [hp, one_pow, Fin.sum_univ_three] at hpn
  have hin : ⟪(y : Space), (p : Space)⟫_ℝ = (y : Space) 0 * (p : Space) 0 +
      (y : Space) 1 * (p : Space) 1 + (y : Space) 2 * (p : Space) 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
    ring
  have hLag : ∑ i : Fin 3, ((p : Space) (i + 1) * (y : Space) i -
      (p : Space) i * (y : Space) (i + 1)) ^ 2 = 1 - ⟪(y : Space), (p : Space)⟫_ℝ ^ 2 := by
    rw [hin]
    have e₁ : (1 : Fin 3) + 1 = 2 := rfl
    have e₂ : (2 : Fin 3) + 1 = 0 := rfl
    simp only [Fin.sum_univ_three, zero_add, e₁, e₂]
    linear_combination (-1) * ((y : Space) 0 ^ 2 + (y : Space) 1 ^ 2 + (y : Space) 2 ^ 2) * hpn - hyn
  simp only [hstep, mul_pow, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg J)
  rw [hLag, h]
  linarith only [sq_nonneg (⟪(y : Space), (p : Space)⟫_ℝ - 1)]

end NLW
