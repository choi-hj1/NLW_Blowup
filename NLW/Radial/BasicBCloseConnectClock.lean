module

public import NLW.Radial.PhysicalJoinedCollar

import NLW.Radial.Bounds
import NLW.Radial.Field
import NLW.Radial.BallRadialCutoff
import NLW.Radial.JoinedPhysicalInverse
import all NLW.Radial.ComplexRegularMode
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pointwise bounds for the actual radial slope and its clock

Section 3.2 and Section 5.2, Proposition 5.4. The radial equation alone gives the bounds of the
principal coefficient `A` along the normalized clock `ξ' = A(ξ)` that enter the joined estimate: the
logarithmic derivative of `A`, the lower bound at the center, the size of the regular remainder of
the conjugating amplitude, and the position of the clock on the logarithmic strip before the
interface.
-/

public section

open Filter Function Set
open scoped ContDiff Topology

namespace NLW

private theorem exp_sixteenth_le : Real.exp (1 / 16) ≤ 16 / 15 := by
  have h := Real.add_one_le_exp (-(1 / 16) : ℝ)
  have hinv : Real.exp (1 / 16 : ℝ) * Real.exp (-(1 / 16)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith only [h, hinv, Real.exp_pos (1 / 16 : ℝ)]

private theorem exp_one_le_three_basicBConnect : Real.exp 1 ≤ 3 := by
  have h := pow_le_pow_left₀ (Real.exp_nonneg _) exp_sixteenth_le 16
  rw [← Real.exp_natCast_mul] at h
  norm_num at h ⊢
  linarith only [h]

/-- The numerical bound that places the unit radial collar in the window of the
principal estimate. -/
theorem exp_two_le_eight : Real.exp 2 ≤ 8 := by
  have h := pow_le_pow_left₀ (Real.exp_nonneg _) exp_sixteenth_le 32
  rw [← Real.exp_natCast_mul] at h
  norm_num at h ⊢
  linarith only [h]

section Slope

variable {α y : ℝ} {v : ℝ → ℝ}

/-- The principal coefficient differs from one by `2 α v² / (1 - v²)`. -/
theorem one_sub_radialA_mul {α v : ℝ} (hv : 1 - v ^ 2 ≠ 0) :
    (1 - radialA α v) * (1 - v ^ 2) = 2 * α * v ^ 2 := by
  unfold radialA
  field_simp
  ring

/-- Section 3.2: an increasing solution of the radial equation satisfies `v coth ≤ 1 - α`. -/
theorem slope_mul_coth_le (hA : 0 < radialA α (v y)) (hd : 0 < deriv v y)
    (hode : radialA α (v y) * deriv v y = 2 * (1 - α) - 2 * v y * Real.coth y) :
    v y * Real.coth y ≤ 1 - α := by
  have h := mul_pos hA hd
  rw [hode] at h
  linarith only [h]

/-- Section 5.2: the regular part of the logarithmic derivative of the conjugating amplitude is
nonnegative and at most `3 α`. -/
theorem conjugationRemainder_mem_Icc (hα : 0 < α) (hα₁ : α ≤ 1 / 4) (hy : 0 < y)
    (hv : 0 < v y ∧ v y < 1 - α) (hd : 0 < deriv v y)
    (hode : radialA α (v y) * deriv v y = 2 * (1 - α) - 2 * v y * Real.coth y) :
    (1 - radialA α (v y)) * Real.coth y + radialA α (v y) - radialConjugationB α ∈
      Icc 0 (3 * α) := by
  have hα' : α < 1 := by linarith only [hα₁]
  have hA := radial_coefficient_bounds hα hα' hv.1.le hv.2.le
  have hvc := slope_mul_coth_le (α := α) (v := v) hA.1 hd hode
  have hk : 1 ≤ Real.coth y := by
    rw [Real.coth_eq_cosh_div_sinh]
    exact (radial_cosh_div_sinh_mem_Icc hy le_rfl).1
  have hv₁ : v y < 1 := hv.2.trans (sub_lt_self _ hα)
  have hden : 0 < 1 - v y ^ 2 := by nlinarith only [hv.1, hv₁]
  have hw := one_sub_radialA_mul (α := α) hden.ne'
  have hw₀ : 0 ≤ 1 - radialA α (v y) := sub_nonneg.mpr hA.2
  have hupper : (1 - radialA α (v y)) * (Real.coth y - 1) ≤ 2 * α := by
    refine le_of_mul_le_mul_right ?_ hden
    have h₁ : v y * (v y * Real.coth y - v y) ≤ v y * (1 - v y) :=
      mul_le_mul_of_nonneg_left (by linarith only [hvc, hα]) hv.1.le
    have h₂ : v y * (1 - v y) ≤ 1 - v y ^ 2 := by nlinarith only [hv₁]
    calc
      _ = ((1 - radialA α (v y)) * (1 - v y ^ 2)) * (Real.coth y - 1) := by ring
      _ = 2 * α * (v y * (v y * Real.coth y - v y)) := by rw [hw]; ring
      _ ≤ 2 * α * (1 - v y ^ 2) :=
        mul_le_mul_of_nonneg_left (h₁.trans h₂) (by linarith only [hα])
  have hlower := mul_nonneg hw₀ (sub_nonneg.mpr hk)
  have hB := radialConjugationB_le_one hα.le hα₁
  have hB' : 1 - α ≤ radialConjugationB α := by
    unfold radialConjugationB
    refine le_mul_of_one_le_left (by linarith only [hα']) ?_
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + 2 * α by linarith only [hα])
  constructor <;> linarith only [hupper, hlower, hB, hB']

/-- Section 3.2: along the radius the principal coefficient decreases with derivative at least `-2`,
uniformly in `α`. -/
theorem deriv_radialA_slope_mem_Icc (hvs : ContDiff ℝ ∞ v) (hα : 0 < α) (hα₁ : α < 1)
    (hy : 0 < y) (hv : 0 < v y ∧ v y < 1 - α) (hd : 0 < deriv v y)
    (hode : radialA α (v y) * deriv v y = 2 * (1 - α) - 2 * v y * Real.coth y) :
    deriv (fun s => radialA α (v s)) y ∈ Icc (-2 : ℝ) 0 := by
  have hk : 1 ≤ Real.coth y := by
    rw [Real.coth_eq_cosh_div_sinh]
    exact (radial_cosh_div_sinh_mem_Icc hy le_rfl).1
  have hd₂ : deriv v y ≤ 2 * (1 - v y) :=
    (radial_derivative_bounds hα hα₁ hv.1.le hv.2.le hk hd.le hode).2.2
  have hgap : 0 < 1 - v y := by linarith only [hv.2, hα]
  have hden : 0 < 1 - v y ^ 2 := by nlinarith only [hv.1, hgap]
  rw [deriv_radialA_fourier hvs hden.ne']
  have hnum : α * v y * deriv v y ≤ 2 * v y * (1 - v y) ^ 2 := by
    calc
      _ ≤ (1 - v y) * v y * (2 * (1 - v y)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hv.2]) hv.1.le) hd₂ hd.le
          (mul_nonneg hgap.le hv.1.le)
      _ = _ := by ring
  have hfour : 4 * v y ≤ (1 + v y) ^ 2 := by nlinarith only [sq_nonneg (1 - v y)]
  constructor
  · rw [le_div_iff₀ (pow_pos hden 2)]
    have h := mul_le_mul_of_nonneg_right hfour (sq_nonneg (1 - v y))
    nlinarith only [hnum, h]
  · exact div_nonpos_of_nonpos_of_nonneg
      (by nlinarith only [mul_pos (mul_pos hα hv.1) hd]) (sq_nonneg _)

/-- The hyperbolic cotangent is at least two up to radius one half. -/
theorem two_le_coth_of_le_half (hy : 0 < y) (hy₁ : y ≤ 1 / 2) : 2 ≤ Real.coth y := by
  have h := (radial_cosh_div_sinh_mem_Icc hy hy₁).2
  rw [Real.coth_eq_cosh_div_sinh]
  refine le_trans ?_ h
  rw [le_div_iff₀ (Real.sinh_pos_iff.mpr (by norm_num)), Real.sinh_eq, Real.cosh_eq]
  have he := Real.exp_pos (1 / 2 : ℝ)
  have hinv : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2)) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2) ≤ 3 := by
    rw [← Real.exp_add]
    norm_num
    exact exp_one_le_three_basicBConnect
  have hmain : Real.exp (1 / 2 : ℝ) ≤ 3 * Real.exp (-(1 / 2)) := by
    refine le_of_mul_le_mul_left ?_ he
    linarith only [hinv, hsq]
  linarith only [hmain]

/-- The hyperbolic cotangent is at most two from radius one onwards. -/
theorem cosh_div_sinh_le_two (hy : 1 ≤ y) : Real.cosh y / Real.sinh y ≤ 2 := by
  refine (radial_cosh_div_sinh_mem_Icc one_pos hy).2.trans ?_
  rw [div_le_iff₀ (Real.sinh_pos_iff.mpr one_pos), Real.sinh_eq, Real.cosh_eq]
  have he := Real.exp_pos (1 : ℝ)
  have hinv : Real.exp (1 : ℝ) * Real.exp (-1) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have htwo : 2 ≤ Real.exp (1 : ℝ) := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  have hmain : 3 * Real.exp (-1 : ℝ) ≤ Real.exp 1 := by
    refine le_of_mul_le_mul_left ?_ he
    nlinarith only [hinv, htwo]
  linarith only [hmain]

/-- Section 5.2: near the center the principal coefficient is at least one half. -/
theorem half_le_radialA_of_le_half (hα : 0 < α) (hα₁ : α ≤ 1 / 4) (hy : 0 < y)
    (hy₁ : y ≤ 1 / 2) (hv : 0 < v y ∧ v y < 1 - α) (hd : 0 < deriv v y)
    (hode : radialA α (v y) * deriv v y = 2 * (1 - α) - 2 * v y * Real.coth y) :
    1 / 2 ≤ radialA α (v y) := by
  have hα' : α < 1 := by linarith only [hα₁]
  have hA := radial_coefficient_bounds hα hα' hv.1.le hv.2.le
  have hvc := slope_mul_coth_le (α := α) (v := v) hA.1 hd hode
  have hk := mul_le_mul_of_nonneg_left (two_le_coth_of_le_half hy hy₁) hv.1.le
  have hvh : v y ≤ 1 / 2 := by linarith only [hvc, hk, hα]
  have hsq : v y ^ 2 ≤ 1 / 4 := by nlinarith only [hv.1, hvh]
  have hden : 0 < 1 - v y ^ 2 := by linarith only [hsq]
  have hw := one_sub_radialA_mul (α := α) hden.ne'
  refine le_of_mul_le_mul_right ?_ hden
  nlinarith only [hw, hsq, hα, hα₁, mul_le_mul_of_nonneg_left hsq hα.le]

end Slope

section Clock

variable {α rc M : ℝ} {v ξ : ℝ → ℝ}

/-- The clock equation `ξ' = A(ξ)` makes a clock through the origin smooth. -/
theorem contDiff_clock_of_equation (hv : ContDiff ℝ ∞ v) (hden : ∀ y, 1 - v y ^ 2 ≠ 0)
    (hξ : ∀ r, HasDerivAt ξ (radialA α (v (ξ r))) r) : ContDiff ℝ ∞ ξ := by
  have hA : ContDiff ℝ ∞ (fun y => radialA α (v y)) :=
    (contDiff_const.sub (contDiff_const.mul (hv.pow 2))).div
      (contDiff_const.sub (hv.pow 2)) hden
  have hd : deriv ξ = (fun y => radialA α (v y)) ∘ ξ := funext fun t => (hξ t).deriv
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (hξ t).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, hd]
    exact ⟨fun t => (hξ t).differentiableAt, fun hn => by simp at hn,
      ((contDiff_infty.mp hA) n).comp ih⟩

/-- Section 5.2: the derivative of the coefficient along the clock, normalized by the coefficient,
is its radial derivative. -/
theorem deriv_radialA_clock (hv : ContDiff ℝ ∞ v) (hden : ∀ y, 1 - v y ^ 2 ≠ 0)
    (hξ : ∀ r, HasDerivAt ξ (radialA α (v (ξ r))) r) (r : ℝ) :
    deriv (fun s => radialA α (v (ξ s))) r =
      deriv (fun y => radialA α (v y)) (ξ r) * radialA α (v (ξ r)) := by
  have hA : ContDiff ℝ ∞ (fun y => radialA α (v y)) :=
    (contDiff_const.sub (contDiff_const.mul (hv.pow 2))).div
      (contDiff_const.sub (hv.pow 2)) hden
  exact (((hA.differentiable (by simp)) (ξ r)).hasDerivAt.comp r (hξ r)).deriv

/-- Section 5.2: if the coefficient is at most `M` on the last unit of radius and the strip has
length `T` with `M T < 1`, then the clock moves by at most one over the strip. -/
theorem clock_strip_le_one {T : ℝ} (hmono : StrictMono ξ)
    (hξ : ∀ r, HasDerivAt ξ (radialA α (v (ξ r))) r)
    (hM : ∀ y, ξ rc - 1 ≤ y → y ≤ ξ rc → radialA α (v y) ≤ M) (hM₀ : 0 ≤ M)
    (hMT : M * T < 1) {r : ℝ} (hr : r ≤ rc) (hrT : rc - r ≤ T) :
    ξ rc - ξ r ≤ 1 := by
  by_contra! h
  have hc : Continuous ξ := continuous_iff_continuousAt.mpr fun t => (hξ t).continuousAt
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc hr hc.continuousOn
    (show ξ rc - 1 ∈ Icc (ξ r) (ξ rc) from ⟨by linarith only [h], by linarith only⟩)
  have hbound := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc s rc)
    (f := ξ) (C := M) hc.continuousOn
    (fun t _ => (hξ t).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      rw [(hξ t).deriv]
      exact hM _ (hs' ▸ hmono.monotone ht.1.le) (hmono.monotone ht.2.le))
    s ⟨le_rfl, hs.2⟩ rc ⟨hs.2, le_rfl⟩ hs.2
  rw [hs', sub_sub_cancel] at hbound
  have hlen := mul_le_mul_of_nonneg_left (show rc - s ≤ T by linarith only [hs.1, hrT]) hM₀
  linarith only [hbound, hlen, hMT]

/-- A positive lower bound for the coefficient bounds the length of the clock
interval by the radius. -/
theorem mul_clock_time_le {m : ℝ} (hrc : 0 ≤ rc) (h0 : ξ 0 = 0)
    (hξ : ∀ r, HasDerivAt ξ (radialA α (v (ξ r))) r)
    (hm : ∀ r ∈ Ioo 0 rc, m ≤ radialA α (v (ξ r))) : m * rc ≤ ξ rc := by
  have hc : Continuous ξ := continuous_iff_continuousAt.mpr fun t => (hξ t).continuousAt
  have h := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc 0 rc)
    (f := ξ) (C := m) hc.continuousOn
    (fun t _ => (hξ t).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      rw [(hξ t).deriv]
      exact hm t ht)
    0 ⟨le_rfl, hrc⟩ rc ⟨hrc, le_rfl⟩ hrc
  simpa only [h0, sub_zero] using h

end Clock

end NLW
