module

public import NLW.Acoustic.JetParameter

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quantitative parameter range for the scaled acoustic formulas

The reciprocal bounds apply jointly in the jet and all four parameters, including
the scaling parameter. The radius is `1 / (16 * M ^ 4)` on the coordinate box
of size `M` with the radial entry bounded in magnitude below by `M⁻¹`.
-/

public section

namespace NLW

private theorem abs_inv_le_of_inv_le_abs {x B : ℝ} (hB : 0 < B)
    (hx : B⁻¹ ≤ |x|) : |x⁻¹| ≤ B := by
  rw [abs_inv]
  exact (inv_le_comm₀ ((inv_pos.mpr hB).trans_le hx) hB).mpr hx

namespace ScaledAcousticJet

/-- The chart denominator and phase slope stay positive, and the metric numerator
has the sign of the radial entry and at least its magnitude. Only the entries
appearing in these expressions require upper bounds. -/
theorem denominator_estimates (j : ScaledAcousticJet) {α L κ M : ℝ}
    (hM : 1 ≤ M) (hα : |α| ≤ (16 * M ^ 4)⁻¹) (hL : |L| ≤ M) (hκ : |κ| ≤ M)
    (hR : |j.R| ≤ M) (hGa : |j.Ga| ≤ M) (hG₁ : |j.G₁| ≤ M) (hG₂ : |j.G₂| ≤ M)
    (hRi : M⁻¹ ≤ |j.R|) :
    1 / 2 ≤ chartDenom α L κ ∧ 1 / 2 ≤ j.slope α ∧
      |j.R| ≤ |j.numerator α L κ| ∧ (0 < j.numerator α L κ ↔ 0 < j.R) := by
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hM4 : 0 < M ^ 4 := pow_pos hM₀ _
  have hsmall₄ : |α| * M ^ 4 ≤ 1 / 16 := by
    calc
      |α| * M ^ 4 ≤ (16 * M ^ 4)⁻¹ * M ^ 4 :=
        mul_le_mul_of_nonneg_right hα hM4.le
      _ = 1 / 16 := by field_simp [hM₀.ne']
  have hsmall {n : ℕ} (hn : n ≤ 4) : |α| * M ^ n ≤ 1 / 16 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM hn) (abs_nonneg α)).trans hsmall₄
  have hmul {x y : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) : |x * y| ≤ M ^ 2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul hx hy (abs_nonneg _) hM₀.le
  have hακ : |α * L * κ| ≤ 1 / 16 := by
    rw [mul_assoc, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hmul hL hκ) (abs_nonneg α)).trans (hsmall (by decide))
  have hαx {x : ℝ} (hx : |x| ≤ M) : |α * x| ≤ 1 / 16 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hx (abs_nonneg α)).trans
      (by simpa only [pow_one] using hsmall (n := 1) (by decide))
  have hd : 15 / 16 ≤ chartDenom α L κ := by
    unfold chartDenom
    linarith only [le_abs_self (α * L * κ), hακ]
  have hw : 15 / 16 ≤ j.slope α := by
    unfold slope
    linarith only [neg_abs_le (α * j.Ga), hαx hGa]
  have hd₀ : 0 < chartDenom α L κ := by linarith only [hd]
  have hb : angularCoeff α L κ ≤ 4 := by
    have hn : |1 - α * L| ≤ 17 / 16 := by
      have h := hαx hL
      rw [abs_le] at h ⊢
      constructor <;> linarith only [h.1, h.2]
    have hratio : |(1 - α * L) / chartDenom α L κ| ≤ 2 := by
      rw [abs_div, abs_of_pos hd₀, div_le_iff₀ hd₀]
      linarith only [hd, hn]
    unfold angularCoeff
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hratio 2
    rw [sq_abs] at hsq
    norm_num at hsq ⊢
    exact hsq
  have hg : |j.gradSq| ≤ 2 * M ^ 2 := by
    unfold gradSq
    calc
      |j.G₁ * j.G₁ + j.G₂ * j.G₂| ≤ |j.G₁ * j.G₁| + |j.G₂ * j.G₂| := abs_add_le ..
      _ ≤ M ^ 2 + M ^ 2 := add_le_add (hmul hG₁ hG₁) (hmul hG₂ hG₂)
      _ = 2 * M ^ 2 := by ring
  have hκR : |κ * j.R ^ 2| ≤ M ^ 3 := by
    rw [pow_two j.R, abs_mul, show M ^ 3 = M * M ^ 2 by ring]
    exact mul_le_mul hκ (hmul hR hR) (abs_nonneg _) hM₀.le
  have hbg : |angularCoeff α L κ * j.gradSq| ≤ 8 * M ^ 2 := by
    have hb₀ : 0 ≤ angularCoeff α L κ := sq_nonneg _
    rw [abs_mul, abs_of_nonneg hb₀, show 8 * M ^ 2 = 4 * (2 * M ^ 2) by ring]
    exact mul_le_mul hb hg (abs_nonneg _) (by norm_num)
  have hM23 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by decide)
  have herror : |j.numerator α L κ - 2 * j.R| ≤ M⁻¹ := by
    rw [numerator, show 2 * j.R - α * κ * j.R ^ 2 - α * angularCoeff α L κ * j.gradSq -
      2 * j.R = -(α * (κ * j.R ^ 2 + angularCoeff α L κ * j.gradSq)) by ring,
      abs_neg, abs_mul]
    calc
      |α| * |κ * j.R ^ 2 + angularCoeff α L κ * j.gradSq| ≤ |α| * (9 * M ^ 3) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg α)
        exact (abs_add_le ..).trans (by linarith only [hκR, hbg, hM23])
      _ = (9 * (|α| * M ^ 4)) * M⁻¹ := by field_simp [hM₀.ne']
      _ ≤ (9 / 16) * M⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith only [hsmall₄]) (inv_nonneg.mpr hM₀.le)
      _ ≤ M⁻¹ := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (by norm_num : (9 : ℝ) / 16 ≤ 1) (inv_nonneg.mpr hM₀.le)
  have hdiff := herror.trans hRi
  have habs : |j.R| ≤ |j.numerator α L κ| := by
    have h := abs_abs_sub_abs_le_abs_sub (j.numerator α L κ) (2 * j.R)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
    linarith only [neg_abs_le (|j.numerator α L κ| - 2 * |j.R|), h, hdiff]
  refine ⟨by linarith only [hd], by linarith only [hw], habs, ?_⟩
  constructor
  · intro hH
    by_contra! hRneg
    have h := le_abs_self (j.numerator α L κ - 2 * j.R)
    rw [abs_of_nonpos hRneg] at hdiff
    linarith only [hH, hRneg, h, hdiff]
  · intro hRpos
    have h := neg_abs_le (j.numerator α L κ - 2 * j.R)
    rw [abs_of_pos hRpos] at hdiff
    linarith only [hRpos, h, hdiff]

end ScaledAcousticJet

namespace AcousticJetParameters

open ScaledAcousticJet

/-- The product norm gives exactly the common bound on all jet and parameter entries. -/
theorem norm_le_iff_coordinate_bounds {p : AcousticJetParameters} {M : ℝ} (hM : 0 ≤ M) :
    ‖p‖ ≤ M ↔ (∀ i, |p.1 i| ≤ M) ∧ |p.2.1| ≤ M ∧ |p.2.2.1| ≤ M ∧
      |p.2.2.2.1| ≤ M ∧ |p.2.2.2.2| ≤ M := by
  simp only [norm_prod_le_iff, pi_norm_le_iff_of_nonneg hM, Real.norm_eq_abs]

/-- On the parameter box with `|α| ≤ 1 / (16 * M ^ 4)`, the two formulas have
nonzero denominators. The reciprocal magnitudes of the radial entry and metric
numerator are bounded by `M`, and those of the chart denominator and phase
slope by `2`. -/
theorem reciprocal_denominator_bounds {p : AcousticJetParameters} {M : ℝ}
    (hM : 1 ≤ M) (hp : ‖p‖ ≤ M) (hR : M⁻¹ ≤ |p.1 0|)
    (hα : |p.2.2.2.2| ≤ (16 * M ^ 4)⁻¹) :
    p ∈ nondegenerateDomain ∧ |(p.1 0)⁻¹| ≤ M ∧
      |(chartDenom p.2.2.2.2 p.2.1 p.2.2.1)⁻¹| ≤ 2 ∧
      |((ofTuple p.1).slope p.2.2.2.2)⁻¹| ≤ 2 ∧
      |((ofTuple p.1).numerator p.2.2.2.2 p.2.1 p.2.2.1)⁻¹| ≤ M := by
  obtain ⟨hv, hL, hκ, _, _⟩ := (norm_le_iff_coordinate_bounds (zero_le_one.trans hM)).mp hp
  obtain ⟨hd, hw, hH, _⟩ :=
    (ofTuple p.1).denominator_estimates hM hα hL hκ (hv 0) (hv 3) (hv 5) (hv 6) hR
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hR₀ := (inv_pos.mpr hM₀).trans_le hR
  have hH' := hR.trans hH
  have hd₀ : 0 < chartDenom p.2.2.2.2 p.2.1 p.2.2.1 := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hd
  have hw₀ : 0 < (ofTuple p.1).slope p.2.2.2.2 := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hw
  refine ⟨⟨abs_pos.mp hR₀, hd₀.ne', hw₀.ne', abs_pos.mp ((inv_pos.mpr hM₀).trans_le hH')⟩,
    abs_inv_le_of_inv_le_abs hM₀ hR, ?_, ?_, abs_inv_le_of_inv_le_abs hM₀ hH'⟩
  · apply abs_inv_le_of_inv_le_abs (by norm_num)
    simpa only [one_div, abs_of_pos hd₀] using hd
  · apply abs_inv_le_of_inv_le_abs (by norm_num)
    simpa only [one_div, abs_of_pos hw₀] using hw

/-- The reciprocal of any product of powers of the four basic denominators
is bounded polynomially in the box size. The exponents may be chosen separately. -/
theorem reciprocal_denominator_product_le {p : AcousticJetParameters} {M : ℝ}
    (hM : 1 ≤ M) (hp : ‖p‖ ≤ M) (hR : M⁻¹ ≤ |p.1 0|)
    (hα : |p.2.2.2.2| ≤ (16 * M ^ 4)⁻¹) (r d w h : ℕ) :
    |((p.1 0) ^ r * chartDenom p.2.2.2.2 p.2.1 p.2.2.1 ^ d *
      (ofTuple p.1).slope p.2.2.2.2 ^ w *
      (ofTuple p.1).numerator p.2.2.2.2 p.2.1 p.2.2.1 ^ h)⁻¹| ≤
      (2 : ℝ) ^ (d + w) * M ^ (r + h) := by
  obtain ⟨_, hr, hd, hw, hh⟩ := reciprocal_denominator_bounds hM hp hR hα
  simp only [mul_inv_rev, ← inv_pow, abs_mul, abs_pow]
  refine le_trans ?_ (show M ^ h * ((2 : ℝ) ^ w * ((2 : ℝ) ^ d * M ^ r)) ≤ _ by
    rw [pow_add, pow_add]
    apply le_of_eq
    ring)
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hh h)
    (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hw w)
      (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hd d)
        (pow_le_pow_left₀ (abs_nonneg _) hr r) (by positivity) (by positivity))
      (by positivity) (by positivity)) (by positivity) (by positivity)

end AcousticJetParameters

end NLW
