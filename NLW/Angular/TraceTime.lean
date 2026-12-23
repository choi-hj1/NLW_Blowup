module

public import NLW.Angular.TraceRotation

import NLW.Angular.ForwardSymbol
import NLW.Angular.TraceDecay
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Time derivatives of the homogeneous heat trace adjustment -/

public section

open Set
open scoped ContDiff

namespace NLW

/-- The first time derivative, taken from the right at the initial time, has
uniform polynomial decay without the scale factor in the bound on the adjustment. -/
theorem exists_abs_derivWithin_angularHeatTraceAdjustment_le (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r b a x A : ℝ} {F : Space → ℝ},
      0 < r → 0 ≤ a → a ≤ 1 → 1 ≤ b → a ≤ x → 0 ≤ A → ContDiff ℝ ∞ F →
        (∀ z : UnitSphere, |F (z : Space)| ≤ A) → ∀ y : UnitSphere,
        |derivWithin (fun t => angularHeatTraceAdjustment r b a F t y) (Ici a) x| ≤
          C * A * ((1 + x / b) ^ j)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_trace_adjustment_derivative_le j
  obtain ⟨C₀, hC₀, hdiagonal⟩ := exists_abs_tsum_forward_heatSourceMode_diagonal_le
  let B := C + C₀ / 4
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨2 ^ j * B, by positivity, ?_⟩
  intro r b a x A F hr ha ha₁ hb hax hA hF hsize y
  have hb' := zero_lt_one.trans_le hb
  rw [(hasDerivWithinAt_angularHeatTraceAdjustment hF hb' hax y).derivWithin
    (uniqueDiffOn_Ici a x hax)]
  let s := 1 + (x - a) / b
  have hs : 1 ≤ s := le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hax) hb'.le)
  have hshifted :
      |(1 / 4) * ∑' l : ℕ, Real.exp (-zonalEigen r l * (x - a)) *
          (1 - spectralCutoff (b * zonalEigen r l)) * heatSourceMode (fun _ => F) y l a| ≤
        B * A * (s ^ j)⁻¹ := by
    rcases eq_or_lt_of_le hax with rfl | hlt
    · have he : b - a + a = b := sub_add_cancel b a
      have hbt : 0 < b - a + a := by rwa [he]
      have hd := hdiagonal (b := b - a) (t := a) hr hbt (f := fun _ => F) hF hsize y
      rw [he] at hd
      simp only [s, sub_self, mul_zero, Real.exp_zero, one_mul, zero_div, add_zero,
        one_pow, inv_one, mul_one, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      calc
        _ ≤ (1 / 4) * (C₀ * A) := mul_le_mul_of_nonneg_left hd (by norm_num)
        _ = (C₀ / 4) * A := by ring
        _ ≤ B * A := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) hA
    · exact (hbound hr hb' hlt hF.continuous hsize y).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (div_nonneg hC₀ (by norm_num))) hA)
          (inv_nonneg.mpr (pow_nonneg (zero_le_one.trans hs) _)))
  have hbase : 1 + x / b ≤ 2 * s := by
    have hshift : a / b ≤ 1 := (div_le_one hb').2 (ha₁.trans hb)
    dsimp only [s] at hs ⊢
    rw [sub_div] at hs ⊢
    linarith
  have hpos : 0 < 1 + x / b :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (ha.trans hax) hb'.le)
  have hcompare : (s ^ j)⁻¹ ≤ 2 ^ j * ((1 + x / b) ^ j)⁻¹ := by
    calc
      (s ^ j)⁻¹ = 2 ^ j * ((2 * s) ^ j)⁻¹ := by
        rw [mul_pow, mul_inv_rev]
        field_simp [pow_ne_zero j (by norm_num : (2 : ℝ) ≠ 0)]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (inv_anti₀ (pow_pos hpos _) (pow_le_pow_left₀ hpos.le hbase j)) (by positivity)
  exact hshifted.trans ((mul_le_mul_of_nonneg_left hcompare (mul_nonneg hB hA)).trans_eq (by ring))

/-- Every differentiation in time transfers another spherical Laplacian to
the initial datum, including when the derivative is taken from the right. -/
theorem iteratedDerivWithin_angularHeatTraceAdjustment
    {r b a x : ℝ} {F : Space → ℝ} (hf : ContDiff ℝ ∞ F) (hb : 0 < b)
    (hx : a ≤ x) (y : UnitSphere) (n : ℕ) :
    iteratedDerivWithin n (fun t => angularHeatTraceAdjustment r b a F t y) (Ici a) x =
      (r ^ 2) ^ n * angularHeatTraceAdjustment r b a ((sphericalLaplaceAt^[n]) F) x y := by
  induction n generalizing x with
  | zero => simp only [iteratedDerivWithin_zero, Function.iterate_zero_apply, pow_zero, one_mul]
  | succ n ih =>
    let G := (sphericalLaplaceAt^[n]) F
    have hG : ContDiff ℝ ∞ G := contDiff_iterate_sphericalLaplaceAt hf n
    have heq : EqOn (iteratedDerivWithin n (fun t => angularHeatTraceAdjustment r b a F t y) (Ici a))
        (fun t => (r ^ 2) ^ n * angularHeatTraceAdjustment r b a G t y) (Ici a) :=
      fun _ ht => ih ht
    rw [iteratedDerivWithin_succ, derivWithin_congr heq (heq hx),
      ((angularHeatTraceAdjustment_solves_on_Ici hG hb hx y).const_mul ((r ^ 2) ^ n)).derivWithin
        (uniqueDiffOn_Ici a x hx), Function.iterate_succ_apply', pow_succ (r ^ 2) n, mul_assoc]

/-- Positive-order time decay uses a bound on the preceding Laplacian power
and carries no additional factor of the time scale. -/
theorem exists_abs_iteratedDerivWithin_succ_angularHeatTraceAdjustment_le (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r b a x A : ℝ} {F : Space → ℝ},
      0 < r → 0 ≤ a → a ≤ 1 → 1 ≤ b → a ≤ x → 0 ≤ A → ContDiff ℝ ∞ F →
        ∀ n : ℕ, (∀ z : UnitSphere, |(sphericalLaplaceAt^[n]) F (z : Space)| ≤ A) →
          ∀ y : UnitSphere,
          |iteratedDerivWithin (n + 1) (fun t => angularHeatTraceAdjustment r b a F t y) (Ici a) x| ≤
            C * (r ^ 2) ^ n * A * ((1 + x / b) ^ j)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_derivWithin_angularHeatTraceAdjustment_le j
  refine ⟨C, hC, ?_⟩
  intro r b a x A F hr ha ha₁ hb hx hA hF n hsize y
  let G := (sphericalLaplaceAt^[n]) F
  have hG : ContDiff ℝ ∞ G := contDiff_iterate_sphericalLaplaceAt hF n
  have hb' := zero_lt_one.trans_le hb
  have heq : EqOn (iteratedDerivWithin n (fun t => angularHeatTraceAdjustment r b a F t y) (Ici a))
      (fun t => (r ^ 2) ^ n * angularHeatTraceAdjustment r b a G t y) (Ici a) :=
    fun _ ht => iteratedDerivWithin_angularHeatTraceAdjustment hF hb' ht y n
  rw [iteratedDerivWithin_succ, derivWithin_congr heq (heq hx),
    derivWithin_const_mul _ (angularHeatTraceAdjustment_solves_on_Ici hG hb' hx y).differentiableWithinAt,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r ^ 2) ^ n)]
  calc
    _ ≤ (r ^ 2) ^ n * (C * A * ((1 + x / b) ^ j)⁻¹) :=
      mul_le_mul_of_nonneg_left (hbound hr ha ha₁ hb hx hA hG hsize y) (by positivity)
    _ = _ := by ring

end NLW
