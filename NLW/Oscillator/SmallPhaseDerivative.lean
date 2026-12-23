module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Derivative of the small Hill phase

The factorization of the off-diagonal and diagonal-difference entries lets us
differentiate the phase through zero using first derivatives alone.
-/

public section

open Set

namespace NLW

private theorem hasDerivWithinAt_rescaledArcsin {S : ℝ → ℝ} {s : Set ℝ} {k S' t : ℝ}
    (hS : HasDerivWithinAt S S' s k) (ht : 0 < t) (htrace : 1 - (S k) ^ 2 = t ^ 2) :
    HasDerivWithinAt (fun u => Real.arcsin (S u) / Real.pi) (S' / t / Real.pi) s k := by
  have harg : S k ∈ Ioo (-1 : ℝ) 1 := by
    have hsq : (S k)^2 < 1 := sub_pos.mp (htrace ▸ pow_pos ht 2)
    exact abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp hsq)
  have hcos : Real.cos (Real.arcsin (S k)) = t := by
    rw [Real.cos_arcsin, htrace, Real.sqrt_sq ht.le]
  have hinv : HasDerivAt Real.arcsin t⁻¹ (S k) := by
    have hsin : HasStrictDerivAt Real.sin t (Real.arcsin (S k)) :=
      hcos ▸ Real.hasStrictDerivAt_sin _
    exact (Real.sinPartialHomeomorph.hasStrictDerivAt_symm harg ht.ne' hsin).hasDerivAt
  simpa only [Function.comp_def, div_eq_inv_mul] using
    (hinv.comp_hasDerivWithinAt k hS).div_const Real.pi

private theorem hasDerivWithinAt_mul_sqrt_smallPhaseRadicand
    {B C D : ℝ → ℝ} {s : Set ℝ} {k B' C' D' : ℝ}
    (hB : HasDerivWithinAt B B' s k) (hC : HasDerivWithinAt C C' s k)
    (hD : HasDerivWithinAt D D' s k) (hq : 0 < B k * C k - (D k)^2) :
    HasDerivWithinAt (fun u => u * Real.sqrt (B u * C u - (D u)^2))
      (Real.sqrt (B k * C k - (D k)^2) +
        k * ((B' * C k + B k * C' - 2 * D k * D') /
          (2 * Real.sqrt (B k * C k - (D k)^2)))) s k := by
  have hrad : HasDerivWithinAt (fun u => B u * C u - (D u)^2)
      (B' * C k + B k * C' - 2 * D k * D') s k := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      (hB.fun_mul hC).fun_sub (hD.fun_pow 2)
  simpa only [id_eq, one_mul] using
    (hasDerivWithinAt_id k s).fun_mul (hrad.sqrt hq.ne')

/-- The rescaled arcsine phase has derivative `(b' * C - c' * B - 2 * D * δ') /
(2 * π * t * √q)` at any point of a real interval with positive radicand and
half-trace. The determinant identity is needed only at the evaluation point.
The factorizations hold on the differentiation set, so the formula also
applies to one-sided derivatives at interval endpoints, including zero. -/
theorem hasDerivWithinAt_smallPhase
    {B C D b c δ : ℝ → ℝ} {s : Set ℝ} {k t b' c' δ' : ℝ}
    (hk : k ∈ s) (hs : UniqueDiffWithinAt ℝ s k)
    (hB : DifferentiableWithinAt ℝ B s k) (hC : DifferentiableWithinAt ℝ C s k)
    (hD : DifferentiableWithinAt ℝ D s k)
    (hb : HasDerivWithinAt b b' s k) (hc : HasDerivWithinAt c c' s k)
    (hδ : HasDerivWithinAt δ δ' s k)
    (hb_eq : EqOn b (fun u => u * B u) s) (hc_eq : EqOn c (fun u => -(u * C u)) s)
    (hδ_eq : EqOn δ (fun u => u * D u) s)
    (hq : 0 < B k * C k - (D k)^2) (ht : 0 < t)
    (htrace : 1 - t^2 = k^2 * (B k * C k - (D k)^2)) :
    HasDerivWithinAt (fun u => Real.arcsin (u * Real.sqrt (B u * C u - (D u)^2)) / Real.pi)
      ((b' * C k - c' * B k - 2 * D k * δ') /
        (2 * Real.pi * t * Real.sqrt (B k * C k - (D k)^2))) s k := by
  let q := B k * C k - (D k)^2
  let q' := derivWithin B s k * C k + B k * derivWithin C s k -
    2 * D k * derivWithin D s k
  have hS := hasDerivWithinAt_mul_sqrt_smallPhaseRadicand hB.hasDerivWithinAt
    hC.hasDerivWithinAt hD.hasDerivWithinAt hq
  have hb_prod := ((hasDerivWithinAt_id k s).fun_mul hB.hasDerivWithinAt).congr_of_mem hb_eq hk
  have hc_prod := ((hasDerivWithinAt_id k s).fun_mul hC.hasDerivWithinAt).fun_neg.congr_of_mem hc_eq hk
  have hδ_prod := ((hasDerivWithinAt_id k s).fun_mul hD.hasDerivWithinAt).congr_of_mem hδ_eq hk
  have hN : b' * C k - c' * B k - 2 * D k * δ' = 2 * q + k * q' := by
    rw [← hb.derivWithin hs, ← hc.derivWithin hs, ← hδ.derivWithin hs,
      hb_prod.derivWithin hs, hc_prod.derivWithin hs, hδ_prod.derivWithin hs]
    dsimp [q, q']
    ring
  have hsq : (Real.sqrt q)^2 = q := Real.sq_sqrt hq.le
  have hcos_sq : 1 - (k * Real.sqrt q)^2 = t^2 := by
    rw [mul_pow, hsq, ← htrace]
    ring
  have hβ := hasDerivWithinAt_rescaledArcsin hS ht hcos_sq
  apply hβ.congr_deriv
  change (Real.sqrt q + k * (q' / (2 * Real.sqrt q))) / t / Real.pi = _
  rw [hN]
  have hsqrt : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  field_simp [ht.ne', Real.pi_ne_zero, hsqrt]
  linear_combination (2 * Real.sqrt q) * hsq

/-- At zero the small Hill phase has derivative `1 / √(1 + 2 * α)`
within any real differentiation set on which the factored entries are
differentiable at zero. -/
theorem hasDerivWithinAt_smallPhase_zero {B C D : ℝ → ℝ} {s : Set ℝ} {α : ℝ}
    (hB : DifferentiableWithinAt ℝ B s 0) (hC : DifferentiableWithinAt ℝ C s 0)
    (hD : DifferentiableWithinAt ℝ D s 0) (hα : 0 < 1 + 2 * α)
    (hB0 : B 0 = Real.pi) (hC0 : C 0 = Real.pi / (1 + 2 * α)) (hD0 : D 0 = 0) :
    HasDerivWithinAt (fun u => Real.arcsin (u * Real.sqrt (B u * C u - (D u)^2)) / Real.pi)
      (1 / Real.sqrt (1 + 2 * α)) s 0 := by
  have hq_value : B 0 * C 0 - (D 0)^2 = Real.pi^2 / (1 + 2 * α) := by
    rw [hB0, hC0, hD0]
    ring
  have hq : 0 < B 0 * C 0 - (D 0)^2 := by
    rw [hq_value]
    exact div_pos (pow_pos Real.pi_pos 2) hα
  have hS := hasDerivWithinAt_mul_sqrt_smallPhaseRadicand hB.hasDerivWithinAt
    hC.hasDerivWithinAt hD.hasDerivWithinAt hq
  have hβ := hasDerivWithinAt_rescaledArcsin hS (t := 1) zero_lt_one (by
    simp only [zero_mul, zero_pow (two_ne_zero : (2 : ℕ) ≠ 0), sub_zero, one_pow])
  apply hβ.congr_deriv
  simp only [zero_mul, add_zero, div_one, hq_value, Real.sqrt_div (sq_nonneg Real.pi),
    Real.sqrt_sq Real.pi_pos.le]
  field_simp [Real.pi_ne_zero, (Real.sqrt_pos.2 hα).ne']

/-- The ordinary derivative at zero for factored entries differentiable on
the real line at zero. -/
theorem hasDerivAt_smallPhase_zero {B C D : ℝ → ℝ} {α : ℝ}
    (hB : DifferentiableAt ℝ B 0) (hC : DifferentiableAt ℝ C 0)
    (hD : DifferentiableAt ℝ D 0) (hα : 0 < 1 + 2 * α)
    (hB0 : B 0 = Real.pi) (hC0 : C 0 = Real.pi / (1 + 2 * α)) (hD0 : D 0 = 0) :
    HasDerivAt (fun u => Real.arcsin (u * Real.sqrt (B u * C u - (D u)^2)) / Real.pi)
      (1 / Real.sqrt (1 + 2 * α)) 0 :=
  hasDerivWithinAt_univ.mp
    (hasDerivWithinAt_smallPhase_zero hB.differentiableWithinAt hC.differentiableWithinAt
      hD.differentiableWithinAt hα hB0 hC0 hD0)

end NLW
