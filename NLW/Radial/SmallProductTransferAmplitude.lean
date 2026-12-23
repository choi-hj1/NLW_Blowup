module

public import NLW.Radial.SmallProductTransferWeight

import all NLW.Radial.Asymptotic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The amplitude of the change of representation near the interface

(5.4). The amplitude `d_b` of the change of representation is one at the interface, and `(log d_b)_ξ
= (coth ξ - B_b) / A_b`. On the ball side `K ≤ κ < 1.7 K` of the interface the numerator is `O(α)`,
which is exponentially small in `1 / ε`, and `A_b` is at least a power of `ε`. Hence the amplitude
is between `1 / 2` and one there, under the conditions `SmallTransferRange` on the parameters.
-/

public section

open Set
open scoped Topology

namespace NLW

namespace JoinedParams

variable {q : JoinedParams} {m : ℕ}

/-- The numerator of the logarithmic derivative of the amplitude. -/
private theorem coth_sub_le (hq : SmallTransferRange m q) {x : ℝ} (hx : x ∈ q.clampInterval) :
    0 ≤ Real.cosh (q.xi x) / Real.sinh (q.xi x) - radialConjugationB q.α ∧
      Real.cosh (q.xi x) / Real.sinh (q.xi x) - radialConjugationB q.α ≤ 5 * q.α := by
  have hα := q.alpha_pos
  have hα₁ := q.alpha_lt
  have h₁ := hq.two_le x hx
  have hκ := (hq.good x hx).kappa_bounds.2
  set u := q.xi x with hu
  have hs : 0 < Real.sinh u := Real.sinh_pos_iff.2 (by linarith only [h₁])
  have he : Real.exp (-u) * Real.exp (-u) = q.α * q.L * q.kappa x := by
    have hpos : 0 < q.α * q.L * q.kappa x := mul_pos (mul_pos hα q.L_pos) (q.kappa_pos x)
    rw [← Real.exp_add, hu, JoinedParams.xi, radialXi, one_div, Real.log_inv,
      show -(-Real.log (q.α * q.L * q.kappa x) / 2) + -(-Real.log (q.α * q.L * q.kappa x) / 2) =
        Real.log (q.α * q.L * q.kappa x) by ring, Real.exp_log hpos]
  have hB₀ : radialConjugationB q.α ≤ 1 := by
    have h₃ : 0 ≤ 1 - q.α := by linarith only [hα₁]
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [radialConjugationB, mul_pow, Real.sq_sqrt (by linarith only [hα])]
    nlinarith only [mul_pos hα hα, mul_nonneg (mul_pos hα hα).le h₃, hα₁]
  have hB₁ : 1 - q.α ≤ radialConjugationB q.α := by
    rw [radialConjugationB]
    exact le_mul_of_one_le_left (by linarith only [hα₁])
      (Real.one_le_sqrt.2 (by linarith only [hα]))
  have hc : Real.cosh u / Real.sinh u = 1 + Real.exp (-u) / Real.sinh u := by
    rw [← Real.cosh_sub_sinh, sub_div, div_self hs.ne']
    ring
  have hle : Real.exp (-u) / Real.sinh u ≤ 4 * q.α := by
    have h₂ : 1 ≤ 4 * (Real.exp (-u) * Real.sinh u) := by
      have h₃ : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h₄ : Real.exp (-u) * Real.exp (-u) ≤ 1 / 2 := by
        rw [he]
        have h₅ := mul_le_mul_of_nonneg_left hκ (mul_pos hα q.L_pos).le
        exact h₅.trans (hq.good x hx).scale
      rw [Real.sinh_eq]
      linarith only [h₃, h₄, show 4 * (Real.exp (-u) * ((Real.exp u - Real.exp (-u)) / 2)) =
        2 * (Real.exp (-u) * Real.exp u) - 2 * (Real.exp (-u) * Real.exp (-u)) by ring]
    have h₆ : Real.exp (-u) * Real.exp (-u) ≤ q.α := by
      rw [he, mul_assoc]
      refine mul_le_of_le_one_right hα.le ?_
      have h₇ := mul_le_mul_of_nonneg_left hκ q.L_pos.le
      linarith only [h₇, hq.L_le]
    rw [div_le_iff₀ hs]
    calc
      Real.exp (-u) ≤ Real.exp (-u) * (4 * (Real.exp (-u) * Real.sinh u)) :=
        le_mul_of_one_le_right (Real.exp_pos _).le h₂
      _ = 4 * (Real.exp (-u) * Real.exp (-u)) * Real.sinh u := by ring
      _ ≤ 4 * q.α * Real.sinh u := by gcongr
  have h₀ : 0 ≤ Real.exp (-u) / Real.sinh u := div_nonneg (Real.exp_pos _).le hs.le
  rw [hc]
  constructor
  · linarith only [h₀, hB₀]
  · linarith only [hle, hB₁]

/-- The logarithmic derivative of the amplitude in the hyperbolic radius. -/
private theorem rate_mem (hq : SmallTransferRange m q) {x : ℝ} (hx : x ∈ q.clampInterval) :
    (Real.cosh (q.xi x) / Real.sinh (q.xi x) - radialConjugationB q.α) /
      radialA q.α (q.v (q.xi x)) ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h₀, h₁⟩ := coth_sub_le hq hx
  have hA := (q.coefficient_bounds (q.xi x)).2.1
  have hgood := hq.good x hx
  have hε := q.eps_pos
  refine ⟨div_nonneg h₀ hA.le, (div_le_one hA).2 (h₁.trans ?_)⟩
  rw [hgood.radialA_eq]
  have h₂ : q.ε ≤ (q.kappa x)⁻¹ := by
    rw [le_inv_comm₀ hε (q.kappa_pos x)]
    exact hgood.kappa_bounds.2.trans hgood.two_K_le
  have h₃ := mul_le_mul hgood.P_lower h₂ hε.le ((pow_pos hε 3).le.trans hgood.P_lower)
  have h₄ : 0 < q.ε ^ 4 := pow_pos hε 4
  linarith only [h₃, h₄, hq.alpha_le, show q.ε ^ 3 * q.ε = q.ε ^ 4 by ring]

/-- On the ball side of the interface the amplitude is between `1 / 2` and one, given
`SmallTransferRange`. -/
theorem amplitude_mem (hq : SmallTransferRange m q) {x : ℝ} (hx : x ∈ q.clampInterval)
    (h : q.right ≤ x) (hr : q.right ∈ q.clampInterval) : q.amplitude x ∈ Icc (1 / 2 : ℝ) 1 := by
  obtain ⟨h₁, h₂⟩ := xi_of_right_le hx h
  have hsub : Icc q.right x ⊆ q.clampInterval := (convex_Ioo _ _).ordConnected.out hr hx
  have hcut : q.xi q.right = q.xiCut := by
    rw [JoinedParams.xi, kappa_eq_of_mem hr, JoinedParams.right,
      mul_div_cancel₀ _ q.eps_pos.ne', add_sub_cancel, JoinedParams.xiCut]
  have hcont : ContinuousOn q.xi (Icc q.right x) := fun y hy =>
    (hasDerivAt_xi (hsub hy)).continuousAt.continuousWithinAt
  have hrate : ∀ u ∈ Icc (q.xi x) q.xiCut, (Real.cosh u / Real.sinh u - radialConjugationB q.α) /
      radialA q.α (q.v u) ∈ Icc (0 : ℝ) 1 := fun u hu => by
    obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc' h hcont (by rwa [hcut])
    exact rate_mem hq (hsub hy)
  rw [amplitude, intervalIntegral.integral_symm]
  set I := ∫ u in q.xi x..q.xiCut, (Real.cosh u / Real.sinh u - radialConjugationB q.α) /
    radialA q.α (q.v u) with hI
  have hI₀ : 0 ≤ I := intervalIntegral.integral_nonneg h₁ fun u hu => (hrate u hu).1
  have hI₁ : I ≤ 1 / 2 := by
    have h₃ := intervalIntegral.norm_integral_le_of_norm_le_const (a := q.xi x) (b := q.xiCut)
      (C := 1) (f := fun u => (Real.cosh u / Real.sinh u - radialConjugationB q.α) /
        radialA q.α (q.v u)) fun u hu => by
          rw [uIoc_of_le h₁] at hu
          have h₄ := hrate u (Ioc_subset_Icc_self hu)
          rw [Real.norm_of_nonneg h₄.1]
          exact h₄.2
    rw [one_mul, abs_of_nonneg (sub_nonneg.2 h₁)] at h₃
    exact ((le_abs_self _).trans h₃).trans (by linarith only [h₂])
  constructor
  · have h₅ := Real.add_one_le_exp (-I)
    linarith only [h₅, hI₁]
  · exact Real.exp_le_one_iff.2 (by linarith only [hI₀])

end JoinedParams

end NLW
