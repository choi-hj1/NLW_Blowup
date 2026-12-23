module

public import NLW.Angular.Coherent
public import NLW.Angular.PeriodicParts

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.Ring

/-! # The averaged coefficients in the angular cubic calculation

Periodic integration by parts gives the first-order cancellation and reduces the second-order
coefficient in (3.23) to `angularFunctional`.
-/

public section

namespace NLW

variable {F G : ℝ × ℝ → ℝ}

private theorem continuous_directional (hF : ContDiff ℝ 2 F) (w : ℝ × ℝ) :
    Continuous (fun θ => fderiv ℝ F θ w) :=
  (hF.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem continuous_graphSecond (hF : ContDiff ℝ 2 F) (w : ℝ × ℝ) :
    Continuous (fun θ => graphSecond F θ w) := by
  have h : ContDiff ℝ 1 (fun θ => fderiv ℝ F θ w) :=
    (hF.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  exact (h.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem angularMean_graphSecond_eq_zero (hF : ContDiff ℝ 2 F)
    (hF₁ : ∀ x y : ℝ, F (x + 2 * Real.pi, y) = F (x, y))
    (hF₂ : ∀ x y : ℝ, F (x, y + 2 * Real.pi) = F (x, y))
    (w : ℝ × ℝ) : angularMean (fun θ => graphSecond F θ w) = 0 := by
  have hp₁ : Function.Periodic F (2 * Real.pi, 0) := by
    rintro ⟨x, y⟩
    simpa only [Prod.mk_add_mk, add_zero] using hF₁ x y
  have hp₂ : Function.Periodic F (0, 2 * Real.pi) := by
    rintro ⟨x, y⟩
    simpa only [Prod.mk_add_mk, add_zero] using hF₂ x y
  exact angularMean_fderiv_eq_zero
    ((hF.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const)
    (fun x y => by
      simpa only [Prod.mk_add_mk, add_zero] using periodic_fderiv_apply hp₁ w (x, y))
    (fun x y => by
      simpa only [Prod.mk_add_mk, add_zero] using periodic_fderiv_apply hp₂ w (x, y)) w

private theorem angularMean_mul_graphSecond_sum (hF : Continuous F) (hG : ContDiff ℝ 2 G)
    (u v : ℝ × ℝ) :
    angularMean (fun θ => F θ * (graphSecond G θ u + graphSecond G θ v)) =
      angularMean (fun θ => F θ * graphSecond G θ u) +
        angularMean (fun θ => F θ * graphSecond G θ v) := by
  simp only [mul_add]
  exact angularMean_add (hF.mul (continuous_graphSecond hG u))
    (hF.mul (continuous_graphSecond hG v))

/-- The order-one mean vanishes for the two spatial directions of the angular functional. -/
theorem angularMean_first_order_eq_zero (N : ℕ) (Λ : ℝ) {Q B₁ : ℝ × ℝ → ℝ}
    (hQ : ContDiff ℝ 2 Q) (hB : ContDiff ℝ 2 B₁)
    (hQ₁ : ∀ x y : ℝ, Q (x + 2 * Real.pi, y) = Q (x, y))
    (hQ₂ : ∀ x y : ℝ, Q (x, y + 2 * Real.pi) = Q (x, y))
    (hB₁ : ∀ x y : ℝ, B₁ (x + 2 * Real.pi, y) = B₁ (x, y))
    (hB₂ : ∀ x y : ℝ, B₁ (x, y + 2 * Real.pi) = B₁ (x, y)) :
    let q := fun θ => fderiv ℝ Q θ (angularTime N)
    let K₂ := fun F θ => graphSecond F θ (angularX N Λ) + graphSecond F θ (angularY N Λ)
    angularMean (fun θ => q θ * K₂ Q θ + K₂ B₁ θ) = 0 := by
  intro q K₂
  let u := angularX N Λ
  let v := angularY N Λ
  have hq : Continuous q := continuous_directional hQ (angularTime N)
  have hK {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) : Continuous (K₂ F) :=
    (continuous_graphSecond hF u).add (continuous_graphSecond hF v)
  rw [angularMean_add (f := fun θ => q θ * K₂ Q θ) (hq.mul (hK hQ)) (hK hB)]
  change angularMean (fun θ => q θ * (graphSecond Q θ u + graphSecond Q θ v)) +
    angularMean (fun θ => graphSecond B₁ θ u + graphSecond B₁ θ v) = 0
  rw [angularMean_mul_graphSecond_sum hq hQ,
    angularMean_add (continuous_graphSecond hB u) (continuous_graphSecond hB v)]
  simp only [angularMean_graphSecond_eq_zero hB hB₁ hB₂, q,
    angularMean_fderiv_mul_graphSecond_eq_zero hQ hQ₁ hQ₂, add_zero]

/-- The averaged second-order coefficient is the angular functional of (3.23). The correction `B₁`
cancels by skew symmetry, and the additive constant averages out. -/
theorem angularMean_cubic_coefficient_eq_angularFunctional (N : ℕ) (Λ c : ℝ)
    {Q B₁ : ℝ × ℝ → ℝ} (hQ : ContDiff ℝ 2 Q) (hB : ContDiff ℝ 2 B₁)
    (hQ₁ : ∀ x y : ℝ, Q (x + 2 * Real.pi, y) = Q (x, y))
    (hQ₂ : ∀ x y : ℝ, Q (x, y + 2 * Real.pi) = Q (x, y))
    (hB₁ : ∀ x y : ℝ, B₁ (x + 2 * Real.pi, y) = B₁ (x, y))
    (hB₂ : ∀ x y : ℝ, B₁ (x, y + 2 * Real.pi) = B₁ (x, y)) :
    let q := fun θ => fderiv ℝ Q θ (angularTime N)
    let g := fun θ => (fderiv ℝ Q θ (angularX N Λ), fderiv ℝ Q θ (angularY N Λ))
    let K₂ := fun F θ => graphSecond F θ (angularX N Λ) + graphSecond F θ (angularY N Λ)
    (1 / 4) * angularMean (fun θ =>
      (q θ ^ 2 - Q θ + fderiv ℝ B₁ θ (angularTime N) - planarNormSq (g θ) / 4 + c) *
        K₂ Q θ + q θ * K₂ B₁ θ) = angularFunctional N Λ Q := by
  intro q g K₂
  let u := angularX N Λ
  let v := angularY N Λ
  let dB := fun θ => fderiv ℝ B₁ θ (angularTime N)
  let A := fun θ => q θ ^ 2 - (1 / 4) * planarNormSq (g θ)
  have hq : Continuous q := continuous_directional hQ (angularTime N)
  have hdB : Continuous dB := continuous_directional hB (angularTime N)
  have hK {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) : Continuous (K₂ F) :=
    (continuous_graphSecond hF u).add (continuous_graphSecond hF v)
  have hg : Continuous (fun θ => planarNormSq (g θ)) :=
    ((continuous_directional hQ u).pow 2).add
      ((continuous_directional hQ v).pow 2)
  have hA : Continuous A := (hq.pow 2).sub (continuous_const.mul hg)
  have hconstant : angularMean (fun θ => c * K₂ Q θ) = 0 := by
    rw [angularMean_const_mul]
    change c * angularMean (fun θ => graphSecond Q θ u + graphSecond Q θ v) = 0
    rw [angularMean_add (continuous_graphSecond hQ u) (continuous_graphSecond hQ v),
      angularMean_graphSecond_eq_zero hQ hQ₁ hQ₂ u,
      angularMean_graphSecond_eq_zero hQ hQ₁ hQ₂ v, add_zero, mul_zero]
  have hcorrection : angularMean (fun θ => dB θ * K₂ Q θ + q θ * K₂ B₁ θ) = 0 := by
    rw [angularMean_add (f := fun θ => dB θ * K₂ Q θ) (g := fun θ => q θ * K₂ B₁ θ)
      (hdB.mul (hK hQ)) (hq.mul (hK hB))]
    change angularMean (fun θ => dB θ * (graphSecond Q θ u + graphSecond Q θ v)) +
      angularMean (fun θ => q θ * (graphSecond B₁ θ u + graphSecond B₁ θ v)) = 0
    rw [angularMean_mul_graphSecond_sum hdB hQ, angularMean_mul_graphSecond_sum hq hB]
    dsimp only [dB, q]
    rw [angularMean_fderiv_mul_graphSecond_eq_neg hB hQ hB₁ hB₂ hQ₁ hQ₂ (angularTime N) u,
      angularMean_fderiv_mul_graphSecond_eq_neg hB hQ hB₁ hB₂ hQ₁ hQ₂ (angularTime N) v,
      ← neg_add, neg_add_cancel]
  have hquadratic : angularMean (fun θ => Q θ * K₂ Q θ) =
      -angularMean (fun θ => planarNormSq (g θ)) := by
    change angularMean (fun θ => Q θ * (graphSecond Q θ u + graphSecond Q θ v)) = _
    rw [angularMean_mul_graphSecond_sum hQ.continuous hQ,
      angularMean_mul_graphSecond_eq_neg (hQ.of_le (by simp)) hQ hQ₁ hQ₂ hQ₁ hQ₂ u,
      angularMean_mul_graphSecond_eq_neg (hQ.of_le (by simp)) hQ hQ₁ hQ₂ hQ₁ hQ₂ v,
      ← neg_add]
    congr 1
    simpa only [g, planarNormSq, pow_two] using
      (angularMean_add (f := fun θ => fderiv ℝ Q θ u * fderiv ℝ Q θ u)
        (g := fun θ => fderiv ℝ Q θ v * fderiv ℝ Q θ v)
        ((continuous_directional hQ u).mul (continuous_directional hQ u))
        ((continuous_directional hQ v).mul (continuous_directional hQ v))).symm
  have hsplit : (fun θ =>
      (q θ ^ 2 - Q θ + dB θ - planarNormSq (g θ) / 4 + c) * K₂ Q θ +
        q θ * K₂ B₁ θ) =
      fun θ => (A θ * K₂ Q θ - Q θ * K₂ Q θ) +
        (dB θ * K₂ Q θ + q θ * K₂ B₁ θ) + c * K₂ Q θ := by
    funext θ
    dsimp only [A]
    ring
  change (1 / 4) * angularMean (fun θ =>
    (q θ ^ 2 - Q θ + dB θ - planarNormSq (g θ) / 4 + c) * K₂ Q θ +
      q θ * K₂ B₁ θ) = _
  rw [hsplit, angularMean_add
    (f := fun θ => (A θ * K₂ Q θ - Q θ * K₂ Q θ) + (dB θ * K₂ Q θ + q θ * K₂ B₁ θ))
    (g := fun θ => c * K₂ Q θ)
    (((hA.mul (hK hQ)).sub (hQ.continuous.mul (hK hQ))).add
      ((hdB.mul (hK hQ)).add (hq.mul (hK hB)))) (continuous_const.mul (hK hQ)),
    angularMean_add (f := fun θ => A θ * K₂ Q θ - Q θ * K₂ Q θ)
      (g := fun θ => dB θ * K₂ Q θ + q θ * K₂ B₁ θ)
      ((hA.mul (hK hQ)).sub (hQ.continuous.mul (hK hQ)))
      ((hdB.mul (hK hQ)).add (hq.mul (hK hB))),
    angularMean_sub (f := fun θ => A θ * K₂ Q θ) (g := fun θ => Q θ * K₂ Q θ)
      (hA.mul (hK hQ)) (hQ.continuous.mul (hK hQ)),
    hconstant, hcorrection, hquadratic, sub_neg_eq_add, add_zero, add_zero]
  change _ = angularMean (fun θ => (1 / 4) * (planarNormSq (g θ) + K₂ Q θ * A θ))
  rw [angularMean_const_mul,
    angularMean_add (g := fun θ => K₂ Q θ * A θ) hg ((hK hQ).mul hA)]
  have hcomm : (fun θ => A θ * K₂ Q θ) = (fun θ => K₂ Q θ * A θ) :=
    funext fun θ => mul_comm (A θ) (K₂ Q θ)
  rw [hcomm, add_comm (angularMean fun θ => K₂ Q θ * A θ)]

end NLW
