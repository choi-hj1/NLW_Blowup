module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Outer ray rate in a null radial coordinate -/

public section

open scoped BigOperators

namespace NLW

/-- The outer rate formula (7.14) in a two-dimensional orthonormal angular frame. The left side is
`(H_k m - ∂a k) / k`, expanded using the momentum derivatives of the ray symbols. The base
derivatives of `k` are substituted using the three derivative hypotheses. The last quotient on the
right is the derivative of `log C` along `∂a + b ∂r + U · ∇y`. -/
theorem ray_rate_outer {k α C : ℝ} (n b mr ma Cr Ca kr ka : ℝ)
    (η U my Cy ky : Fin 2 → ℝ) (hk : 0 < k) (hα : 0 < √α) (hC : 0 < C)
    (hn : 1 - n ^ 2 = C * (∑ j, η j ^ 2) / k ^ 2)
    (hr : kr = -n * mr + Cr * (∑ j, η j ^ 2) / (2 * k))
    (ha : ka = -n * ma + Ca * (∑ j, η j ^ 2) / (2 * k))
    (hy : ∀ j, ky j = -n * my j + Cy j * (∑ i, η i ^ 2) / (2 * k)) :
    ((2 - b) * n * mr +
      (∑ j, (C * η j / (√α * k) - n * U j) * my j) -
      kr * b - (∑ j, ky j * U j) - ka) / k =
    n * (2 * mr + ma) / k + C * (∑ j, η j * my j) / (√α * k ^ 2) -
      (1 - n ^ 2) / 2 * ((Ca + b * Cr + ∑ j, U j * Cy j) / C) := by
  rw [hr, ha, hn]
  simp_rw [hy]
  simp only [Fin.sum_univ_two]
  field_simp [hk.ne', hα.ne', hC.ne']
  ring

end NLW
