module

public import NLW.Angular.EnvelopeSign
public import NLW.Angular.FluxDivergence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Strict absorption of the angular mean flux

The slow divergence in (3.35) costs at most one quarter of the envelope margin once `Λ` reaches a
threshold independent of `N`. At a zero of the cutoff the envelope and flux-divergence terms vanish
exactly.
-/

public section

open scoped ContDiff

namespace NLW

/-- The actual mean flux and the error in the mean identity each cost at most a
quarter of the envelope margin. The lower bound on `Λ` depends only on the
margin coefficient `c` and the coordinate derivative bound `B`. -/
theorem angular_gamma_lower_bound {N : ℕ} (hN : 1 ≤ N) {Λ B c : ℝ}
    (hΛ : 4 ≤ Λ) (hc : 0 < c) (hlarge : 40 * (245760 : ℝ) ^ 2 * B / c ≤ Λ)
    {lam : ℝ × ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ lam) {y : ℝ × ℝ}
    (hlam : |lam y| ≤ 1) (hx : |fderiv ℝ lam y (1, 0)| ≤ B)
    (hy : |fderiv ℝ lam y (0, 1)| ≤ B) {ℓ F Γ : ℝ}
    (hsign : 2 * ℓ + angularEnvelopeFunctional N Λ (lam y) + F / 2 ≤
      -(c / (Λ ^ 2 * (N : ℝ))))
    (herror : |-Γ - (2 * ℓ + angularEnvelopeFunctional N Λ (lam y) + F / 2 -
      (fderiv ℝ (angularFluxX N Λ lam) y (1, 0) +
        fderiv ℝ (angularFluxY N Λ lam) y (0, 1)) / 4)| ≤ c / (4 * Λ ^ 2 * (N : ℝ))) :
    c / (2 * Λ ^ 2 * (N : ℝ)) ≤ Γ := by
  have hΛpos : 0 < Λ := (by norm_num : (0 : ℝ) < 4).trans_le hΛ
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hbound : 40 * (245760 : ℝ) ^ 2 * B / (Λ ^ 3 * (N : ℝ)) ≤
      c / (Λ ^ 2 * (N : ℝ)) := by
    calc
      _ ≤ Λ * c / (Λ ^ 3 * (N : ℝ)) :=
        div_le_div_of_nonneg_right ((div_le_iff₀ hc).mp hlarge)
          (mul_nonneg (pow_nonneg hΛpos.le _) hNpos.le)
      _ = _ := by field_simp [hΛpos.ne', hNpos.ne']
  have hflux := (abs_le.mp
    ((abs_angular_flux_divergence_le hN hΛ hsmooth hlam hx hy).trans hbound)).1
  have hratio (a : ℝ) : c / (a * Λ ^ 2 * (N : ℝ)) = c / (Λ ^ 2 * (N : ℝ)) / a := by
    rw [← div_mul_eq_div_div]
    congr 1
    ring
  rw [hratio] at herror ⊢
  linarith only [hsign, hflux, (abs_le.mp herror).2]

/-- At a zero of the cutoff with `F = -2 * Astar`, the deviation from
`Astar - 2 * ℓ` is exactly the absolute error in the angular mean identity. -/
theorem abs_angular_gamma_sub_eq_of_cutoff_zero {N : ℕ} (hN : 1 ≤ N)
    {Λ : ℝ} (hΛ : 4 ≤ Λ) {lam : ℝ × ℝ → ℝ} {y : ℝ × ℝ}
    (hd : DifferentiableAt ℝ lam y) (hlam : lam y = 0) {ℓ F Γ Astar : ℝ}
    (hF : F = -2 * Astar) :
    |Γ - (Astar - 2 * ℓ)| =
      |-Γ - (2 * ℓ + angularEnvelopeFunctional N Λ (lam y) + F / 2 -
        (fderiv ℝ (angularFluxX N Λ lam) y (1, 0) +
          fderiv ℝ (angularFluxY N Λ lam) y (0, 1)) / 4)| := by
  rw [fderiv_angularFluxX_apply hN Λ hd, fderiv_angularFluxY_apply hN Λ hd,
    hlam, (angular_envelope_bounds hN hΛ).1, hF]
  simp only [mul_zero, zero_mul, add_zero, zero_div, sub_zero]
  calc
    |Γ - (Astar - 2 * ℓ)| = |-(Γ - (Astar - 2 * ℓ))| := (abs_neg _).symm
    _ = _ := by
      congr 1
      ring

end NLW
