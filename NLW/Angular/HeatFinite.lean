module

public import NLW.Angular.HeatPolynomial
public import NLW.Angular.LegendreSum

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! # Finite zonal heat solutions -/

public section

open scoped BigOperators ContDiff

namespace NLW

/-- The finite zonal heat sum, with the heat factor on each spectral coefficient. -/
@[expose] noncomputable def heatZonal (L : ℕ) (a : ℕ → ℝ) (r t : ℝ) (u x : Space) : ℝ :=
  zonalSum L (fun j => Real.exp (-(zonalEigen r j) * t) * a j) (inner ℝ u x)

/-- A finite heat sum is jointly smooth in time and the ambient spatial variable. -/
theorem contDiff_heatZonal (L : ℕ) (a : ℕ → ℝ) (r : ℝ) (u : Space) :
    ContDiff ℝ ∞ (fun p : ℝ × Space => heatZonal L a r p.1 u p.2) := by
  unfold heatZonal zonalSum
  apply ContDiff.sum
  intro j _
  have htime : ContDiff ℝ ∞ (fun p : ℝ × Space => Real.exp (-(zonalEigen r j) * p.1)) :=
    (contDiff_const.mul contDiff_fst).exp
  have hspace : ContDiff ℝ ∞ (fun p : ℝ × Space => legendre j (inner ℝ u p.2)) :=
    (contDiff_legendre j).comp ((innerSL ℝ u).contDiff.comp contDiff_snd)
  have hweight : ContDiff ℝ ∞ (fun p : ℝ × Space => Real.exp (-(zonalEigen r j) * p.1) * a j) :=
    htime.mul contDiff_const
  exact (contDiff_const.mul hweight).mul hspace

@[simp]
theorem heatZonal_zero (L : ℕ) (a : ℕ → ℝ) (r : ℝ) (u x : Space) :
    heatZonal L a r 0 u x = zonalSum L a (inner ℝ u x) := by
  simp only [heatZonal, mul_zero, Real.exp_zero, one_mul]

/-- Differentiating the finite heat sum in time gives the spherical Laplacian
in the spatial variable multiplied by `r²`. -/
theorem hasDerivAt_heatZonal (L : ℕ) (a : ℕ → ℝ) (r t : ℝ) {u : Space}
    (hu : ‖u‖ = 1) (x : Space) :
    HasDerivAt (fun s => heatZonal L a r s u x)
      (r ^ 2 * sphericalLaplaceAt (fun y => heatZonal L a r t u y) x) t := by
  have hterm (j : ℕ) :
      HasDerivAt (fun s => (2 * (j : ℝ) + 1) *
        (Real.exp (-(zonalEigen r j) * s) * a j) * legendre j (inner ℝ u x))
        ((2 * (j : ℝ) + 1) * (-(zonalEigen r j) *
          Real.exp (-(zonalEigen r j) * t) * a j) * legendre j (inner ℝ u x)) t := by
    have h := (((hasDerivAt_id' t).const_mul (-(zonalEigen r j))).exp.mul_const (a j)).const_mul
      (2 * (j : ℝ) + 1)
    refine (h.mul_const (legendre j (inner ℝ u x))).congr_deriv ?_
    simp only [mul_one]
    ring
  refine (HasDerivAt.fun_sum (u := Finset.range L) (fun j _ => hterm j)).congr_deriv ?_
  unfold heatZonal
  rw [sphericalLaplaceAt_zonalSum L _ hu, zonalSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold zonalEigen
  ring

theorem deriv_heatZonal (L : ℕ) (a : ℕ → ℝ) (r t : ℝ) {u : Space} (hu : ‖u‖ = 1) (x : Space) :
    deriv (fun s => heatZonal L a r s u x) t =
      r ^ 2 * sphericalLaplaceAt (fun y => heatZonal L a r t u y) x :=
  (hasDerivAt_heatZonal L a r t hu x).deriv

/-- At physical radius `J`, the heat coefficient on the reference unit sphere is
`1 / (4 * J²)`. -/
theorem hasDerivAt_heatZonal_physical (L : ℕ) (a : ℕ → ℝ) (J t : ℝ) {u : Space}
    (hu : ‖u‖ = 1) (x : Space) :
    HasDerivAt (fun s => heatZonal L a (1 / (2 * J)) s u x)
      ((1 / (4 * J ^ 2)) *
        sphericalLaplaceAt (fun y => heatZonal L a (1 / (2 * J)) t u y) x) t := by
  refine (hasDerivAt_heatZonal L a (1 / (2 * J)) t hu x).congr_deriv ?_
  rw [div_pow, one_pow, mul_pow]
  norm_num

end NLW
