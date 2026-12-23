module

public import NLW.Statement
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import NLW.Physical.LocalBalance

/-! # Divergence of the acoustic phase current -/

public section

open scoped BigOperators ContDiff InnerProductSpace

namespace NLW

/-- The time divergence of the acoustic current minus its spatial divergence,
computed using the standard orthonormal basis of physical space. -/
@[expose] noncomputable def phaseCurrent (A θ : ℝ → Space → ℝ) (t : ℝ) (x : Space) : ℝ :=
  deriv (fun s => A s x ^ 2 * deriv (fun r => θ r x) s) t -
    ∑ i : Fin 3, fderiv ℝ
      (fun y => A t y ^ 2 * fderiv ℝ (θ t) y (EuclideanSpace.basisFun (Fin 3) ℝ i))
      x (EuclideanSpace.basisFun (Fin 3) ℝ i)

/-- The acoustic current factors as the amplitude times the transport coefficient
of the leading wave. -/
theorem phase_current_eq {A θ : ℝ → Space → ℝ} {t : ℝ} {x : Space}
    (hA : ContDiffAt ℝ ∞ (Function.uncurry A) (t, x))
    (hθ : ContDiffAt ℝ ∞ (Function.uncurry θ) (t, x)) :
    phaseCurrent A θ t x =
      A t x * (2 * (deriv (fun s => A s x) t * deriv (fun s => θ s x) t -
        ⟪gradient (A t) x, gradient (θ t) x⟫_ℝ) +
        A t x * (deriv (deriv (fun s => θ s x)) t - Laplacian.laplacian (θ t) x)) := by
  have hAt : ContDiffAt ℝ ∞ (fun s => A s x) t :=
    hA.comp t (contDiffAt_id.prodMk contDiffAt_const)
  have hθt : ContDiffAt ℝ ∞ (fun s => θ s x) t :=
    hθ.comp t (contDiffAt_id.prodMk contDiffAt_const)
  have hAx : ContDiffAt ℝ ∞ (A t) x :=
    hA.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hθx : ContDiffAt ℝ ∞ (θ t) x :=
    hθ.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hAd : DifferentiableAt ℝ (fun s => A s x) t := hAt.differentiableAt (by simp)
  have hθd : DifferentiableAt ℝ (deriv (fun s => θ s x)) t :=
    (hθt.derivWithin (m := 1) (by simp)).differentiableAt one_ne_zero
  have htime := ((hAd.hasDerivAt.fun_pow 2).fun_mul hθd.hasDerivAt).deriv
  have hspace := divergence_weighted_wave_flux hAx hAx hθx
  unfold phaseCurrent
  simp only [pow_two] at htime ⊢
  rw [htime, hspace]
  ring

/-- At a point of strictly positive amplitude, a vanishing acoustic current
forces its transport coefficient to vanish. -/
theorem phase_transport_eq_zero_of_current_eq_zero {A θ : ℝ → Space → ℝ} {t : ℝ}
    {x : Space} (hA : ContDiffAt ℝ ∞ (Function.uncurry A) (t, x))
    (hθ : ContDiffAt ℝ ∞ (Function.uncurry θ) (t, x))
    (hpos : 0 < A t x) (hcurrent : phaseCurrent A θ t x = 0) :
    2 * (deriv (fun s => A s x) t * deriv (fun s => θ s x) t -
      ⟪gradient (A t) x, gradient (θ t) x⟫_ℝ) +
      A t x * (deriv (deriv (fun s => θ s x)) t - Laplacian.laplacian (θ t) x) = 0 := by
  rw [phase_current_eq hA hθ] at hcurrent
  exact (mul_eq_zero.mp hcurrent).resolve_left hpos.ne'

/-- At a timelike point, the positive mass due to the phase determines both the
natural power and the square of the amplitude. Here `S` is the squared time
derivative of the phase minus the squared norm of its spatial gradient. -/
theorem timelike_amplitude_powers {p : ℕ} (hp : 1 < p) {A S : ℝ}
    (hS : 0 < S) (hA : A = S ^ (1 / ((p : ℝ) - 1))) :
    0 < A ∧ A ^ (p - 1) = S ∧ A ^ 2 = S ^ (2 / ((p : ℝ) - 1)) := by
  subst A
  refine ⟨Real.rpow_pos_of_pos hS _, ?_, ?_⟩
  · have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.le_of_lt hp), Nat.cast_one]
    rw [← hcast, one_div]
    exact Real.rpow_inv_natCast_pow hS.le (Nat.sub_ne_zero_of_lt hp)
  · rw [← Real.rpow_two, ← Real.rpow_mul hS.le]
    congr 1
    ring

end NLW
