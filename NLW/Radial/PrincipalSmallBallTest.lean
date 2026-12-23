module

public import NLW.Radial.PrincipalSmallWeightRotation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficients of the ball test on the overlap

(5.29). In the outer variable `x` the ball test, divided by the weight, has the coefficients `4 P_b
a₁ / (ε ^ 2 ρ_c)` on `F_x` and `∓ 2 t / (ε ^ 2 ρ_c)`, `2 t / (ε ρ_c)` on `∂_Ω F` and `F`. They are
functions of the radius `r(x)` and of the angular variable.

This file defines the coefficient of `F_x` (`smallBallRadial`); its bounds are proved in
`NLW.Radial.PrincipalSmallBallRadial`. It defines the quotient `t / ρ_c` (`smallBallWeight`), of
which the other two coefficients are multiples. Assuming `SmallBallData`, on `smallCollar ε` the
quotient is at most `2 ε ^ 2` and is Lipschitz in `x` with the constant `5 ε / a₀`. If moreover
`ρ_c` is smooth and `Λ` bounds its logarithmic gradient on the sphere of radius `S`, the quotient
changes by at most `9 ε ^ 2 Λ |t|` along the flows `smallExpFlow S w`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

variable {ε ℓ α a₀ Cρ rc : ℝ} {v ξ q ψ : ℝ → ℝ} {N : ℕ} {ystar : UnitSphere}

local notation "c" => radialOuterCoefficients ε ℓ α v
local notation "clock" => physicalJoinedClockOfShell ε ℓ α v
local notation "γ" => joinedClockRate ε (radialConjugationB α) ξ (fun s => radialA α (v (ξ s)))

/-- The coefficient of `F_x` in the ball test, for the interface density `ρ`. -/
@[expose] noncomputable def smallBallRadial (ε ℓ α rc : ℝ) (v : ℝ → ℝ) (ρ x : ℝ) : ℝ :=
  4 * (radialOuterCoefficients ε ℓ α v).P x / ε ^ 2 *
    (ballRadialMultiplier ε ((radialOuterCoefficients ε ℓ α v).P
      (radialOuterCoefficients ε ℓ α v).xc) ρ rc (physicalJoinedClockOfShell ε ℓ α v x) / ρ)

/-- The quotient `t / ρ_c` in the outer variable. -/
@[expose] noncomputable def smallBallWeight (ε ℓ α rc : ℝ) (v ξ ψ : ℝ → ℝ) (N : ℕ)
    (ystar : UnitSphere) (x : ℝ) (y : UnitSphere) : ℝ :=
  localizedBallWeight ε rc N ψ ξ (joinedClockRate ε (radialConjugationB α) ξ
      (fun s => radialA α (v (ξ s)))) ystar (physicalJoinedClockOfShell ε ℓ α v x) y /
    ballInterfaceRho (E := Space) ε N (ξ rc) y ystar

/-- The assumptions on the clock and the parameters under which the ball test is
controlled on the overlap. -/
structure SmallBallData (ε ℓ α a₀ Cρ rc : ℝ) (v ξ q ψ : ℝ → ℝ) : Prop where
  /-- The clock of the ball interval. -/
  isClock : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc
  /-- The radial solution. -/
  isSlope : IsActualRadialSlope α v
  /-- The angular cutoff. -/
  isCutoff : IsBallAngularCutoff ψ
  eps_pos : 0 < ε
  eps_lt : ε < 1
  one_le_cut : 1 ≤ radialCut ε
  scale_pos : 0 < ℓ
  alpha_pos : 0 < α
  lower_pos : 0 < a₀
  /-- The interface is at hyperbolic radius at least three. -/
  three_le_seam : 3 ≤ ξ rc

namespace SmallBallData

variable (h : SmallBallData ε ℓ α a₀ Cρ rc v ξ q ψ)
include h

theorem mem_collar_seam : (c).xc ∈ smallCollar ε :=
  ⟨le_rfl, div_le_div_of_nonneg_right (by linarith only [h.one_le_cut]) h.eps_pos.le⟩

theorem clock_facts {x : ℝ} (hx : x ∈ smallCollar ε) :
    clock x ∈ Ioc 0 rc ∧ 2 < ξ (clock x) ∧ ξ rc - ξ (clock x) ≤ 1 / 2 := by
  obtain ⟨h₁, -, h₂⟩ :=
    h.isClock.clock_ofShell h.isSlope.smooth h.eps_pos h.scale_pos h.alpha_pos hx
  exact ⟨h₁, by linarith only [h₂, h.three_le_seam], h₂⟩

theorem hasDerivAt_clock {x : ℝ} (hx : x ∈ smallCollar ε) :
    HasDerivAt clock (-(ε / (2 * (c).P x))) x ∧ |-(ε / (2 * (c).P x))| ≤ 1 / (2 * a₀ * ε) := by
  have hε := h.eps_pos
  have ha := h.lower_pos
  obtain ⟨-, hP, -⟩ := h.isClock.principal_ofShell h.isSlope hε h.one_le_cut h.scale_pos
    h.alpha_pos hx
  have hP₀ : 0 < (c).P x := (by positivity : 0 < a₀ * ε ^ 2).trans_le hP
  refine ⟨h.isClock.hasDerivAt_clock h.isSlope hε h.one_le_cut h.scale_pos h.alpha_pos hx, ?_⟩
  rw [abs_neg, abs_of_pos (by positivity)]
  calc
    _ ≤ ε / (2 * (a₀ * ε ^ 2)) := by gcongr
    _ = _ := by field_simp

/-- The quotient `t / ρ_c` is at most `2 ε ^ 2`. -/
theorem abs_weight_le {x : ℝ} (hx : x ∈ smallCollar ε) (y : UnitSphere) :
    |smallBallWeight ε ℓ α rc v ξ ψ N ystar x y| ≤ 2 * ε ^ 2 := by
  obtain ⟨hr, hξ, hd⟩ := h.clock_facts hx
  have hq := localizedBallWeight_div_mem (N := N) (ystar := ystar) h.isClock h.isCutoff h.eps_pos
    h.eps_lt.le hr.2 hξ.le hd y
  exact (abs_of_nonneg hq.1).trans_le hq.2

/-- The quotient `t / ρ_c` is Lipschitz in the outer variable. -/
theorem abs_weight_sub_le {x x' : ℝ} (hx : x ∈ smallCollar ε) (hx' : x' ∈ smallCollar ε)
    (y : UnitSphere) : |smallBallWeight ε ℓ α rc v ξ ψ N ystar x' y -
      smallBallWeight ε ℓ α rc v ξ ψ N ystar x y| ≤ 5 * ε / a₀ * |x' - x| := by
  have hε := h.eps_pos
  have ha := h.lower_pos
  have hd (x : ℝ) (hx : x ∈ smallCollar ε) : ∃ t',
      HasDerivAt (fun x => smallBallWeight ε ℓ α rc v ξ ψ N ystar x y) t' x ∧
        |t'| ≤ 5 * ε / a₀ := by
    obtain ⟨hr, hξ, hd⟩ := h.clock_facts hx
    obtain ⟨t', ht, ht'⟩ := exists_hasDerivAt_localizedBallWeight (N := N) (ystar := ystar)
      h.isClock h.isSlope h.isCutoff hε h.eps_lt.le hr.2 hξ hd y
    obtain ⟨hc, hc'⟩ := h.hasDerivAt_clock hx
    refine ⟨_, (ht.comp x hc).div_const _, ?_⟩
    rw [mul_div_right_comm, abs_mul]
    refine (mul_le_mul ht' hc' (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
    ring
  choose! t' ht ht' using hd
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => smallBallWeight ε ℓ α rc v ξ ψ N ystar x y)
    (fun x hx => (ht x hx).hasDerivWithinAt) ht' (convex_Icc _ _) hx hx'

/-- The quotient `t / ρ_c` is Lipschitz along the scaled rotations. -/
theorem abs_weight_rotation_sub_le {S Λ : ℝ} (hΛ : ∀ y : UnitSphere,
      ‖outerLogWeightGradient S (fun z => ballInterfaceRho (E := Space) ε N (ξ rc) z ystar) y‖ ≤ Λ)
    (hsmooth : ContDiff ℝ ∞ fun z : Space => ballInterfaceRho (E := Space) ε N (ξ rc) z ystar)
    {x : ℝ} (hx : x ∈ smallCollar ε) (w : SmallVector) (t : ℝ) (y : UnitSphere) :
    |smallBallWeight ε ℓ α rc v ξ ψ N ystar x ((smallExpFlow S w).map t y) -
      smallBallWeight ε ℓ α rc v ξ ψ N ystar x y| ≤ 9 * ε ^ 2 * Λ * |t| := by
  obtain ⟨hr, hξ, hd⟩ := h.clock_facts hx
  exact abs_localizedBallWeight_div_rotation_sub_le h.isClock h.isCutoff h.eps_pos h.eps_lt.le
    hr.2 hξ.le hd N ystar hΛ hsmooth w t y

/-- The value of the quotient at the interface. -/
theorem weight_seam (y : UnitSphere) : smallBallWeight ε ℓ α rc v ξ ψ N ystar (c).xc y =
    ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2 := by
  have hs := h.isClock.clock_ofShell_seam h.isSlope.smooth h.eps_pos
  have hρ : ballInterfaceRho (E := Space) ε N (ξ rc) y ystar ≠ 0 := by
    unfold ballInterfaceRho
    positivity
  rw [smallBallWeight, hs, localizedBallWeight_eq_interface h.isCutoff
    (by linarith only [h.three_le_seam]), intervalIntegral.integral_same, neg_zero, Real.exp_zero,
    mul_one, mul_div_cancel_right₀ _ hρ]

theorem continuousOn_clock : ContinuousOn clock (smallCollar ε) := fun _ hx =>
  (h.hasDerivAt_clock hx).1.continuousAt.continuousWithinAt

theorem continuous_coefficient : Continuous fun s => radialA α (v (ξ s)) := by
  unfold radialA
  have hvξ := h.isSlope.smooth.continuous.comp h.isClock.smooth.continuous
  exact (continuous_const.sub (continuous_const.mul (hvξ.pow 2))).div
    (continuous_const.sub (hvξ.pow 2)) fun s => (h.isClock.coefficient (ξ s)).1.ne'

/-- The quotient `t / ρ_c` is continuous on the overlap. -/
theorem continuousOn_weight :
    ContinuousOn (uncurry (smallBallWeight ε ℓ α rc v ξ ψ N ystar)) (smallCollar ε ×ˢ univ) := by
  have hγ : Continuous γ := (contDiff_joinedClockRate (ε := ε) (B := radialConjugationB α) (n := 0)
    (contDiff_zero.2 h.isClock.smooth.continuous)
    (contDiff_zero.2 h.continuous_coefficient)).continuous
  have hI : Continuous fun r => ∫ u in r..rc, γ u := by
    have h₁ := intervalIntegral.continuous_primitive (μ := volume) (fun a b => hγ.intervalIntegrable a b) rc
    have h₂ : (fun r => ∫ u in r..rc, γ u) = fun r => -∫ u in rc..r, γ u :=
      funext fun r => intervalIntegral.integral_symm _ _
    rw [h₂]
    exact h₁.neg
  have hρ {f : ℝ × UnitSphere → ℝ} (hf : Continuous f) : Continuous fun z : ℝ × UnitSphere =>
      ballInterfaceRho (E := Space) ε N (f z) z.2 ystar := by
    unfold ballInterfaceRho
    refine Continuous.inv₀ ?_ fun z => by positivity
    exact continuous_const.add (((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul hf))).pow 2).mul (((continuous_subtypeVal.comp
        continuous_snd).sub continuous_const).norm.pow 2))
  have hpos (s : ℝ) (y : Space) : ballInterfaceRho (E := Space) ε N s y ystar ≠ 0 := by
    unfold ballInterfaceRho
    positivity
  let g : ℝ × UnitSphere → ℝ := fun z => ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2 *
    ballInterfaceRho (E := Space) ε N (ξ z.1) z.2 ystar * Real.exp (-(∫ u in z.1..rc, γ u)) /
      ballInterfaceRho (E := Space) ε N (ξ rc) z.2 ystar
  have hg : Continuous g :=
    ((continuous_const.mul (hρ (h.isClock.smooth.continuous.comp continuous_fst))).mul
      (Real.continuous_exp.comp (hI.comp continuous_fst).neg)).div (hρ continuous_const)
        fun z => hpos _ _
  have hc : ContinuousOn (fun z : ℝ × UnitSphere => (clock z.1, z.2)) (smallCollar ε ×ˢ univ) :=
    (h.continuousOn_clock.comp continuousOn_fst
      fun (z : ℝ × UnitSphere) (hz : z ∈ smallCollar ε ×ˢ univ) => hz.1).prodMk continuousOn_snd
  refine (hg.comp_continuousOn hc).congr fun z hz => ?_
  change smallBallWeight ε ℓ α rc v ξ ψ N ystar z.1 z.2 = g (clock z.1, z.2)
  rw [smallBallWeight, localizedBallWeight_eq_interface h.isCutoff (h.clock_facts hz.1).2.1.le]

end SmallBallData

end NLW
