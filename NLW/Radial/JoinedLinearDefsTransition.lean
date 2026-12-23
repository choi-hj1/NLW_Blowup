module

public import NLW.Radial.JoinedLinearDefsBallField
public import NLW.Radial.JoinedLinearDefsRates
import all NLW.Radial.JoinedHighOrderActualFields
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The derivatives of the outer representation of a field

Proposition 5.8, step 2 of the proof (the two representations on the overlap). On `clampInterval`,
near the interface, the radial derivative of the outer representation `F = T f` is a combination of
the outer representations of `f, ∂_τ f` and `Y · ∂_Y f` (`radial_transition_apply`). The torus
derivatives and the rotations commute with `T` (`letter_transition`). No bound of jets is proved
here; the comparison of jets of order `k` on compact sets is in
`NLW.Radial.JoinedLinearDefsCompare`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- The radial derivative along a line. -/
theorem hasDerivAt_joinedSmoothRadial (u : Smooth) (x : ℝ) (y : Cell) :
    HasDerivAt (fun x => (u : Outer → ℝ) (x, y)) ((joinedSmoothRadial u : Outer → ℝ) (x, y)) x := by
  have h₁ := ((joinedSmoothAlgebra_contDiff u).differentiable (by simp) (x, y)).hasFDerivAt
  have h₂ : HasDerivAt (fun x : ℝ => ((x, y) : Outer)) ((1 : ℝ), (0 : Cell)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  refine (h₁.comp_hasDerivAt x h₂).congr_deriv ?_
  change _ = fderiv ℝ (u : Outer → ℝ) (x, y) ((1, 0) + 0)
  rw [add_zero]

namespace JoinedParams

variable (q : JoinedParams)

/-- The point of the ball which corresponds to a point of the outer interval. -/
@[expose] noncomputable def outerPoint (z : Outer) : Cell :=
  (z.2.1 + q.phase z.1 • q.Ω, q.radius z.1 • z.2.2)

theorem continuous_outerPoint : Continuous q.outerPoint :=
  ((continuous_fst.comp continuous_snd).add ((q.contDiff_phase.continuous.comp
    continuous_fst).smul continuous_const)).prodMk ((q.contDiff_radius.continuous.comp
      continuous_fst).smul (continuous_snd.comp continuous_snd))

theorem transition_eq (f : Ball) (z : Outer) :
    (q.transition f : Outer → ℝ) z = q.amplitude z.1 * (f : Cell → ℝ) (q.outerPoint z) := rfl

section RadialSmooth

private theorem contDiff_comp_xi {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Ioi 0)) :
    ContDiff ℝ ∞ fun x => g (q.xi x) := hg.comp_contDiff q.contDiff_xi q.xi_pos

private theorem contDiff_step : ContDiff ℝ ∞ fun x => q.ε / (2 * q.kappa x) :=
  contDiff_const.div (contDiff_const.mul q.contDiff_kappa) fun x =>
    (mul_pos two_pos (q.kappa_pos x)).ne'

private theorem contDiffOn_coth :
    ContDiffOn ℝ ∞ (fun u => Real.cosh u / Real.sinh u) (Ioi 0) :=
  Real.contDiff_cosh.contDiffOn.div Real.contDiff_sinh.contDiffOn fun _ hu =>
    (Real.sinh_pos_iff.2 hu).ne'

theorem contDiff_amplitudeRate : ContDiff ℝ ∞ fun x => -(q.ε / (2 * q.kappa x)) *
    ((Real.cosh (q.xi x) / Real.sinh (q.xi x) - radialConjugationB q.α) /
      radialA q.α (q.v (q.xi x))) :=
  q.contDiff_step.neg.mul (q.contDiff_comp_xi (g := fun u => (Real.cosh u / Real.sinh u -
    radialConjugationB q.α) / radialA q.α (q.v u)) ((contDiffOn_coth.sub contDiffOn_const).div
      q.contDiff_radialA.contDiffOn fun u _ => (q.coefficient_bounds u).2.1.ne'))

theorem contDiff_phaseRate : ContDiff ℝ ∞ fun x => q.ε / (2 * q.kappa x) *
    (((1 + 2 * q.α) * q.v (q.xi x) - Real.sqrt (1 + 2 * q.α)) / radialA q.α (q.v (q.xi x))) :=
  q.contDiff_step.mul (q.contDiff_comp_xi (g := fun u => ((1 + 2 * q.α) * q.v u -
    Real.sqrt (1 + 2 * q.α)) / radialA q.α (q.v u)) (((contDiff_const.mul q.slope.smooth).sub
      contDiff_const).contDiffOn.div q.contDiff_radialA.contDiffOn
        fun u _ => (q.coefficient_bounds u).2.1.ne'))

theorem contDiff_radiusRate : ContDiff ℝ ∞ fun x => -(q.ε / (2 * q.kappa x)) *
    (Real.cosh (q.xi x) / Real.sinh (q.xi x)) :=
  q.contDiff_step.neg.mul (q.contDiff_comp_xi contDiffOn_coth)

theorem contDiff_radiusRate_inv : ContDiff ℝ ∞ fun x => -(2 * q.kappa x / q.ε) *
    (Real.sinh (q.xi x) / Real.cosh (q.xi x)) :=
  ((contDiff_const.mul q.contDiff_kappa).div_const _).neg.mul
    ((Real.contDiff_sinh.comp q.contDiff_xi).div (Real.contDiff_cosh.comp q.contDiff_xi)
      fun _ => (Real.cosh_pos _).ne')

end RadialSmooth

/-- The logarithmic derivative of the amplitude. -/
@[expose] noncomputable def amplitudeRate : Smooth := joinedSmoothRadialFunction _ q.contDiff_amplitudeRate

/-- The derivative of the phase in the units of `∂_τ`. -/
@[expose] noncomputable def phaseRate : Smooth := joinedSmoothRadialFunction _ q.contDiff_phaseRate

/-- The logarithmic derivative of the radius. -/
@[expose] noncomputable def radiusRate : Smooth := joinedSmoothRadialFunction _ q.contDiff_radiusRate

/-- The inverse of the logarithmic derivative of the radius. -/
@[expose] noncomputable def radiusRateInv : Smooth :=
  joinedSmoothRadialFunction _ q.contDiff_radiusRate_inv

theorem radiusRateInv_mul (u : Smooth) : q.radiusRateInv * (q.radiusRate * u) = u :=
  Subtype.ext <| funext fun z => by
    have h₁ := (q.kappa_pos z.1).ne'
    have h₂ := q.eps_pos.ne'
    have h₃ := (Real.sinh_pos_iff.2 (q.xi_pos z.1)).ne'
    have h₄ := (Real.cosh_pos (q.xi z.1)).ne'
    change -(2 * q.kappa z.1 / q.ε) * (Real.sinh (q.xi z.1) / Real.cosh (q.xi z.1)) *
      (-(q.ε / (2 * q.kappa z.1)) * (Real.cosh (q.xi z.1) / Real.sinh (q.xi z.1)) *
        (u : Outer → ℝ) z) = _
    field_simp

/-- The radial derivative of the outer representation, as a function of the ball point. -/
theorem radial_transition_apply (f : Ball) {z : Outer} (hz : z.1 ∈ q.clampInterval) :
    (joinedSmoothRadial (q.transition f) : Outer → ℝ) z =
      ((q.amplitudeRate * q.transition f + q.phaseRate * q.transition (ballTimeField q.ε q.Ω f) +
        q.radiusRate * q.transition (ballEulerField f) : Smooth) : Outer → ℝ) z := by
  obtain ⟨x, Θ, y⟩ := z
  change x ∈ q.clampInterval at hz
  have hf := ((joinedSmoothAlgebra_contDiff f).differentiable (by simp)
    (q.outerPoint (x, Θ, y))).hasFDerivAt
  have h₁ := ((hasDerivAt_phase hz).smul_const q.Ω).const_add Θ
  have h₂ := (hasDerivAt_radius hz).smul_const y
  have h₃ : HasDerivAt (fun x => q.outerPoint (x, Θ, y)) _ x := HasDerivAt.prodMk h₁ h₂
  have h := (hasDerivAt_amplitude hz).mul (hf.comp_hasDerivAt x h₃)
  refine (hasDerivAt_joinedSmoothRadial (q.transition f) x (Θ, y)).unique (h.congr_deriv ?_)
  set L := fderiv ℝ (f : Cell → ℝ) (q.outerPoint (x, Θ, y)) with hL
  have hD : (q.transition (ballTimeField q.ε q.Ω f) : Outer → ℝ) (x, Θ, y) =
      q.amplitude x * L ((q.ε⁻¹ • q.Ω, 0) + 0) := rfl
  have hE : (q.transition (ballEulerField f) : Outer → ℝ) (x, Θ, y) =
      q.amplitude x * L (0 + (0, q.radius x • y)) := rfl
  change _ = -(q.ε / (2 * q.kappa x)) * ((Real.cosh (q.xi x) / Real.sinh (q.xi x) -
      radialConjugationB q.α) / radialA q.α (q.v (q.xi x))) *
        (q.amplitude x * (f : Cell → ℝ) (q.outerPoint (x, Θ, y))) +
    q.ε / (2 * q.kappa x) * (((1 + 2 * q.α) * q.v (q.xi x) - Real.sqrt (1 + 2 * q.α)) /
      radialA q.α (q.v (q.xi x))) * (q.transition (ballTimeField q.ε q.Ω f) : Outer → ℝ) (x, Θ, y) +
    -(q.ε / (2 * q.kappa x)) * (Real.cosh (q.xi x) / Real.sinh (q.xi x)) *
      (q.transition (ballEulerField f) : Outer → ℝ) (x, Θ, y)
  rw [hD, hE, add_zero, zero_add]
  set p := ((1 + 2 * q.α) * q.v (q.xi x) - Real.sqrt (1 + 2 * q.α)) / radialA q.α (q.v (q.xi x))
  have hsplit : (((1 / (2 * q.kappa x) * p) • q.Ω,
      (-(q.ε / (2 * q.kappa x)) * Real.cosh (q.xi x)) • y) : Cell) =
        (q.ε / (2 * q.kappa x) * p) • ((q.ε⁻¹ • q.Ω, 0) : Cell) +
          (-(q.ε / (2 * q.kappa x)) * (Real.cosh (q.xi x) / Real.sinh (q.xi x))) •
            ((0, q.radius x • y) : Cell) := by
    have h₁ := q.eps_pos.ne'
    have h₃ := (Real.sinh_pos_iff.2 (q.xi_pos x)).ne'
    refine Prod.ext ?_ ?_
    · change (1 / (2 * q.kappa x) * p) • q.Ω = (q.ε / (2 * q.kappa x) * p) • q.ε⁻¹ • q.Ω +
        (-(q.ε / (2 * q.kappa x)) * (Real.cosh (q.xi x) / Real.sinh (q.xi x))) • (0 : ℝ × ℝ)
      rw [smul_zero, add_zero, smul_smul]
      congr 1
      field_simp
    · change (-(q.ε / (2 * q.kappa x)) * Real.cosh (q.xi x)) • y = (q.ε / (2 * q.kappa x) * p) •
        (0 : Space) + (-(q.ε / (2 * q.kappa x)) * (Real.cosh (q.xi x) / Real.sinh (q.xi x))) •
          Real.sinh (q.xi x) • y
      rw [smul_zero, zero_add, smul_smul]
      congr 1
      field_simp
  rw [hsplit, map_add, map_smul, map_smul]
  simp only [smul_eq_mul, Function.comp_apply]
  change _ * (f : Cell → ℝ) (q.outerPoint (x, Θ, y)) + _ = _
  ring

theorem radial_transition_eventuallyEq (f : Ball) {z : Outer} (hz : z.1 ∈ q.clampInterval) :
    (joinedSmoothRadial (q.transition f) : Outer → ℝ) =ᶠ[𝓝 z]
      ((q.amplitudeRate * q.transition f + q.phaseRate * q.transition (ballTimeField q.ε q.Ω f) +
        q.radiusRate * q.transition (ballEulerField f) : Smooth) : Outer → ℝ) :=
  (continuousAt_fst.eventually (q.isOpen_clampInterval.mem_nhds hz)).mono fun _ hw =>
    q.radial_transition_apply f hw

theorem letter_transition (j : Letters) (f : Ball) : joinedSmoothLetter q.S j (q.transition f) =
    q.transition (joinedBallLetter q.S j f) :=
  joinedSmoothLetter_transition _ _ _ _ _ _ _

end JoinedParams

end NLW
