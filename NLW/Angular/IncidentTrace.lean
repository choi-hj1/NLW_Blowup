module

public import NLW.Angular.IncidentSeries
public import NLW.Angular.Second

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

/-! # The incident trace at `κ = 1`

At zero fast radial phase the incident field is the time derivative of the
prescribed potential. Its fast radial derivative is minus one quarter of the
planar angular Laplacian of that potential.
-/

public section

open scoped BigOperators ContDiff

namespace NLW

/-- At `κ = 1`, the cosine initial data and the affine incident phase give
the axial derivative of a single incident mode at every fast radial point. -/
theorem IsIncidentWave.hasDerivAt_initial_radial {N : ℕ} {Λ δ : ℝ}
    {lam : ℝ × ℝ → ℝ} {i : AngularIndex N} {Q : ℝ × (ℝ × ℝ) × ℝ → ℝ}
    (hQ : IsIncidentWave N Λ δ lam i Q) (y θ : ℝ × ℝ) (x : ℝ) :
    HasDerivAt
      (fun w => Q (1, y,
        angularPhase (angularLabel N i) (angularOffset N i) θ - angularRadial N Λ i * w))
      (incidentAmplitude N Λ lam y * angularRadial N Λ i *
        Real.sin (angularPhase (angularLabel N i) (angularOffset N i) θ -
          angularRadial N Λ i * x)) x := by
  have hphase := (hasDerivAt_const_mul (x := x) (angularRadial N Λ i)).const_sub
    (angularPhase (angularLabel N i) (angularOffset N i) θ)
  have h := hphase.cos.const_mul (incidentAmplitude N Λ lam y)
  simp_rw [hQ.2.2.1]
  convert h using 1
  ring

/-- The incident trace is the time derivative of the prescribed angular potential,
with the envelope evaluated at the fixed slow point. -/
theorem qIn_one_zero {N Λ : ℕ} (hN : 1 ≤ N) {δ : ℝ} {lam : ℝ × ℝ → ℝ}
    (hQ : ∀ i, IsIncidentWave N (Λ : ℝ) δ lam i (incidentWave N Λ lam i))
    (y θ : ℝ × ℝ) :
    qIn N Λ lam 1 y θ 0 =
      fderiv ℝ (angularPotential N (incidentAmplitude N Λ lam y)) θ (angularTime N) := by
  rw [fderiv_angularPotential_time hN]
  simp only [qIn, mul_zero, sub_zero, angularSource]
  exact Finset.sum_congr rfl fun i _ => (hQ i).2.2.1 y _

/-- At the matching point `(κ, x) = (1, 0)`, the actual axial derivative of
the incident field is `Z = -𝒦² Q / 4`. -/
theorem hasDerivAt_qIn_one_zero {N Λ : ℕ} {δ : ℝ} {lam : ℝ × ℝ → ℝ}
    (hQ : ∀ i, IsIncidentWave N (Λ : ℝ) δ lam i (incidentWave N Λ lam i))
    (y θ : ℝ × ℝ) :
    let Q := angularPotential N (incidentAmplitude N Λ lam y)
    HasDerivAt (qIn N Λ lam 1 y θ)
      (-(angularSecond Q (angularX N Λ) θ + angularSecond Q (angularY N Λ) θ) / 4) 0 := by
  dsimp only
  rw [angularSecond_angularPotential_planar, angularLaplacian, ← Finset.sum_neg_distrib,
    Finset.sum_div]
  unfold qIn
  have hsum : (∑ i : AngularIndex N,
        -(-4 * incidentAmplitude N Λ lam y * angularRadial N Λ i * angularSin N i θ) / 4) =
      ∑ i : AngularIndex N,
        incidentAmplitude N Λ lam y * angularRadial N Λ i * angularSin N i θ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum]
  refine HasDerivAt.fun_sum (fun i _ => ?_)
  simpa only [mul_zero, sub_zero, angularSin] using (hQ i).hasDerivAt_initial_radial y θ 0

/-- The axial derivative of the incident trace, expressed using `deriv`. -/
theorem deriv_qIn_one_zero {N Λ : ℕ} {δ : ℝ} {lam : ℝ × ℝ → ℝ}
    (hQ : ∀ i, IsIncidentWave N (Λ : ℝ) δ lam i (incidentWave N Λ lam i))
    (y θ : ℝ × ℝ) :
    let Q := angularPotential N (incidentAmplitude N Λ lam y)
    deriv (qIn N Λ lam 1 y θ) 0 =
      -(angularSecond Q (angularX N Λ) θ + angularSecond Q (angularY N Λ) θ) / 4 :=
  (hasDerivAt_qIn_one_zero hQ y θ).deriv

/-- One incident slab, fixed before the envelope, supports the incident family
and both matching identities at every slow point and angular phase. -/
theorem exists_incident_trace {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ δ > (0 : ℝ), ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam →
      (∀ y, lam y ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i, IsIncidentWave N (Λ : ℝ) δ lam i (incidentWave N Λ lam i)) ∧
      ∀ y θ : ℝ × ℝ,
        let Q := angularPotential N (incidentAmplitude N Λ lam y)
        qIn N Λ lam 1 y θ 0 = fderiv ℝ Q θ (angularTime N) ∧
        HasDerivAt (qIn N Λ lam 1 y θ)
          (-(angularSecond Q (angularX N Λ) θ + angularSecond Q (angularY N Λ) θ) / 4) 0 := by
  obtain ⟨δ, hδ, hfamily⟩ := exists_incident_wave_family (Nat.cast_le.mpr hΛ) hN
  refine ⟨δ, hδ, fun lam hdiff hrange => ?_⟩
  have hQ := hfamily lam hdiff hrange
  have hN₁ : 1 ≤ N := (by decide : 1 ≤ (56033280 : ℕ)).trans hN
  exact ⟨hQ, fun y θ => ⟨qIn_one_zero hN₁ hQ y θ, hasDerivAt_qIn_one_zero hQ y θ⟩⟩

end NLW
