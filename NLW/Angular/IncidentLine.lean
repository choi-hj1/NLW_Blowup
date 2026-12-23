module

public import NLW.Angular.IncidentLabels
public import NLW.Angular.LineWave
public import NLW.Angular.Mean

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Lattice coefficients of an incident wave

At a fixed slow point, the shifted angular profile lifts to its resonant lattice line.
The normalized radial primitive solves the homogeneous inward principal equation.
-/

public section

open scoped ContDiff Interval

namespace NLW

/-- The shifted angular slice of an incident wave is smooth at every slow point of the
closed slab, including its left endpoint. -/
theorem IsIncidentWave.contDiff_angle_shift {N : ℕ} {Λ δ : ℝ}
    {lam : ℝ × ℝ → ℝ} {i : AngularIndex N} {Q : ℝ × (ℝ × ℝ) × ℝ → ℝ}
    (hQ : IsIncidentWave N Λ δ lam i Q) {κ : ℝ} (hκ : 1 - δ ≤ κ)
    (y : ℝ × ℝ) (φ : ℝ) : ContDiff ℝ ∞ (fun t : ℝ ↦ Q (κ, y, t + φ)) := by
  have hslice : ContDiff ℝ ∞ (fun t : ℝ ↦ (κ, y, t + φ)) :=
    contDiff_const.prodMk (contDiff_const.prodMk (contDiff_id.add contDiff_const))
  rw [← contDiffOn_univ]
  exact hQ.1.comp hslice.contDiffOn (fun _ _ ↦ hκ)

/-- At each slow point, take the actual circle coefficients of the shifted angle profile
and extend them by zero off the integer multiples of the incident generator. -/
@[expose] noncomputable def incidentLineCoefficients {N Λ : ℕ} (labels : IncidentLabels N Λ)
    (i : AngularIndex N) (Q : ℝ × (ℝ × ℝ) × ℝ → ℝ) (κ : ℝ) (y : ℝ × ℝ) (φ : ℝ) :
    WaveLattice → ℂ :=
  lineWaveCoefficients (labels.q i) (fun t : ℝ ↦ (Q (κ, y, t + φ) : ℂ))

/-- On the incident line, the coefficient at the `k`th multiple is the `k`th Fourier
coefficient of the shifted angular slice. -/
theorem incident_line_coefficients_apply_zsmul {N Λ : ℕ} (labels : IncidentLabels N Λ)
    (i : AngularIndex N) (Q : ℝ × (ℝ × ℝ) × ℝ → ℝ) (κ : ℝ) (y : ℝ × ℝ) (φ : ℝ) (k : ℤ) :
    incidentLineCoefficients labels i Q κ y φ (k • labels.q i) =
      AddCircle.fourierCoeffOn Real.two_pi_pos (fun t : ℝ ↦ (Q (κ, y, t + φ) : ℂ)) k :=
  line_wave_coefficients_apply_zsmul (labels.angular_ne_zero i) _ k

/-- The shifted generator phase agrees with the incident angular phase minus its radial part. -/
theorem IncidentLabels.wave_lattice_phase_add_eq {N Λ : ℕ} (labels : IncidentLabels N Λ)
    (i : AngularIndex N) (θ : ℝ × ℝ) (x φ : ℝ) :
    waveLatticePhase labels.d θ x (labels.q i) + φ =
      angularPhase (angularLabel N i) φ θ - angularRadial N Λ i * x := by
  rw [waveLatticePhase, labels.radial_eq i, labels.angular_eq i, angularPhase, sub_add_eq_add_sub]

/-- For any incident wave at a fixed slow point of the closed slab, the actual shifted
line coefficients are rapid and conjugate-symmetric, with support on nonzero angular
resonances. They recover the incident wave at its phase, and their normalized radial
primitive is annihilated by the inward principal operator and recovers the wave under
twice radial differentiation. -/
theorem IsIncidentWave.resonant_line {N Λ : ℕ} (hN : 0 < N) (hΛ : 4 ≤ Λ)
    {δ : ℝ} {lam : ℝ × ℝ → ℝ} {i : AngularIndex N} {Q : ℝ × (ℝ × ℝ) × ℝ → ℝ}
    (hQ : IsIncidentWave N (Λ : ℝ) δ lam i Q) {κ : ℝ} (hκ : 1 - δ ≤ κ)
    (y : ℝ × ℝ) (φ : ℝ) :
    let labels := incidentLabels hN hΛ
    let c := incidentLineCoefficients labels i Q κ y φ
    let F := latticeReconstruct labels.d (latticeRadialPrimitive labels.d c)
    RapidLattice c ∧ LatticeConjSymmetric c ∧
      Function.support c ⊆ {r | latticeInwardSymbol labels.P labels.d Λ r = 0 ∧ r.1 ≠ 0} ∧
      (∀ r, quadValue r.2 = 0 → c r = 0) ∧
      (∀ θ x, latticeReconstruct labels.d c θ x =
        (Q (κ, y, angularPhase (angularLabel N i) φ θ - angularRadial N Λ i * x) : ℂ)) ∧
      latticePrincipalOperator labels.P Λ F = 0 ∧
      (∀ θ x, 2 * deriv (F θ) x =
        (Q (κ, y, angularPhase (angularLabel N i) φ θ - angularRadial N Λ i * x) : ℂ)) := by
  let labels := incidentLabels hN hΛ
  obtain ⟨hp, hmean⟩ := hQ.2.2.2.1 κ hκ y
  have hsmooth : ContDiff ℝ ∞ (fun t : ℝ ↦ (Q (κ, y, t + φ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hQ.contDiff_angle_shift hκ y φ)
  have hshift : Function.Periodic (fun t : ℝ ↦ (Q (κ, y, t + φ) : ℂ)) (2 * Real.pi) := by
    intro t
    change (Q (κ, y, t + 2 * Real.pi + φ) : ℂ) = (Q (κ, y, t + φ) : ℂ)
    rw [add_right_comm t (2 * Real.pi) φ]
    exact congrArg Complex.ofReal (hp (t + φ))
  have hshiftMean : (∫ t in (0 : ℝ)..(2 * Real.pi), (Q (κ, y, t + φ) : ℂ)) = 0 := by
    have htranslate : (∫ t in φ..(2 * Real.pi + φ), Q (κ, y, t)) = 0 := by
      simpa only [add_comm (2 * Real.pi) φ, zero_add, hmean] using hp.intervalIntegral_add_eq φ 0
    rw [intervalIntegral.integral_ofReal,
      intervalIntegral.integral_comp_add_right (fun t : ℝ ↦ Q (κ, y, t)) φ,
      zero_add, htranslate, Complex.ofReal_zero]
  have hΛpos : 0 < Λ := (by decide : 0 < (4 : ℕ)).trans_le hΛ
  simpa only [incidentLineCoefficients, labels.wave_lattice_phase_add_eq i] using
    (resonant_line_wave labels.P_pos labels.d_pos hΛpos
      (labels.angular_ne_zero i) (labels.inward_symbol_eq_zero i)
      hsmooth hshift (fun _ ↦ Complex.ofReal_im _) hshiftMean)

end NLW
