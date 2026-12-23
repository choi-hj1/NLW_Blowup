module

public import NLW.Angular.IncidentLine
public import NLW.Angular.LineSuperposition
public import NLW.Angular.PhaseChoice

import Mathlib.Basic.Complex.BigOperators

/-! # The total incident field and its inward primitive

The damped waves are evaluated at the prescribed angles and assembled on the
common resonant lattice. The primitive uses the zero radial mean normalization.
-/

public section

open scoped BigOperators ContDiff

namespace NLW

/-- The total incident field at the prescribed angular and radial phases. -/
@[expose] noncomputable def qIn (N Λ : ℕ) (lam : ℝ × ℝ → ℝ)
    (κ : ℝ) (y θ : ℝ × ℝ) (x : ℝ) : ℝ :=
  ∑ i : AngularIndex N, incidentWave N Λ lam i
    (κ, y, angularPhase (angularLabel N i) (angularOffset N i) θ - angularRadial N Λ i * x)

/-- The sum of the actual shifted circle coefficients on the incident lines. -/
@[expose] noncomputable def incidentCoefficients {N Λ : ℕ} (labels : IncidentLabels N Λ)
    (lam : ℝ × ℝ → ℝ) (κ : ℝ) (y : ℝ × ℝ) (r : WaveLattice) : ℂ :=
  ∑ i : AngularIndex N,
    incidentLineCoefficients labels i (incidentWave N Λ lam i) κ y (angularOffset N i) r

/-- The normalized primitive of the total incident field in the axial variable. -/
@[expose] noncomputable def incidentPrimitive {N Λ : ℕ} (labels : IncidentLabels N Λ)
    (lam : ℝ × ℝ → ℝ) (κ : ℝ) (y : ℝ × ℝ) : (ℝ × ℝ) → ℝ → ℂ :=
  latticeReconstruct labels.d (latticeRadialPrimitive labels.d (incidentCoefficients labels lam κ y))

/-- The total coefficients vanish off the union of the incident lines. -/
theorem support_incident_coefficients_subset_lines {N Λ : ℕ} (labels : IncidentLabels N Λ)
    (lam : ℝ × ℝ → ℝ) (κ : ℝ) (y : ℝ × ℝ) :
    Function.support (incidentCoefficients labels lam κ y) ⊆
      {r | ∃ (i : AngularIndex N) (k : ℤ), k • labels.q i = r} := by
  intro r hr
  by_contra hn
  apply hr
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  exact line_embedding_apply_of_not_mem_range _ (fun ⟨k, hk⟩ ↦ hn ⟨i, k, hk⟩)

/-- Radial integration of the incident coefficients introduces no new modes. -/
theorem support_incident_primitive_coefficients_subset {N Λ : ℕ} (labels : IncidentLabels N Λ)
    (lam : ℝ × ℝ → ℝ) (κ : ℝ) (y : ℝ × ℝ) :
    Function.support (latticeRadialPrimitive labels.d (incidentCoefficients labels lam κ y)) ⊆
      Function.support (incidentCoefficients labels lam κ y) := by
  intro r hr hz
  exact hr (by rw [latticeRadialPrimitive, hz, zero_div])

/-- The field, its coefficients, and the primitive vanish if every backward
characteristic from the slow point starts where the envelope vanishes. -/
theorem incident_series_eq_zero_of_envelope_eq_zero {N Λ : ℕ} (labels : IncidentLabels N Λ)
    {lam : ℝ × ℝ → ℝ} {κ : ℝ} {y : ℝ × ℝ}
    (hz : ∀ i, lam (y - (κ - 1) • incidentVelocity N Λ i) = 0) :
    qIn N Λ lam κ y = 0 ∧ incidentCoefficients labels lam κ y = 0 ∧
      incidentPrimitive labels lam κ y = 0 := by
  have hw (i : AngularIndex N) (z : ℝ) : incidentWave N Λ lam i (κ, y, z) = 0 := by
    simp only [incidentWave, burgWave, incidentAmplitude, hz i, mul_zero, zero_div, zero_mul]
  have hc : incidentCoefficients labels lam κ y = 0 := by
    funext r
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hr : r ∈ Set.range (fun k : ℤ ↦ k • labels.q i)
    · obtain ⟨k, rfl⟩ := hr
      rw [incident_line_coefficients_apply_zsmul, AddCircle.fourierCoeffOn_eq_integral]
      simp only [hw, Complex.ofReal_zero, smul_zero, intervalIntegral.integral_zero]
    · exact line_embedding_apply_of_not_mem_range _ hr
  refine ⟨?_, hc, ?_⟩
  · funext θ x
    exact Finset.sum_eq_zero fun i _ ↦ hw i _
  · funext θ x
    simp only [incidentPrimitive, hc, latticeReconstruct, latticeSeries, latticeRadialPrimitive,
      Pi.zero_apply, zero_div, zero_mul, tsum_zero]

/-- The normalized primitive is the finite sum of the normalized primitives on the
individual incident lines. -/
theorem incident_primitive_eq_sum {N Λ : ℕ} (hN : 0 < N) (hΛ : 4 ≤ Λ)
    {δ : ℝ} {lam : ℝ × ℝ → ℝ}
    (hQ : ∀ i, IsIncidentWave N (Λ : ℝ) δ lam i (incidentWave N Λ lam i))
    {κ : ℝ} (hκ : 1 - δ ≤ κ) (y θ : ℝ × ℝ) (x : ℝ) :
    let labels := incidentLabels hN hΛ
    incidentPrimitive labels lam κ y θ x =
      ∑ i : AngularIndex N, latticeReconstruct labels.d (latticeRadialPrimitive labels.d
        (incidentLineCoefficients labels i (incidentWave N Λ lam i) κ y (angularOffset N i))) θ x := by
  exact lattice_reconstruct_radial_primitive_finset_sum
    (fun i _ ↦ ((hQ i).resonant_line hN hΛ hκ y (angularOffset N i)).1) _ θ x

/-- At each slow point of the common slab, the total incident field is exactly its
rapid lattice reconstruction. Its normalized primitive is real and rapid, is
annihilated by the inward principal operator, and recovers the incident field
under twice axial differentiation. -/
theorem incident_series_of_is_incident_wave {N Λ : ℕ} (hN : 0 < N) (hΛ : 4 ≤ Λ)
    {δ : ℝ} {lam : ℝ × ℝ → ℝ}
    (hQ : ∀ i, IsIncidentWave N (Λ : ℝ) δ lam i (incidentWave N Λ lam i))
    {κ : ℝ} (hκ : 1 - δ ≤ κ) (y : ℝ × ℝ) :
    let labels := incidentLabels hN hΛ
    let c := incidentCoefficients labels lam κ y
    let F := incidentPrimitive labels lam κ y
    RapidLattice c ∧ LatticeConjSymmetric c ∧
      Function.support c ⊆
        {r | latticeInwardSymbol labels.P labels.d Λ r = 0 ∧ r.1 ≠ 0 ∧ quadValue r.2 ≠ 0} ∧
      (∀ θ x, latticeReconstruct labels.d c θ x = (qIn N Λ lam κ y θ x : ℂ)) ∧
      RapidLattice (latticeRadialPrimitive labels.d c) ∧
      LatticeConjSymmetric (latticeRadialPrimitive labels.d c) ∧
      (∀ θ x, (F θ x).im = 0) ∧
      latticePrincipalOperator labels.P Λ F = 0 ∧
      (∀ θ x, 2 * deriv (F θ) x = (qIn N Λ lam κ y θ x : ℂ)) := by
  let labels := incidentLabels hN hΛ
  let c (i : AngularIndex N) :=
    incidentLineCoefficients labels i (incidentWave N Λ lam i) κ y (angularOffset N i)
  have hl (i : AngularIndex N) := (hQ i).resonant_line hN hΛ hκ y (angularOffset N i)
  have hs (i : AngularIndex N) : Function.support (c i) ⊆
      {r | latticeInwardSymbol labels.P labels.d Λ r = 0 ∧ r.1 ≠ 0 ∧ quadValue r.2 ≠ 0} := by
    intro r hr
    obtain ⟨hres, ha⟩ := (hl i).2.2.1 hr
    exact ⟨hres, ha, fun hz ↦ hr ((hl i).2.2.2.1 r hz)⟩
  obtain ⟨hr, hc, hsupport, hsum, _, hpr, hpc, _, hreal, hA, hderiv⟩ :=
    resonant_wave_superposition labels.d_pos c (fun i ↦ (hl i).1) (fun i ↦ (hl i).2.1) hs
  have hphase (θ : ℝ × ℝ) (x : ℝ) :
      ∑ i, latticeReconstruct labels.d (c i) θ x = (qIn N Λ lam κ y θ x : ℂ) := by
    rw [qIn, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (hl i).2.2.2.2.1 θ x
  refine ⟨hr, hc, hsupport, fun θ x ↦ (hsum θ x).trans (hphase θ x), hpr, hpc,
    hreal, hA, fun θ x ↦ ?_⟩
  have hx := hderiv θ x
  rw [hphase θ x] at hx
  have hF : HasDerivAt (incidentPrimitive labels lam κ y θ) (qIn N Λ lam κ y θ x / 2 : ℂ) x :=
    hx
  change 2 * deriv (incidentPrimitive labels lam κ y θ) x = (qIn N Λ lam κ y θ x : ℂ)
  rw [hF.deriv, mul_comm (2 : ℂ), div_mul_cancel₀ _ two_ne_zero]

/-- The prescribed amplitude and the exact frequency bounds give a single common
slab, chosen before the envelope, on which the incident series and its primitive
satisfy the inward equations. -/
theorem exists_incident_series {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ δ > (0 : ℝ), ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam →
      (∀ y, lam y ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i, IsIncidentWave N (Λ : ℝ) δ lam i (incidentWave N Λ lam i)) ∧
      ∀ κ : ℝ, 1 - δ ≤ κ → ∀ y : ℝ × ℝ,
        let labels := incidentLabels ((by decide : 0 < (56033280 : ℕ)).trans_le hN) hΛ
        let c := incidentCoefficients labels lam κ y
        let F := incidentPrimitive labels lam κ y
        RapidLattice c ∧ LatticeConjSymmetric c ∧
          Function.support c ⊆
            {r | latticeInwardSymbol labels.P labels.d Λ r = 0 ∧ r.1 ≠ 0 ∧ quadValue r.2 ≠ 0} ∧
          (∀ θ x, latticeReconstruct labels.d c θ x = (qIn N Λ lam κ y θ x : ℂ)) ∧
          RapidLattice (latticeRadialPrimitive labels.d c) ∧
          LatticeConjSymmetric (latticeRadialPrimitive labels.d c) ∧
          (∀ θ x, (F θ x).im = 0) ∧
          latticePrincipalOperator labels.P Λ F = 0 ∧
          (∀ θ x, 2 * deriv (F θ) x = (qIn N Λ lam κ y θ x : ℂ)) := by
  obtain ⟨δ, hδ, hfamily⟩ := exists_incident_wave_family (Nat.cast_le.mpr hΛ) hN
  refine ⟨δ, hδ, fun lam hdiff hrange ↦ ?_⟩
  have hQ := hfamily lam hdiff hrange
  exact ⟨hQ, fun _ hκ y ↦ incident_series_of_is_incident_wave
    ((by decide : 0 < (56033280 : ℕ)).trans_le hN) hΛ hQ hκ y⟩

end NLW
