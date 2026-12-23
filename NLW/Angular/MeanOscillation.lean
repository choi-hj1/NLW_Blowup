module

public import NLW.Angular.AngularProjection
public import NLW.Angular.ProfileJets

import NLW.Angular.Generators
import Mathlib.Tactic.NormNum

/-! # Inversion on the radial-oscillatory part of the angular mean

The known right-hand side for the projected velocity is corrected by the slow derivative
of the earlier profile. The fast radial derivative is then inverted at precisely the
zero angular and nonzero radial labels.
-/

public section

open scoped ComplexConjugate

namespace NLW

/-- The modes in the angular mean with nonzero radial label. -/
@[expose] def meanOscillationModes : Set WaveLattice :=
  {q | q.1 = 0 ∧ q.2 ≠ 0}

/-- The sector forcing obtained from the known projected velocity data `r` and
the known slow derivative slice `vκ = ∂κ Vᵢ₋₂`. -/
@[expose] noncomputable def meanOscillationRhs (r vκ : WaveLattice → ℂ) : WaveLattice → ℂ :=
  meanOscillationModes.indicator (r - (2 : ℂ) • vκ)

/-- The radial-oscillatory coefficients of `Fᵢ₋₁` with zero joint constant. -/
@[expose] noncomputable def meanOscillation (d : ℕ) (r vκ : WaveLattice → ℂ) : WaveLattice → ℂ :=
  latticeRadialPrimitive d (meanOscillationRhs r vκ)

/-- On the sector, the forcing is the given velocity minus twice the slow derivative. -/
theorem mean_oscillation_rhs_apply_of_mem {r vκ : WaveLattice → ℂ} {q : WaveLattice}
    (hq : q ∈ meanOscillationModes) : meanOscillationRhs r vκ q = r q - 2 * vκ q :=
  Set.indicator_of_mem hq _

/-- The sector forcing has no coefficients outside the zero-angular, nonzero-radial labels. -/
theorem mean_oscillation_rhs_apply_of_notMem {r vκ : WaveLattice → ℂ} {q : WaveLattice}
    (hq : q ∉ meanOscillationModes) : meanOscillationRhs r vκ q = 0 :=
  Set.indicator_of_notMem hq _

/-- The solution vanishes outside the radial-oscillatory sector. -/
theorem mean_oscillation_apply_of_notMem (d : ℕ) (r vκ : WaveLattice → ℂ) {q : WaveLattice}
    (hq : q ∉ meanOscillationModes) : meanOscillation d r vκ q = 0 := by
  simp only [meanOscillation, latticeRadialPrimitive, mean_oscillation_rhs_apply_of_notMem hq,
    zero_div]

/-- In particular the solution has zero joint constant. -/
@[simp] theorem mean_oscillation_zero (d : ℕ) (r vκ : WaveLattice → ℂ) :
    meanOscillation d r vκ 0 = 0 :=
  mean_oscillation_apply_of_notMem d r vκ (fun h ↦ h.2 rfl)

private theorem quad_value_zero : quadValue 0 = 0 := by
  simp only [quadValue, Prod.fst_zero, Prod.snd_zero, Int.cast_zero, mul_zero, add_zero]

private theorem radial_label_eq_zero_of_quad_value_eq_zero {q : WaveLattice}
    (h : quadValue q.2 = 0) : q.2 = 0 :=
  quad_value_injective (h.trans quad_value_zero.symm)

private theorem mean_oscillation_rhs_eq_zero_of_quad_value_eq_zero (r vκ : WaveLattice → ℂ)
    (q : WaveLattice) (hq : quadValue q.2 = 0) : meanOscillationRhs r vκ q = 0 :=
  mean_oscillation_rhs_apply_of_notMem (fun h ↦ h.2 (radial_label_eq_zero_of_quad_value_eq_zero hq))

/-- Twice the fast radial derivative recovers the corrected and masked data at every mode. -/
theorem two_smul_lattice_axial_derivative_mean_oscillation {d : ℕ} (hd : 0 < d)
    (r vκ : WaveLattice → ℂ) :
    (2 : ℂ) • latticeAxialDerivative d (meanOscillation d r vκ) = meanOscillationRhs r vκ :=
  two_mul_radial_derivative_multiplier_lattice_radial_primitive hd
    (mean_oscillation_rhs_eq_zero_of_quad_value_eq_zero r vκ)

/-- The velocity equation holds at every zero angular, nonzero radial mode. -/
theorem mean_oscillation_recovers_velocity {d : ℕ} (hd : 0 < d)
    (r vκ : WaveLattice → ℂ) {q : WaveLattice} (hq : q ∈ meanOscillationModes) :
    2 * latticeAxialDerivative d (meanOscillation d r vκ) q + 2 * vκ q = r q := by
  have h := congrFun (two_smul_lattice_axial_derivative_mean_oscillation hd r vκ) q
  rw [Pi.smul_apply, smul_eq_mul, mean_oscillation_rhs_apply_of_mem hq] at h
  exact eq_sub_iff_add_eq.mp h

private theorem axial_multiplier_ne_zero {d : ℕ} (hd : 0 < d) {q : WaveLattice}
    (hq : q.2 ≠ 0) : latticeCharDerivativeMultiplier d 0 1 q ≠ 0 := by
  have hfreq : quadValue q.2 / (d : ℝ) ≠ 0 :=
    div_ne_zero (fun h ↦ hq (radial_label_eq_zero_of_quad_value_eq_zero h))
      (Nat.cast_ne_zero.mpr hd.ne')
  simp only [latticeCharDerivativeMultiplier, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero,
    mul_one, zero_sub, Complex.ofReal_neg]
  exact mul_ne_zero Complex.I_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hfreq))

/-- The supported solution of the velocity equation is unique. -/
theorem mean_oscillation_unique {d : ℕ} (hd : 0 < d) {r vκ F : WaveLattice → ℂ}
    (hF : ∀ q ∉ meanOscillationModes, F q = 0)
    (heq : ∀ q ∈ meanOscillationModes, 2 * latticeAxialDerivative d F q + 2 * vκ q = r q) :
    F = meanOscillation d r vκ := by
  funext q
  by_cases hq : q ∈ meanOscillationModes
  · have h := add_right_cancel ((heq q hq).trans (mean_oscillation_recovers_velocity hd r vκ hq).symm)
    rw [latticeAxialDerivative, latticeAxialDerivative] at h
    exact mul_left_cancel₀ (axial_multiplier_ne_zero hd hq.2)
      (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h)
  · rw [hF q hq, mean_oscillation_apply_of_notMem d r vκ hq]

/-- The sector velocity equation has exactly one solution supported on the sector. -/
theorem existsUnique_mean_oscillation {d : ℕ} (hd : 0 < d) (r vκ : WaveLattice → ℂ) :
    ∃! F : WaveLattice → ℂ, (∀ q ∉ meanOscillationModes, F q = 0) ∧
      ∀ q ∈ meanOscillationModes, 2 * latticeAxialDerivative d F q + 2 * vκ q = r q :=
  ⟨meanOscillation d r vκ,
    ⟨fun _ ↦ mean_oscillation_apply_of_notMem d r vκ,
      fun _ ↦ mean_oscillation_recovers_velocity hd r vκ⟩,
    fun _ h ↦ mean_oscillation_unique hd h.1 h.2⟩

/-- The solution depends only on the corrected data on the radial-oscillatory sector. -/
theorem mean_oscillation_congr (d : ℕ) {r vκ r' vκ' : WaveLattice → ℂ}
    (h : ∀ q ∈ meanOscillationModes, r q - 2 * vκ q = r' q - 2 * vκ' q) :
    meanOscillation d r vκ = meanOscillation d r' vκ' := by
  have hRhs : meanOscillationRhs r vκ = meanOscillationRhs r' vκ' := by
    funext q
    by_cases hq : q ∈ meanOscillationModes
    · simpa only [mean_oscillation_rhs_apply_of_mem hq] using h q hq
    · simp only [mean_oscillation_rhs_apply_of_notMem hq]
  unfold meanOscillation
  rw [hRhs]

/-- Rapid input slices give rapid corrected sector data. -/
theorem RapidLattice.mean_oscillation_rhs {r vκ : WaveLattice → ℂ}
    (hr : RapidLattice r) (hvκ : RapidLattice vκ) : RapidLattice (meanOscillationRhs r vκ) := by
  intro j
  refine ((hr.sub (hvκ.smul 2)) j).of_nonneg_of_le
    (fun q ↦ mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _)
      (norm_nonneg _)) (fun q ↦ ?_)
  by_cases hq : q ∈ meanOscillationModes
  · rw [mean_oscillation_rhs_apply_of_mem hq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  · rw [mean_oscillation_rhs_apply_of_notMem hq, norm_zero, mul_zero]
    exact mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _) (norm_nonneg _)

/-- The sector inverse preserves rapid coefficient decay. -/
theorem RapidLattice.mean_oscillation {r vκ : WaveLattice → ℂ}
    (hr : RapidLattice r) (hvκ : RapidLattice vκ) (d : ℕ) : RapidLattice (meanOscillation d r vκ) :=
  (hr.mean_oscillation_rhs hvκ).radial_primitive d

/-- Subtracting the slow derivative and projecting preserve conjugate symmetry. -/
theorem LatticeConjSymmetric.mean_oscillation_rhs {r vκ : WaveLattice → ℂ}
    (hr : LatticeConjSymmetric r) (hvκ : LatticeConjSymmetric vκ) :
    LatticeConjSymmetric (meanOscillationRhs r vκ) := by
  intro q
  have hneg : -q ∈ meanOscillationModes ↔ q ∈ meanOscillationModes := by
    change (-(q.1) = 0 ∧ -(q.2) ≠ 0) ↔ (q.1 = 0 ∧ q.2 ≠ 0)
    simp only [neg_eq_zero, neg_ne_zero]
  by_cases hq : q ∈ meanOscillationModes
  · rw [mean_oscillation_rhs_apply_of_mem hq, mean_oscillation_rhs_apply_of_mem (hneg.mpr hq),
      hr q, hvκ q, map_sub, map_mul, map_ofNat]
  · rw [mean_oscillation_rhs_apply_of_notMem hq,
      mean_oscillation_rhs_apply_of_notMem (fun h ↦ hq (hneg.mp h)), map_zero]

/-- The sector inverse preserves the conjugate symmetry of real fields. -/
theorem LatticeConjSymmetric.mean_oscillation {r vκ : WaveLattice → ℂ}
    (hr : LatticeConjSymmetric r) (hvκ : LatticeConjSymmetric vκ) (d : ℕ) :
    LatticeConjSymmetric (meanOscillation d r vκ) :=
  (hr.mean_oscillation_rhs hvκ).radial_primitive d

/-- Reconstruction of the solution is independent of the angular coordinates. -/
theorem lattice_reconstruct_mean_oscillation_eq (d : ℕ) (r vκ : WaveLattice → ℂ)
    (θ φ : ℝ × ℝ) (x : ℝ) :
    latticeReconstruct d (meanOscillation d r vκ) θ x =
      latticeReconstruct d (meanOscillation d r vκ) φ x := by
  simp only [latticeReconstruct, latticeSeries]
  apply tsum_congr
  intro q
  by_cases hq : q ∈ meanOscillationModes
  · have hzero : q.1 = 0 := hq.1
    simp only [latticeChar, hzero, Prod.fst_zero, Prod.snd_zero, Int.cast_zero, zero_mul, add_zero]
  · simp only [mean_oscillation_apply_of_notMem d r vκ hq, zero_mul]

/-- The reconstructed solution has a radial derivative given by half the
reconstructed sector forcing. -/
theorem hasDerivAt_lattice_reconstruct_mean_oscillation {d : ℕ} (hd : 0 < d)
    {r vκ : WaveLattice → ℂ} (hr : RapidLattice r) (hvκ : RapidLattice vκ)
    (θ : ℝ × ℝ) (x : ℝ) :
    HasDerivAt (latticeReconstruct d (meanOscillation d r vκ) θ)
      (latticeReconstruct d (meanOscillationRhs r vκ) θ x / 2) x :=
  hasDerivAt_lattice_reconstruct_radial_primitive hd (hr.mean_oscillation_rhs hvκ)
    (mean_oscillation_rhs_eq_zero_of_quad_value_eq_zero r vκ) θ x

/-- The reconstructed solution has twice its radial derivative equal to the
reconstruction of the corrected sector forcing. -/
theorem two_mul_deriv_lattice_reconstruct_mean_oscillation {d : ℕ} (hd : 0 < d)
    {r vκ : WaveLattice → ℂ} (hr : RapidLattice r) (hvκ : RapidLattice vκ)
    (θ : ℝ × ℝ) (x : ℝ) :
    2 * deriv (latticeReconstruct d (meanOscillation d r vκ) θ) x =
      latticeReconstruct d (meanOscillationRhs r vκ) θ x :=
  two_mul_deriv_lattice_reconstruct_radial_primitive hd (hr.mean_oscillation_rhs hvκ)
    (mean_oscillation_rhs_eq_zero_of_quad_value_eq_zero r vκ) θ x

/-- The reconstruction of the solution is real for conjugate-symmetric data. -/
theorem im_lattice_reconstruct_mean_oscillation {r vκ : WaveLattice → ℂ}
    (hr : LatticeConjSymmetric r) (hvκ : LatticeConjSymmetric vκ)
    (d : ℕ) (θ : ℝ × ℝ) (x : ℝ) :
    (latticeReconstruct d (meanOscillation d r vκ) θ x).im = 0 :=
  (hr.mean_oscillation hvκ d).im_reconstruct d θ x

/-- The sector inverse preserves all frequency and slow decay weights and all slow jets. -/
theorem RapidProfile.mean_oscillation {a : ℝ} {S : Set (ℝ × ℝ)}
    {r vκ : ProfilePoint → WaveLattice → ℂ} (hr : RapidProfile a S r) (hvκ : RapidProfile a S vκ)
    (d : ℕ) : RapidProfile a S (fun z ↦ meanOscillation d (r z) (vκ z)) :=
  (((hr.sub (hvκ.smul 2)).indicator meanOscillationModes).radial_primitive d)

/-- A rapid earlier profile supplies the required rapid slow time derivative,
including at the initial slow time. -/
theorem RapidProfile.mean_oscillation_of_time_derivative {a : ℝ} {S : Set (ℝ × ℝ)}
    {r V : ProfilePoint → WaveLattice → ℂ} (hr : RapidProfile a S r) (hV : RapidProfile a S V)
    (d : ℕ) : RapidProfile a S
      (fun z ↦ meanOscillation d (r z)
        (fun q ↦ fderivWithin ℝ (fun y ↦ V y q) (profileDomain a) z (1, 0))) :=
  hr.mean_oscillation (hV.directional_derivative (1, 0)) d

end NLW
