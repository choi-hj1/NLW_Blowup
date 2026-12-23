module

public import NLW.Angular.LayerFastInverse
public import NLW.Angular.ProfileDivision
public import NLW.Angular.ProfileSeminorm
public import NLW.Angular.ProfileSpectralOperators

/-! # Normalized fast temporal inversion on slow profiles

The departure-layer temporal primitive acts on the full angular–axial lattice.
Its normalization removes precisely the zero angular labels. The small divisor
costs one lattice weight at every slow jet order.
-/

public section

namespace NLW.SlowProfile

noncomputable section

variable {a : ℝ}

/-- The normalized fast temporal inverse on the full angular–axial coefficient profiles. -/
@[expose] def fastTemporalInverse (P : ℕ) : SlowProfile a →ₗ[ℚ] SlowProfile a :=
  multiplierLinearMap (C := (P : ℝ)) (k := 1) (latticeTemporalPrimitive P 1) fun q ↦ by
    rw [pow_one]
    exact norm_lattice_temporal_primitive_one_le P q

/-- Each slice of the profile inverse is the lattice temporal primitive. -/
@[simp] theorem fastTemporalInverse_apply (P : ℕ) (f : SlowProfile a)
    (z : profileDomain a) (q : WaveLattice) :
    fastTemporalInverse P f z q = latticeTemporalPrimitive P (f z) q := by
  rw [fastTemporalInverse, multiplierLinearMap_apply]
  simp only [latticeTemporalPrimitive, Pi.one_apply, div_eq_inv_mul, mul_one]

/-- The temporal inverse has zero angular mean at every axial frequency. -/
@[simp] theorem angularMean_fastTemporalInverse (P : ℕ) (f : SlowProfile a) :
    angularMean (fastTemporalInverse P f) = 0 := by
  apply ext
  intro z q
  rw [angularMean_apply, fastTemporalInverse_apply, zero_apply]
  by_cases hq : q.1 = 0
  · rw [ite_eq_left hq, lattice_temporal_primitive_eq_zero P (f z) hq]
  · rw [ite_eq_right hq]

/-- Temporal differentiation after inversion recovers the angularly oscillatory part. -/
theorem fastTemporalDerivation_fastTemporalInverse {P : ℕ} (hP : 0 < P)
    (f : SlowProfile a) :
    fastTemporalDerivation P (fastTemporalInverse P f) = f - angularMean f := by
  apply ext
  intro z q
  change fastTemporalDerivation P (fastTemporalInverse P f) z q =
    f z q - angularMean f z q
  rw [fastTemporalDerivation_apply, fastTemporalInverse_apply, angularMean_apply]
  exact temporal_multiplier_lattice_temporal_primitive hP (f z) q

/-- Inversion after temporal differentiation recovers the same oscillatory part. -/
theorem fastTemporalInverse_fastTemporalDerivation {P : ℕ} (hP : 0 < P)
    (f : SlowProfile a) :
    fastTemporalInverse P (fastTemporalDerivation P f) = f - angularMean f := by
  rw [← fastTemporalDerivation_fastTemporalInverse hP f]
  apply ext
  intro z q
  simp only [fastTemporalInverse, multiplierLinearMap_apply, fastTemporalDerivation_apply,
    mul_left_comm]

/-- On angular-mean-zero profiles the normalized primitive is a right inverse. -/
theorem fastTemporalDerivation_fastTemporalInverse_of_angularMean_eq_zero {P : ℕ}
    (hP : 0 < P) (f : SlowProfile a) (hf : angularMean f = 0) :
    fastTemporalDerivation P (fastTemporalInverse P f) = f := by
  rw [fastTemporalDerivation_fastTemporalInverse hP, hf, sub_zero]

/-- The fast solvability condition of layer iteration holds in the slow profile algebra. -/
theorem exists_fastTemporalDerivation_eq_of_angularMean_eq_zero {P : ℕ} (hP : 0 < P)
    (f : SlowProfile a) (hf : angularMean f = 0) :
    ∃ w : SlowProfile a, fastTemporalDerivation P w = f :=
  ⟨fastTemporalInverse P f, fastTemporalDerivation_fastTemporalInverse_of_angularMean_eq_zero hP f hf⟩

/-- A source of zero angular mean has a unique primitive of zero angular mean. -/
theorem existsUnique_fastTemporalDerivation_eq_of_angularMean_eq_zero {P : ℕ} (hP : 0 < P)
    (f : SlowProfile a) (hf : angularMean f = 0) :
    ∃! w : SlowProfile a, angularMean w = 0 ∧ fastTemporalDerivation P w = f := by
  refine ⟨fastTemporalInverse P f, ⟨angularMean_fastTemporalInverse P f,
    fastTemporalDerivation_fastTemporalInverse_of_angularMean_eq_zero hP f hf⟩, ?_⟩
  intro w hw
  rw [← hw.2, fastTemporalInverse_fastTemporalDerivation hP, hw.1, sub_zero]

/-- Temporal inversion loses at most one lattice weight and no slow derivatives. -/
theorem jetSeminorm_fastTemporalInverse_le (P : ℕ) (f : SlowProfile a) (n j : ℕ)
    (z : profileDomain a) :
    (fastTemporalInverse P f).jetSeminorm n j z ≤ (P : ℝ) * f.jetSeminorm n (j + 1) z := by
  unfold jetSeminorm profileJetSeminorm
  rw [← (f.summable_jetSeminorm n (j + 1) z).tsum_mul_left (P : ℝ)]
  refine ((fastTemporalInverse P f).summable_jetSeminorm n j z).tsum_le_tsum
    (fun q ↦ ?_) ((f.summable_jetSeminorm n (j + 1) z).mul_left (P : ℝ))
  rw [fastTemporalInverse, iteratedFDerivWithin_multiplierLinearMap, norm_smul, pow_succ]
  calc
    _ ≤ latticeWeight q ^ j * (((P : ℝ) * latticeWeight q) *
        ‖iteratedFDerivWithin ℝ n (fun y ↦ f.representative y q) (profileDomain a) z‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (norm_lattice_temporal_primitive_one_le P q) (norm_nonneg _))
        (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) j)
    _ = _ := by ac_rfl

/-- Reconstructing the profile inverse gives the normalized layer primitive at every axial point. -/
theorem reconstruct_fastTemporalInverse (P d : ℕ) (f : SlowProfile a)
    (z : profileDomain a) :
    latticeReconstruct d (fastTemporalInverse P f z) =
      layerFastInverse P d f.representative z := by
  rw [layerFastInverse]
  congr 1
  funext q
  rw [fastTemporalInverse_apply]
  exact congrArg (fun g : WaveLattice → ℂ ↦ latticeTemporalPrimitive P g q)
    (funext (f.representative_apply z)).symm

/-- The reconstructed primitive differentiates to the full reconstructed source of zero angular mean. -/
theorem temporal_deriv_layerFastInverse_of_angularMean_eq_zero {P : ℕ} (hP : 0 < P)
    (d : ℕ) (f : SlowProfile a) (hf : angularMean f = 0) (z : profileDomain a) :
    latticeDirectionalDeriv (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) 0
        (layerFastInverse P d f.representative z) =
      latticeReconstruct d (f z) := by
  rw [← reconstruct_fastTemporalInverse, ← reconstruct_fastTemporalDerivation P d,
    fastTemporalDerivation_fastTemporalInverse_of_angularMean_eq_zero hP f hf]

end

end NLW.SlowProfile
