module

public import NLW.Angular.MeanResidual
public import NLW.Angular.ProfileDivision
public import NLW.Angular.ProfileSpectralOperators
public import NLW.Angular.SlowProfileRadial

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Flat inward profile operators on the slow Fourier algebra

The slow operators differentiate on the closed profile domain. The fast operators
are character multipliers, and their principal combination has the inward lattice
symbol. The flat residual and its angular projection can therefore be evaluated on
every slow slice.
-/

public section

open scoped ContDiff

namespace NLW

open SlowProfile

noncomputable section

/-- The seven flat inward operators acting on locally rapid slow profiles. -/
@[expose] def inwardProfileOperators (a : ℝ) (P d Λ : ℕ) :
    ProfileOperators (SlowProfile a) where
  slow := (kappaDerivation a).toLinearMap
  fast := (fastAxialDerivation d).toLinearMap
  time := (fastTemporalDerivation P).toLinearMap
  angle₁ := (fastSpatialDerivation₁ P Λ).toLinearMap
  angle₂ := (fastSpatialDerivation₂ P Λ).toLinearMap
  space₁ := (spatialDerivation₁ a).toLinearMap
  space₂ := (spatialDerivation₂ a).toLinearMap

variable {a : ℝ} {P d Λ : ℕ}

/-- Slice evaluation intertwines the four fast operators with the rapid-series derivations. -/
theorem inward_profile_is_fourier_evaluation (P d Λ : ℕ) (z : profileDomain a) :
    (inwardProfileOperators a P d Λ).IsFourierEvaluation (SlowProfile.eval z) P d Λ where
  fast f := eval_fastDirectionalDerivation d 0 1 f z
  time f := eval_fastDirectionalDerivation 0 _ 0 f z
  angle₁ f := eval_fastDirectionalDerivation 0 _ 0 f z
  angle₂ f := eval_fastDirectionalDerivation 0 _ 0 f z

/-- The slow coordinate evaluates to a constant Fourier series on each slice. -/
@[simp] theorem eval_inward_kappa (z : profileDomain a) :
    SlowProfile.eval z (kappa a) = RapidSeries.constant (z.val.1 : ℂ) :=
  RapidSeries.ext fun q ↦ by rw [SlowProfile.eval_apply, kappa_apply, RapidSeries.constant_apply]

/-- The forcing parameter evaluates to a constant Fourier series on each slice. -/
@[simp] theorem eval_inward_ell (ℓ : ℝ) (z : profileDomain a) :
    SlowProfile.eval z (SlowProfile.ell a ℓ) = RapidSeries.constant (ℓ : ℂ) :=
  RapidSeries.ext fun q ↦ by rw [SlowProfile.eval_apply, ell_apply, RapidSeries.constant_apply]

/-- The principal combination acts coefficientwise by the inward symbol. -/
theorem inward_profile_principal_apply (P d Λ : ℕ) (f : SlowProfile a)
    (z : profileDomain a) (q : WaveLattice) :
    profilePrincipal (inwardProfileOperators a P d Λ) f z q =
      (latticeInwardSymbol P d Λ q : ℂ) * f z q := by
  simp only [profilePrincipal, inwardProfileOperators, Derivation.coeFn_coe,
    two_mul, SlowProfile.add_apply, ← Algebra.smul_def, SlowProfile.rat_smul_apply,
    fastAxialDerivation_apply, fastTemporalDerivation_apply,
    fastSpatialDerivation₁_apply, fastSpatialDerivation₂_apply]
  rw [latticeInwardSymbol, planarNormSq]
  push_cast
  simp only [← mul_assoc]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Division by the inward symbol inverts the principal operator on the nonresonant modes. -/
theorem inward_profile_principal_div (P d Λ : ℕ) (hP : 0 < P) (hd : 0 < d)
    (u : SlowProfile a) :
    profilePrincipal (inwardProfileOperators a P d Λ) (divInwardSymbol P d Λ hP hd u) =
      nonresonantModes P d Λ u :=
  SlowProfile.ext fun z q ↦
    (inward_profile_principal_apply P d Λ _ z q).trans
      (mul_inward_symbol_divInwardSymbol P d Λ hP hd u z q)

/-- The inward equation is solvable precisely for forcing with zero resonant coefficients. -/
theorem exists_inward_profile_principal_eq (P d Λ : ℕ) (hP : 0 < P) (hd : 0 < d)
    (u : SlowProfile a) :
    (∃ v, profilePrincipal (inwardProfileOperators a P d Λ) v = u) ↔
      ∀ (z : profileDomain a) q, latticeInwardSymbol P d Λ q = 0 → u z q = 0 := by
  rw [← exists_inward_solution_iff P d Λ hP hd u]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, fun z q ↦ (inward_profile_principal_apply P d Λ v z q).symm⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, SlowProfile.ext fun z q ↦
      (inward_profile_principal_apply P d Λ v z q).trans (hv z q)⟩

/-- The radial primitive inverts twice the fast derivative away from its axial kernel. -/
theorem inward_profile_two_fast_radial_primitive (P Λ : ℕ) (hd : 0 < d)
    (u : SlowProfile a) :
    2 * (inwardProfileOperators a P d Λ).fast (radialPrimitive d u) =
      SlowProfile.mask {q | quadValue q.2 ≠ 0} u := by
  apply SlowProfile.ext
  intro z q
  simp only [inwardProfileOperators, Derivation.coeFn_coe, fastAxialDerivation,
    two_mul, SlowProfile.add_apply, fastDirectionalDerivation_apply]
  simpa only [two_mul, add_mul] using two_mul_radial_multiplier_radialPrimitive hd u z q

/-- The equation for twice the fast axial derivative is solvable precisely when
the forcing has no coefficients in its axial kernel. -/
theorem exists_inward_profile_two_fast_eq (P Λ : ℕ) (hd : 0 < d) (u : SlowProfile a) :
    (∃ v, 2 * (inwardProfileOperators a P d Λ).fast v = u) ↔
      ∀ (z : profileDomain a) q, quadValue q.2 = 0 → u z q = 0 := by
  rw [← exists_radial_solution_iff hd u]
  have happ (v : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
      (2 * (inwardProfileOperators a P d Λ).fast v) z q =
        (2 * latticeCharDerivativeMultiplier d 0 1 q) * v z q := by
    simp only [inwardProfileOperators, Derivation.coeFn_coe, fastAxialDerivation,
      two_mul, SlowProfile.add_apply, fastDirectionalDerivation_apply, add_mul]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, fun z q ↦ (happ v z q).symm⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, SlowProfile.ext fun z q ↦ (happ v z q).trans (hv z q)⟩

/-- The slow coordinate is nonzero everywhere on a positive half-line. -/
theorem inward_kappa_ne_zero (ha : 0 < a) (z : profileDomain a) : (z.val.1 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (ha.trans_le z.property.1))

/-- The background velocity `b = 1 / κ` as a smooth joint zero mode on the positive half-line. -/
@[expose] def inwardProfileBackground (a : ℝ) (ha : 0 < a) : SlowProfile a :=
  zeroMode (Complex.ofRealCLM ∘ (Prod.fst : ProfilePoint → ℝ))⁻¹
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).contDiffOn.inv
      (fun z hz ↦ inward_kappa_ne_zero ha ⟨z, hz⟩))

/-- The background velocity is the convolution inverse of the slow coordinate. -/
@[simp] theorem kappa_mul_inward_profile_background (ha : 0 < a) :
    kappa a * inwardProfileBackground a ha = 1 := by
  apply SlowProfile.ext
  intro z q
  rw [kappa, zeroMode_mul_apply, inwardProfileBackground, zeroMode_apply, one_apply]
  change (z.val.1 : ℂ) * ((z.val.1 : ℂ)⁻¹ * latticeDelta q) = latticeDelta q
  rw [← mul_assoc, mul_inv_cancel₀ (inward_kappa_ne_zero ha z), one_mul]

/-- The slow radial derivative of the background is minus its square. -/
@[simp] theorem inward_profile_slow_background (P d Λ : ℕ) (ha : 0 < a) :
    (inwardProfileOperators a P d Λ).slow (inwardProfileBackground a ha) =
      -(inwardProfileBackground a ha) ^ 2 := by
  change kappaDerivation a (inwardProfileBackground a ha) = _
  have h := (kappaDerivation a).leibniz_of_mul_eq_one
    (show inwardProfileBackground a ha * kappa a = 1 by
      rw [mul_comm, kappa_mul_inward_profile_background])
  simpa only [kappaDerivation_kappa, smul_eq_mul, mul_one] using h

/-- The fast axial derivative of the radial background vanishes. -/
@[simp] theorem inward_profile_fast_background (P d Λ : ℕ) (ha : 0 < a) :
    (inwardProfileOperators a P d Λ).fast (inwardProfileBackground a ha) = 0 := by
  simp only [inwardProfileOperators, Derivation.coeFn_coe, inwardProfileBackground,
    fastAxialDerivation, fastDirectionalDerivation_zeroMode]

private theorem fastDirectionalDerivation_kappa (d : ℕ) (u : ℝ × ℝ) (v : ℝ) :
    fastDirectionalDerivation d u v (kappa a) = 0 := by
  rw [kappa, fastDirectionalDerivation_zeroMode]

/-- Coefficient extraction from the unrewritten flat residual, with the actual radial
background and with smooth slow potentials in the joint zero mode. -/
theorem inward_flat_residual_coeff_eq (P d Λ : ℕ) (ha : 0 < a) (ℓ : ℝ)
    {N i : ℕ} (hi : i + 1 < N) (F : ℕ → SlowProfile a)
    (H Gb : ℕ → ProfilePoint → ℂ)
    (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (profileDomain a))
    (hGb : ∀ j, ContDiffOn ℝ ∞ (Gb j) (profileDomain a)) :
    let D := inwardProfileOperators a P d Λ
    let H₀ := fun j ↦ zeroMode (H j) (hH j)
    let Gb₀ := fun j ↦ zeroMode (Gb j) (hGb j)
    (flatRationalResidualPolynomial N D (kappa a) (inwardProfileBackground a ha)
      (SlowProfile.ell a ℓ) F H₀ Gb₀).coeff (i + 2) =
      profileResidualCoeff D (kappa a) (SlowProfile.ell a ℓ) i F H₀ Gb₀ := by
  dsimp only
  apply flat_residual_coeff_eq hi
  · exact kappa_mul_inward_profile_background ha
  · exact kappaDerivation_kappa
  · exact fastDirectionalDerivation_kappa d 0 1
  · intro u v
    exact (kappaDerivation a).leibniz u v
  · intro u v
    exact (fastAxialDerivation d : Derivation ℚ (SlowProfile a) (SlowProfile a)).leibniz u v
  · intro j
    change fastDirectionalDerivation 0 (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) 0
      (directionalDerivation (1, 0, 0) (zeroMode (Gb j) (hGb j) + zeroMode (H j) (hH j))) = 0
    rw [← directionalDerivation_fastDirectionalDerivation]
    simp only [map_add, fastDirectionalDerivation_zeroMode, add_zero, map_zero]
  · intro j
    simp only [inwardProfileOperators, Derivation.coeFn_coe, fastSpatialDerivation₁,
      map_add, fastDirectionalDerivation_zeroMode, add_zero]
  · intro j
    simp only [inwardProfileOperators, Derivation.coeFn_coe, fastSpatialDerivation₂,
      map_add, fastDirectionalDerivation_zeroMode, add_zero]
  · intro u
    exact directionalDerivation_fastDirectionalDerivation (0, 1, 0) 0 ((Λ : ℝ) / P, 0) 0 u
  · intro u
    exact directionalDerivation_fastDirectionalDerivation (0, 0, 1) 0 (0, (Λ : ℝ) / P) 0 u

/-- The only current-velocity term in the next logarithmic coefficient is the
product of the incident velocity, the current velocity, and κ squared. -/
theorem inward_profile_logCoeff_succ (P d Λ : ℕ) (F H Gb : ℕ → SlowProfile a)
    {i : ℕ} (hi : 2 ≤ i) :
    let D := inwardProfileOperators a P d Λ
    let R := profileVelocity D F H Gb
    logCoeff (kappa a) R (i + 1) =
      logCoeff (kappa a) (truncateProfile i R) (i + 1) +
        kappa a ^ 2 * (2 * D.fast (F 0)) * R i :=
  profile_logCoeff_succ_eq_truncate_add _ _ F H Gb hi


/-- Reconstruction intertwines the profile principal operator with the flat fast operator. -/
theorem reconstruct_inward_profile_principal (P d Λ : ℕ) (f : SlowProfile a)
    (z : profileDomain a) :
    latticeReconstruct d (profilePrincipal (inwardProfileOperators a P d Λ) f z) =
      latticePrincipalOperator P Λ (latticeReconstruct d (f z)) := by
  rw [lattice_principal_operator_reconstruct (f z).rapid_coe]
  congr 1
  funext q
  exact inward_profile_principal_apply P d Λ f z q

/-- Reconstruction intertwines every slow directional derivation with the slow
within-derivative at fixed fast variables, including on the boundary κ = a. -/
theorem reconstruct_inward_profile_slow_direction (d : ℕ) (v : ProfilePoint) (f : SlowProfile a)
    (z : profileDomain a) (θ : ℝ × ℝ) (x : ℝ) :
    latticeReconstruct d (directionalDerivation v f z) θ x =
      fderivWithin ℝ (fun y ↦ latticeReconstruct d (f.representative y) θ x)
        (profileDomain a) z v := by
  obtain ⟨g, hg, heq⟩ := f.locallyRapid_representative z z.property
  have he : Filter.EventuallyEq (nhdsWithin z.val (profileDomain a))
      (fun y ↦ latticeReconstruct d (f.representative y) θ x)
      (fun y ↦ latticeReconstruct d (g y) θ x) :=
    heq.mono fun _ hy ↦ congrArg (fun u ↦ latticeReconstruct d u θ x) hy
  rw [he.fderivWithin_eq_of_mem z.property]
  have hd := hasFDerivWithinAt_reconstruct_slow hg d θ x z.property
  rw [hd.fderivWithin (uniqueDiffOn_profile_domain a z z.property)]
  obtain ⟨C, _, hC⟩ := hg.exists_jet_majorant 1 0 0 0
  have hs : Summable (fun q ↦ latticeChar d θ x q •
      fderivWithin ℝ (fun y ↦ g y q) (profileDomain a) z.val) := by
    apply (summable_inv_lattice_weight_pow_eight.mul_left C).of_norm_bounded
    intro q
    rw [norm_smul, norm_lattice_char, one_mul, ← norm_iteratedFDerivWithin_one
      (fun y ↦ g y q) (uniqueDiffOn_profile_domain a z z.property)]
    simpa only [profileSlowWeight, pow_zero, one_mul, mul_one] using hC z z.property q
  have hsum := (ContinuousLinearMap.apply ℝ ℂ v).map_tsum hs
  simp only [ContinuousLinearMap.apply_apply] at hsum
  rw [hsum]
  apply tsum_congr
  intro q
  have hq := congrFun ((profileDirectionalDerivative_eventuallyEq v heq).eq_of_nhdsWithin
    z.property) q
  rw [directionalDerivation_apply, show
    fderivWithin ℝ (fun y ↦ f.representative y q) (profileDomain a) z v =
      fderivWithin ℝ (fun y ↦ g y q) (profileDomain a) z v from hq]
  exact mul_comm _ _

/-- Evaluating the slow logarithmic coefficient gives the logarithmic coefficient
of the slice velocities in the rapid convolution algebra. -/
theorem eval_inward_logCoeff (z : profileDomain a) (R : ℕ → SlowProfile a) (n : ℕ) :
    SlowProfile.eval z (logCoeff (kappa a) R n) =
      logCoeff (RapidSeries.constant (z.val.1 : ℂ)) (fun j ↦ SlowProfile.eval z (R j)) n := by
  have hc (U : ℕ → SlowProfile a) (l n : ℕ) :
      SlowProfile.eval z (cauchyPowCoeff U l n) =
        cauchyPowCoeff (fun j ↦ SlowProfile.eval z (U j)) l n := by
    induction l generalizing n with
    | zero =>
      by_cases hn : n = 0 <;> simp only [cauchyPowCoeff_zero, hn, ite_true, ite_false,
        map_one, map_zero]
    | succ l ih =>
      simp only [cauchyPowCoeff_succ, map_sum, map_mul, ih]
  simp only [logCoeff, map_sum, map_mul, AlgHom.commutes, hc, eval_inward_kappa]

/-- The torus mean of the reconstructed residual retains every axial label at zero
angular label. The slow derivatives are taken before the slice evaluation. -/
theorem angular_mean_inward_profile_residual (P d Λ : ℕ) (ℓ : ℝ)
    (F H Gb : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i) (z : profileDomain a) (x : ℝ) :
    let D := inwardProfileOperators a P d Λ
    let R := profileVelocity D F H Gb
    angularMeanComplex (fun θ ↦ latticeReconstruct d
      (profileResidualCoeff D (kappa a) (SlowProfile.ell a ℓ) i F H Gb z) θ x) =
      latticeReconstruct d (fun q ↦ if q.1 = 0 then
        D.slow (logCoeff (kappa a) R i) z q +
        latticeAxialDerivative d (logCoeff (kappa a) R (i + 1) z) q +
        profileLaplacian D (profilePotential F H Gb (i - 2)) z q / 2 -
        R i z q + (if i = 2 ∧ q = 0 then 2 * (ℓ : ℂ) else 0)
        else 0) 0 x :=
  (inward_profile_is_fourier_evaluation P d Λ z).angular_mean_residual
    (kappa a) (SlowProfile.ell a ℓ) F H Gb hi (ℓ : ℂ) (eval_inward_ell ℓ z) x

/-- After the torus projection, the current velocity enters the fast logarithmic
source only through its nonresonant, nonzero-angular coefficients. -/
theorem inward_axial_logCoeff_succ_apply_of_fst_eq_zero
    (hP : 0 < P) (hd : 0 < d) (F H Gb : ℕ → SlowProfile a)
    {i : ℕ} (hi : 2 ≤ i) (z : profileDomain a)
    (hAngular : ∀ q, q.1 = 0 → F 0 z q = 0)
    (hprincipal : profilePrincipal (inwardProfileOperators a P d Λ) (F 0) = 0)
    {q : WaveLattice} (hq : q.1 = 0) :
    let D := inwardProfileOperators a P d Λ
    let R := profileVelocity D F H Gb
    D.fast (logCoeff (kappa a) R (i + 1)) z q =
      D.fast (logCoeff (kappa a) (truncateProfile i R) (i + 1)) z q +
      (z.val.1 : ℂ) ^ 2 * latticeAxialDerivative d
        (latticeConv (R 1 z) (profileNonresonant P d Λ (R i z))) q := by
  let D := inwardProfileOperators a P d Λ
  let R := profileVelocity D F H Gb
  change SlowProfile.eval z (D.fast (logCoeff (kappa a) R (i + 1))) q = _
  have hE := inward_profile_is_fourier_evaluation P d Λ z
  have hzero : (fun j ↦ SlowProfile.eval z (R j)) 0 = 0 := by
    simp [R, profileVelocity]
  have hincident (m : WaveLattice) (hm : F 0 z m = 0) : R 1 z m = 0 := by
    simp only [R, profileVelocity_one, D, inwardProfileOperators, Derivation.coeFn_coe,
      two_mul, SlowProfile.add_apply, fastAxialDerivation_apply, hm, mul_zero, add_zero]
  have hres (m : WaveLattice) (hm : latticeInwardSymbol P d Λ m ≠ 0) : F 0 z m = 0 := by
    have h := inward_profile_principal_apply P d Λ (F 0) z m
    rw [hprincipal, SlowProfile.zero_apply] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (Complex.ofReal_ne_zero.mpr hm)
  have htruncate : (fun j ↦ SlowProfile.eval z (truncateProfile i R j)) =
      truncateProfile i (fun j ↦ SlowProfile.eval z (R j)) := by
    funext j
    by_cases hj : j < i <;> simp only [truncateProfile, hj, ite_true, ite_false, map_zero]
  change SlowProfile.eval z (D.fast (logCoeff (kappa a) R (i + 1))) q =
    SlowProfile.eval z (D.fast (logCoeff (kappa a) (truncateProfile i R) (i + 1))) q + _
  rw [hE.fast_apply, hE.fast_apply, eval_inward_logCoeff, eval_inward_logCoeff, htruncate]
  exact lattice_axial_derivative_logCoeff_succ_eq_truncate_add_of_fst_eq_zero
    hP hd z.val.1 _ hzero (i := i) hi
    (fun m hm ↦ hincident m (hAngular m hm)) (fun m hm ↦ hincident m (hres m hm)) hq


/-- The inverse given by division solves the unprojected principal equation
when the forcing is zero on the symbol's zero set. -/
theorem inward_profile_principal_div_of_vanishes
    (P d Λ : ℕ) (hP : 0 < P) (hd : 0 < d) (u : SlowProfile a)
    (hu : ∀ (z : profileDomain a) q, latticeInwardSymbol P d Λ q = 0 → u z q = 0) :
    profilePrincipal (inwardProfileOperators a P d Λ) (divInwardSymbol P d Λ hP hd u) = u :=
  SlowProfile.ext fun z q ↦
    (inward_profile_principal_apply P d Λ _ z q).trans
      (mul_inward_symbol_divInwardSymbol_of_vanishes P d Λ hP hd u hu z q)

/-- The degree-`i` logarithmic coefficient uses only velocities below degree `i`. -/
theorem inward_profile_logCoeff_eq_truncate (P d Λ : ℕ) (F H Gb : ℕ → SlowProfile a) (i : ℕ) :
    let R := profileVelocity (inwardProfileOperators a P d Λ) F H Gb
    logCoeff (kappa a) R i = logCoeff (kappa a) (truncateProfile i R) i :=
  logCoeff_eq_truncate _ _ (by simp [profileVelocity]) i

/-- The flat rational residual extracts the profile equation with the normalized
radial potential coefficients and smooth slow heat potentials. -/
theorem inward_flat_residual_radial_coeff_eq (P d Λ : ℕ) (ha : 0 < a) (ℓ : ℝ)
    (c : ℕ → ℝ) {N i : ℕ} (hi : i + 1 < N) (F : ℕ → SlowProfile a)
    (H : ℕ → ProfilePoint → ℂ) (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (profileDomain a)) :
    let D := inwardProfileOperators a P d Λ
    let H₀ := fun j ↦ zeroMode (H j) (hH j)
    let Gb := radialPotentialCoeff a c ℓ
    (flatRationalResidualPolynomial N D (kappa a) (inwardProfileBackground a ha)
      (SlowProfile.ell a ℓ) F H₀ Gb).coeff (i + 2) =
      profileResidualCoeff D (kappa a) (SlowProfile.ell a ℓ) i F H₀ Gb := by
  exact inward_flat_residual_coeff_eq P d Λ ha ℓ hi F H
    (fun j z ↦ (radialProfilePotentialCoeff c ℓ j z.1 : ℂ)) hH
    (fun j ↦ ((Complex.ofRealCLM.contDiff.comp
      (contDiff_radialProfilePotentialCoeff c ℓ j)).comp contDiff_fst).contDiffOn)

private def reconstructSlice (d : ℕ) (z : profileDomain a) (θ : ℝ × ℝ) (x : ℝ) :
    SlowProfile a →ₗ[ℚ] ℂ where
  toFun f := latticeReconstruct d (f z) θ x
  map_add' f g := lattice_series_add (f z).rapid_coe (g z).rapid_coe (norm_lattice_char d θ x)
  map_smul' r f := by
    have h : ((r • f) z : WaveLattice → ℂ) = (r : ℂ) • (f z : WaveLattice → ℂ) :=
      funext fun q ↦ SlowProfile.rat_smul_apply r f z q
    rw [latticeReconstruct, h, lattice_series_smul]
    exact (Rat.smul_def r _).symm

private theorem reconstructSlice_apply (d : ℕ) (z : profileDomain a) (θ : ℝ × ℝ) (x : ℝ)
    (f : SlowProfile a) :
    reconstructSlice d z θ x f = latticeReconstruct d (f z) θ x := rfl

private theorem reconstructSlice_two_mul (d : ℕ) (z : profileDomain a) (θ : ℝ × ℝ) (x : ℝ)
    (f : SlowProfile a) : reconstructSlice d z θ x (2 * f) = 2 * reconstructSlice d z θ x f := by
  rw [two_mul, map_add, two_mul]

private theorem reconstructSlice_half_mul (d : ℕ) (z : profileDomain a) (θ : ℝ × ℝ) (x : ℝ)
    (f : SlowProfile a) :
    reconstructSlice d z θ x (algebraMap ℚ (SlowProfile a) (1 / 2 : ℚ) * f) =
      reconstructSlice d z θ x f / 2 := by
  rw [← Algebra.smul_def, map_smul, Rat.smul_def]
  norm_num [div_eq_mul_inv, mul_comm]

private theorem reconstructSlice_ell (d : ℕ) (z : profileDomain a) (θ : ℝ × ℝ) (x ℓ : ℝ) :
    reconstructSlice d z θ x (SlowProfile.ell a ℓ) = (ℓ : ℂ) := by
  change (∑' q : WaveLattice, SlowProfile.ell a ℓ z q * latticeChar d θ x q) = _
  rw [tsum_eq_single (0 : WaveLattice)]
  · simp only [ell_apply, latticeDelta, ite_true, lattice_char_zero, mul_one]
  · intro q hq
    simp only [ell_apply, latticeDelta, ite_eq_right hq, mul_zero, zero_mul]

/-- The reconstructed higher coefficient is the flat chart expression with the
fast derivatives acting on the reconstructed functions. Slow derivatives are taken
on the profile before restriction to the slice. -/
theorem reconstruct_inward_profile_residual (P d Λ : ℕ) (ℓ : ℝ)
    (F H Gb : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i)
    (z : profileDomain a) (θ : ℝ × ℝ) (x : ℝ) :
    let D := inwardProfileOperators a P d Λ
    let R := profileVelocity D F H Gb
    let T := logCoeff (kappa a) R
    latticeReconstruct d (profileResidualCoeff D (kappa a) (SlowProfile.ell a ℓ) i F H Gb z) θ x =
      latticePrincipalOperator P Λ (latticeReconstruct d (F i z)) θ x +
      (2 * latticeDirectionalDeriv (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) 0
        (latticeReconstruct d (D.slow (F (i - 1)) z)) θ x +
        latticeDirectionalDeriv ((Λ : ℝ) / P, 0) 0
          (latticeReconstruct d (D.space₁ (F (i - 1)) z)) θ x +
        latticeDirectionalDeriv (0, (Λ : ℝ) / P) 0
          (latticeReconstruct d (D.space₂ (F (i - 1)) z)) θ x) +
      latticeReconstruct d (profileLaplacian D (profilePotential F H Gb (i - 2)) z) θ x / 2 +
      latticeReconstruct d (D.slow (T i) z) θ x +
      latticeDirectionalDeriv 0 1 (latticeReconstruct d (T (i + 1) z)) θ x -
      latticeReconstruct d (R i z) θ x + (if i = 2 then 2 * (ℓ : ℂ) else 0) := by
  have hforce :
      reconstructSlice d z θ x (if i = 2 then 2 * SlowProfile.ell a ℓ else 0) =
        if i = 2 then 2 * (ℓ : ℂ) else 0 := by
    by_cases h : i = 2 <;> simp only [h, ite_true, ite_false, map_zero,
      reconstructSlice_two_mul, reconstructSlice_ell]
  refine (show reconstructSlice d z θ x
    (profileResidualCoeff (inwardProfileOperators a P d Λ) (kappa a) (SlowProfile.ell a ℓ)
      i F H Gb) = _ from ?_)
  simp only [profileResidualCoeff, ite_eq_left hi, ite_eq_left (show 1 ≤ i by omega),
    profileMixed, map_add, map_sub, reconstructSlice_two_mul, reconstructSlice_half_mul, hforce]
  change latticeReconstruct d (profilePrincipal (inwardProfileOperators a P d Λ) (F i) z) θ x +
    (2 * latticeReconstruct d (fastTemporalDerivation P
      ((inwardProfileOperators a P d Λ).slow (F (i - 1))) z) θ x +
    latticeReconstruct d (fastSpatialDerivation₁ P Λ
      ((inwardProfileOperators a P d Λ).space₁ (F (i - 1))) z) θ x +
    latticeReconstruct d (fastSpatialDerivation₂ P Λ
      ((inwardProfileOperators a P d Λ).space₂ (F (i - 1))) z) θ x) + _ + _ +
    latticeReconstruct d (fastAxialDerivation d
      (logCoeff (kappa a) (profileVelocity (inwardProfileOperators a P d Λ) F H Gb) (i + 1)) z)
      θ x - _ + _ = _
  rw [reconstruct_inward_profile_principal, reconstruct_fastTemporalDerivation,
    reconstruct_fastSpatialDerivation₁, reconstruct_fastSpatialDerivation₂,
    reconstruct_fastAxialDerivation, reconstructSlice_apply, reconstructSlice_apply,
    reconstructSlice_apply]

end

end NLW
