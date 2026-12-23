module

public import NLW.Angular.InitialProfile
public import NLW.Angular.InwardProfileOperators

import NLW.Angular.AngularProjection
import NLW.Angular.ProfileMultipliers

/-! # The first nonresonant inward correction

The known source in the order-one equation determines the normalized quotient
off resonance. The source's angular mean vanishes by resonant convolution
cancellation and the fast axial derivative.
-/

public section

namespace NLW

open Set SlowProfile

noncomputable section

variable {a : ℝ} {P d Λ : ℕ}

/-- The known terms on the left of the order-one inward equation. -/
@[expose] def firstInwardForcing (P d Λ : ℕ) (F₀ qIn : SlowProfile a) : SlowProfile a :=
  let D := inwardProfileOperators a P d Λ
  profileMixed D F₀ - qIn + kappa a ^ 2 * qIn * D.fast qIn

private theorem slow_neg_apply (u : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    (-u) z q = -u z q := rfl

private theorem slow_sub_apply (u v : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    (u - v) z q = u z q - v z q := rfl

private theorem rapid_representative {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f)
    (u : SlowProfile a) (hu : ∀ (z : profileDomain a) q, u z q = f z q) :
    RapidProfile a S u.representative :=
  hf.congr fun z hz ↦ funext fun q ↦
    (u.representative_apply ⟨z, hz⟩ q).trans (hu ⟨z, hz⟩ q)

private theorem rapid_slow_derivative {S : Set (ℝ × ℝ)} {u : SlowProfile a}
    (hu : RapidProfile a S u.representative) (v : ProfilePoint) :
    RapidProfile a S (directionalDerivation v u).representative :=
  rapid_representative (hu.directional_derivative v) _ (directionalDerivation_apply v u)

private theorem rapid_fast_derivative {S : Set (ℝ × ℝ)} {u : SlowProfile a}
    (hu : RapidProfile a S u.representative) (d : ℕ) (v : ℝ × ℝ) (w : ℝ) :
    RapidProfile a S (fastDirectionalDerivation d v w u).representative := by
  refine rapid_representative (hu.fast_directional_derivative d v w) _ fun z q ↦ ?_
  rw [fastDirectionalDerivation_apply, u.representative_apply]

private theorem kappa_sq_mul_apply (u : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    (kappa a ^ 2 * u) z q = (z.val.1 : ℂ) ^ 2 * u z q := by
  rw [pow_two, mul_assoc, kappa, zeroMode_mul_apply, zeroMode_mul_apply, pow_two, mul_assoc]
  rfl

/-- The known source retains every slow and Fourier weight of the leading data. -/
theorem rapid_firstInwardForcing {S : Set (ℝ × ℝ)} {F₀ qIn : SlowProfile a}
    (hF₀ : RapidProfile a S F₀.representative) (hqIn : RapidProfile a S qIn.representative)
    (P d Λ : ℕ) : RapidProfile a S (firstInwardForcing P d Λ F₀ qIn).representative := by
  let u := fastTemporalDerivation P (kappaDerivation a F₀)
  let v₁ := fastSpatialDerivation₁ P Λ (spatialDerivation₁ a F₀)
  let v₂ := fastSpatialDerivation₂ P Λ (spatialDerivation₂ a F₀)
  let w := fastAxialDerivation d qIn
  have hu : RapidProfile a S u.representative :=
    rapid_fast_derivative (rapid_slow_derivative hF₀ (1, 0, 0)) 0 _ 0
  have hv₁ : RapidProfile a S v₁.representative :=
    rapid_fast_derivative (rapid_slow_derivative hF₀ (0, 1, 0)) 0 _ 0
  have hv₂ : RapidProfile a S v₂.representative :=
    rapid_fast_derivative (rapid_slow_derivative hF₀ (0, 0, 1)) 0 _ 0
  have hw : RapidProfile a S w.representative := rapid_fast_derivative hqIn d 0 1
  refine rapid_representative
    (((((hu.add hu).add hv₁).add hv₂).sub hqIn).add
      ((rapid_profile_conv hqIn hw).mul_time_pow 2)) _ fun z q ↦ ?_
  change (2 * u + v₁ + v₂ - qIn + kappa a ^ 2 * qIn * w : SlowProfile a) z q = _
  rw [mul_assoc (kappa a ^ 2), SlowProfile.add_apply, kappa_sq_mul_apply, SlowProfile.mul_apply]
  simp only [two_mul, SlowProfile.add_apply, slow_sub_apply, representative_apply]
  rw [funext (qIn.representative_apply z), funext (w.representative_apply z)]

private theorem first_mixed_apply_of_fst_eq_zero (F₀ : SlowProfile a)
    (z : profileDomain a) {q : WaveLattice} (hq : q.1 = 0) :
    profileMixed (inwardProfileOperators a P d Λ) F₀ z q = 0 := by
  simp only [profileMixed, inwardProfileOperators, Derivation.coeFn_coe,
    two_mul, SlowProfile.add_apply,
    fastTemporalDerivation_apply_of_angular_eq_zero _ _ _ _ hq,
    fastSpatialDerivation₁_apply_of_fst_eq_zero _ _ _ _ _ (congrArg Prod.fst hq),
    fastSpatialDerivation₂_apply_of_snd_eq_zero _ _ _ _ _ (congrArg Prod.snd hq), add_zero]

/-- The known source has no zero-angular coefficient when the incident field has
only nonzero angular resonances. The quadratic term cancels by axial
differentiation of the self-convolution. -/
theorem firstInwardForcing_apply_of_fst_eq_zero (hP : 0 < P) (hd : 0 < d)
    (F₀ qIn : SlowProfile a) (z : profileDomain a)
    (hAngular : ∀ q : WaveLattice, q.1 = 0 → qIn z q = 0)
    (hRes : ∀ q, latticeInwardSymbol P d Λ q ≠ 0 → qIn z q = 0)
    {q : WaveLattice} (hq : q.1 = 0) :
    firstInwardForcing P d Λ F₀ qIn z q = 0 := by
  let D := inwardProfileOperators a P d Λ
  have hfast : D.fast (qIn * qIn) = qIn * D.fast qIn + qIn * D.fast qIn :=
    (fastAxialDerivation d : Derivation ℚ (SlowProfile a) (SlowProfile a)).leibniz qIn qIn
  have hconv : D.fast (qIn * qIn) z q = 0 := by
    change SlowProfile.eval z (D.fast (qIn * qIn)) q = 0
    rw [(inward_profile_is_fourier_evaluation P d Λ z).fast_apply]
    exact lattice_axial_derivative_conv_eq_zero_of_resonant_support hP hd
      hAngular hAngular hRes hRes hq
  rw [hfast, SlowProfile.add_apply] at hconv
  have hquad : (qIn * D.fast qIn) z q = 0 := by
    have htwo : (2 : ℂ) * (qIn * D.fast qIn) z q = 0 := by
      rw [two_mul]
      exact hconv
    exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero
  change (profileMixed D F₀ - qIn + kappa a ^ 2 * qIn * D.fast qIn) z q = 0
  rw [mul_assoc, SlowProfile.add_apply, slow_sub_apply,
    first_mixed_apply_of_fst_eq_zero F₀ z hq, hAngular q hq, kappa_sq_mul_apply, hquad,
    mul_zero, sub_zero, add_zero]

/-- A resonant leading potential with zero angular mean has zero-angular
order-one forcing when its incident field is twice the fast axial derivative. -/
theorem firstInwardForcing_apply_of_resonant_leading (hP : 0 < P) (hd : 0 < d)
    (F₀ qIn : SlowProfile a) (hVelocity : 2 * fastAxialDerivation d F₀ = qIn)
    (hRes : resonantModes P d Λ F₀ = F₀) (hMean : SlowProfile.angularMean F₀ = 0)
    (z : profileDomain a) {q : WaveLattice} (hq : q.1 = 0) :
    firstInwardForcing P d Λ F₀ qIn z q = 0 := by
  have hzero (m : WaveLattice) (hm : F₀ z m = 0) : qIn z m = 0 := by
    rw [← hVelocity, two_mul, SlowProfile.add_apply, fastAxialDerivation_apply, hm,
      mul_zero, add_zero]
  apply firstInwardForcing_apply_of_fst_eq_zero hP hd F₀ qIn z _ _ hq
  · intro m hm
    apply hzero
    have he := congrArg (fun u : SlowProfile a ↦ u z m) hMean
    rw [angularMean_apply, ite_eq_left hm, SlowProfile.zero_apply] at he
    exact he
  · intro m hm
    apply hzero
    have he := congrArg (fun u : SlowProfile a ↦ u z m) hRes
    rw [resonantModes_apply,
      indicator_of_notMem (show m ∉ {r | latticeInwardSymbol P d Λ r = 0} from hm)] at he
    exact he.symm

namespace InitialProfile

variable {N Λ : ℕ} {labels : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ}
variable (p : InitialProfile a labels lam)

/-- The canonical nonresonant component of the first correction, obtained by
dividing the negative order-one source by the inward principal symbol. -/
@[expose] def F1Nonresonant : SlowProfile a :=
  divInwardSymbol labels.P labels.d Λ labels.P_pos labels.d_pos
    (-firstInwardForcing labels.P labels.d Λ p.F0 p.qIn)

/-- The first correction has the negative source divided by the principal symbol. -/
theorem F1Nonresonant_apply (z : profileDomain a) (q : WaveLattice) :
    p.F1Nonresonant z q =
      -firstInwardForcing labels.P labels.d Λ p.F0 p.qIn z q /
        (latticeInwardSymbol labels.P labels.d Λ q : ℂ) := by
  rw [F1Nonresonant, divInwardSymbol_apply, slow_neg_apply]

/-- The normalized first correction has zero resonant coefficients. -/
theorem F1Nonresonant_apply_of_resonant (z : profileDomain a) {q : WaveLattice}
    (hq : latticeInwardSymbol labels.P labels.d Λ q = 0) : p.F1Nonresonant z q = 0 :=
  divInwardSymbol_apply_of_resonant labels.P labels.d Λ labels.P_pos labels.d_pos _ z hq

/-- The first nonresonant correction has all global rapid weights on the initial slab. -/
theorem rapid_F1Nonresonant : RapidProfile a (tsupport lam) p.F1Nonresonant.representative := by
  apply rapid_divInwardSymbol _ labels.P labels.d Λ labels.P_pos labels.d_pos
  have hf := rapid_firstInwardForcing p.rapid_F0 p.rapid_qIn labels.P labels.d Λ
  refine rapid_representative (hf.smul (-1)) _ fun z q ↦ ?_
  simp only [slow_neg_apply, neg_one_mul, representative_apply]

/-- The order-one known source of the canonical leading profile vanishes at
every zero angular label. -/
theorem firstInwardForcing_apply_of_fst_eq_zero (z : profileDomain a) {q : WaveLattice}
    (hq : q.1 = 0) :
    firstInwardForcing labels.P labels.d Λ p.F0 p.qIn z q = 0 :=
  firstInwardForcing_apply_of_resonant_leading labels.P_pos labels.d_pos p.F0 p.qIn
    p.two_mul_fastAxialDerivation_F0 p.F0_projections.1 p.F0_projections.2.2.1 z hq

/-- The angular projection of the canonical order-one source vanishes. -/
theorem angularMean_firstInwardForcing :
    SlowProfile.angularMean (firstInwardForcing labels.P labels.d Λ p.F0 p.qIn) = 0 := by
  apply SlowProfile.ext
  intro z q
  rw [angularMean_apply, SlowProfile.zero_apply]
  by_cases hq : q.1 = 0
  · rw [ite_eq_left hq, p.firstInwardForcing_apply_of_fst_eq_zero z hq]
  · rw [ite_eq_right hq]

/-- The genuine order-one residual separates into its principal part and the
known source when the zeroth potential is the initial profile. -/
theorem profileResidualCoeff_one_eq (ℓ : ℝ) (F H Gb : ℕ → SlowProfile a)
    (hF₀ : F 0 = p.F0) :
    let D := inwardProfileOperators a labels.P labels.d Λ
    profileResidualCoeff D (kappa a) (SlowProfile.ell a ℓ) 1 F H Gb =
      profilePrincipal D (F 1) + firstInwardForcing labels.P labels.d Λ p.F0 p.qIn := by
  dsimp only
  rw [profileResidualCoeff_one_eq_incident _ _ _ _ _ _
    (fastDirectionalDerivation_zeroMode _ _ _ _ _)
    (fastAxialDerivation labels.d : Derivation ℚ (SlowProfile a) (SlowProfile a)).leibniz,
    hF₀]
  change profilePrincipal _ (F 1) + profileMixed _ p.F0 -
    (2 * fastAxialDerivation labels.d p.F0) +
    kappa a ^ 2 * (2 * fastAxialDerivation labels.d p.F0) *
      fastAxialDerivation labels.d (2 * fastAxialDerivation labels.d p.F0) = _
  rw [p.two_mul_fastAxialDerivation_F0, firstInwardForcing]
  rw [add_sub_assoc, add_assoc]
  rfl

/-- Inserting the normalized first correction kills each nonresonant coefficient
of the actual order-one residual. -/
theorem profileResidualCoeff_one_apply_of_nonresonant (ℓ : ℝ) (F H Gb : ℕ → SlowProfile a)
    (hF₀ : F 0 = p.F0) (hF₁ : F 1 = p.F1Nonresonant)
    (z : profileDomain a) {q : WaveLattice}
    (hq : latticeInwardSymbol labels.P labels.d Λ q ≠ 0) :
    profileResidualCoeff (inwardProfileOperators a labels.P labels.d Λ)
      (kappa a) (SlowProfile.ell a ℓ) 1 F H Gb z q = 0 := by
  rw [p.profileResidualCoeff_one_eq ℓ F H Gb hF₀, hF₁, F1Nonresonant,
    inward_profile_principal_div, SlowProfile.add_apply, nonresonantModes_apply,
    indicator_of_mem (show q ∈ {m | latticeInwardSymbol labels.P labels.d Λ m ≠ 0} from hq),
    slow_neg_apply, neg_add_cancel]

/-- With the first nonresonant correction inserted, the order-one residual is
exactly the resonant projection of the known source. -/
theorem profileResidualCoeff_one_eq_resonantModes (ℓ : ℝ) (F H Gb : ℕ → SlowProfile a)
    (hF₀ : F 0 = p.F0) (hF₁ : F 1 = p.F1Nonresonant) :
    profileResidualCoeff (inwardProfileOperators a labels.P labels.d Λ)
      (kappa a) (SlowProfile.ell a ℓ) 1 F H Gb =
      resonantModes labels.P labels.d Λ (firstInwardForcing labels.P labels.d Λ p.F0 p.qIn) := by
  apply SlowProfile.ext
  intro z q
  rw [resonantModes_apply]
  by_cases hq : latticeInwardSymbol labels.P labels.d Λ q = 0
  · rw [indicator_of_mem (show q ∈ {r | latticeInwardSymbol labels.P labels.d Λ r = 0} from hq),
      p.profileResidualCoeff_one_eq ℓ F H Gb hF₀, SlowProfile.add_apply,
      inward_profile_principal_apply, hq, Complex.ofReal_zero, zero_mul, zero_add]
  · rw [indicator_of_notMem (show q ∉ {r | latticeInwardSymbol labels.P labels.d Λ r = 0}
      from hq)]
    exact p.profileResidualCoeff_one_apply_of_nonresonant ℓ F H Gb hF₀ hF₁ z hq

end InitialProfile

end

end NLW
