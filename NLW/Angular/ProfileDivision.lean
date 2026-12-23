module

public import NLW.Angular.SlowProfileAlgebra

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Mode projections and division of slow profiles

Slice masks preserve local and global rapidity. The normalized radial primitive and
the inverse inward symbol solve the coefficient equations on the respective
complements of the kernels, and have zero coefficients on the kernels.
-/

public section

open Set

namespace NLW.SlowProfile

noncomputable section

variable {a : ℝ}

private theorem locallyRapid_slice_map {f : ProfilePoint → WaveLattice → ℂ}
    (hf : LocallyRapidProfile a f) (T : (WaveLattice → ℂ) → WaveLattice → ℂ)
    (hT : ∀ {F : ProfilePoint → WaveLattice → ℂ}, RapidProfile a ∅ F →
      RapidProfile a ∅ (fun z ↦ T (F z))) :
    LocallyRapidProfile a (fun z ↦ T (f z)) := by
  intro z hz
  obtain ⟨F, hF, hEq⟩ := hf z hz
  exact ⟨_, hT hF, hEq.mono fun _ h ↦ congrArg T h⟩

private def sliceMap (u : SlowProfile a) (T : (WaveLattice → ℂ) → WaveLattice → ℂ)
    (hT : ∀ {F : ProfilePoint → WaveLattice → ℂ}, RapidProfile a ∅ F →
      RapidProfile a ∅ (fun z ↦ T (F z))) : SlowProfile a :=
  ofProfile (fun z ↦ T (u.representative z))
    (locallyRapid_slice_map u.locallyRapid_representative T hT)

private theorem sliceMap_apply (u : SlowProfile a)
    (T : (WaveLattice → ℂ) → WaveLattice → ℂ)
    (hT : ∀ {F : ProfilePoint → WaveLattice → ℂ}, RapidProfile a ∅ F →
      RapidProfile a ∅ (fun z ↦ T (F z))) (z : profileDomain a) (q : WaveLattice) :
    sliceMap u T hT z q = T (u z) q := by
  rw [sliceMap, ofProfile_apply, funext (u.representative_apply z)]

private theorem rapid_representative_of_apply {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f)
    (u : SlowProfile a) (h : ∀ (z : profileDomain a) q, u z q = f z q) :
    RapidProfile a S u.representative :=
  hf.congr fun z hz ↦ funext fun q ↦ (u.representative_apply ⟨z, hz⟩ q).trans (h ⟨z, hz⟩ q)

private theorem rapid_empty_reference {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f) :
    RapidProfile a ∅ f := by
  refine ⟨hf.1, fun n j b c ↦ ?_⟩
  simpa only [profileSlowWeight, Metric.infDist_empty, add_zero, one_pow, pow_zero, mul_one]
    using (hf.2 n j b 0)

/-- Restrict a globally rapid family with any reference support to a slow profile. -/
def ofRapid {S : Set (ℝ × ℝ)} (f : ProfilePoint → WaveLattice → ℂ)
    (hf : RapidProfile a S f) : SlowProfile a :=
  ofProfile f (LocallyRapidProfile.of_rapid (rapid_empty_reference hf))

/-- Restriction of a globally rapid family preserves every coefficient on the domain. -/
@[simp] theorem ofRapid_apply {S : Set (ℝ × ℝ)} (f : ProfilePoint → WaveLattice → ℂ)
    (hf : RapidProfile a S f) (z : profileDomain a) (q : WaveLattice) :
    ofRapid f hf z q = f z q := by
  rw [ofRapid, ofProfile_apply]

/-- The chosen representative of a restricted rapid family retains its original weights. -/
theorem rapid_ofRapid {S : Set (ℝ × ℝ)} {f : ProfilePoint → WaveLattice → ℂ}
    (hf : RapidProfile a S f) : RapidProfile a S (ofRapid f hf).representative :=
  rapid_representative_of_apply hf (ofRapid f hf) (ofRapid_apply f hf)

/-- Keep the modes in a fixed set in every slow slice. -/
def mask (T : Set WaveLattice) (u : SlowProfile a) : SlowProfile a :=
  sliceMap u (fun g ↦ T.indicator g) (fun hf ↦ hf.indicator T)

/-- Taking a mode projection commutes with taking a slow slice. -/
@[simp] theorem mask_apply (T : Set WaveLattice) (u : SlowProfile a)
    (z : profileDomain a) (q : WaveLattice) :
    mask T u z q = T.indicator (u z : WaveLattice → ℂ) q :=
  sliceMap_apply u (fun g ↦ T.indicator g) (fun hf ↦ hf.indicator T) z q

/-- Keeping the same mode set twice gives the same projection. -/
@[simp] theorem mask_mask (T : Set WaveLattice) (u : SlowProfile a) :
    mask T (mask T u) = mask T u := by
  apply ext
  intro z q
  rw [mask_apply T (mask T u)]
  by_cases h : q ∈ T
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h, mask_apply, indicator_of_notMem h]

/-- The complementary mode projections sum to the original profile. -/
theorem mask_add_compl (T : Set WaveLattice) (u : SlowProfile a) :
    mask T u + mask Tᶜ u = u := by
  apply ext
  intro z q
  rw [add_apply, mask_apply, mask_apply]
  by_cases h : q ∈ T
  · rw [indicator_of_mem h, indicator_of_notMem (show q ∉ Tᶜ from not_not_intro h), add_zero]
  · rw [indicator_of_notMem h, indicator_of_mem (show q ∈ Tᶜ from h), zero_add]

/-- Mode projection preserves all global rapid-profile weights of the input. -/
theorem rapid_mask {S : Set (ℝ × ℝ)} {u : SlowProfile a}
    (hu : RapidProfile a S u.representative) (T : Set WaveLattice) :
    RapidProfile a S (mask T u).representative := by
  apply rapid_representative_of_apply (hu.indicator T)
  intro z q
  rw [mask_apply, funext (u.representative_apply z)]

/-- The torus mean keeps exactly the modes with zero angular label. -/
def angularMean (u : SlowProfile a) : SlowProfile a :=
  mask {q | q.1 = 0} u

/-- The angular-mean coefficient equals the input coefficient on angular-zero modes. -/
@[simp] theorem angularMean_apply (u : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    angularMean u z q = if q.1 = 0 then u z q else 0 := by
  rw [angularMean, mask_apply]
  by_cases h : q.1 = 0
  · rw [indicator_of_mem (show q ∈ {m : WaveLattice | m.1 = 0} from h), ite_eq_left h]
  · rw [indicator_of_notMem (show q ∉ {m : WaveLattice | m.1 = 0} from h), ite_eq_right h]

/-- The joint constant keeps only the simultaneous angular and radial zero mode. -/
def jointConstant (u : SlowProfile a) : SlowProfile a :=
  mask {q | q = 0} u

/-- The joint-constant coefficient equals the input coefficient at the zero lattice point. -/
@[simp] theorem jointConstant_apply (u : SlowProfile a)
    (z : profileDomain a) (q : WaveLattice) :
    jointConstant u z q = if q = 0 then u z q else 0 := by
  rw [jointConstant, mask_apply]
  by_cases h : q = 0
  · rw [indicator_of_mem (show q ∈ {m : WaveLattice | m = 0} from h), ite_eq_left h]
  · rw [indicator_of_notMem (show q ∉ {m : WaveLattice | m = 0} from h), ite_eq_right h]

/-- Keep the modes in the kernel of the inward principal symbol. -/
def resonantModes (P d Λ : ℕ) (u : SlowProfile a) : SlowProfile a :=
  mask {q | latticeInwardSymbol P d Λ q = 0} u

/-- The resonant mask acts on each slow slice by the inward kernel indicator. -/
@[simp] theorem resonantModes_apply (P d Λ : ℕ) (u : SlowProfile a)
    (z : profileDomain a) (q : WaveLattice) :
    resonantModes P d Λ u z q =
      {m : WaveLattice | latticeInwardSymbol P d Λ m = 0}.indicator (u z : WaveLattice → ℂ) q :=
  mask_apply _ u z q

/-- Keep the modes outside the kernel of the inward principal symbol. -/
def nonresonantModes (P d Λ : ℕ) (u : SlowProfile a) : SlowProfile a :=
  mask {q | latticeInwardSymbol P d Λ q ≠ 0} u

/-- The nonresonant mask acts on each slice by the complementary indicator. -/
@[simp] theorem nonresonantModes_apply (P d Λ : ℕ) (u : SlowProfile a)
    (z : profileDomain a) (q : WaveLattice) :
    nonresonantModes P d Λ u z q =
      {m : WaveLattice | latticeInwardSymbol P d Λ m ≠ 0}.indicator (u z : WaveLattice → ℂ) q :=
  mask_apply _ u z q

/-- The resonant and nonresonant parts sum to the input. -/
theorem resonantModes_add_nonresonantModes (P d Λ : ℕ) (u : SlowProfile a) :
    resonantModes P d Λ u + nonresonantModes P d Λ u = u :=
  mask_add_compl {q | latticeInwardSymbol P d Λ q = 0} u

/-- The angular mean preserves global rapidity. -/
theorem rapid_angularMean {S : Set (ℝ × ℝ)} {u : SlowProfile a}
    (hu : RapidProfile a S u.representative) :
    RapidProfile a S (angularMean u).representative :=
  rapid_mask hu _

/-- The joint constant preserves global rapidity. -/
theorem rapid_jointConstant {S : Set (ℝ × ℝ)} {u : SlowProfile a}
    (hu : RapidProfile a S u.representative) :
    RapidProfile a S (jointConstant u).representative :=
  rapid_mask hu _

/-- The resonant mask preserves global rapidity. -/
theorem rapid_resonantModes {S : Set (ℝ × ℝ)} {u : SlowProfile a}
    (hu : RapidProfile a S u.representative) (P d Λ : ℕ) :
    RapidProfile a S (resonantModes P d Λ u).representative :=
  rapid_mask hu _

/-- The nonresonant mask preserves global rapidity. -/
theorem rapid_nonresonantModes {S : Set (ℝ × ℝ)} {u : SlowProfile a}
    (hu : RapidProfile a S u.representative) (P d Λ : ℕ) :
    RapidProfile a S (nonresonantModes P d Λ u).representative :=
  rapid_mask hu _

/-- The canonical primitive for twice the fast radial derivative. -/
def radialPrimitive (d : ℕ) (u : SlowProfile a) : SlowProfile a :=
  sliceMap u (latticeRadialPrimitive d) (fun hf ↦ hf.radial_primitive d)

/-- The bundled primitive has the lattice radial primitive as each slice. -/
@[simp] theorem radialPrimitive_apply (d : ℕ) (u : SlowProfile a)
    (z : profileDomain a) (q : WaveLattice) :
    radialPrimitive d u z q = latticeRadialPrimitive d (u z) q :=
  sliceMap_apply u (latticeRadialPrimitive d) (fun hf ↦ hf.radial_primitive d) z q

/-- The normalized radial primitive has zero coefficients on the radial kernel. -/
theorem radialPrimitive_apply_of_radial_label_eq_zero (d : ℕ) (u : SlowProfile a)
    (z : profileDomain a) {q : WaveLattice} (hq : quadValue q.2 = 0) :
    radialPrimitive d u z q = 0 :=
  (radialPrimitive_apply d u z q).trans
    (lattice_radial_primitive_eq_zero_of_radial_label_eq_zero d (u z) hq)

/-- The normalized radial primitive preserves all global rapid-profile weights. -/
theorem rapid_radialPrimitive {S : Set (ℝ × ℝ)} {u : SlowProfile a}
    (hu : RapidProfile a S u.representative) (d : ℕ) :
    RapidProfile a S (radialPrimitive d u).representative := by
  apply rapid_representative_of_apply (hu.radial_primitive d)
  intro z q
  rw [radialPrimitive_apply, funext (u.representative_apply z)]

private theorem two_radial_multiplier (d : ℕ) (q : WaveLattice) :
    2 * latticeCharDerivativeMultiplier d 0 1 q =
      -(2 : ℂ) * Complex.I * ((quadValue q.2 / (d : ℝ) : ℝ) : ℂ) := by
  simp only [latticeCharDerivativeMultiplier, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero,
    mul_one, zero_sub, Complex.ofReal_neg]
  ring

/-- Twice the fast radial derivative of the primitive recovers precisely the forcing
outside the radial kernel, for every slice and mode. -/
theorem two_mul_radial_multiplier_radialPrimitive {d : ℕ} (hd : 0 < d)
    (u : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    (2 * latticeCharDerivativeMultiplier d 0 1 q) * radialPrimitive d u z q =
      mask {m | quadValue m.2 ≠ 0} u z q := by
  rw [two_radial_multiplier, radialPrimitive_apply, latticeRadialPrimitive, mask_apply]
  by_cases hq : quadValue q.2 = 0
  · rw [indicator_of_notMem (show q ∉ {m : WaveLattice | quadValue m.2 ≠ 0} from
      fun h ↦ h hq), hq, zero_div, Complex.ofReal_zero, mul_zero, zero_mul]
  · rw [indicator_of_mem (show q ∈ {m : WaveLattice | quadValue m.2 ≠ 0} from hq)]
    exact mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (fun h ↦ div_ne_zero hq (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)) (Complex.ofReal_eq_zero.mp h)))

/-- The radial primitive recovers the full forcing when the radial kernel coefficients vanish. -/
theorem two_mul_radial_multiplier_radialPrimitive_of_vanishes {d : ℕ} (hd : 0 < d)
    (u : SlowProfile a) (hu : ∀ (z : profileDomain a) q, quadValue q.2 = 0 → u z q = 0)
    (z : profileDomain a) (q : WaveLattice) :
    (2 * latticeCharDerivativeMultiplier d 0 1 q) * radialPrimitive d u z q = u z q := by
  rw [two_mul_radial_multiplier_radialPrimitive hd, mask_apply]
  by_cases hq : quadValue q.2 = 0
  · rw [indicator_of_notMem (show q ∉ {m : WaveLattice | quadValue m.2 ≠ 0} from
      fun h ↦ h hq), hu z q hq]
  · rw [indicator_of_mem (show q ∈ {m : WaveLattice | quadValue m.2 ≠ 0} from hq)]

/-- The radial equation is solvable in slow profiles exactly when the forcing vanishes
at every zero radial label. The normalized primitive supplies the solution. -/
theorem exists_radial_solution_iff {d : ℕ} (hd : 0 < d) (u : SlowProfile a) :
    (∃ v : SlowProfile a, ∀ (z : profileDomain a) q,
      (2 * latticeCharDerivativeMultiplier d 0 1 q) * v z q = u z q) ↔
    ∀ (z : profileDomain a) q, quadValue q.2 = 0 → u z q = 0 := by
  constructor
  · rintro ⟨v, hv⟩ z q hq
    simpa only [two_radial_multiplier, hq, zero_div, Complex.ofReal_zero, mul_zero, zero_mul]
      using (hv z q).symm
  · intro hu
    exact ⟨radialPrimitive d u, two_mul_radial_multiplier_radialPrimitive_of_vanishes hd u hu⟩

/-- Divide by the inward principal symbol, with zero coefficients at resonance. -/
def divInwardSymbol (P d Λ : ℕ) (hP : 0 < P) (hd : 0 < d) (u : SlowProfile a) :
    SlowProfile a :=
  sliceMap u (fun g q ↦ g q / (latticeInwardSymbol P d Λ q : ℂ))
    (fun hf ↦ hf.div_inward_symbol P d Λ hP hd)

/-- The inward inverse has the expected quotient coefficient in every slice. -/
@[simp] theorem divInwardSymbol_apply (P d Λ : ℕ) (hP : 0 < P) (hd : 0 < d)
    (u : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    divInwardSymbol P d Λ hP hd u z q = u z q / (latticeInwardSymbol P d Λ q : ℂ) :=
  sliceMap_apply u (fun g q ↦ g q / (latticeInwardSymbol P d Λ q : ℂ))
    (fun hf ↦ hf.div_inward_symbol P d Λ hP hd) z q

/-- The normalized inward inverse has zero coefficients on resonant modes. -/
theorem divInwardSymbol_apply_of_resonant (P d Λ : ℕ) (hP : 0 < P) (hd : 0 < d)
    (u : SlowProfile a) (z : profileDomain a) {q : WaveLattice}
    (hq : latticeInwardSymbol P d Λ q = 0) :
    divInwardSymbol P d Λ hP hd u z q = 0 := by
  rw [divInwardSymbol_apply, hq, Complex.ofReal_zero, div_zero]

/-- Division off the inward kernel preserves all global rapid-profile weights. -/
theorem rapid_divInwardSymbol {S : Set (ℝ × ℝ)} {u : SlowProfile a}
    (hu : RapidProfile a S u.representative) (P d Λ : ℕ) (hP : 0 < P) (hd : 0 < d) :
    RapidProfile a S (divInwardSymbol P d Λ hP hd u).representative := by
  apply rapid_representative_of_apply (hu.div_inward_symbol P d Λ hP hd)
  intro z q
  rw [divInwardSymbol_apply, u.representative_apply]

/-- Multiplying the inward quotient by the symbol recovers precisely the
nonresonant part of the forcing, for every slice and mode. -/
theorem mul_inward_symbol_divInwardSymbol (P d Λ : ℕ) (hP : 0 < P) (hd : 0 < d)
    (u : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    (latticeInwardSymbol P d Λ q : ℂ) * divInwardSymbol P d Λ hP hd u z q =
      nonresonantModes P d Λ u z q := by
  rw [divInwardSymbol_apply, nonresonantModes_apply]
  by_cases hq : latticeInwardSymbol P d Λ q = 0
  · rw [indicator_of_notMem
      (show q ∉ {m : WaveLattice | latticeInwardSymbol P d Λ m ≠ 0} from fun h ↦ h hq),
      hq, Complex.ofReal_zero, zero_mul]
  · rw [indicator_of_mem
      (show q ∈ {m : WaveLattice | latticeInwardSymbol P d Λ m ≠ 0} from hq)]
    exact mul_div_cancel₀ _ (fun h ↦ hq (Complex.ofReal_eq_zero.mp h))

/-- The inward inverse recovers the full forcing when the resonant coefficients vanish. -/
theorem mul_inward_symbol_divInwardSymbol_of_vanishes (P d Λ : ℕ)
    (hP : 0 < P) (hd : 0 < d) (u : SlowProfile a)
    (hu : ∀ (z : profileDomain a) q, latticeInwardSymbol P d Λ q = 0 → u z q = 0)
    (z : profileDomain a) (q : WaveLattice) :
    (latticeInwardSymbol P d Λ q : ℂ) * divInwardSymbol P d Λ hP hd u z q = u z q := by
  rw [divInwardSymbol_apply]
  exact congrFun (mul_div_inward_symbol_eq (hu z)) q

/-- The inward principal coefficient equation is solvable in slow profiles exactly when
the forcing vanishes on every resonant mode. The normalized quotient supplies the solution. -/
theorem exists_inward_solution_iff (P d Λ : ℕ) (hP : 0 < P) (hd : 0 < d) (u : SlowProfile a) :
    (∃ v : SlowProfile a, ∀ (z : profileDomain a) q,
      (latticeInwardSymbol P d Λ q : ℂ) * v z q = u z q) ↔
    ∀ (z : profileDomain a) q, latticeInwardSymbol P d Λ q = 0 → u z q = 0 := by
  constructor
  · rintro ⟨v, hv⟩ z q hq
    simpa only [hq, Complex.ofReal_zero, zero_mul] using (hv z q).symm
  · intro hu
    exact ⟨divInwardSymbol P d Λ hP hd u,
      mul_inward_symbol_divInwardSymbol_of_vanishes P d Λ hP hd u hu⟩

end

end NLW.SlowProfile
