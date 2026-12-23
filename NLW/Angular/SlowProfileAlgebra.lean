module

public import NLW.Angular.LocalProfileJets
public import NLW.Angular.RapidAlgebra
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.Derivation.Basic

/-! # The algebra of slow profiles

The carrier consists of rapid Fourier slices on the closed slow half-space, with
compact-local bounds on every slow jet. Convolution is multiplication in each
slice. Ambient representatives supply within-derivatives, including at the boundary.
-/

public section

open Set
open scoped ContDiff

namespace NLW

noncomputable section

/-- The rational subalgebra of slice families admitting a locally rapid representative. -/
@[expose] def slowProfileSubalgebra (a : ℝ) : Subalgebra ℚ (profileDomain a → RapidSeries) where
  carrier := {u | ∃ f, LocallyRapidProfile a f ∧ ∀ z : profileDomain a, ∀ q, u z q = f z q}
  add_mem' := by
    rintro u w ⟨f, hf, he⟩ ⟨g, hg, hg'⟩
    exact ⟨_, hf.add hg, fun z q ↦ (RapidSeries.add_apply ..).trans (by rw [he, hg'])⟩
  mul_mem' := by
    rintro u w ⟨f, hf, he⟩ ⟨g, hg, hg'⟩
    refine ⟨_, hf.conv hg, fun z q ↦ ?_⟩
    rw [Pi.mul_apply, RapidSeries.mul_apply, funext (he z), funext (hg' z)]
  algebraMap_mem' r :=
    ⟨_, LocallyRapidProfile.zero_mode (h := fun _ ↦ (r : ℂ)) contDiffOn_const,
      fun _ q ↦ RapidSeries.algebraMap_apply r q⟩

/-- Compact-locally rapid profiles on the closed slow domain, with slice convolution. -/
abbrev SlowProfile (a : ℝ) := ↥(slowProfileSubalgebra a)

namespace SlowProfile

variable {a : ℝ}

instance : CoeFun (SlowProfile a) (fun _ ↦ profileDomain a → RapidSeries) :=
  ⟨Subtype.val⟩

/-- Restrict a locally rapid ambient coefficient family to the closed slow domain. -/
@[expose] def ofProfile (f : ProfilePoint → WaveLattice → ℂ) (hf : LocallyRapidProfile a f) :
    SlowProfile a :=
  ⟨fun z ↦ ⟨f z, hf.slice z.property⟩, ⟨f, hf, fun _ _ ↦ rfl⟩⟩

/-- The constructor preserves coefficients on the slow domain. -/
@[simp] theorem ofProfile_apply (f : ProfilePoint → WaveLattice → ℂ)
    (hf : LocallyRapidProfile a f) (z : profileDomain a) (q : WaveLattice) :
    ofProfile f hf z q = f z q := rfl

/-- Equality of all coefficients on the domain determines a slow profile. -/
@[ext] theorem ext {u w : SlowProfile a} (h : ∀ z q, u z q = w z q) : u = w :=
  Subtype.ext (funext fun z ↦ RapidSeries.ext (h z))

/-- An ambient representative used for taking within-derivatives. -/
def representative (u : SlowProfile a) : ProfilePoint → WaveLattice → ℂ :=
  u.property.choose

/-- The chosen representative is locally rapid. -/
theorem locallyRapid_representative (u : SlowProfile a) :
    LocallyRapidProfile a u.representative :=
  u.property.choose_spec.1

/-- The representative recovers the bundled coefficients on the domain. -/
theorem representative_apply (u : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    u.representative z q = u z q :=
  (u.property.choose_spec.2 z q).symm

/-- Restricting any agreeing locally rapid representative recovers the original profile. -/
theorem ofProfile_eq (u : SlowProfile a) (f : ProfilePoint → WaveLattice → ℂ)
    (hf : LocallyRapidProfile a f) (he : ∀ z : profileDomain a, ∀ q, f z q = u z q) :
    ofProfile f hf = u :=
  ext he

/-- Each fixed slow slice is an algebra homomorphism to the rapid convolution algebra. -/
@[expose] def eval (z : profileDomain a) : SlowProfile a →ₐ[ℚ] RapidSeries :=
  (Pi.evalAlgHom ℚ (fun _ : profileDomain a ↦ RapidSeries) z).comp
    (slowProfileSubalgebra a).val

/-- Evaluation as an algebra homomorphism agrees with slice application. -/
@[simp] theorem eval_apply (z : profileDomain a) (u : SlowProfile a) : eval z u = u z := rfl

/-- Addition is coefficientwise. -/
@[simp] theorem add_apply (u w : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    (u + w) z q = u z q + w z q := rfl

/-- Multiplication is convolution in each slow slice. -/
@[simp] theorem mul_apply (u w : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    (u * w) z q = latticeConv (u z) (w z) q := rfl

/-- Restriction of ambient convolution is multiplication of the restricted profiles. -/
theorem ofProfile_conv {f g : ProfilePoint → WaveLattice → ℂ}
    (hf : LocallyRapidProfile a f) (hg : LocallyRapidProfile a g) :
    ofProfile (fun z ↦ latticeConv (f z) (g z)) (hf.conv hg) =
      ofProfile f hf * ofProfile g hg :=
  ext fun _ _ ↦ rfl

/-- Rational scalars act coefficientwise by complex multiplication. -/
@[simp] theorem rat_smul_apply (r : ℚ) (u : SlowProfile a) (z : profileDomain a)
    (q : WaveLattice) : (r • u) z q = (r : ℂ) * u z q := rfl

/-- The zero profile has zero coefficients. -/
@[simp] theorem zero_apply (z : profileDomain a) (q : WaveLattice) :
    (0 : SlowProfile a) z q = 0 := rfl

/-- The unit profile is the constant family of convolution units. -/
@[simp] theorem one_apply (z : profileDomain a) (q : WaveLattice) :
    (1 : SlowProfile a) z q = latticeDelta q := rfl

/-- The rational algebra map places its value in the joint zero mode. -/
@[simp] theorem algebraMap_apply (r : ℚ) (z : profileDomain a) (q : WaveLattice) :
    (algebraMap ℚ (SlowProfile a) r) z q = (r : ℂ) * latticeDelta q := rfl

/-- A smooth slow function belongs to the algebra as a joint zero mode. -/
@[expose] def zeroMode (h : ProfilePoint → ℂ) (hh : ContDiffOn ℝ ∞ h (profileDomain a)) :
    SlowProfile a :=
  ofProfile (fun z q ↦ h z * latticeDelta q) (LocallyRapidProfile.zero_mode hh)

/-- A smooth zero mode has the expected delta coefficients. -/
@[simp] theorem zeroMode_apply (h : ProfilePoint → ℂ)
    (hh : ContDiffOn ℝ ∞ h (profileDomain a)) (z : profileDomain a) (q : WaveLattice) :
    zeroMode h hh z q = h z * latticeDelta q := rfl

/-- Multiplying by a smooth zero mode scales each coefficient by its slow value. -/
theorem zeroMode_mul_apply (h : ProfilePoint → ℂ) (hh : ContDiffOn ℝ ∞ h (profileDomain a))
    (u : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    (zeroMode h hh * u) z q = h z * u z q := by
  rw [mul_apply]
  change latticeConv (h z • latticeDelta) (u z) q = _
  rw [lattice_conv_smul_left, lattice_conv_delta_left]
  rfl

/-- Slow time κ in the joint zero mode. -/
@[expose] def kappa (a : ℝ) : SlowProfile a :=
  zeroMode (Complex.ofRealCLM ∘ (Prod.fst : ProfilePoint → ℝ))
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).contDiffOn

/-- The real parameter ℓ as a constant joint zero mode. -/
@[expose] def ell (a ℓ : ℝ) : SlowProfile a :=
  zeroMode (fun _ ↦ (ℓ : ℂ)) contDiffOn_const

/-- The Fourier coefficients of slow time κ. -/
@[simp] theorem kappa_apply (z : profileDomain a) (q : WaveLattice) :
    kappa a z q = (z.val.1 : ℂ) * latticeDelta q := rfl

/-- The Fourier coefficients of the constant parameter ℓ. -/
@[simp] theorem ell_apply (ℓ : ℝ) (z : profileDomain a) (q : WaveLattice) :
    ell a ℓ z q = (ℓ : ℂ) * latticeDelta q := rfl

/-- All within jets of a representative are independent of its off-domain values. -/
theorem iteratedFDerivWithin_representative_eq (u : SlowProfile a)
    (f : ProfilePoint → WaveLattice → ℂ) (hf : ∀ z : profileDomain a, ∀ q, f z q = u z q)
    (n : ℕ) (z : profileDomain a) (q : WaveLattice) :
    iteratedFDerivWithin ℝ n (fun y ↦ u.representative y q) (profileDomain a) z =
      iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z :=
  profile_jet_eq_of_eqOn
    (fun _ hy ↦ funext fun m ↦ (u.representative_apply ⟨_, hy⟩ m).trans (hf ⟨_, hy⟩ m).symm)
    n z.property q

private def directionalProfile (v : ProfilePoint) (u : SlowProfile a) : SlowProfile a :=
  ofProfile (profileDirectionalDerivative a v u.representative)
    (u.locallyRapid_representative.directional_derivative v)

private theorem directionalProfile_apply_of_eq (v : ProfilePoint) (u : SlowProfile a)
    (f : ProfilePoint → WaveLattice → ℂ) (hf : ∀ z : profileDomain a, ∀ q, f z q = u z q)
    (z : profileDomain a) (q : WaveLattice) :
    directionalProfile v u z q = profileDirectionalDerivative a v f z q := by
  apply congrFun (profileDirectionalDerivative_eqOn _ v z.property) q
  exact fun _ hy ↦ funext fun m ↦ (u.representative_apply ⟨_, hy⟩ m).trans (hf ⟨_, hy⟩ m).symm

private def directionalLinearMap (v : ProfilePoint) : SlowProfile a →ₗ[ℚ] SlowProfile a where
  toFun := directionalProfile v
  map_add' u w := ext fun z q ↦ by
    change directionalProfile v (u + w) z q =
      directionalProfile v u z q + directionalProfile v w z q
    rw [directionalProfile_apply_of_eq v (u + w) (fun y m ↦ u.representative y m + w.representative y m)
      (fun y m ↦ by rw [add_apply, representative_apply, representative_apply])]
    change fderivWithin ℝ (fun y ↦ u.representative y q + w.representative y q)
      (profileDomain a) z v = _
    rw [fderivWithin_fun_add (uniqueDiffOn_profile_domain a z z.property)
      ((u.locallyRapid_representative.contDiffOn q).differentiableOn (by simp) z z.property)
      ((w.locallyRapid_representative.contDiffOn q).differentiableOn (by simp) z z.property)]
    rfl
  map_smul' r u := ext fun z q ↦ by
    change directionalProfile v (r • u) z q = (r : ℂ) * directionalProfile v u z q
    rw [directionalProfile_apply_of_eq v (r • u) (fun y m ↦ (r : ℂ) * u.representative y m)
      (fun y m ↦ by rw [rat_smul_apply, representative_apply])]
    change fderivWithin ℝ (fun y ↦ (r : ℂ) • u.representative y q) (profileDomain a) z v = _
    rw [fderivWithin_fun_const_smul (uniqueDiffOn_profile_domain a z z.property)
      ((u.locallyRapid_representative.contDiffOn q).differentiableOn (by simp) z z.property)]
    rfl

/-- Within differentiation in any fixed slow direction is a rational-linear derivation. -/
def directionalDerivation (v : ProfilePoint) : Derivation ℚ (SlowProfile a) (SlowProfile a) :=
  Derivation.mk' (directionalLinearMap v) fun u w ↦ ext fun z q ↦ by
    change directionalProfile v (u * w) z q =
      (u * directionalProfile v w + w * directionalProfile v u) z q
    rw [directionalProfile_apply_of_eq v (u * w)
      (fun y ↦ latticeConv (u.representative y) (w.representative y))
      (fun y m ↦ by
        rw [mul_apply, funext (u.representative_apply y), funext (w.representative_apply y)])]
    rw [add_apply, mul_apply, mul_apply, add_comm]
    rw [lattice_conv_comm_apply (w z : WaveLattice → ℂ)]
    have h := congrFun (u.locallyRapid_representative.directional_derivative_conv
      w.locallyRapid_representative v z.property) q
    rw [funext (u.representative_apply z), funext (w.representative_apply z)] at h
    exact h

/-- A directional derivative can be computed using any representative agreeing on the domain. -/
theorem directionalDerivation_apply_of_eq (v : ProfilePoint) (u : SlowProfile a)
    (f : ProfilePoint → WaveLattice → ℂ) (hf : ∀ z : profileDomain a, ∀ q, f z q = u z q)
    (z : profileDomain a) (q : WaveLattice) :
    directionalDerivation v u z q = profileDirectionalDerivative a v f z q :=
  directionalProfile_apply_of_eq v u f hf z q

/-- A directional derivative is the within-derivative of each represented coefficient. -/
theorem directionalDerivation_apply (v : ProfilePoint) (u : SlowProfile a)
    (z : profileDomain a) (q : WaveLattice) :
    directionalDerivation v u z q =
      fderivWithin ℝ (fun y ↦ u.representative y q) (profileDomain a) z v :=
  directionalDerivation_apply_of_eq v u u.representative u.representative_apply z q

/-- A directional derivative of a constructed profile uses its original ambient family. -/
@[simp] theorem directionalDerivation_ofProfile_apply (v : ProfilePoint)
    (f : ProfilePoint → WaveLattice → ℂ) (hf : LocallyRapidProfile a f)
    (z : profileDomain a) (q : WaveLattice) :
    directionalDerivation v (ofProfile f hf) z q = profileDirectionalDerivative a v f z q :=
  directionalDerivation_apply_of_eq v (ofProfile f hf) f (fun _ _ ↦ rfl) z q

/-- Restricting an ambient within-derivative gives the bundled profile derivative. -/
theorem directionalDerivation_ofProfile (v : ProfilePoint)
    (f : ProfilePoint → WaveLattice → ℂ) (hf : LocallyRapidProfile a f) :
    directionalDerivation v (ofProfile f hf) =
      ofProfile (profileDirectionalDerivative a v f) (hf.directional_derivative v) :=
  ext (directionalDerivation_ofProfile_apply v f hf)

/-- The derivation in the slow time coordinate κ. -/
@[expose] def kappaDerivation (a : ℝ) : Derivation ℚ (SlowProfile a) (SlowProfile a) :=
  directionalDerivation (1, 0, 0)

/-- The derivation in the first slow spatial coordinate. -/
@[expose] def spatialDerivation₁ (a : ℝ) : Derivation ℚ (SlowProfile a) (SlowProfile a) :=
  directionalDerivation (0, 1, 0)

/-- The derivation in the second slow spatial coordinate. -/
@[expose] def spatialDerivation₂ (a : ℝ) : Derivation ℚ (SlowProfile a) (SlowProfile a) :=
  directionalDerivation (0, 0, 1)

/-- Differentiating a smooth zero mode differentiates its slow coefficient. -/
@[simp] theorem directionalDerivation_zeroMode_apply (v : ProfilePoint) (h : ProfilePoint → ℂ)
    (hh : ContDiffOn ℝ ∞ h (profileDomain a)) (z : profileDomain a) (q : WaveLattice) :
    directionalDerivation v (zeroMode h hh) z q =
      fderivWithin ℝ h (profileDomain a) z v * latticeDelta q := by
  rw [zeroMode, directionalDerivation_ofProfile_apply]
  change fderivWithin ℝ (fun y ↦ h y * latticeDelta q) (profileDomain a) z v = _
  rw [fderivWithin_mul_const (uniqueDiffOn_profile_domain a z z.property)
    (hh.differentiableOn (by simp) z z.property)]
  exact mul_comm _ _

/-- The derivative of κ in a slow direction is its time component in the zero mode. -/
theorem directionalDerivation_kappa (v : ProfilePoint) :
    directionalDerivation v (kappa a) = ell a v.1 := by
  apply ext
  intro z q
  rw [kappa, directionalDerivation_zeroMode_apply, ell_apply]
  let L : ProfilePoint →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
  have hL := (L.hasFDerivWithinAt (x := z.val) (s := profileDomain a)).fderivWithin
    (uniqueDiffOn_profile_domain a z z.property)
  change fderivWithin ℝ L (profileDomain a) z v * latticeDelta q = _
  rw [hL]
  rfl

/-- All slow directional derivatives of the constant parameter ℓ vanish. -/
@[simp] theorem directionalDerivation_ell (v : ProfilePoint) (ℓ : ℝ) :
    directionalDerivation v (ell a ℓ) = 0 := by
  apply ext
  intro z q
  rw [ell, directionalDerivation_zeroMode_apply, fderivWithin_fun_const, zero_apply]
  exact zero_mul _

/-- The time derivative of κ is the unit profile. -/
@[simp] theorem kappaDerivation_kappa : kappaDerivation a (kappa a) = 1 := by
  rw [kappaDerivation, directionalDerivation_kappa]
  exact ext fun z q ↦ by simp

/-- The first spatial derivative of κ vanishes. -/
@[simp] theorem spatialDerivation₁_kappa : spatialDerivation₁ a (kappa a) = 0 := by
  rw [spatialDerivation₁, directionalDerivation_kappa]
  exact ext fun z q ↦ by simp

/-- The second spatial derivative of κ vanishes. -/
@[simp] theorem spatialDerivation₂_kappa : spatialDerivation₂ a (kappa a) = 0 := by
  rw [spatialDerivation₂, directionalDerivation_kappa]
  exact ext fun z q ↦ by simp

end SlowProfile

end

end NLW
