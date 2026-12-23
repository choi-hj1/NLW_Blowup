module

public import NLW.Angular.SlowProfileAlgebra
public import NLW.Angular.ProfileCoefficient

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Radial zero modes of slow profiles

Smooth scalar functions of κ embed as joint zero modes. The slow time derivation
agrees with scalar differentiation, including at the boundary of the slow domain.
This embeds the normalized radial potential coefficients and their velocities.
-/

public section

open scoped ContDiff

namespace NLW
namespace SlowProfile

noncomputable section

variable {a : ℝ}

/-- A joint zero mode recovers the original function at the zero lattice index. -/
@[simp] theorem zeroMode_apply_zero (h : ProfilePoint → ℂ)
    (hh : ContDiffOn ℝ ∞ h (profileDomain a)) (z : profileDomain a) :
    zeroMode h hh z 0 = h z := by
  simp only [zeroMode_apply, latticeDelta, ite_true, mul_one]

/-- Equality of slow zero modes is exactly equality of the scalar functions on the domain. -/
theorem zeroMode_eq_iff {f g : ProfilePoint → ℂ}
    (hf : ContDiffOn ℝ ∞ f (profileDomain a)) (hg : ContDiffOn ℝ ∞ g (profileDomain a)) :
    zeroMode f hf = zeroMode g hg ↔ Set.EqOn f g (profileDomain a) := by
  constructor
  · intro h z hz
    simpa only [zeroMode_apply_zero] using congrArg (fun u : SlowProfile a ↦ u ⟨z, hz⟩ 0) h
  · intro h
    apply ext
    intro z q
    rw [zeroMode_apply, zeroMode_apply, h z.property]

/-- Embed a smooth complex-valued function of κ into the joint zero mode. -/
@[expose] def kappaZeroMode (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) : SlowProfile a :=
  zeroMode (fun z ↦ f z.1) (hf.comp contDiff_fst).contDiffOn

/-- The coefficients of a κ-only zero mode. -/
@[simp] theorem kappaZeroMode_apply (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (z : profileDomain a) (q : WaveLattice) :
    kappaZeroMode f hf z q = f z.val.1 * latticeDelta q := by
  rw [kappaZeroMode, zeroMode_apply]

/-- A κ-only zero mode determines the scalar function on the closed κ half-line. -/
theorem kappaZeroMode_eq_iff {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (kappaZeroMode f hf : SlowProfile a) = kappaZeroMode g hg ↔ Set.EqOn f g (Set.Ici a) := by
  rw [kappaZeroMode, kappaZeroMode, zeroMode_eq_iff]
  exact ⟨fun h x hx ↦ h (show (x, 0, 0) ∈ profileDomain a from ⟨hx, Set.mem_univ _⟩),
    fun h _ hz ↦ h hz.1⟩

/-- The embedding takes scalar addition to addition of profiles. -/
theorem kappaZeroMode_add {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (kappaZeroMode (fun κ ↦ f κ + g κ) (hf.add hg) : SlowProfile a) =
      kappaZeroMode f hf + kappaZeroMode g hg := by
  apply ext
  intro z q
  simp only [kappaZeroMode_apply, add_apply, add_mul]

/-- The embedding takes scalar multiplication to slice convolution of profiles. -/
theorem kappaZeroMode_mul {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (kappaZeroMode (fun κ ↦ f κ * g κ) (hf.mul hg) : SlowProfile a) =
      kappaZeroMode f hf * kappaZeroMode g hg := by
  apply ext
  intro z q
  rw [kappaZeroMode_apply,
    show (kappaZeroMode f hf : SlowProfile a) =
        zeroMode (fun y ↦ f y.1) (hf.comp contDiff_fst).contDiffOn from rfl,
    zeroMode_mul_apply, kappaZeroMode_apply, mul_assoc]

/-- The directional derivative of a κ-only mode uses the κ component of the direction. -/
theorem directionalDerivation_kappaZeroMode_apply (v : ProfilePoint)
    (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (z : profileDomain a) (q : WaveLattice) :
    directionalDerivation v (kappaZeroMode f hf) z q =
      (v.1 • deriv f z.val.1) * latticeDelta q := by
  rw [kappaZeroMode, directionalDerivation_zeroMode_apply]
  have hd := ((hf.differentiable (by simp) z.val.1).hasDerivAt.hasFDerivAt.comp z.val
    (hasFDerivAt_fst (𝕜 := ℝ))).hasFDerivWithinAt (s := profileDomain a)
  change fderivWithin ℝ (f ∘ Prod.fst) (profileDomain a) z.val v * latticeDelta q = _
  rw [hd.fderivWithin (uniqueDiffOn_profile_domain a z z.property)]
  rfl

/-- κ differentiation of a smooth scalar mode is the mode of its ordinary derivative. -/
@[simp] theorem kappaDerivation_kappaZeroMode (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) :
    kappaDerivation a (kappaZeroMode f hf) =
      kappaZeroMode (deriv f) (contDiff_infty_iff_deriv.mp hf).2 := by
  apply ext
  intro z q
  rw [kappaDerivation, directionalDerivation_kappaZeroMode_apply, kappaZeroMode_apply]
  simp only [one_smul]

/-- The first slow spatial derivative of a κ-only zero mode vanishes. -/
@[simp] theorem spatialDerivation₁_kappaZeroMode (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) :
    spatialDerivation₁ a (kappaZeroMode f hf) = 0 := by
  apply ext
  intro z q
  rw [spatialDerivation₁, directionalDerivation_kappaZeroMode_apply, zero_apply]
  simp only [zero_smul, zero_mul]

/-- The second slow spatial derivative of a κ-only zero mode vanishes. -/
@[simp] theorem spatialDerivation₂_kappaZeroMode (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) :
    spatialDerivation₂ a (kappaZeroMode f hf) = 0 := by
  apply ext
  intro z q
  rw [spatialDerivation₂, directionalDerivation_kappaZeroMode_apply, zero_apply]
  simp only [zero_smul, zero_mul]

/-- The normalized scalar radial potential coefficient is smooth in κ. -/
theorem contDiff_radialProfilePotentialCoeff (c : ℕ → ℝ) (ℓ : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (radialProfilePotentialCoeff c ℓ n) := by
  by_cases hn : n % 2 = 0
  · rw [show radialProfilePotentialCoeff c ℓ n = fun κ ↦
        c (n / 2 + 1) * ℓ ^ (n / 2 + 1) * (κ ^ (n / 2 + 1) - 1) /
          (2 * ((n / 2 + 1 : ℕ) : ℝ)) from
      funext fun κ ↦ by simp only [radialProfilePotentialCoeff, ite_eq_left hn]]
    exact (contDiff_const.mul ((contDiff_id.pow _).sub contDiff_const)).div_const _
  · rw [show radialProfilePotentialCoeff c ℓ n = fun _ ↦ 0 from
      funext fun κ ↦ by simp only [radialProfilePotentialCoeff, ite_eq_right hn]]
    exact contDiff_const

/-- Lift the normalized radial potential coefficient of degree `n + 2` to a slow profile. -/
@[expose] def radialPotentialCoeff (a : ℝ) (c : ℕ → ℝ) (ℓ : ℝ) (n : ℕ) : SlowProfile a :=
  kappaZeroMode (Complex.ofRealCLM ∘ radialProfilePotentialCoeff c ℓ n)
    (Complex.ofRealCLM.contDiff.comp (contDiff_radialProfilePotentialCoeff c ℓ n))

/-- The lifted radial potential has the original scalar coefficient in the joint zero mode. -/
@[simp] theorem radialPotentialCoeff_apply (c : ℕ → ℝ) (ℓ : ℝ) (n : ℕ)
    (z : profileDomain a) (q : WaveLattice) :
    radialPotentialCoeff a c ℓ n z q =
      (radialProfilePotentialCoeff c ℓ n z.val.1 : ℂ) * latticeDelta q := by
  exact kappaZeroMode_apply _ _ z q

/-- The lifted radial velocity coefficient is the common radial Taylor term of degree `n + 2`. -/
@[expose] def radialVelocityCoeff (a : ℝ) (c : ℕ → ℝ) (ℓ : ℝ) (n : ℕ) : SlowProfile a :=
  kappaZeroMode (Complex.ofRealCLM ∘ fun κ ↦
    if n % 2 = 0 then c (n / 2 + 1) * ℓ ^ (n / 2 + 1) * κ ^ (n / 2) else 0)
    (Complex.ofRealCLM.contDiff.comp (by
      by_cases hn : n % 2 = 0
      · simp only [ite_eq_left hn]
        exact contDiff_const.mul (contDiff_id.pow _)
      · simp only [ite_eq_right hn]
        exact contDiff_const))

/-- The lifted radial velocity has the even Taylor coefficient and vanishes at odd degrees. -/
@[simp] theorem radialVelocityCoeff_apply (c : ℕ → ℝ) (ℓ : ℝ) (n : ℕ)
    (z : profileDomain a) (q : WaveLattice) :
    radialVelocityCoeff a c ℓ n z q =
      ((if n % 2 = 0 then c (n / 2 + 1) * ℓ ^ (n / 2 + 1) * z.val.1 ^ (n / 2)
        else 0 : ℝ) : ℂ) * latticeDelta q := by
  exact kappaZeroMode_apply _ _ z q

/-- The κ derivative of the lifted potential carries half of the radial velocity coefficient. -/
theorem kappaDerivation_radialPotentialCoeff_apply (c : ℕ → ℝ) (ℓ : ℝ) (n : ℕ)
    (z : profileDomain a) (q : WaveLattice) :
    kappaDerivation a (radialPotentialCoeff a c ℓ n) z q =
      ((if n % 2 = 0 then c (n / 2 + 1) * ℓ ^ (n / 2 + 1) * z.val.1 ^ (n / 2) / 2
        else 0 : ℝ) : ℂ) * latticeDelta q := by
  have hd := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z.val.1
    (hasDerivAt_radialProfilePotentialCoeff c ℓ n z.val.1)).deriv
  rw [radialPotentialCoeff, kappaDerivation_kappaZeroMode, kappaZeroMode_apply]
  exact congrArg (fun w : ℂ ↦ w * latticeDelta q) hd

/-- In the slow-profile algebra, twice the κ derivative is the radial velocity coefficient. -/
theorem two_mul_kappaDerivation_radialPotentialCoeff (c : ℕ → ℝ) (ℓ : ℝ) (n : ℕ) :
    2 * kappaDerivation a (radialPotentialCoeff a c ℓ n) = radialVelocityCoeff a c ℓ n := by
  apply ext
  intro z q
  rw [two_mul, add_apply, kappaDerivation_radialPotentialCoeff_apply, ← add_mul,
    ← Complex.ofReal_add, radialVelocityCoeff_apply]
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn, ite_eq_left hn, add_halves]
  · rw [ite_eq_right hn, ite_eq_right hn, zero_add]

end

end SlowProfile
end NLW
