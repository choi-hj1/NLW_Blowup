module

public import NLW.Angular.LayerPotential
public import NLW.Angular.ProfileDivision
public import NLW.Angular.ProfileSpectralOperators

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-! # Leading departure layer in the slow-profile algebra

The slow coordinates are `(r, y)`. The layer coefficient, logarithmic root, and
inward-normalized potential occupy the joint zero Fourier mode.
-/

public section

open scoped ContDiff

namespace NLW

noncomputable section

open SlowProfile

variable {a : ℝ} {Γ : ℝ × ℝ → ℝ}

private theorem contDiff_layerProfileParam (hΓ : ContDiff ℝ ∞ Γ) :
    ContDiff ℝ ∞ (fun z : ProfilePoint ↦ (Γ z.2, z.1)) :=
  (hΓ.comp contDiff_snd).prodMk contDiff_fst

/-- The positive logarithmic root is smooth in the layer coordinates. -/
theorem contDiff_layerProfileRoot (hΓ : ContDiff ℝ ∞ Γ) (hpos : ∀ y, 0 < Γ y) :
    ContDiff ℝ ∞ (fun z : ProfilePoint ↦ layerRoot (Γ z.2) z.1) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact (contDiffAt_layer_root (r := z.1) (hpos z.2)).comp z (f := fun w : ProfilePoint ↦ (Γ w.2, w.1))
    (contDiff_layerProfileParam hΓ).contDiffAt

/-- The inward-normalized primitive is smooth in the layer coordinates. -/
theorem contDiff_layerProfilePrimitive (hΓ : ContDiff ℝ ∞ Γ)
    (hpos : ∀ y, 0 < Γ y) :
    ContDiff ℝ ∞ (fun z : ProfilePoint ↦ layerPrimitive (Γ z.2) z.1) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact (contDiffAt_layer_primitive (r := z.1) (hpos z.2)).comp z (f := fun w : ProfilePoint ↦ (Γ w.2, w.1))
    (contDiff_layerProfileParam hΓ).contDiffAt

/-- The slow coefficient `Γ(y)` embedded in the joint zero mode. -/
@[expose] def layerProfileGamma (a : ℝ) (Γ : ℝ × ℝ → ℝ) (hΓ : ContDiff ℝ ∞ Γ) :
    SlowProfile a :=
  zeroMode (Complex.ofRealCLM ∘ fun z ↦ Γ z.2)
    (Complex.ofRealCLM.contDiff.comp (hΓ.comp contDiff_snd)).contDiffOn

/-- The positive logarithmic root `R̂₀(r,y)` embedded in the joint zero mode. -/
@[expose] def layerProfileU₀ (a : ℝ) (Γ : ℝ × ℝ → ℝ) (hΓ : ContDiff ℝ ∞ Γ)
    (hpos : ∀ y, 0 < Γ y) : SlowProfile a :=
  zeroMode (Complex.ofRealCLM ∘ fun z ↦ layerRoot (Γ z.2) z.1)
    (Complex.ofRealCLM.contDiff.comp (contDiff_layerProfileRoot hΓ hpos)).contDiffOn

/-- The inward-normalized leading potential `h₀(r,y)` in the joint zero mode. -/
@[expose] def layerProfileH₀ (a : ℝ) (Γ : ℝ × ℝ → ℝ) (hΓ : ContDiff ℝ ∞ Γ)
    (hpos : ∀ y, 0 < Γ y) : SlowProfile a :=
  zeroMode (Complex.ofRealCLM ∘ fun z ↦ layerPrimitive (Γ z.2) z.1)
    (Complex.ofRealCLM.contDiff.comp (contDiff_layerProfilePrimitive hΓ hpos)).contDiffOn

variable (hΓ : ContDiff ℝ ∞ Γ) (hpos : ∀ y, 0 < Γ y)

/-- The coefficients of the lifted slow parameter. -/
@[simp] theorem layerProfileGamma_apply (z : profileDomain a) (q : WaveLattice) :
    layerProfileGamma a Γ hΓ z q = (Γ z.val.2 : ℂ) * latticeDelta q :=
  zeroMode_apply _ _ z q

/-- The coefficients of the lifted positive root. -/
@[simp] theorem layerProfileU₀_apply (z : profileDomain a) (q : WaveLattice) :
    layerProfileU₀ a Γ hΓ hpos z q = (layerRoot (Γ z.val.2) z.val.1 : ℂ) * latticeDelta q :=
  zeroMode_apply _ _ z q

/-- The leading potential is the integral of half the velocity from the inward end. -/
theorem layerProfileH₀_apply (z : profileDomain a) (q : WaveLattice) :
    layerProfileH₀ a Γ hΓ hpos z q =
      ((layerPotential (fun p : (ℝ × ℝ) × ℝ ↦ layerRoot (Γ p.1) p.2 / 2)
        (z.val.2, z.val.1) : ℝ) : ℂ) * latticeDelta q := by
  have hp := layerPotential_layerRoot (r := z.val.1) (hpos z.val.2)
  change (layerPrimitive (Γ z.val.2) z.val.1 : ℂ) * latticeDelta q = _
  rw [← hp]
  rfl

/-- The radial profile derivation on a smooth zero mode uses the derivative
of its ambient radial slice, including at the boundary of the slow half-space. -/
theorem kappaDerivation_zeroMode_apply_of_hasDerivAt {f : ProfilePoint → ℂ}
    (hf : ContDiff ℝ ∞ f) (z : profileDomain a) (q : WaveLattice) {d : ℂ}
    (hd : HasDerivAt (fun t ↦ f (t, z.val.2)) d z.val.1) :
    kappaDerivation a (zeroMode f hf.contDiffOn) z q = d * latticeDelta q := by
  have hline : HasDerivAt (fun t : ℝ ↦ (t, z.val.2)) (1, 0) z.val.1 :=
    (hasDerivAt_id' z.val.1).prodMk (hasDerivAt_const z.val.1 z.val.2)
  have hfull := (hf.differentiable (by simp) z.val).hasFDerivAt
  have hdir := (hfull.comp_hasDerivAt z.val.1 hline).unique hd
  rw [kappaDerivation, directionalDerivation_zeroMode_apply,
    hfull.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_profile_domain a z z.property)]
  exact congrArg (fun w : ℂ ↦ w * latticeDelta q) hdir

/-- The slow parameter is independent of the radial coordinate. -/
@[simp] theorem kappaDerivation_layerProfileGamma :
    kappaDerivation a (layerProfileGamma a Γ hΓ) = 0 := by
  apply SlowProfile.ext
  intro z q
  have hd : HasDerivAt (fun _ : ℝ ↦ Complex.ofRealCLM (Γ z.val.2)) 0 z.val.1 :=
    hasDerivAt_const z.val.1 _
  calc
    kappaDerivation a (layerProfileGamma a Γ hΓ) z q = (0 : ℂ) * latticeDelta q :=
      kappaDerivation_zeroMode_apply_of_hasDerivAt
        (Complex.ofRealCLM.contDiff.comp (hΓ.comp contDiff_snd)) z q hd
    _ = (0 : SlowProfile a) z q := by rw [zero_mul, zero_apply]

/-- Radial differentiation of the root gives its exact positive slope. -/
theorem kappaDerivation_layerProfileU₀_apply (z : profileDomain a) (q : WaveLattice) :
    kappaDerivation a (layerProfileU₀ a Γ hΓ hpos) z q =
      ((layerRoot (Γ z.val.2) z.val.1 / (Γ z.val.2 + layerRoot (Γ z.val.2) z.val.1) : ℝ) : ℂ) *
        latticeDelta q :=
  kappaDerivation_zeroMode_apply_of_hasDerivAt
    (Complex.ofRealCLM.contDiff.comp (contDiff_layerProfileRoot hΓ hpos)) z q
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z.val.1 (hasDerivAt_layer_root (hpos z.val.2)))

/-- The leading nonlinear radial equation in the slow-profile algebra. -/
theorem layerProfile_leading :
    (layerProfileGamma a Γ hΓ + layerProfileU₀ a Γ hΓ hpos) *
      kappaDerivation a (layerProfileU₀ a Γ hΓ hpos) = layerProfileU₀ a Γ hΓ hpos := by
  have hsmooth : ContDiff ℝ ∞
      (Complex.ofRealCLM ∘ fun z : ProfilePoint ↦ Γ z.2 + layerRoot (Γ z.2) z.1) :=
    Complex.ofRealCLM.contDiff.comp
      ((hΓ.comp contDiff_snd).add (contDiff_layerProfileRoot hΓ hpos))
  have hsum : layerProfileGamma a Γ hΓ + layerProfileU₀ a Γ hΓ hpos =
      zeroMode (Complex.ofRealCLM ∘ fun z ↦ Γ z.2 + layerRoot (Γ z.2) z.1)
        hsmooth.contDiffOn := by
    apply SlowProfile.ext
    intro z q
    rw [add_apply, layerProfileGamma_apply, layerProfileU₀_apply, zeroMode_apply]
    change _ = (↑(Γ z.val.2 + layerRoot (Γ z.val.2) z.val.1) : ℂ) * latticeDelta q
    rw [Complex.ofReal_add, add_mul]
  apply SlowProfile.ext
  intro z q
  rw [hsum, zeroMode_mul_apply, kappaDerivation_layerProfileU₀_apply, ← mul_assoc]
  have hlead := add_mul_deriv_layer_root (r := z.val.1) (hpos z.val.2)
  rw [deriv_layer_root (hpos z.val.2)] at hlead
  have hcoeff := congrArg (fun t : ℝ ↦ (t : ℂ) * latticeDelta q) hlead
  simp only [Complex.ofReal_mul] at hcoeff
  rw [layerProfileU₀_apply]
  exact hcoeff

/-- The leading potential equation, with the rational half used by layer iteration. -/
theorem kappaDerivation_layerProfileH₀ :
    kappaDerivation a (layerProfileH₀ a Γ hΓ hpos) =
      algebraMap ℚ (SlowProfile a) (1 / 2 : ℚ) * layerProfileU₀ a Γ hΓ hpos := by
  apply SlowProfile.ext
  intro z q
  have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z.val.1
    (hasDerivAt_layer_primitive (r := z.val.1) (hpos z.val.2))
  rw [layerProfileH₀, kappaDerivation_zeroMode_apply_of_hasDerivAt
    (Complex.ofRealCLM.contDiff.comp (contDiff_layerProfilePrimitive hΓ hpos)) z q hd,
    ← Algebra.smul_def, rat_smul_apply, layerProfileU₀_apply]
  change (↑(layerRoot (Γ z.val.2) z.val.1 / 2) : ℂ) * latticeDelta q = _
  push_cast
  ring

/-- The sum of squares of the fast spatial derivations kills the leading potential. -/
theorem layerProfile_angularSquare_H₀ (P Λ : ℕ) :
    fastSpatialDerivation₁ P Λ (fastSpatialDerivation₁ P Λ (layerProfileH₀ a Γ hΓ hpos)) +
      fastSpatialDerivation₂ P Λ (fastSpatialDerivation₂ P Λ (layerProfileH₀ a Γ hΓ hpos)) = 0 := by
  have h₁ : fastSpatialDerivation₁ P Λ (layerProfileH₀ a Γ hΓ hpos) = 0 :=
    fastDirectionalDerivation_zeroMode _ _ _ _ _
  have h₂ : fastSpatialDerivation₂ P Λ (layerProfileH₀ a Γ hΓ hpos) = 0 :=
    fastDirectionalDerivation_zeroMode _ _ _ _ _
  rw [h₁, h₂, map_zero, map_zero, add_zero]

/-- Angular averaging fixes every smooth joint zero mode. -/
theorem angularMean_zeroMode (f : ProfilePoint → ℂ)
    (hf : ContDiffOn ℝ ∞ f (profileDomain a)) :
    angularMean (zeroMode f hf) = zeroMode f hf := by
  apply SlowProfile.ext
  intro z q
  rw [angularMean_apply]
  by_cases hq : q = 0
  · subst q
    rw [ite_eq_left (show (0 : WaveLattice).1 = 0 from rfl)]
  · simp only [zeroMode_apply, latticeDelta, ite_eq_right hq, mul_zero, ite_self]

/-- Angular averaging fixes the slow layer parameter. -/
@[simp] theorem angularMean_layerProfileGamma :
    angularMean (layerProfileGamma a Γ hΓ) = layerProfileGamma a Γ hΓ :=
  angularMean_zeroMode _ _

/-- Angular averaging fixes the leading velocity. -/
@[simp] theorem angularMean_layerProfileU₀ :
    angularMean (layerProfileU₀ a Γ hΓ hpos) = layerProfileU₀ a Γ hΓ hpos :=
  angularMean_zeroMode _ _

/-- Angular averaging fixes the leading potential. -/
@[simp] theorem angularMean_layerProfileH₀ :
    angularMean (layerProfileH₀ a Γ hΓ hpos) = layerProfileH₀ a Γ hΓ hpos :=
  angularMean_zeroMode _ _

end

end NLW
