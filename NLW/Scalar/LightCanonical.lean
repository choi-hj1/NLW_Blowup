module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Null Hamiltonian flow under a coordinate change

The physical covector is obtained by inverse transpose of the coordinate derivative.
The two contributions from the coordinate Hessian cancel in its evolution.
-/

public section

open ContinuousLinearMap Set

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "D" => StrongDual ℝ E

/-- Recover the physical covector from the chart covector by inverse transpose. -/
@[expose] noncomputable def lightPhysicalCovector (Φ : E → E) (x : E) (ξ : D) : D :=
  ξ.comp (Ring.inverse (fderiv ℝ Φ x))

/-- Pull back a constant quadratic symbol on the physical cotangent space. -/
@[expose] noncomputable def lightPullbackSymbol (Φ : E → E) (b : D →L[ℝ] D →L[ℝ] ℝ)
    (x : E) (ξ : D) : ℝ :=
  b (lightPhysicalCovector Φ x ξ) (lightPhysicalCovector Φ x ξ)

/-- Pulling the recovered covector back through the coordinate derivative gives the chart
covector. -/
theorem light_physical_covector_apply_fderiv {Φ : E → E} {x : E}
    (h : IsUnit (fderiv ℝ Φ x)) (ξ : D) (w : E) :
    lightPhysicalCovector Φ x ξ (fderiv ℝ Φ x w) = ξ w := by
  change ξ ((Ring.inverse (fderiv ℝ Φ x) * fderiv ℝ Φ x) w) = ξ w
  rw [Ring.inverse_mul_cancel _ h]
  rfl

private theorem fderiv_light_quadratic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : D →L[ℝ] D →L[ℝ] ℝ) {g : X → D} {g' : X →L[ℝ] D} {q : X}
    (hg : HasFDerivAt g g' q) (v : X) :
    fderiv ℝ (fun z ↦ b (g z) (g z)) q v = b (g q) (g' v) + b (g' v) (g q) := by
  rw [(b.hasFDerivAt_of_bilinear hg hg).fderiv]
  rfl

/-- The fiber derivative of the pulled-back symbol is the physical quadratic differential
applied to the inverse pullback of the test covector. -/
theorem fderiv_light_pullback_symbol_fiber (Φ : E → E) (b : D →L[ℝ] D →L[ℝ] ℝ)
    (x : E) (ξ ζ : D) :
    fderiv ℝ (lightPullbackSymbol Φ b x) ξ ζ =
      b (lightPhysicalCovector Φ x ξ) (lightPhysicalCovector Φ x ζ) +
      b (lightPhysicalCovector Φ x ζ) (lightPhysicalCovector Φ x ξ) := by
  let A := Ring.inverse (fderiv ℝ Φ x)
  let L := (compL ℝ E E ℝ).flip A
  exact fderiv_light_quadratic b (L.hasFDerivAt (x := ξ)) ζ

variable [FiniteDimensional ℝ E]

private theorem hasFDerivAt_light_inverse {Φ : E → E} {x : E}
    (hΦ : ContDiffAt ℝ 2 Φ x) (h : IsUnit (fderiv ℝ Φ x)) :
    HasFDerivAt (fun y ↦ Ring.inverse (fderiv ℝ Φ y))
      ((-mulLeftRight ℝ (E →L[ℝ] E) (Ring.inverse (fderiv ℝ Φ x))
        (Ring.inverse (fderiv ℝ Φ x))).comp (fderiv ℝ (fderiv ℝ Φ) x)) x := by
  have hA := (hΦ.fderiv_right_succ (n := 1)).differentiableAt (by decide)
  obtain ⟨u, hu⟩ := h
  have hi : HasFDerivAt Ring.inverse (-mulLeftRight ℝ (E →L[ℝ] E)
      (Ring.inverse (fderiv ℝ Φ x)) (Ring.inverse (fderiv ℝ Φ x))) (fderiv ℝ Φ x) := by
    rw [← hu, Ring.inverse_unit]
    exact hasFDerivAt_ringInverse u
  exact hi.comp x hA.hasFDerivAt

/-- The base derivative at fixed chart covector contains the negative Hessian contraction
from differentiating the inverse transpose. -/
theorem fderiv_light_pullback_symbol_base {Φ : E → E} {x : E}
    (hΦ : ContDiffAt ℝ 2 Φ x) (h : IsUnit (fderiv ℝ Φ x))
    (b : D →L[ℝ] D →L[ℝ] ℝ) (ξ : D) (w : E) :
    fderiv ℝ (fun y ↦ lightPullbackSymbol Φ b y ξ) x w =
      -(b (lightPhysicalCovector Φ x ξ)
          (((lightPhysicalCovector Φ x ξ).comp (fderiv ℝ (fderiv ℝ Φ) x w)).comp
            (Ring.inverse (fderiv ℝ Φ x))) +
        b (((lightPhysicalCovector Φ x ξ).comp (fderiv ℝ (fderiv ℝ Φ) x w)).comp
            (Ring.inverse (fderiv ℝ Φ x))) (lightPhysicalCovector Φ x ξ)) := by
  have hη := ((compL ℝ E E ℝ ξ).hasFDerivAt).comp x (hasFDerivAt_light_inverse hΦ h)
  change HasFDerivAt (fun y ↦ lightPhysicalCovector Φ y ξ) _ x at hη
  rw [show (fun y ↦ lightPullbackSymbol Φ b y ξ) =
      (fun y ↦ b (lightPhysicalCovector Φ y ξ) (lightPhysicalCovector Φ y ξ)) by rfl,
    fderiv_light_quadratic b hη w]
  simp only [comp_apply, neg_apply, mulLeftRight_apply, compL_apply, map_neg,
    ← neg_add]
  rfl

/-- In normalized chart Hamilton equations, the physical covector has derivative zero.
The normalization is the same scalar multiplier in both equations. The first equation
tests the base velocity against each chart covector, and the second tests the covector
velocity against each chart tangent vector. -/
theorem hasDerivAt_light_physical_covector_zero {Φ : E → E}
    (b : D →L[ℝ] D →L[ℝ] ℝ) {x : ℝ → E} {ξ : ℝ → D} {t a : ℝ}
    {v : E} {p : D} (hΦ : ContDiffAt ℝ 2 Φ (x t)) (h : IsUnit (fderiv ℝ Φ (x t)))
    (hx : HasDerivAt x v t) (hξ : HasDerivAt ξ p t)
    (hv : ∀ ζ : D, ζ v = a * fderiv ℝ (lightPullbackSymbol Φ b (x t)) (ξ t) ζ)
    (hp : ∀ w : E, p w = -(a * fderiv ℝ (fun y ↦ lightPullbackSymbol Φ b y (ξ t)) (x t) w)) :
    HasDerivAt (fun s ↦ lightPhysicalCovector Φ (x s) (ξ s)) 0 t := by
  let A := fderiv ℝ Φ (x t)
  let H := fderiv ℝ (fderiv ℝ Φ) (x t)
  let η := lightPhysicalCovector Φ (x t) (ξ t)
  have hInv := (hasFDerivAt_light_inverse hΦ h).comp_hasDerivAt t hx
  obtain ⟨η', hη⟩ : ∃ η', HasDerivAt (fun s ↦ lightPhysicalCovector Φ (x s) (ξ s)) η' t :=
    ⟨_, hξ.clm_comp hInv⟩
  have hA := ((hΦ.fderiv_right_succ (n := 1)).differentiableAt (by decide)).hasFDerivAt
  have hnear : ∀ᶠ s in nhds t, IsUnit (fderiv ℝ Φ (x s)) :=
    (hA.comp_hasDerivAt t hx).continuousAt (Units.isOpen.mem_nhds h)
  have hzero : η' = 0 := by
    ext z
    obtain ⟨w, rfl⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp h).2 z
    change η' (A w) = (0 : D) (A w)
    have hAw : HasDerivAt (fun s ↦ fderiv ℝ Φ (x s) w) (H v w) t :=
      (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp_hasDerivAt t
        (hA.comp_hasDerivAt t hx)
    -- Differentiate the identity pairing the physical covector with the pushed-forward test vector.
    have hpair := hη.clm_apply hAw
    have hpair' := hpair.congr_of_eventuallyEq
      (hnear.mono fun s hs ↦ (light_physical_covector_apply_fderiv hs (ξ s) w).symm)
    have hpw := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt t hξ
    have hc := hpair'.unique hpw
    -- The base equation, Hessian symmetry and the fiber equation identify the two Hessian terms.
    have hsymm := (hΦ.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField,
      le_refl])).eq v w
    have heq : p w = η (H v w) := by
      rw [hp, fderiv_light_pullback_symbol_base hΦ h, mul_neg, neg_neg, hsymm]
      have hf := fderiv_light_pullback_symbol_fiber Φ b (x t) (ξ t) (η.comp (H w))
      exact (congrArg (a * ·) hf).symm.trans (hv (η.comp (H w))).symm
    rw [zero_apply]
    exact add_right_cancel (hc.trans (heq.trans (zero_add _).symm))
  rwa [hzero] at hη

/-- The physical vector represented by the differential of the constant quadratic symbol
at a covector. For a symmetric form this is twice the vector obtained by raising the covector. -/
noncomputable def lightQuadraticDirection (b : D →L[ℝ] D →L[ℝ] ℝ) (η : D) : E :=
  (Module.evalEquiv ℝ E).symm
    (((b η + b.flip η).toLinearMap).comp
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).toLinearMap)

/-- Pairing the physical direction against a covector gives the quadratic differential. -/
theorem apply_light_quadratic_direction (b : D →L[ℝ] D →L[ℝ] ℝ) (η ζ : D) :
    ζ (lightQuadraticDirection b η) = b η ζ + b ζ η := by
  unfold lightQuadraticDirection
  exact Module.apply_evalEquiv_symm_apply ℝ E ζ.toLinearMap _

/-- At a regular covector the physical direction is nonzero. -/
theorem light_quadratic_direction_ne_zero (b : D →L[ℝ] D →L[ℝ] ℝ) (η : D)
    (h : ∃ ζ : D, b η ζ + b ζ η ≠ 0) : lightQuadraticDirection b η ≠ 0 := by
  obtain ⟨ζ, hζ⟩ := h
  intro hz
  apply hζ
  rw [← apply_light_quadratic_direction, hz, map_zero]

/-- The fiber Hamilton equation alone transforms the base velocity into the normalized
physical direction. -/
theorem hasDerivAt_light_physical_position {Φ : E → E}
    (b : D →L[ℝ] D →L[ℝ] ℝ) {x : ℝ → E} {ξ : D} {t a : ℝ} {v : E}
    (hΦ : DifferentiableAt ℝ Φ (x t)) (h : IsUnit (fderiv ℝ Φ (x t)))
    (hx : HasDerivAt x v t)
    (hv : ∀ ζ : D, ζ v = a * fderiv ℝ (lightPullbackSymbol Φ b (x t)) ξ ζ) :
    HasDerivAt (fun s ↦ Φ (x s))
      (a • lightQuadraticDirection b (lightPhysicalCovector Φ (x t) ξ)) t := by
  have hpull (u : D) : lightPhysicalCovector Φ (x t) (u.comp (fderiv ℝ Φ (x t))) = u := by
    ext z
    obtain ⟨w, rfl⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp h).2 z
    exact light_physical_covector_apply_fderiv h _ w
  have hvel : a • lightQuadraticDirection b (lightPhysicalCovector Φ (x t) ξ) =
      fderiv ℝ Φ (x t) v := by
    apply (Module.bijective_dual_eval ℝ E).1
    ext ζ
    let ζ' : D := LinearMap.toContinuousLinearMap ζ
    change ζ' (_ : E) = ζ' (_ : E)
    have he := hv (ζ'.comp (fderiv ℝ Φ (x t)))
    rw [fderiv_light_pullback_symbol_fiber, hpull] at he
    simpa only [map_smul, smul_eq_mul, apply_light_quadratic_direction, comp_apply] using he.symm
  rw [hvel]
  exact hΦ.hasFDerivAt.comp_hasDerivAt t hx

/-- On an open connected parameter interval, a normalized null Hamiltonian path has one
constant physical covector and moves along its fixed null direction. Nullity is expressed
both in the quadratic symbol and by the pairing of the covector with its raised direction. -/
theorem light_null_bicharacteristic_coordinate_change {Φ : E → E}
    (b : D →L[ℝ] D →L[ℝ] ℝ) {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {x : ℝ → E} {ξ : ℝ → D} {v : ℝ → E} {p : ℝ → D}
    {a : ℝ → ℝ} (hΦ : ∀ t ∈ I, ContDiffAt ℝ 2 Φ (x t))
    (hinv : ∀ t ∈ I, IsUnit (fderiv ℝ Φ (x t)))
    (hx : ∀ t ∈ I, HasDerivAt x (v t) t) (hξ : ∀ t ∈ I, HasDerivAt ξ (p t) t)
    (hv : ∀ t ∈ I, ∀ ζ : D, ζ (v t) = a t * fderiv ℝ (lightPullbackSymbol Φ b (x t)) (ξ t) ζ)
    (hp : ∀ t ∈ I, ∀ w : E,
      p t w = -(a t * fderiv ℝ (fun y ↦ lightPullbackSymbol Φ b y (ξ t)) (x t) w))
    (hnull : lightPullbackSymbol Φ b (x t₀) (ξ t₀) = 0) :
    let η₀ := lightPhysicalCovector Φ (x t₀) (ξ t₀)
    let d := lightQuadraticDirection b η₀
    b η₀ η₀ = 0 ∧ η₀ d = 0 ∧ ∀ t ∈ I,
      lightPhysicalCovector Φ (x t) (ξ t) = η₀ ∧
      HasDerivAt (fun s ↦ Φ (x s)) (a t • d) t := by
  intro η₀ d
  have hnull₀ : b η₀ η₀ = 0 := hnull
  have hη (t : ℝ) (ht : t ∈ I) : HasDerivAt (fun s ↦ lightPhysicalCovector Φ (x s) (ξ s)) 0 t :=
    hasDerivAt_light_physical_covector_zero b (hΦ t ht) (hinv t ht) (hx t ht) (hξ t ht)
      (hv t ht) (hp t ht)
  refine ⟨hnull₀, ?_, fun t ht ↦ ?_⟩
  · rw [show d = lightQuadraticDirection b η₀ by rfl, apply_light_quadratic_direction,
      hnull₀, add_zero]
  · have hc : lightPhysicalCovector Φ (x t) (ξ t) = η₀ :=
      hI.is_const_of_deriv_eq_zero hIc (fun s hs ↦ (hη s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (hη s hs).deriv) ht ht₀
    have hd := hasDerivAt_light_physical_position b ((hΦ t ht).differentiableAt (by decide))
      (hinv t ht) (hx t ht) (hv t ht)
    rw [hc] at hd
    exact ⟨hc, hd⟩

end NLW
