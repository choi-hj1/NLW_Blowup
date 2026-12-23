module

public import NLW.Acoustic.OuterDampingUndamped
public import NLW.Acoustic.OuterExactTime
public import NLW.Acoustic.OuterExactPullback
import NLW.Acoustic.OuterDampingModes
import all NLW.Acoustic.OuterDampingData
import all NLW.Acoustic.OuterDampingPullback
import NLW.Acoustic.OuterDampingReadback
import NLW.Acoustic.OuterExactJets
import NLW.Acoustic.OuterExactOverlap
import all NLW.Acoustic.OuterDampingUndamped
import all NLW.Acoustic.OuterExactPullback
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FiniteNonlinearPatch
import all NLW.Acoustic.FiniteNonlinearGalerkin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The coefficients along an exact phase

Section 6.2. The time matrix and the fluxes of the finite system depend on the comparison only
through the first jet of the actual phase. They are the same when the phase itself is the comparison
and the difference is zero. Suppose the point formed from the state of the phase, in one of the two
normalizations, lies in the domain and has a positive time matrix and bounded fluxes. Then the point
at zero difference in the outgoing normalization has these properties, with a loss of `ε²` in both
bounds.

The results summarized here hold under the hypotheses of `DampingZeroBounds.of_outgoing` and
`DampingZeroBounds.of_transition`.
-/

public section

noncomputable section

open Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "P" => AcousticPhysicalSectionPoint
local notation "Vec" => Fin 6 → ℝ

/-- The covariant Hessian of a profile with two derivatives at the point is
symmetric. -/
theorem damping_profileHessian_symmetric (ε J : ℝ) (Ω : ℝ × ℝ) {f : P → ℝ} {x : P}
    (hf : ContDiffAt ℝ 2 f x) (v w : (ℝ × ℝ) × Space) :
    acousticPhysicalProfileHessian ε J Ω f x v w = acousticPhysicalProfileHessian ε J Ω f x w v := by
  have hk := hf.isSymmSndFDerivAt (by simp) (acousticPhysicalProfileDirections ε J Ω v)
    (acousticPhysicalProfileDirections ε J Ω w)
  simp only [acousticPhysicalProfileHessian, acousticPhysicalAngularMetric, sub_apply,
    smul_apply, smul_eq_mul, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]
  rw [hk, real_inner_comm]

/-- The conditions at the zero point of an exact phase: the coefficients are
defined, the time matrix is at least `c`, and the angular fluxes are at most
`F`, in the frame of the cap about `pole`. -/
@[expose] def DampingZeroBounds (ε α L J c F : ℝ) (Ω : ℝ × ℝ) (height U : P → ℝ)
    (pole y : UnitSphere) (t : ℝ) (θ : ℝ × ℝ) : Prop :=
  dampingZeroPoint ε J Ω height U pole y t θ ∈ finiteAcousticPointDomain .outgoing ε α L 0 ∧
  (∀ z : Vec, c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients .outgoing
    ε α L 0 0 (dampingZeroPoint ε J Ω height U pole y t θ)).1 *ᵥ z)) ∧
  ∀ (i : Fin 3) (l l' : Fin 6), |(finiteAcousticPointCoefficients .outgoing ε α L 0 0
    (dampingZeroPoint ε J Ω height U pole y t θ)).2.1 i.succ l l'| ≤ F

variable {ε α L J : ℝ} {Ω : ℝ × ℝ} {height U : P → ℝ} {t : ℝ} {θ : ℝ × ℝ} {pole y : UnitSphere}

/-- The bounds at the zero point do not depend on the cap. -/
theorem DampingZeroBounds.change_cap {c F r s : ℝ} {pole' : UnitSphere}
    (h : DampingZeroBounds ε α L J c F Ω height U pole y t θ)
    (hcap : (y : Space) ∈ acousticSphericalCap pole r)
    (hcap' : (y : Space) ∈ acousticSphericalCap pole' s)
    (hU : ContDiffAt ℝ 2 U (height (t, θ, (y : Space)), θ, (y : Space))) :
    DampingZeroBounds ε α L J c F Ω height U pole' y t θ := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨hiff, hco⟩ := finiteAcousticPointCoefficients_cap_eq (mode := .outgoing) (α := α)
    (ℓ := L) (δ := 0) (γ := 0) (ε := ε) hcap' hcap
    (acousticPhysicalTensorBackground .outgoing ε J Ω height U (t, θ, y))
    (fun v w ↦ damping_profileHessian_symmetric ε J Ω hU v w) (0 : Vec)
  have hc : finiteAcousticPointCoefficients .outgoing ε α L 0 0
      (dampingZeroPoint ε J Ω height U pole' y t θ) =
      finiteAcousticPointCoefficients .outgoing ε α L 0 0
        (dampingZeroPoint ε J Ω height U pole y t θ) := hco h₁
  refine ⟨hiff.mpr h₁, fun z ↦ ?_, fun i l l' ↦ ?_⟩
  · rw [hc]
    exact h₂ z
  · rw [hc]
    exact h₃ i l l'

/-- The zero point has the first jet of the phase, and it is defined as soon as
the jet is nondegenerate. -/
private theorem damping_zeroPoint_jet (hε : ε ≠ 0) (hR : nullSphereRadius (α * L) = ε * J)
    (hh : ContDiff ℝ ∞ height) (hnz : ∀ x : P, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) {r : ℝ}
    (hcap : (y : Space) ∈ acousticSphericalCap pole r)
    (hU : ContDiffAt ℝ 2 U (height (t, θ, (y : Space)), θ, (y : Space))) :
    let p := dampingZeroPoint ε J Ω height U pole y t θ
    let j := acousticOuterFirst (scaledAcousticGraphJet (nullSphereRadius (α * L))
      (fun s ↦ U (dampingOrbit ε Ω θ s)) 0 (height (t, θ, (y : Space))) y
        (acousticCapBasis pole y hcap))
    finiteAcousticPointJet .outgoing ε 0 p = j ∧ p.prevFirst = j := by
  intro p j
  have hz : dampingArray ε J Ω height U U (t, θ, (y : Space)) = 0 := by
    rw [dampingArray_sub]
    have h₀ : (fun x ↦ U x - U x) = (0 : P → ℝ) := by
      funext x
      exact sub_self _
    rw [h₀]
    have h₁ : dampingPotential ε height 0 0 = fun _ ↦ 0 := by
      funext x
      simp [dampingPotential]
    have h₂ (x : P) : dampingRadial ε height 0 0 x = 0 := by
      simp [dampingRadial]
    have h₃ (x : P) (i : Fin 4) :
        acousticPhysicalSectionGradient J Ω (dampingPotential ε height 0 0) x i = 0 := by
      simp [acousticPhysicalSectionGradient, h₁]
    rw [dampingArray_eq_readings]
    funext i
    refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i) i
    · exact congrFun h₁ _
    · simp only [Fin.cases_succ, Fin.cases_zero, h₂, h₃, mul_zero, add_zero]
      rfl
    · simp only [Fin.cases_succ, h₃, mul_zero]
      rfl
  constructor
  · have h := finiteAcousticPointJet_dampingArray (J := J) (Ω := Ω) hh hnz pole hU hU hε hR hcap
    rw [hz] at h
    exact h
  · exact acousticCapComparisonFirst_eq_scaledAcousticGraphJet hR Ω θ y pole hcap U
      (hU.differentiableAt (by simp))

/-- A point in one of the two rows with the geometry of the graph and the first
jet of the phase gives the bounds at the zero point. -/
private theorem damping_zeroBounds_of_point {mode : FiniteGraphNormalization} {c F r : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hc : 0 ≤ c) (hF : 0 ≤ F)
    (hR : nullSphereRadius (α * L) = ε * J)
    (hh : ContDiff ℝ ∞ height) (hnz : ∀ x : P, fderiv ℝ height x (1, (0, 0), 0) ≠ 0)
    (hcap : (y : Space) ∈ acousticSphericalCap pole r)
    (hU : ContDiffAt ℝ 2 U (height (t, θ, (y : Space)), θ, (y : Space)))
    {q : FiniteAcousticPoint} (hq : q ∈ finiteAcousticPointDomain mode ε α L 0)
    (hspeed : q.speed = (dampingZeroPoint ε J Ω height U pole y t θ).speed)
    (hheight : q.height = (dampingZeroPoint ε J Ω height U pole y t θ).height)
    (hshear : q.shear = (dampingZeroPoint ε J Ω height U pole y t θ).shear)
    (hframe : q.frame = (dampingZeroPoint ε J Ω height U pole y t θ).frame)
    (hjet : finiteAcousticPointJet mode ε 0 q =
      acousticOuterFirst (scaledAcousticGraphJet (nullSphereRadius (α * L))
        (fun s ↦ U (dampingOrbit ε Ω θ s)) 0 (height (t, θ, (y : Space))) y
          (acousticCapBasis pole y hcap)))
    (hmass : ∀ z : Vec, c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of
      (finiteAcousticPhysicalPointCoefficients mode ε α L 0 0 q y).1 *ᵥ z))
    (hflux : ∀ (i : Fin 3) (l l' : Fin 6),
      |(finiteAcousticPhysicalPointCoefficients mode ε α L 0 0 q y).2.1 i.succ l l'| ≤ F) :
    DampingZeroBounds ε α L J (ε ^ 2 * c) ((ε ^ 2)⁻¹ * F) Ω height U pole y t θ := by
  let p := dampingZeroPoint ε J Ω height U pole y t θ
  obtain ⟨hj, hprev⟩ := damping_zeroPoint_jet (α := α) (L := L) (Ω := Ω) (U := U) hε.ne' hR hh hnz
    hcap hU
  have hjj : finiteAcousticPointJet .outgoing ε 0 p = finiteAcousticPointJet mode ε 0 q :=
    hj.trans hjet.symm
  have hseg : q.speed ≠ 0 ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      ScaledAcousticJet.chartDenom α L q.height ≠ 0 ∧
      acousticOuterNumerator α L q.height
        (AffineMap.lineMap q.prevFirst (finiteAcousticPointJet mode ε 0 q) s) ≠ 0 ∧
      acousticOuterSlope α
        (AffineMap.lineMap q.prevFirst (finiteAcousticPointJet mode ε 0 q) s) ≠ 0 := hq
  have hd : p.speed ≠ 0 := hspeed ▸ hseg.1
  have hend := hseg.2 1 (right_mem_Icc.mpr zero_le_one)
  rw [AffineMap.lineMap_apply_one, hheight] at hend
  have hdom : p ∈ finiteAcousticPointDomain .outgoing ε α L 0 := by
    change p.speed ≠ 0 ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      ScaledAcousticJet.chartDenom α L p.height ≠ 0 ∧
      acousticOuterNumerator α L p.height
        (AffineMap.lineMap p.prevFirst (finiteAcousticPointJet .outgoing ε 0 p) s) ≠ 0 ∧
      acousticOuterSlope α
        (AffineMap.lineMap p.prevFirst (finiteAcousticPointJet .outgoing ε 0 p) s) ≠ 0
    refine ⟨hd, fun s _ ↦ ?_⟩
    rw [hjj, show p.prevFirst = finiteAcousticPointJet mode ε 0 q from hprev.trans hjet.symm,
      AffineMap.lineMap_same_apply]
    exact hend
  -- The time and flux matrices of the point `q` in terms of the geometry of `p`.
  have hqm : Matrix.of (finiteAcousticPhysicalPointCoefficients mode ε α L 0 0 q y).1 =
      acousticOuterCompletedMass mode ε p.speed α L p.height
        (finiteAcousticPointJet mode ε 0 q) p.shear (Matrix.of p.frame) y := by
    rw [← hspeed, ← hheight, ← hshear, ← hframe]
    rfl
  have hqf (i : Fin 4) : (finiteAcousticPhysicalPointCoefficients mode ε α L 0 0 q y).2.1 i =
      acousticOuterCompletedFlux mode ε p.speed α L p.height
        (finiteAcousticPointJet mode ε 0 q) p.shear (Matrix.of p.frame) y i := by
    rw [← hspeed, ← hheight, ← hshear, ← hframe]
    rfl
  have hpc : finiteAcousticPointCoefficients .outgoing ε α L 0 0 p =
      finiteAcousticPhysicalPointCoefficients .outgoing ε α L 0 0 p y :=
    finiteAcousticPointCoefficients_cap_physical pole y _ _
  have hpm : Matrix.of (finiteAcousticPhysicalPointCoefficients .outgoing ε α L 0 0 p y).1 =
      acousticOuterCompletedMass .outgoing ε p.speed α L p.height
        (finiteAcousticPointJet mode ε 0 q) p.shear (Matrix.of p.frame) y := by
    rw [← hjj]
    rfl
  have hpf (i : Fin 4) : (finiteAcousticPhysicalPointCoefficients .outgoing ε α L 0 0 p y).2.1 i =
      acousticOuterCompletedFlux .outgoing ε p.speed α L p.height
        (finiteAcousticPointJet mode ε 0 q) p.shear (Matrix.of p.frame) y i := by
    rw [← hjj]
    rfl
  have hε₂ : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε₁
  have hinv : 1 ≤ (ε ^ 2)⁻¹ := (one_le_inv₀ (pow_pos hε 2)).mpr hε₂
  refine ⟨hdom, fun z ↦ ?_, fun i l l' ↦ ?_⟩
  · rw [show finiteAcousticPointCoefficients .outgoing ε α L 0 0
      (dampingZeroPoint ε J Ω height U pole y t θ) = _ from hpc, hpm]
    rw [hqm] at hmass
    cases mode with
    | transition => exact damping_completedMass_outgoing hε hε₁ hd hc hmass z
    | outgoing =>
      refine le_trans ?_ (hmass z)
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hc hε₂)
        (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  · rw [show finiteAcousticPointCoefficients .outgoing ε α L 0 0
      (dampingZeroPoint ε J Ω height U pole y t θ) = _ from hpc, hpf]
    have h₁ := hflux i l l'
    rw [hqf] at h₁
    cases mode with
    | transition =>
      exact (damping_completedFlux_outgoing hε hε₁ hd i.succ l l').trans
        (mul_le_mul_of_nonneg_left h₁ (by positivity))
    | outgoing => exact h₁.trans (le_mul_of_one_le_left hF hinv)

/-- Section 6.2: the zero point from the state of the phase in the outgoing normalization. The state
is taken relative to any comparison `f`. -/
theorem DampingZeroBounds.of_outgoing {c F r : ℝ} {f : P → ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hc : 0 ≤ c) (hF : 0 ≤ F) (hR : nullSphereRadius (α * L) = ε * J) (hh : ContDiff ℝ ∞ height)
    (hnz : ∀ x : P, fderiv ℝ height x (1, (0, 0), 0) ≠ 0)
    (hcap : (y : Space) ∈ acousticSphericalCap pole r)
    (hU : ContDiffAt ℝ 2 U (height (t, θ, (y : Space)), θ, (y : Space)))
    (hf : ContDiffAt ℝ 2 f (height (t, θ, (y : Space)), θ, (y : Space))) :
    let q : FiniteAcousticPoint := (acousticCapBackground pole y
      (acousticPhysicalTensorBackground .outgoing ε J Ω height f (t, θ, y)),
        outerExactState .outgoing ε J Ω height U f (t, θ, (y : Space)))
    q ∈ finiteAcousticPointDomain .outgoing ε α L 0 →
    (∀ z : Vec, c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of
      (finiteAcousticPointCoefficients .outgoing ε α L 0 0 q).1 *ᵥ z)) →
    (∀ (i : Fin 3) (l l' : Fin 6),
      |(finiteAcousticPointCoefficients .outgoing ε α L 0 0 q).2.1 i.succ l l'| ≤ F) →
    DampingZeroBounds ε α L J (ε ^ 2 * c) ((ε ^ 2)⁻¹ * F) Ω height U pole y t θ := by
  intro q hq hmass hflux
  have hco : finiteAcousticPointCoefficients .outgoing ε α L 0 0 q =
      finiteAcousticPhysicalPointCoefficients .outgoing ε α L 0 0 q y :=
    finiteAcousticPointCoefficients_cap_physical pole y _ _
  rw [hco] at hmass hflux
  exact damping_zeroBounds_of_point hε hε₁ hc hF hR hh hnz hcap hU hq rfl rfl rfl rfl
    (finiteAcousticPointJet_outerExactState hh hnz pole hU hf hε.ne' hR hcap) hmass hflux

/-- Section 6.2: the zero point from the state of the phase in the transition normalization, where
the graphs are parametrized by `r = s / ε²`. -/
theorem DampingZeroBounds.of_transition {c F r : ℝ} {f : P → ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hc : 0 ≤ c) (hF : 0 ≤ F) (hR : nullSphereRadius (α * L) = ε * J) (hh : ContDiff ℝ ∞ height)
    (hnz : ∀ x : P, fderiv ℝ height x (1, (0, 0), 0) < 0)
    (hcap : (y : Space) ∈ acousticSphericalCap pole r)
    (hU : ContDiffAt ℝ 2 U (height (ε ^ 2 * t, θ, (y : Space)), θ, (y : Space)))
    (hf : ContDiffAt ℝ 2 f (height (ε ^ 2 * t, θ, (y : Space)), θ, (y : Space))) :
    let q : FiniteAcousticPoint := (acousticCapBackground pole y
      (acousticPhysicalTensorBackground .transition ε J Ω (outerExactTransitionHeight ε height) f
        (t, θ, y)),
      outerExactState .transition ε J Ω (outerExactTransitionHeight ε height) U f
        (t, θ, (y : Space)))
    q ∈ finiteAcousticPointDomain .transition ε α L 0 →
    (∀ z : Vec, c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of
      (finiteAcousticPointCoefficients .transition ε α L 0 0 q).1 *ᵥ z)) →
    (∀ (i : Fin 3) (l l' : Fin 6),
      |(finiteAcousticPointCoefficients .transition ε α L 0 0 q).2.1 i.succ l l'| ≤ F) →
    DampingZeroBounds ε α L J (ε ^ 2 * c) ((ε ^ 2)⁻¹ * F) Ω height U pole y (ε ^ 2 * t) θ := by
  intro q hq hmass hflux
  have hco : finiteAcousticPointCoefficients .transition ε α L 0 0 q =
      finiteAcousticPhysicalPointCoefficients .transition ε α L 0 0 q y :=
    finiteAcousticPointCoefficients_cap_physical pole y _ _
  rw [hco] at hmass hflux
  have hjet := finiteAcousticPointJet_outerExactState (mode := .transition) (J := J) (Ω := Ω)
    (U := U) (f := f) (θ := θ) (t := t)
    (contDiff_outerExactTransitionHeight ε hh)
    (fun x ↦ (outerExact_transitionHeight_rate hε hh hnz x).ne) pole hU hf hε.ne' hR hcap
  exact damping_zeroBounds_of_point (t := ε ^ 2 * t) hε hε₁ hc hF hR hh (fun x ↦ (hnz x).ne) hcap
    hU hq (outerExact_heightSpeed_transitionHeight hε.ne' hh (t, θ, (y : Space))) rfl
    (outerExact_sectionGradient_transitionHeight ε J Ω hh (t, θ, (y : Space))) rfl hjet hmass hflux

end NLW
