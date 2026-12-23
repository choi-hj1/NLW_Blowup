module

public import NLW.Acoustic.OuterExactSlab
public import NLW.Acoustic.FinitePhysicalJet
import all NLW.Acoustic.FinitePhysicalConstraint
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FiniteFlowCharts
import all NLW.Acoustic.SeedLocalFrameContinuation
import Mathlib.Tactic.FieldSimp

/-! # The scalar profile of the exact solution and its first jet

Section 6.2, the constraints after (6.6). A profile `U` of `(κ, θ, y)` whose values on the moving
graphs are the comparison plus the scaled potential of the solution has the first derivatives
recorded in the solution array. This holds in both normalizations, in particular on the tilted
graphs of the transition. No identity between derivatives is assumed.
-/

public section

open Filter Metric Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Chart" => ℝ × ℝ × Space

local instance instCompactSpaceUnitSphereOuterExactReadout : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

variable {mode : FiniteGraphNormalization} {ε α L δ J : ℝ} {Ω : Angles}
  {height reference : Phys → ℝ} {a b μ : ℝ} {k : ℕ} {G : List Letter → ℝ → C(X, Vec)}
  {V : ℝ → C(X, Vec)}

/-- Section 6.2: the domain and the lower bound of the time matrix hold in every cap frame which
contains the point. -/
theorem OuterExactSolution.domain_and_mass
    (h : OuterExactSolution mode ε α L δ J Ω height reference a b μ k G V)
    (href : ContDiff ℝ ∞ reference) {t : ℝ} (ht : t ∈ Icc a b) (θ : Angles)
    (pole y : UnitSphere) {r : ℝ} (hy : (y : Space) ∈ acousticSphericalCap pole r) :
    let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
    let q : FiniteAcousticPoint := (acousticCapBackground pole y
      (acousticPhysicalTensorBackground mode ε J Ω height reference (t, θ, y)), G [] t x)
    q ∈ finiteAcousticPointDomain mode ε α L 0 ∧ ∀ z : Vec, μ * (∑ j, z j ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPhysicalPointCoefficients mode ε α L δ 0 q y).1 *ᵥ z) := by
  intro x q
  obtain ⟨p, hp, hd, hm, -⟩ := h.equation t ht θ y
  obtain ⟨hd', hc⟩ := seedPhysical_cap_domain_and_coefficients mode ε α L δ J Ω height reference
    href t θ y pole p hy hp (G [] t x) hd
  refine ⟨hd', fun z ↦ ?_⟩
  have h₁ := hm z
  rw [← hc] at h₁
  exact h₁

/-- Section 6.2: the reading of a profile `U` from the solution. On every graph of the interval its
value is the comparison plus the scaled potential. -/
def OuterExactProfile (mode : FiniteGraphNormalization) (ε : ℝ) (height reference : Phys → ℝ)
    (a b : ℝ) (G : List Letter → ℝ → C(X, Vec)) (U : Phys → ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere),
    U (height (t, θ, y), θ, y) = reference (height (t, θ, y), θ, y) +
      mode.potentialVariationScale ε *
        G [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) 0

/-- Section 6.2: the normalized potential of a profile `U` relative to the comparison, on the moving
graphs. -/
@[expose] noncomputable def outerExactPotential (mode : FiniteGraphNormalization) (ε : ℝ)
    (height U reference : Phys → ℝ) (x : Phys) : ℝ :=
  (mode.potentialVariationScale ε)⁻¹ * (U - reference) (height x, x.2)

/-- Section 6.2: the derivatives of the normalized potential along the evolution parameter, the
clock and the three rotations are the ones recorded in the solution array. They are computed from
the values of the profile on the graphs. -/
theorem OuterExactSolution.fderiv_potential_eq
    (h : OuterExactSolution mode ε α L δ J Ω height reference a b μ k G V)
    (hε : ε ≠ 0) (hJ : J ≠ 0) (hk : 1 ≤ k) (hμ : 0 < μ)
    (hh : ContDiff ℝ ∞ height) (href : ContDiff ℝ ∞ reference) {U : Phys → ℝ}
    (hU : OuterExactProfile mode ε height reference a b G U)
    {t : ℝ} (ht : t ∈ Ioo a b) (θ : Angles) (y : UnitSphere)
    (hUd : DifferentiableAt ℝ U (height (t, θ, (y : Space)), θ, (y : Space))) (i : Fin 5) :
    let x : Phys := (t, θ, (y : Space))
    let z : Vec := G [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
    let q : Fin 4 → ℝ := fun i ↦ (finiteGraphWeight ε i)⁻¹ * z i.succ.succ
    fderiv ℝ (outerExactPotential mode ε height U reference) x
        (acousticPhysicalSectionGenerators J Ω (y : Space) i) =
      finitePhysicalJetV (mode.b ε (acousticPhysicalHeightSpeed mode ε height x))
        (z 1 - mode.eta ε * q 0) q i := by
  intro x z q
  have htI := Ioo_subset_Icc_self ht
  let σ := mode.potentialVariationScale ε
  have hσ : σ ≠ 0 := by
    cases mode
    · exact pow_ne_zero _ hε
    · exact neg_ne_zero.mpr hε
  let f : Phys → ℝ := fun s ↦ σ⁻¹ * (U - reference) (height s, s.2)
  have hyn : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hfd : DifferentiableAt ℝ f x := by
    have h₁ : DifferentiableAt ℝ (fun s : Phys ↦ (height s, s.2)) x :=
      (hh.differentiable (by simp) x).prodMk differentiableAt_snd
    have h₂ : DifferentiableAt ℝ (U - reference) (height x, x.2) :=
      hUd.sub (href.differentiable (by simp) _)
    exact (h₂.comp x h₁).const_mul σ⁻¹
  have hval (t' : ℝ) (ht' : t' ∈ Icc a b) (z : Angles × Space) (hz : ‖z.2‖ = 1) :
      f (t', z) = finiteAcousticAmbientLift (G [] t') z 0 := by
    let v : UnitSphere := ⟨z.2, mem_sphere_zero_iff_norm.mpr hz⟩
    have he : z = (z.1, (v : Space)) := rfl
    have hu := hU t' ht' z.1 v
    change σ⁻¹ * (U (height (t', z), z) - reference (height (t', z), z)) = _
    have hu' : U (height (t', z), z) = reference (height (t', z), z) +
        σ * G [] t' (((z.1.1 : UnitAddCircle), (z.1.2 : UnitAddCircle)), v) 0 := hu
    rw [hu', add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hσ, one_mul]
    conv_rhs => rw [he, finiteAcousticAmbientLift_unit]
  change fderiv ℝ f x (acousticPhysicalSectionGenerators J Ω (y : Space) i) = _
  have hflow (j : Letter) : HasDerivAt
      (fun u ↦ (G [] t).comp (finiteAcousticTangentialFlow J j u)) (G [j] t) 0 := by
    simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using
      h.flow_deriv t htI [] (Nat.lt_of_lt_of_le Nat.zero_lt_one hk) j 0
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · obtain ⟨p, -, he⟩ := h.equation t htI θ y
    have hrow := (finiteAcousticPhysical_lifted_kinematic_time hJ hε Ω mode α L δ height reference hh
      (G []) (V t) (fun j ↦ G [j] t) (Icc a b) t θ p y (h.time_deriv t htI) hflow hμ he.2).1
    have hrow' := hrow.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hc : HasDerivAt (fun s : ℝ ↦ ((s, θ, (y : Space)) : Phys)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (θ, (y : Space)))
    have hf := (hfd.hasFDerivAt.comp_hasDerivAt t hc)
    have he' : (f ∘ fun s : ℝ ↦ ((s, θ, (y : Space)) : Phys)) =ᶠ[𝓝 t]
        fun s ↦ finiteAcousticAmbientLift (G [] s) (θ, (y : Space)) 0 := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      exact hval s hs (θ, (y : Space)) hyn
    have hu := (hf.congr_of_eventuallyEq he'.symm).unique hrow'
    simp only [finiteAcousticAmbientLift_unit] at hu
    exact hu
  · obtain ⟨c, hc₀, hcn, hc⟩ := exists_finiteAcousticPhysical_orbit J Ω θ y i
    let Y := (acousticPhysicalSectionGenerators J Ω (y : Space) i.succ).2
    have hc' : HasDerivAt c Y 0 := by simpa only [hc₀, Y] using hc 0
    have hgen : ((0 : ℝ), Y) = acousticPhysicalSectionGenerators J Ω (y : Space) i.succ := by
      have h₀ (j : Fin 4) : ((0 : ℝ), (acousticPhysicalSectionGenerators J Ω (y : Space) j.succ).2) =
          acousticPhysicalSectionGenerators J Ω (y : Space) j.succ :=
        Fin.cases rfl (fun _ ↦ rfl) j
      exact h₀ i
    have hfd' : HasFDerivAt f (fderiv ℝ f x) (t, c 0) := by
      rw [hc₀]
      exact hfd.hasFDerivAt
    have hf := hfd'.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) t).prodMk hc')
    have hyz : (y : Space) ≠ 0 := norm_ne_zero_iff.mp (by rw [hyn]; exact one_ne_zero)
    have hlift := hasFDerivAt_finiteAcousticAmbientLift hJ
      (p := (θ, (y : Space))) hyz hflow
    let pr : Vec →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    have hl₀ : DifferentiableAt ℝ (fun z ↦ finiteAcousticAmbientLift (G [] t) z 0)
        (θ, (y : Space)) := (pr.hasFDerivAt.comp _ hlift).differentiableAt
    have hl₁ : HasFDerivAt (fun z ↦ finiteAcousticAmbientLift (G [] t) z 0)
        (fderiv ℝ (fun z ↦ finiteAcousticAmbientLift (G [] t) z 0) (θ, (y : Space))) (c 0) := by
      rw [hc₀]
      exact hl₀.hasFDerivAt
    have hl := hl₁.comp_hasDerivAt 0 hc'
    have he : (f ∘ fun s : ℝ ↦ ((t, c s) : Phys)) =
        (fun z ↦ finiteAcousticAmbientLift (G [] t) z 0) ∘ c :=
      funext fun s ↦ hval t htI (c s) (hcn s)
    change HasDerivAt (f ∘ fun s : ℝ ↦ ((t, c s) : Phys)) (fderiv ℝ f x (0, Y)) 0 at hf
    rw [he, hgen] at hf
    rw [hf.unique hl]
    exact (h.gradient t htI θ y i).symm

/-- Section 6.2: the first jet of the profile at an interior graph is the first jet of the solution
array. The profile has to be differentiable at the point; its derivatives are computed, not assumed.
-/
theorem OuterExactSolution.firstJet_eq
    (h : OuterExactSolution mode ε α L δ J Ω height reference a b μ k G V)
    (hε : ε ≠ 0) (hJ : J ≠ 0) (hk : 1 ≤ k) (hμ : 0 < μ)
    (hh : ContDiff ℝ ∞ height) (href : ContDiff ℝ ∞ reference) {U : Phys → ℝ}
    (hU : OuterExactProfile mode ε height reference a b G U)
    {t : ℝ} (ht : t ∈ Ioo a b) (θ : Angles) (y pole : UnitSphere) {r : ℝ}
    (hy : (y : Space) ∈ acousticSphericalCap pole r)
    (hrate : fderiv ℝ height (t, θ, (y : Space)) (1, (0, 0), 0) ≠ 0)
    (hUd : DifferentiableAt ℝ U (height (t, θ, (y : Space)), θ, (y : Space))) :
    let q : FiniteAcousticPoint := (acousticCapBackground pole y
      (acousticPhysicalTensorBackground mode ε J Ω height reference (t, θ, y)),
        G [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y))
    finiteAcousticPointJet mode ε 0 q = acousticOuterFirst (scaledAcousticGraphJet (ε * J)
      (fun s : Chart ↦ U (s.2.1, s.1 • (ε⁻¹ • Ω) + θ, s.2.2)) 0 (height (t, θ, (y : Space))) y
      (acousticCapBasis pole y hy)) := by
  intro q
  exact finiteAcousticPointJet_eq_scaledAcousticGraphJet_of_pullback mode hε rfl Ω θ t y pole hy
    height reference U _ (hh.differentiable (by simp) _) hrate (href.differentiable (by simp) _)
    hUd fun i ↦ h.fderiv_potential_eq hε hJ hk hμ hh href hU ht θ y hUd i

end NLW
