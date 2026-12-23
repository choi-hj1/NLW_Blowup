module

public import NLW.Acoustic.OuterExactRegular
public import NLW.Acoustic.OuterExactEquation
public import NLW.Acoustic.OuterDampingTime
import NLW.Acoustic.OuterDampingReadback
import all NLW.Acoustic.OuterExactReadout
import all NLW.Acoustic.OuterExactPullback
import all NLW.Acoustic.OuterDampingTime
import all NLW.Acoustic.FiniteFlowCharts

/-! # The phase of a solution on the whole sphere

Section 6.2, after (6.6): the first order system comes from a phase. The phase `U` of a solution is
the comparison potential plus the scaled first component, read at the parameter of the graph through
the point. It has as many derivatives as the solution at the points of the open slab, its array is
the solution, and it solves the scaled equation there. This holds in both normalizations.

The results summarized here hold under the hypotheses of `contDiffAt_outerExactPhase` and
`OuterExactSolution.scaledAcousticGraphRhs_eq_zero`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Phys" => AcousticPhysicalSectionPoint

/-- Section 6.2: the phase of a solution, as a function of the height, the angles and the direction.
-/
def outerExactPhase (mode : FiniteGraphNormalization) (ε : ℝ) (height reference : Phys → ℝ)
    (G : List Letter → ℝ → C(X, Vec)) (q : Phys) : ℝ :=
  reference q + mode.potentialVariationScale ε *
    dampingLift (G []) (dampingTime height q, q.2) 0

variable {mode : FiniteGraphNormalization} {ε α L δ J : ℝ} {Ω : Angles}
  {height reference : Phys → ℝ} {a b μ : ℝ} {k n : ℕ} {G : List Letter → ℝ → C(X, Vec)}
  {V : ℝ → C(X, Vec)}

theorem outerExact_lift_unit (S : ℝ → C(X, Vec)) (t : ℝ) (θ : Angles) (y : UnitSphere) :
    dampingLift S (t, θ, (y : Space)) =
      S t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) :=
  finiteAcousticAmbientLift_unit (S t) θ y

/-- On every graph the phase is the comparison plus the scaled potential. -/
theorem outerExactPhase_height (hh : ContDiff ℝ ∞ height)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) < 0) (t : ℝ) (θ : Angles) (y : UnitSphere) :
    outerExactPhase mode ε height reference G (height (t, θ, (y : Space)), θ, (y : Space)) =
      reference (height (t, θ, (y : Space)), θ, (y : Space)) + mode.potentialVariationScale ε *
        G [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) 0 := by
  have h : dampingTime height (height (t, θ, (y : Space)), θ, (y : Space)) = t :=
    dampingTime_height hh hrate (t, θ, (y : Space))
  simp only [outerExactPhase, h, outerExact_lift_unit]

theorem outerExactProfile_phase (hh : ContDiff ℝ ∞ height)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) < 0) (a b : ℝ) :
    OuterExactProfile mode ε height reference a b G (outerExactPhase mode ε height reference G) :=
  fun t _ θ y ↦ outerExactPhase_height hh hrate t θ y

/-- The phase has the joint derivatives of the solution at the points of the open slab. -/
theorem contDiffAt_outerExactPhase (hreg : OuterExactRegular a b n G) (hh : ContDiff ℝ ∞ height)
    (href : ContDiff ℝ ∞ reference) (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) < 0) {x : Phys}
    (ht : x.1 ∈ Ioo a b) (hx : x.2.2 ≠ 0) :
    ContDiffAt ℝ n (outerExactPhase mode ε height reference G) (height x, x.2) := by
  obtain ⟨hT, -⟩ := contDiffAt_dampingTime hh hrate x
  have hval : dampingTime height (height x, x.2) = x.1 := dampingTime_height hh hrate x
  have hmap : ContDiffAt ℝ n (fun q : Phys ↦ ((dampingTime height q, q.2) : Phys))
      (height x, x.2) := (hT.of_le (by simp)).prodMk contDiffAt_snd
  have hL : ContDiffAt ℝ n (dampingLift (G [])) (dampingTime height (height x, x.2), x.2) := by
    rw [hval]
    exact hreg.contDiffAt ((isOpen_outerExactRegular a b).mem_nhds ⟨ht, hx⟩)
  have hc : ContDiffAt ℝ n (fun q : Phys ↦ dampingLift (G []) (dampingTime height q, q.2))
      (height x, x.2) :=
    ContDiffAt.comp (height x, x.2) (g := dampingLift (G []))
      (f := fun q : Phys ↦ ((dampingTime height q, q.2) : Phys)) hL hmap
  exact ((href.of_le (by simp)).contDiffAt).add (contDiffAt_const.mul (contDiffAt_pi.mp hc 0))

/-- The array of a phase with two derivatives is the solution, at the points of the open
slab. -/
theorem OuterExactSolution.state_eq
    (h : OuterExactSolution mode ε α L δ J Ω height reference a b μ k G V)
    (hε : ε ≠ 0) (hJ : J ≠ 0) (hk : 1 ≤ k) (hμ : 0 < μ) (hh : ContDiff ℝ ∞ height)
    (href : ContDiff ℝ ∞ reference) (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0)
    {U : Phys → ℝ} (hU : OuterExactProfile mode ε height reference a b G U) {t : ℝ}
    (ht : t ∈ Ioo a b) (θ : Angles) (y : UnitSphere)
    (hUd : DifferentiableAt ℝ U (height (t, θ, (y : Space)), θ, (y : Space))) :
    outerExactState mode ε J Ω height U reference (t, θ, (y : Space)) =
      G [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) :=
  (h.state_eq_array hε hJ hk hμ hh href hU ht θ y (hrate _) hUd).symm

/-- Section 6.2, after (6.6): a phase with two derivatives which is read from a solution solves the
scaled equation at the points of the open slab. -/
theorem OuterExactSolution.scaledAcousticGraphRhs_eq_zero
    (h : OuterExactSolution mode ε α L δ J Ω height reference a b μ k G V)
    (hε : ε ≠ 0) (hJ : J ≠ 0) (hR : nullSphereRadius (α * L) = ε * J) (hk : 1 ≤ k) (hμ : 0 < μ)
    (hh : ContDiff ℝ ∞ height) (href : ContDiff ℝ ∞ reference)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) {U : Phys → ℝ}
    (hU : OuterExactProfile mode ε height reference a b G U)
    (hU₂ : ∀ t ∈ Ioo a b, ∀ (θ : Angles) (y : UnitSphere),
      ContDiffAt ℝ 2 U (height (t, θ, (y : Space)), θ, (y : Space)))
    {t : ℝ} (ht : t ∈ Ioo a b) (θ : Angles) (y : UnitSphere) :
    scaledAcousticGraphRhs α L δ (fun s ↦ U (dampingOrbit ε Ω θ s)) 0
      (height (t, θ, (y : Space))) y = 0 := by
  have htI := Ioo_subset_Icc_self ht
  have hf : ContDiffAt ℝ 2 reference (height (t, θ, (y : Space)), θ, (y : Space)) :=
    (href.of_le (by simp)).contDiffAt
  let A := outerExactState mode ε J Ω height U reference
  have hA : ∀ s ∈ Ioo a b, ∀ (z : Angles × Space) (hz : ‖z.2‖ = 1), A (s, z) =
      G [] s (((z.1.1 : UnitAddCircle), (z.1.2 : UnitAddCircle)),
        ⟨z.2, mem_sphere_zero_iff_norm.mpr hz⟩) := fun s hs z hz ↦
    h.state_eq hε hJ hk hμ hh href hrate hU hs z.1 ⟨z.2, mem_sphere_zero_iff_norm.mpr hz⟩
      ((hU₂ s hs z.1 ⟨z.2, mem_sphere_zero_iff_norm.mpr hz⟩).differentiableAt (by simp))
  obtain ⟨hAd, -, -⟩ := hasFDerivAt_outerExactState (mode := mode) (ε := ε) (J := J) (Ω := Ω)
    (x := (t, θ, (y : Space))) hh (hU₂ t ht θ y) hf
  have hab : a < b := ht.1.trans ht.2
  let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hVt : V t x = fderiv ℝ A (t, θ, (y : Space)) (1, (0, 0), 0) :=
    section_time_eq_fderiv hab htI (h.time_deriv t htI) hAd (by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2)] with s hs
      exact hA s hs (θ, (y : Space)) hy)
  have hYt (i : Fin 4) : finiteAcousticClockDirections Ω (fun j ↦ G [j] t x) i =
      fderiv ℝ A (t, θ, (y : Space)) (acousticPhysicalSectionGenerators J Ω (y : Space) i.succ) :=
    finiteAcousticClockDirections_eq_fderiv hJ Ω (d := fun j ↦ G [j] t) (fun j ↦ by
      simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using
        h.flow_deriv t htI [] (Nat.lt_of_lt_of_le Nat.zero_lt_one hk) j 0) hAd
      (Eventually.of_forall fun z hz ↦ hA t ht z hz) i
  obtain ⟨pole, hcap, hdom, hmass, heq⟩ := h.equation t htI θ y
  have hz : A (t, θ, (y : Space)) = G [] t x := hA t ht (θ, (y : Space)) hy
  refine (outerExact_system_iff_scaledAcousticGraphRhs (mode := mode) (Ω := Ω) (δ := δ) hh hrate
    pole (hU₂ t ht θ y) hf hε hR hcap hμ ?_ ?_).mp ?_
  · change ((_, A (t, θ, (y : Space))) : FiniteAcousticPoint) ∈ _
    rw [hz]
    exact hdom
  · change ∀ w : Vec, _ ≤ w ⬝ᵥ (Matrix.of (finiteAcousticPhysicalPointCoefficients mode ε α L δ 0
      (_, A (t, θ, (y : Space))) y).1 *ᵥ w)
    rw [hz]
    exact hmass
  · change Matrix.of (finiteAcousticPhysicalPointCoefficients mode ε α L δ 0
        (_, A (t, θ, (y : Space))) y).1 *ᵥ fderiv ℝ A (t, θ, (y : Space)) (1, (0, 0), 0) +
      (∑ k : Fin 4, Matrix.of ((finiteAcousticPhysicalPointCoefficients mode ε α L δ 0
        (_, A (t, θ, (y : Space))) y).2.1 k) *ᵥ fderiv ℝ A (t, θ, (y : Space))
          (acousticPhysicalSectionGenerators J Ω (y : Space) k.succ)) =
      Matrix.of (finiteAcousticPhysicalPointCoefficients mode ε α L δ 0
        (_, A (t, θ, (y : Space))) y).2.2.1 *ᵥ A (t, θ, (y : Space)) +
      (finiteAcousticPhysicalPointCoefficients mode ε α L δ 0 (_, A (t, θ, (y : Space))) y).2.2.2
    rw [hz, ← hVt]
    simp only [← hYt]
    exact heq

end NLW
