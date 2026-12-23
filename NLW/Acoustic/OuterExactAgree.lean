module

public import NLW.Acoustic.OuterExactPhaseSolution
import NLW.Acoustic.OuterExactUnique
import NLW.Acoustic.OuterExactSection
import NLW.Acoustic.OuterDampingReadback
import all NLW.Acoustic.OuterExactPullback
import all NLW.Acoustic.OuterExactHandover
import all NLW.Acoustic.OuterExactReadout
import all NLW.Acoustic.FiniteNonlinearTrace

/-! # Agreement of a solution with an exact phase

Section 6.3, uniqueness near the initial surface. Let a solution stay inside the tube where the
coefficients of the system are defined and the time matrix is positive. An exact phase whose array
agrees with the solution on the initial graph agrees with it on the whole interval. The phase is not
assumed to stay in the tube: this follows by continuation, since the two agree up to the first time
at which it could leave.

The results summarized here hold under the hypotheses of `OuterExactSolution.eq_state_of_phase`.
-/

public section

open Filter Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Phys" => AcousticPhysicalSectionPoint

local instance instCompactSpaceUnitSphereOuterExactAgree : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

variable {mode : FiniteGraphNormalization} {ε α L δ J : ℝ} {Ω : Angles}
  {height reference U : Phys → ℝ} {a b μ : ℝ} {k : ℕ} {G : List Letter → ℝ → C(X, Vec)}
  {V : ℝ → C(X, Vec)}

/-- A solution on an interval is a solution on every smaller one. -/
theorem OuterExactSolution.mono
    (h : OuterExactSolution mode ε α L δ J Ω height reference a b μ k G V) {a' b' : ℝ}
    (ha : a ≤ a') (hb : b' ≤ b) :
    OuterExactSolution mode ε α L δ J Ω height reference a' b' μ k G V := by
  have hs : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  exact ⟨h.continuous_velocity, h.continuous_words, fun t ht ↦ (h.time_deriv t (hs ht)).mono hs,
    fun t ht ↦ h.flow_deriv t (hs ht), fun t ht ↦ h.equation t (hs ht),
    fun t ht ↦ h.gradient t (hs ht)⟩

/-- Section 6.3: the tube of the comparison. For differences of size at most `r` the coefficients
are defined on the graphs of `[a, b]` and the time matrix is at least `c`, in some cap about every
point. -/
@[expose] def OuterExactPhaseTube (mode : FiniteGraphNormalization) (ε α L J : ℝ) (Ω : Angles)
    (height reference : Phys → ℝ) (a b c r : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), ∃ pole : UnitSphere,
    (y : Space) ∈ acousticSphericalCap pole (1 / 4) ∧ ∀ u : Vec, ‖u‖ ≤ r →
    let q : FiniteAcousticPoint := (acousticCapBackground pole y
      (acousticPhysicalTensorBackground mode ε J Ω height reference (t, θ, y)), u)
    q ∈ finiteAcousticPointDomain mode ε α L 0 ∧ ∀ z : Vec, c * (∑ j, z j ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α L 0 0 q).1 *ᵥ z)

/-- Section 6.3, uniqueness near the initial surface, for the undamped system in either
normalization. The solution stays strictly inside the tube. The phase `U` has two derivatives at the
points of the graphs of `[a, b]` and solves the scaled equation there. If its array is the solution
on the first graph, it is the solution on all of them. -/
theorem OuterExactSolution.eq_state_of_phase
    (h : OuterExactSolution mode ε α L 0 J Ω height reference a b μ k G V) (hε : ε ≠ 0)
    (hJ : J ≠ 0) (hR : nullSphereRadius (α * L) = ε * J) (hab : a ≤ b) (hk : 1 ≤ k)
    (hh : ContDiff ℝ ∞ height) (hhp : AcousticPhysicalPeriodic height)
    (href : ContDiff ℝ ∞ reference) (hrefp : AcousticPhysicalPeriodic reference)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) {c r : ℝ} (hc : 0 < c)
    (htube : OuterExactPhaseTube mode ε α L J Ω height reference a b c r)
    (hsmall : ∀ t ∈ Icc a b, ‖G [] t‖ < r) (hUp : AcousticPhysicalPeriodic U)
    (hU₂ : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere),
      ContDiffAt ℝ 2 U (height (t, θ, (y : Space)), θ, (y : Space)))
    (heq : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere),
      scaledAcousticGraphRhs α L 0 (fun s ↦ U (dampingOrbit ε Ω θ s)) 0
        (height (t, θ, (y : Space))) y = 0)
    (hinit : ∀ (θ : Angles) (y : UnitSphere),
      outerExactState mode ε J Ω height U reference (a, θ, (y : Space)) =
        G [] a (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)) :
    ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere),
      outerExactState mode ε J Ω height U reference (t, θ, (y : Space)) =
        G [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) := by
  let A := outerExactState mode ε J Ω height U reference
  obtain ⟨S, -, -, hSc, -, -, hS, -, -⟩ := exists_outerExact_section hab J
    (periodic_outerExactState (mode := mode) (ε := ε) (J := J) (Ω := Ω) hhp hUp hrefp)
    fun t ht θ y ↦ contDiffAt_outerExactState hh (hU₂ t ht θ y)
      (href.of_le (by simp)).contDiffAt
  have hext {u v : C(X, Vec)} (h : ∀ (θ : Angles) (y : UnitSphere),
      u (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        v (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)) : u = v := by
    ext x : 1
    obtain ⟨⟨θ, y⟩, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    exact h θ y
  have hsub : Icc a b ⊆ {t | S t = G [] t} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin
      ((isClosed_eq hSc (h.continuous_words [])).inter isClosed_Icc)
      (hext fun θ y ↦ (hS a ⟨le_rfl, hab⟩ θ y).trans (hinit θ y)) ?_
    rintro x ⟨hx, hxI⟩
    have hxI' : x ∈ Icc a b := Ico_subset_Icc_self hxI
    have hxr : ‖S x‖ < r := by
      rw [show S x = G [] x from hx]
      exact hsmall x hxI'
    -- The phase stays in the tube for a short time.
    obtain ⟨d, hxd, hd⟩ : ∃ d ∈ Ioc x b, ∀ t ∈ Icc x d, ‖S t‖ ≤ r := by
      have hev : ∀ᶠ t in 𝓝 x, ‖S t‖ < r := (hSc.norm.tendsto x).eventually_lt_const hxr
      obtain ⟨e, he, heb⟩ := Metric.eventually_nhds_iff.mp hev
      refine ⟨min b (x + e / 2), ⟨lt_min hxI.2 (by linarith only [he]), min_le_left _ _⟩,
        fun t ht ↦ (heb ?_).le⟩
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith only [ht.2.trans (min_le_right _ _), he]
    have hsI : Icc x d ⊆ Icc a b := Icc_subset_Icc hxI.1 hxd.2
    obtain ⟨G', V', hG', hval⟩ := exists_outerExactSolution_of_phase (mode := mode) (U := U)
      (δ := 0) (Ω := Ω) hε hJ hR hxd.1 hc hh hhp href hrefp hrate hUp
      (fun t ht ↦ hU₂ t (hsI ht)) (fun t ht ↦ heq t (hsI ht)) (fun t ht θ y ↦ by
        obtain ⟨pole, hcap, hp⟩ := htube t (hsI ht) θ y
        have hnorm : ‖A (t, θ, (y : Space))‖ ≤ r := by
          rw [show A (t, θ, (y : Space)) = _ from (hS t (hsI ht) θ y).symm]
          exact ((S t).norm_coe_le_norm _).trans (hd t ht)
        obtain ⟨h₁, h₂⟩ := hp _ hnorm
        refine ⟨pole, hcap, h₁, fun z ↦ ?_⟩
        have h₃ := h₂ z
        rw [finiteAcousticPointCoefficients_cap_physical] at h₃
        exact h₃)
    have hx₀ : G' [] x = G [] x := (hext fun θ y ↦ (hval x ⟨le_rfl, hxd.1.le⟩ θ y).trans
      (hS x hxI' θ y).symm).trans hx
    have hagree := hG'.eq_of_initial_eq (h.mono hxI.1 hxd.2) hε le_rfl hk hc hh hhp href hrefp hrate
      hx₀
    refine mem_of_superset (Ioc_mem_nhdsGT hxd.1) fun t ht ↦ ?_
    have ht' : t ∈ Icc x d := Ioc_subset_Icc_self ht
    exact (hext fun θ y ↦ (hS t (hsI ht') θ y).trans (hval t ht' θ y).symm).trans (hagree t ht')
  intro t ht θ y
  rw [← hS t ht θ y, show S t = G [] t from hsub ht]

/-- If the array of a phase is the solution, the phase is read from the solution: its values
on the graphs are the comparison plus the scaled first component. -/
theorem outerExactProfile_of_state_eq (hε : ε ≠ 0)
    (hstate : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere),
      outerExactState mode ε J Ω height U reference (t, θ, (y : Space)) =
        G [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)) :
    OuterExactProfile mode ε height reference a b G U := by
  intro t ht θ y
  have h : (mode.potentialVariationScale ε)⁻¹ * (U (height (t, θ, (y : Space)), θ, (y : Space)) -
      reference (height (t, θ, (y : Space)), θ, (y : Space))) =
        G [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) 0 :=
    congrFun (hstate t ht θ y) 0
  rw [← h, mul_inv_cancel_left₀ (outerExact_potentialScale_ne_zero mode hε), add_sub_cancel]

end NLW
