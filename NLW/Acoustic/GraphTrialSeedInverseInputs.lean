module

public import NLW.Acoustic.GraphTrialSeedFrozenInverse

import all NLW.Radial.JoinedCompatibleSpace

/-! # Discharged inputs for the joined seed frozen inverse

Sections 5.6 and 6.1. This module discharges several structural inputs of
`exists_joinedCompatibleCompactInverse_of_basicB` and `exists_seedJoinedFrozenInverse_of_fullDomain`
using the actual compatible space, angular degree projections, and physical boundary and radial
tests of the project:

* injectivity of the source pairing `rhs.comp toSource` when `rhs` is an inner
  product pairing against a test map with dense range;
* uniqueness of the full-domain weak inverse from triviality of the
  degree-restricted kernels of `joinedCompatibleEnergyForm`;
* elimination of the separate `energy`, `hread`, `N`, and `M` inputs in
  `exists_seedJoinedFrozenInverse_of_fullDomain` and coupling with the
  compact-perturbation inverse `H`, together with the vanishing of the actual
  exterior trace and shell radial tests on the recovered field.
-/

public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NLW

section Inputs

variable {R a b S₀ ε : ℝ} {Ω : ℝ × ℝ}
variable {ρb : C(BallForcingDomain R, ℝ)} {ρx : C(UnitSphere, ℝ)}
variable (hR : 0 < R) (hab : a < b)

local notation "Energy" => JoinedPhysicalModalL2 R a b S₀
local notation "Src" => JoinedL2Source R a b S₀ ρb ρx
local notation "Compatible" => (joinedCompatibleSpace ε Ω S₀ hR hab)

variable (α : ℝ) (v : ℝ → ℝ) (c : OuterCoefficients)
variable (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
variable (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
variable (hq : ContinuousOn c.q (Icc a b))

local notation "BaseForm" =>
  (joinedCompatibleEnergyForm (ε := ε) (Ω := Ω) (S := S₀) hR hab α v c hv hden hP hb hq)

/-- Section 5.6: an inner-product source pairing against a compatible test map with dense range
separates sources, so precomposition with any injective `toSource` satisfies the `hsep` input of
`exists_seedJoinedFrozenInverse_of_fullDomain`. -/
theorem injective_rhs_comp_of_denseRange
    {H Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (test : Compatible →L[ℝ] H) (hdense : DenseRange test)
    (toSource : Q →L[ℝ] H) (hinj : Function.Injective toSource) :
    Function.Injective
      (((innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ H) test).comp toSource) := by
  intro y₁ y₂ h
  apply hinj
  apply sub_eq_zero.mp
  rw [← map_sub]
  have hzero (u : Compatible) : ⟪toSource (y₁ - y₂), test u⟫_ℝ = 0 := by
    have he := congrArg (fun L : Compatible →L[ℝ] ℝ ↦ L u) h
    change ⟪toSource y₁, test u⟫_ℝ = ⟪toSource y₂, test u⟫_ℝ at he
    rw [map_sub, inner_sub_left, he, sub_self]
  have hle : Dense {z : H | ⟪toSource (y₁ - y₂), z⟫_ℝ = 0} :=
    hdense.mono fun z hz ↦ by
      rcases hz with ⟨u, rfl⟩
      exact hzero u
  have hall (z : H) : ⟪toSource (y₁ - y₂), z⟫_ℝ = 0 :=
    closure_minimal (fun _ hz ↦ hz)
      (isClosed_eq (innerSL ℝ (toSource (y₁ - y₂))).continuous continuous_const)
      (hle z)
  exact inner_self_eq_zero.mp (hall (toSource (y₁ - y₂)))

/-- Section 5.6: triviality of the kernel of `joinedCompatibleEnergyForm` on each spherical degree
space implies triviality of its kernel on the whole compatible space. -/
theorem joinedCompatible_eq_zero_of_degree_kernel
    (hdeg : ∀ l (z : Compatible),
      z.val ∈ joinedCompatibleDegreeSpace ε Ω S₀ hR hab l → BaseForm z = 0 → z = 0)
    {z : Compatible} (hz : BaseForm z = 0) : z = 0 := by
  apply Subtype.ext
  refine eq_zero_of_joinedCompatibleDegreeProj_eq_zero hR hab z.property fun l ↦ ?_
  let zl : Compatible :=
    ⟨joinedCompatibleDegreeProj ε Ω S₀ hR hab l z.val,
      joinedCompatibleDegreeProj_mem hR hab l z.val⟩
  have hzl : BaseForm zl = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    have hker : ∀ u ∈ Compatible,
        joinedFullDomainEnergyForm α v c hv hden hP hb hq z.val u = 0 := by
      intro u hu
      have he : BaseForm z ⟨u, hu⟩ = 0 := by rw [hz]; rfl
      exact he
    exact joinedCompatibleDegreeProj_kernel hR hab l α v c hv hden hP hb hq
      z.property hker w.val w.property
  letI instCompleteSpaceGraphTrialSeedInverseInputs :
      CompleteSpace (joinedCompatibleDegreeSpace ε Ω S₀ hR hab l) :=
    isClosed_closure.completeSpace_coe
  have hmem : zl.val ∈ joinedCompatibleDegreeSpace ε Ω S₀ hR hab l :=
    Submodule.starProjection_apply_mem _ _
  exact congrArg Subtype.val (hdeg l zl hmem hzl)

/-- Section 5.6: uniqueness of a weak inverse for `joinedCompatibleEnergyForm` follows from
triviality of the degree-restricted kernels. -/
theorem joinedCompatible_huniq_of_degree_kernel
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (rhs : F →L[ℝ] Compatible →L[ℝ] ℝ) (H : F →L[ℝ] Compatible)
    (hweak : ∀ f, BaseForm (H f) = rhs f)
    (hdeg : ∀ l (z : Compatible),
      z.val ∈ joinedCompatibleDegreeSpace ε Ω S₀ hR hab l → BaseForm z = 0 → z = 0) :
    ∀ f (u : Compatible), (∀ q, BaseForm u q = rhs f q) → H f = u := by
  refine (joinedCompatible_huniq_iff hR hab BaseForm rhs H hweak).mpr ?_
  intro z hz
  exact joinedCompatible_eq_zero_of_degree_kernel hR hab α v c hv hden hP hb hq hdeg
    (ContinuousLinearMap.ext hz)

section HigherInputs

variable {S I T Q V V₀ : Type*} [Fintype S]
variable {X E : S → Type*} [∀ j, MeasurableSpace (X j)]
variable [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
variable [∀ j, CompleteSpace (E j)]
variable {μ : (j : S) → Measure (X j)} {ν : I → (j : S) → Measure (X j)}
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable [AddCommGroup V] [Module ℝ V] [AddCommGroup V₀] [Module ℝ V₀]

local notation "Slots" => SeedJoinedSlots E μ

/-- Sections 5.6 and 6.1. Couples `exists_joinedCompatibleCompactInverse_of_basicB` with
`exists_seedJoinedFrozenInverse_of_fullDomain` using `P := rhs.comp K`, constructing `energy` from
`hmem`, and taking `N := norm` with `M := 1`. The recovered field automatically satisfies the weak
equation for `H`, the project's exterior trace condition, and its shell radial derivative tests. -/
theorem exists_seedJoinedFrozenInverse_of_compactInputs
    (p : ℕ) (hp : Odd p) {pMin : ℕ} (hpMin : pMin ≤ p)
    {ε₀ : ℝ} (hε : ε ∈ Ioo 0 ε₀)
    (rhs : Src →L[ℝ] Compatible →L[ℝ] ℝ)
    (sourceCore : V₀ →ₗ[ℝ] Src) (energyCore : V₀ →ₗ[ℝ] Compatible)
    (hdenseCore : DenseRange sourceCore) {Cbase : ℝ}
    (hbase : ∀ w, ‖energyCore w‖ ≤ Cbase * ‖sourceCore w‖)
    (hcoreBase : ∀ w, BaseForm (energyCore w) = rhs (sourceCore w))
    (K : Compatible →L[ℝ] Src) (hcompact : IsCompactOperator K)
    {C : ℝ} (hC : 0 ≤ C)
    (hbasicB : ∀ f u, (BaseForm + rhs.comp K) u = rhs f → ‖u‖ ≤ C * ‖f‖)
    (toSource : Q →L[ℝ] Src)
    (hsep : Function.Injective (rhs.comp toSource))
    (forget : Slots →L[ℝ] Energy) (tests : T → Slots →L[ℝ] ℝ)
    (weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j))
    (ref : I) (href : ∀ j (z : Lp (E j) 2 (μ j)), ‖weight ref j z‖ = ‖z‖)
    (source : V →ₗ[ℝ] Q) (jet : V →ₗ[ℝ] Slots)
    (hdense : DenseRange source)
    (hmem : ∀ w, forget (jet w) ∈ Compatible)
    (htest : ∀ w k, tests k (jet w) = 0)
    (hcore : ∀ w, (BaseForm + rhs.comp K) ⟨forget (jet w), hmem w⟩ = rhs (toSource (source w)))
    (order : S → ℕ) {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hrec : ∀ i w j, ‖weight i j (jet w j)‖ ≤
      C₁ * ∑ k ∈ Finset.univ.filter (fun k ↦ order k < order j),
        ‖weight i k (jet w k)‖ + C₀ * ‖source w‖)
    (A : Slots →ₗ[ℝ] Q)
    (hOp : ∀ u (hu : forget u ∈ Compatible), (∀ k, tests k u = 0) →
      (BaseForm + rhs.comp K) ⟨forget u, hu⟩ = rhs (toSource (A u))) :
    ∃ (H : Src →L[ℝ] Compatible) (Gi : Q →L[ℝ] Slots),
      ‖H‖ ≤ C ∧
      (∀ f, (BaseForm + rhs.comp K) (H f) = rhs f) ∧
      (∀ f u, (BaseForm + rhs.comp K) u = rhs f → H f = u) ∧
      ‖Gi‖ ≤ seedJoinedRecoveryConstant order C₀ C₁ ∧
      (∀ y, A (Gi y) = y) ∧
      (∀ y, forget (Gi y) = (H (toSource y) : Energy)) ∧
      (∀ y, forget (Gi y) ∈ Compatible) ∧
      (∀ y, joinedPhysicalModalTrace hab (forget (Gi y)) = 0) ∧
      (∀ y (w : ℝ → ℝ) (hw : ContDiff ℝ 1 w), w b = 0 →
        joinedCompatibleShellRadialTest w hw (forget (Gi y)) = 0) ∧
      (∀ y k, tests k (Gi y) = 0) ∧
      (∀ i y, seedJoinedCenterNorm weight i (Gi y) ≤
        seedJoinedRecoveryConstant order C₀ C₁ * ‖y‖) ∧
      (∀ y, ‖forget (Gi y)‖ ≤ (C * ‖toSource‖) * ‖y‖) ∧
      (∀ u, forget u ∈ Compatible → (∀ k, tests k u = 0) →
        ‖forget u‖ ≤ (C * ‖toSource‖) * ‖A u‖) := by
  obtain ⟨H, hHnorm, hHweak, hHuniq⟩ :=
    exists_joinedCompatibleCompactInverse_of_basicB hR hab α v c hv hden hP hb hq
      rhs sourceCore energyCore hdenseCore hbase hcoreBase K hcompact hC hbasicB
  let energy : V →ₗ[ℝ] Compatible := (forget.toLinearMap.comp jet).codRestrict Compatible hmem
  obtain ⟨Gi, hGinorm, hGA, hGdir, hGtest, hGcenter, hGlow, hAlow⟩ :=
    exists_seedJoinedFrozenInverse_of_fullDomain hR hab α v c hv hden hP hb hq
      p hp hpMin hε (rhs.comp K) rhs toSource hsep forget tests weight ref href
      source jet energy hdense (fun _ ↦ rfl) htest hcore order hC₀ hC₁ hrec
      A hOp hC zero_le_one (fun z ↦ ‖z‖) (fun z ↦ by simp only [one_mul, le_refl]) hbasicB
  have hmatch (y : Q) : forget (Gi y) = (H (toSource y) : Energy) := by
    have he : (BaseForm + rhs.comp K) ⟨forget (Gi y), hGdir y⟩ = rhs (toSource y) := by
      have := hOp (Gi y) (hGdir y) (hGtest y)
      rwa [hGA y] at this
    exact (congrArg Subtype.val (hHuniq (toSource y) ⟨forget (Gi y), hGdir y⟩ he)).symm
  refine ⟨H, Gi, hHnorm, hHweak, hHuniq, hGinorm, hGA, hmatch, hGdir, ?_, ?_,
    hGtest, hGcenter, ?_, ?_⟩
  · intro y
    exact joinedPhysicalModalTrace_eq_zero_of_mem_joinedCompatibleSpace hR hab (hGdir y)
  · intro y w hw hwb
    exact joinedCompatibleShellRadialTest_eq_zero hR hab (hGdir y) hw hwb
  · intro y
    simpa only [one_mul] using hGlow y
  · intro u hu ht
    simpa only [one_mul] using hAlow u hu ht

end HigherInputs

end Inputs

end NLW
