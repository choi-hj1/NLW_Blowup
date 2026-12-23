module

public import NLW.Acoustic.GraphTrialSeedInverseInputs

import all NLW.Radial.JoinedCompatibleSpace

/-! # Further discharged inputs for the joined seed frozen inverse

Sections 5.6 and 6.1. Continuing `NLW.Acoustic.GraphTrialSeedInverseInputs`, this module proves
further hypotheses of `exists_seedJoinedFrozenInverse_of_compactInputs` and extends the
degree-kernel uniqueness reduction to perturbed operators:

* kernel triviality and weak-inverse uniqueness for `BaseForm + Pert` from
  degree-restricted kernels whenever `Pert` commutes with
  `joinedCompatibleDegreeProj`;
* derivation of the full-domain estimate `hbasicB` from coercivity of
  `BaseForm + Pert`, or from coercivity of `BaseForm` plus a quadratic-form
  bound on `Pert`;
* restatement of `exists_seedJoinedFrozenInverse_of_compactInputs` with `rhs`,
  `hsep`, `C`, `hC`, and `hbasicB` discharged via a dense-range compatible
  test map and coercivity.
-/

public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NLW

section PerturbedAndCoercive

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

/-- Section 5.6: triviality of the kernel of the perturbed operator `BaseForm + Pert` on the
compatible space follows from triviality of its kernel on each spherical degree space whenever
`Pert` commutes with the angular degree projections. -/
theorem joinedCompatible_perturbed_eq_zero_of_degree_kernel
    (Pert : Compatible →L[ℝ] Compatible →L[ℝ] ℝ)
    (hPertComm : ∀ l (z w : Compatible),
      Pert ⟨joinedCompatibleDegreeProj ε Ω S₀ hR hab l z.val,
        joinedCompatibleDegreeProj_mem hR hab l z.val⟩ w =
      Pert z ⟨joinedCompatibleDegreeProj ε Ω S₀ hR hab l w.val,
        joinedCompatibleDegreeProj_mem hR hab l w.val⟩)
    (hdeg : ∀ l (z : Compatible),
      z.val ∈ joinedCompatibleDegreeSpace ε Ω S₀ hR hab l →
      (BaseForm + Pert) z = 0 → z = 0)
    {z : Compatible} (hz : (BaseForm + Pert) z = 0) : z = 0 := by
  apply Subtype.ext
  refine eq_zero_of_joinedCompatibleDegreeProj_eq_zero hR hab z.property fun l ↦ ?_
  let zl : Compatible :=
    ⟨joinedCompatibleDegreeProj ε Ω S₀ hR hab l z.val,
      joinedCompatibleDegreeProj_mem hR hab l z.val⟩
  have hzl : (BaseForm + Pert) zl = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    let wl : Compatible :=
      ⟨joinedCompatibleDegreeProj ε Ω S₀ hR hab l w.val,
        joinedCompatibleDegreeProj_mem hR hab l w.val⟩
    have hBase : BaseForm zl w = BaseForm z wl :=
      joinedFullDomainEnergyForm_degreeProj_comm hR hab l α v c hv hden hP hb hq
        z.property w.property
    change BaseForm zl w + Pert zl w = 0
    rw [hBase, hPertComm l z w]
    have he : (BaseForm + Pert) z wl = 0 := by rw [hz]; rfl
    exact he
  let instCompleteSpaceGraphTrialSeedInverseInputsNext :
      CompleteSpace (joinedCompatibleDegreeSpace ε Ω S₀ hR hab l) :=
    isClosed_closure.completeSpace_coe
  have hmem : zl.val ∈ joinedCompatibleDegreeSpace ε Ω S₀ hR hab l :=
    Submodule.starProjection_apply_mem _ _
  exact congrArg Subtype.val (hdeg l zl hmem hzl)

/-- Section 5.6: uniqueness of a weak inverse for the perturbed operator `BaseForm + Pert` follows
from triviality of the degree-restricted kernels when `Pert` commutes with angular degree
projections. -/
theorem joinedCompatible_perturbed_huniq_of_degree_kernel
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Pert : Compatible →L[ℝ] Compatible →L[ℝ] ℝ)
    (hPertComm : ∀ l (z w : Compatible),
      Pert ⟨joinedCompatibleDegreeProj ε Ω S₀ hR hab l z.val,
        joinedCompatibleDegreeProj_mem hR hab l z.val⟩ w =
      Pert z ⟨joinedCompatibleDegreeProj ε Ω S₀ hR hab l w.val,
        joinedCompatibleDegreeProj_mem hR hab l w.val⟩)
    (rhs : F →L[ℝ] Compatible →L[ℝ] ℝ) (H : F →L[ℝ] Compatible)
    (hweak : ∀ f, (BaseForm + Pert) (H f) = rhs f)
    (hdeg : ∀ l (z : Compatible),
      z.val ∈ joinedCompatibleDegreeSpace ε Ω S₀ hR hab l →
      (BaseForm + Pert) z = 0 → z = 0) :
    ∀ f (u : Compatible), (∀ q, (BaseForm + Pert) u q = rhs f q) → H f = u := by
  refine (joinedCompatible_huniq_iff hR hab (BaseForm + Pert) rhs H hweak).mpr ?_
  intro z hz
  exact joinedCompatible_perturbed_eq_zero_of_degree_kernel hR hab α v c hv hden hP hb hq
    Pert hPertComm hdeg (ContinuousLinearMap.ext hz)

/-- Section 5.6: coercivity of `BaseForm + Pert` together with a bilinear bound on `rhs` implies the
full-domain a priori estimate `hbasicB` with constant `Crhs / c₀`. -/
theorem joinedCompatible_basicB_of_coercive
    (Pert : Compatible →L[ℝ] Compatible →L[ℝ] ℝ)
    (rhs : Src →L[ℝ] Compatible →L[ℝ] ℝ)
    {c₀ Crhs : ℝ} (hc₀ : 0 < c₀) (hCrhs : 0 ≤ Crhs)
    (hrhs : ∀ f u, |rhs f u| ≤ Crhs * ‖f‖ * ‖u‖)
    (hcoerc : ∀ u : Compatible, c₀ * ‖u‖ ^ 2 ≤ (BaseForm + Pert) u u) :
    ∀ f u, (BaseForm + Pert) u = rhs f → ‖u‖ ≤ (Crhs / c₀) * ‖f‖ := by
  intro f u hu
  have hnonneg : 0 ≤ (Crhs / c₀) * ‖f‖ :=
    mul_nonneg (div_nonneg hCrhs hc₀.le) (norm_nonneg f)
  by_cases hu0 : ‖u‖ = 0
  · rw [hu0]
    exact hnonneg
  · have hupos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    have h1 : c₀ * ‖u‖ ^ 2 ≤ rhs f u := by
      have := hcoerc u
      rwa [hu] at this
    have h2 : rhs f u ≤ Crhs * ‖f‖ * ‖u‖ := (le_abs_self _).trans (hrhs f u)
    have h3 : c₀ * ‖u‖ ≤ Crhs * ‖f‖ := by
      have hsq : c₀ * ‖u‖ * ‖u‖ ≤ Crhs * ‖f‖ * ‖u‖ := by
        simpa only [pow_two, mul_assoc] using h1.trans h2
      exact le_of_mul_le_mul_right hsq hupos
    have h4 : ‖u‖ ≤ (Crhs * ‖f‖) / c₀ := (le_div_iff₀ hc₀).mpr (by rwa [mul_comm])
    simpa only [mul_div_right_comm] using h4

/-- Section 5.6: coercivity of `BaseForm` with constant `c₀` and a quadratic-form bound `|Pert u u|
≤ Cpert * ‖u‖ ^ 2` with `Cpert < c₀` imply the full-domain estimate `hbasicB` for `BaseForm + Pert`
with constant `Crhs / (c₀ - Cpert)`. -/
theorem joinedCompatible_basicB_of_base_coercive
    (Pert : Compatible →L[ℝ] Compatible →L[ℝ] ℝ)
    (rhs : Src →L[ℝ] Compatible →L[ℝ] ℝ)
    {c₀ Cpert Crhs : ℝ} (hPert : Cpert < c₀) (hCrhs : 0 ≤ Crhs)
    (hrhs : ∀ f u, |rhs f u| ≤ Crhs * ‖f‖ * ‖u‖)
    (hPertBound : ∀ u : Compatible, |Pert u u| ≤ Cpert * ‖u‖ ^ 2)
    (hcoerc : ∀ u : Compatible, c₀ * ‖u‖ ^ 2 ≤ BaseForm u u) :
    ∀ f u, (BaseForm + Pert) u = rhs f → ‖u‖ ≤ (Crhs / (c₀ - Cpert)) * ‖f‖ := by
  refine joinedCompatible_basicB_of_coercive hR hab α v c hv hden hP hb hq Pert rhs
    (sub_pos.mpr hPert) hCrhs hrhs fun u ↦ ?_
  have hPlow : -Cpert * ‖u‖ ^ 2 ≤ Pert u u := by
    have h := (abs_le.mp (hPertBound u)).1
    simpa only [neg_mul] using h
  have hsum : c₀ * ‖u‖ ^ 2 + (-Cpert * ‖u‖ ^ 2) ≤ BaseForm u u + Pert u u :=
    add_le_add (hcoerc u) hPlow
  change (c₀ - Cpert) * ‖u‖ ^ 2 ≤ BaseForm u u + Pert u u
  have heq : (c₀ - Cpert) * ‖u‖ ^ 2 = c₀ * ‖u‖ ^ 2 + (-Cpert * ‖u‖ ^ 2) := by ring
  rw [heq]
  exact hsum

section HigherInputsNext

variable {S I T Q V V₀ Hspace : Type*} [Fintype S]
variable {X E : S → Type*} [∀ j, MeasurableSpace (X j)]
variable [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
variable [∀ j, CompleteSpace (E j)]
variable {μ : (j : S) → Measure (X j)} {ν : I → (j : S) → Measure (X j)}
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable [NormedAddCommGroup Hspace] [InnerProductSpace ℝ Hspace]
variable [AddCommGroup V] [Module ℝ V] [AddCommGroup V₀] [Module ℝ V₀]

local notation "Slots" => SeedJoinedSlots E μ

/-- The real-bilinear inner-product source pairing induced by a compatible
test map `test : Compatible →L[ℝ] Hspace` and a source embedding
`embed : Src →L[ℝ] Hspace`. -/
noncomputable def joinedCompatibleInnerRhs
    (test : Compatible →L[ℝ] Hspace) (embed : Src →L[ℝ] Hspace) :
    Src →L[ℝ] Compatible →L[ℝ] ℝ :=
  (((innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ Hspace) test).comp embed)

/-- Sections 5.6 and 6.1. Restates `exists_seedJoinedFrozenInverse_of_compactInputs` with `rhs`,
`hsep`, `C`, `hC`, and `hbasicB` discharged from a dense-range compatible test map `test :
Compatible →L[ℝ] Hspace`, injective maps `embed : Src →L[ℝ] Hspace` and `toSource : Q →L[ℝ] Src`,
and coercivity of `BaseForm + rhs.comp K`. -/
theorem exists_seedJoinedFrozenInverse_of_denseTest_and_coercive
    (p : ℕ) (hp : Odd p) {pMin : ℕ} (hpMin : pMin ≤ p)
    {ε₀ : ℝ} (hε : ε ∈ Ioo 0 ε₀)
    (test : Compatible →L[ℝ] Hspace) (hdenseTest : DenseRange test)
    (embed : Src →L[ℝ] Hspace) (hembed : Function.Injective embed)
    (toSource : Q →L[ℝ] Src) (htoSource : Function.Injective toSource)
    (sourceCore : V₀ →ₗ[ℝ] Src) (energyCore : V₀ →ₗ[ℝ] Compatible)
    (hdenseCore : DenseRange sourceCore) {Cbase : ℝ}
    (hbase : ∀ w, ‖energyCore w‖ ≤ Cbase * ‖sourceCore w‖)
    (hcoreBase : ∀ w,
      BaseForm (energyCore w) =
        joinedCompatibleInnerRhs hR hab test embed (sourceCore w))
    (K : Compatible →L[ℝ] Src) (hcompact : IsCompactOperator K)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hcoerc : ∀ u : Compatible,
      c₀ * ‖u‖ ^ 2 ≤
        (BaseForm + (joinedCompatibleInnerRhs hR hab test embed).comp K) u u)
    (forget : Slots →L[ℝ] Energy) (tests : T → Slots →L[ℝ] ℝ)
    (weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j))
    (ref : I) (href : ∀ j (z : Lp (E j) 2 (μ j)), ‖weight ref j z‖ = ‖z‖)
    (source : V →ₗ[ℝ] Q) (jet : V →ₗ[ℝ] Slots)
    (hdense : DenseRange source)
    (hmem : ∀ w, forget (jet w) ∈ Compatible)
    (htest : ∀ w k, tests k (jet w) = 0)
    (hcore : ∀ w,
      (BaseForm + (joinedCompatibleInnerRhs hR hab test embed).comp K)
        ⟨forget (jet w), hmem w⟩ =
        joinedCompatibleInnerRhs hR hab test embed (toSource (source w)))
    (order : S → ℕ) {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hrec : ∀ i w j, ‖weight i j (jet w j)‖ ≤
      C₁ * ∑ k ∈ Finset.univ.filter (fun k ↦ order k < order j),
        ‖weight i k (jet w k)‖ + C₀ * ‖source w‖)
    (A : Slots →ₗ[ℝ] Q)
    (hOp : ∀ u (hu : forget u ∈ Compatible), (∀ k, tests k u = 0) →
      (BaseForm + (joinedCompatibleInnerRhs hR hab test embed).comp K)
        ⟨forget u, hu⟩ =
        joinedCompatibleInnerRhs hR hab test embed (toSource (A u))) :
    let rhs := joinedCompatibleInnerRhs hR hab test embed
    let C := (‖embed‖ * ‖test‖) / c₀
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
  intro rhs C
  have hsep : Function.Injective (rhs.comp toSource) :=
    injective_rhs_comp_of_denseRange hR hab test hdenseTest (embed.comp toSource)
      (hembed.comp htoSource)
  have hCrhs : 0 ≤ ‖embed‖ * ‖test‖ := mul_nonneg (norm_nonneg embed) (norm_nonneg test)
  have hrhsBound (f : Src) (u : Compatible) :
      |rhs f u| ≤ (‖embed‖ * ‖test‖) * ‖f‖ * ‖u‖ := by
    change |⟪embed f, test u⟫_ℝ| ≤ (‖embed‖ * ‖test‖) * ‖f‖ * ‖u‖
    calc
      |⟪embed f, test u⟫_ℝ| ≤ ‖embed f‖ * ‖test u‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖embed‖ * ‖f‖) * (‖test‖ * ‖u‖) :=
        mul_le_mul (embed.le_opNorm f) (test.le_opNorm u) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (‖embed‖ * ‖test‖) * ‖f‖ * ‖u‖ := by ring
  have hC : 0 ≤ C := div_nonneg hCrhs hc₀.le
  have hbasicB : ∀ f u, (BaseForm + rhs.comp K) u = rhs f → ‖u‖ ≤ C * ‖f‖ :=
    joinedCompatible_basicB_of_coercive hR hab α v c hv hden hP hb hq
      (rhs.comp K) rhs hc₀ hCrhs hrhsBound hcoerc
  exact exists_seedJoinedFrozenInverse_of_compactInputs hR hab α v c hv hden hP hb hq
    p hp hpMin hε rhs sourceCore energyCore hdenseCore hbase hcoreBase K hcompact hC hbasicB
    toSource hsep forget tests weight ref href source jet hdense hmem htest hcore
    order hC₀ hC₁ hrec A hOp

end HigherInputsNext

end PerturbedAndCoercive

end NLW
