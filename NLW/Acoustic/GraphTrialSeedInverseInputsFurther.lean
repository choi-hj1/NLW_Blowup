module

public import NLW.Acoustic.GraphTrialSeedInverseInputsNext

import all NLW.Acoustic.GraphTrialSeedInverseInputsNext

/-! # Additional discharged inputs for the joined seed frozen inverse

Sections 5.6 and 6.1. Continuing `NLW.Acoustic.GraphTrialSeedInverseInputsNext`, this module
discharges the base-form estimate `hbase` and the perturbed coercivity hypothesis `hcoerc` in
`exists_seedJoinedFrozenInverse_of_denseTest_and_coercive` from coercivity of the unperturbed
operator `joinedCompatibleEnergyForm` and a smallness bound on the compact perturbation `K`:

* bilinear-form bounds for `joinedCompatibleInnerRhs` and its composition
  with a bounded perturbation `K`;
* derivation of the base a priori estimate `hbase` from coercivity of
  `joinedCompatibleEnergyForm`;
* coercivity of `BaseForm + Pert` and its trivial kernel from coercivity of
  `BaseForm` together with a quadratic-form bound `|Pert u u| ≤ Cpert * ‖u‖ ^ 2`
  satisfying `Cpert < c₀`;
* restatement of `exists_seedJoinedFrozenInverse_of_denseTest_and_coercive`
  with `hbase`, `Cbase`, and perturbed `hcoerc` discharged, plus a corollary
  using the operator-norm smallness condition `‖embed‖ * ‖test‖ * ‖K‖ < c₀`.
-/

public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NLW

section BaseCoerciveInputs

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

variable {Hspace : Type*} [NormedAddCommGroup Hspace] [InnerProductSpace ℝ Hspace]

/-- Section 5.6: bilinear bound for `joinedCompatibleInnerRhs`. -/
theorem joinedCompatibleInnerRhs_abs_le
    (test : Compatible →L[ℝ] Hspace) (embed : Src →L[ℝ] Hspace)
    (f : Src) (u : Compatible) :
    |joinedCompatibleInnerRhs hR hab test embed f u| ≤
      (‖embed‖ * ‖test‖) * ‖f‖ * ‖u‖ := by
  change |⟪embed f, test u⟫_ℝ| ≤ (‖embed‖ * ‖test‖) * ‖f‖ * ‖u‖
  calc
    |⟪embed f, test u⟫_ℝ| ≤ ‖embed f‖ * ‖test u‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖embed‖ * ‖f‖) * (‖test‖ * ‖u‖) :=
      mul_le_mul (embed.le_opNorm f) (test.le_opNorm u) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (‖embed‖ * ‖test‖) * ‖f‖ * ‖u‖ := by ring

/-- Section 5.6: quadratic-form bound for the compact perturbation `(joinedCompatibleInnerRhs hR hab
test embed).comp K` in terms of operator norms. -/
theorem joinedCompatibleInnerRhs_comp_abs_le
    (test : Compatible →L[ℝ] Hspace) (embed : Src →L[ℝ] Hspace)
    (K : Compatible →L[ℝ] Src) (u : Compatible) :
    |(joinedCompatibleInnerRhs hR hab test embed).comp K u u| ≤
      (‖embed‖ * ‖test‖ * ‖K‖) * ‖u‖ ^ 2 := by
  have h1 := joinedCompatibleInnerRhs_abs_le hR hab test embed (K u) u
  have h2 : (‖embed‖ * ‖test‖) * ‖K u‖ * ‖u‖ ≤
      (‖embed‖ * ‖test‖) * (‖K‖ * ‖u‖) * ‖u‖ := by
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg u)
    exact mul_le_mul_of_nonneg_left (K.le_opNorm u)
      (mul_nonneg (norm_nonneg embed) (norm_nonneg test))
  have h3 : (‖embed‖ * ‖test‖) * (‖K‖ * ‖u‖) * ‖u‖ =
      (‖embed‖ * ‖test‖ * ‖K‖) * ‖u‖ ^ 2 := by ring
  exact h1.trans (h2.trans_eq h3)

/-- Section 5.6: coercivity of `BaseForm` with constant `c₀` and a quadratic-form bound `|Pert u u|
≤ Cpert * ‖u‖ ^ 2` imply coercivity of `BaseForm + Pert` with constant `c₀ - Cpert`. -/
theorem joinedCompatible_coercive_of_base_coercive
    (Pert : Compatible →L[ℝ] Compatible →L[ℝ] ℝ)
    {c₀ Cpert : ℝ}
    (hPertBound : ∀ u : Compatible, |Pert u u| ≤ Cpert * ‖u‖ ^ 2)
    (hcoerc : ∀ u : Compatible, c₀ * ‖u‖ ^ 2 ≤ BaseForm u u) :
    ∀ u : Compatible, (c₀ - Cpert) * ‖u‖ ^ 2 ≤ (BaseForm + Pert) u u := by
  intro u
  have hPlow : -Cpert * ‖u‖ ^ 2 ≤ Pert u u := by
    have h := (abs_le.mp (hPertBound u)).1
    simpa only [neg_mul] using h
  have hsum : c₀ * ‖u‖ ^ 2 + (-Cpert * ‖u‖ ^ 2) ≤ BaseForm u u + Pert u u :=
    add_le_add (hcoerc u) hPlow
  change (c₀ - Cpert) * ‖u‖ ^ 2 ≤ BaseForm u u + Pert u u
  have heq : (c₀ - Cpert) * ‖u‖ ^ 2 = c₀ * ‖u‖ ^ 2 + (-Cpert * ‖u‖ ^ 2) := by ring
  rw [heq]
  exact hsum

/-- Section 5.6: coercivity of `BaseForm + Pert` with positive constant `c₁` immediately implies
triviality of its kernel on the compatible space. -/
theorem joinedCompatible_perturbed_eq_zero_of_coercive
    (Pert : Compatible →L[ℝ] Compatible →L[ℝ] ℝ)
    {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hcoerc : ∀ u : Compatible, c₁ * ‖u‖ ^ 2 ≤ (BaseForm + Pert) u u)
    {z : Compatible} (hz : (BaseForm + Pert) z = 0) : z = 0 := by
  have h0 : c₁ * ‖z‖ ^ 2 ≤ 0 := by
    have h := hcoerc z
    have hzz : (BaseForm + Pert) z z = 0 := by rw [hz]; rfl
    rwa [hzz] at h
  have hsq : ‖z‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h0 hc₁
  have hz0 : ‖z‖ ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz0)

/-- Section 5.6: coercivity of `BaseForm` with constant `c₀` implies the base estimate `hbase` on
any core satisfying `BaseForm (energyCore w) = rhs (sourceCore w)`. -/
theorem joinedCompatible_hbase_of_coercive
    {V₀ : Type*} [AddCommGroup V₀] [Module ℝ V₀]
    (test : Compatible →L[ℝ] Hspace) (embed : Src →L[ℝ] Hspace)
    (sourceCore : V₀ →ₗ[ℝ] Src) (energyCore : V₀ →ₗ[ℝ] Compatible)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hcoerc : ∀ u : Compatible, c₀ * ‖u‖ ^ 2 ≤ BaseForm u u)
    (hcoreBase : ∀ w,
      BaseForm (energyCore w) =
        joinedCompatibleInnerRhs hR hab test embed (sourceCore w)) :
    ∀ w, ‖energyCore w‖ ≤ ((‖embed‖ * ‖test‖) / c₀) * ‖sourceCore w‖ := by
  intro w
  set u := energyCore w
  set f := sourceCore w
  have hCrhs : 0 ≤ ‖embed‖ * ‖test‖ := mul_nonneg (norm_nonneg embed) (norm_nonneg test)
  have hnonneg : 0 ≤ ((‖embed‖ * ‖test‖) / c₀) * ‖f‖ :=
    mul_nonneg (div_nonneg hCrhs hc₀.le) (norm_nonneg f)
  by_cases hu0 : ‖u‖ = 0
  · rw [hu0]
    exact hnonneg
  · have hupos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    have h1 : c₀ * ‖u‖ ^ 2 ≤ joinedCompatibleInnerRhs hR hab test embed f u := by
      have := hcoerc u
      rwa [hcoreBase w] at this
    have h2 : joinedCompatibleInnerRhs hR hab test embed f u ≤
        (‖embed‖ * ‖test‖) * ‖f‖ * ‖u‖ :=
      (le_abs_self _).trans (joinedCompatibleInnerRhs_abs_le hR hab test embed f u)
    have h3 : c₀ * ‖u‖ ≤ (‖embed‖ * ‖test‖) * ‖f‖ := by
      have hsq : c₀ * ‖u‖ * ‖u‖ ≤ (‖embed‖ * ‖test‖) * ‖f‖ * ‖u‖ := by
        simpa only [pow_two, mul_assoc] using h1.trans h2
      exact le_of_mul_le_mul_right hsq hupos
    have h4 : ‖u‖ ≤ ((‖embed‖ * ‖test‖) * ‖f‖) / c₀ :=
      (le_div_iff₀ hc₀).mpr (by rwa [mul_comm])
    simpa only [mul_div_right_comm] using h4

section HigherInputsFurther

variable {S I T Q V V₀ : Type*} [Fintype S]
variable {X E : S → Type*} [∀ j, MeasurableSpace (X j)]
variable [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
variable [∀ j, CompleteSpace (E j)]
variable {μ : (j : S) → Measure (X j)} {ν : I → (j : S) → Measure (X j)}
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable [AddCommGroup V] [Module ℝ V] [AddCommGroup V₀] [Module ℝ V₀]

local notation "Slots" => SeedJoinedSlots E μ

/-- Sections 5.6 and 6.1. Restates `exists_seedJoinedFrozenInverse_of_denseTest_and_coercive` with
`hbase`, `Cbase`, and the perturbed coercivity hypothesis `hcoerc` discharged from coercivity of
`BaseForm` with constant `c₀` and a quadratic-form bound `|rhs (K u) u| ≤ Cpert * ‖u‖ ^ 2` with
`Cpert < c₀`. -/
theorem exists_seedJoinedFrozenInverse_of_denseTest_and_baseCoercive
    (p : ℕ) (hp : Odd p) {pMin : ℕ} (hpMin : pMin ≤ p)
    {ε₀ : ℝ} (hε : ε ∈ Ioo 0 ε₀)
    (test : Compatible →L[ℝ] Hspace) (hdenseTest : DenseRange test)
    (embed : Src →L[ℝ] Hspace) (hembed : Function.Injective embed)
    (toSource : Q →L[ℝ] Src) (htoSource : Function.Injective toSource)
    (sourceCore : V₀ →ₗ[ℝ] Src) (energyCore : V₀ →ₗ[ℝ] Compatible)
    (hdenseCore : DenseRange sourceCore)
    (hcoreBase : ∀ w,
      BaseForm (energyCore w) =
        joinedCompatibleInnerRhs hR hab test embed (sourceCore w))
    (K : Compatible →L[ℝ] Src) (hcompact : IsCompactOperator K)
    {c₀ Cpert : ℝ} (hc₀ : 0 < c₀) (hPert : Cpert < c₀)
    (hPertBound : ∀ u : Compatible,
      |(joinedCompatibleInnerRhs hR hab test embed).comp K u u| ≤ Cpert * ‖u‖ ^ 2)
    (hbaseCoerc : ∀ u : Compatible, c₀ * ‖u‖ ^ 2 ≤ BaseForm u u)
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
    let C := (‖embed‖ * ‖test‖) / (c₀ - Cpert)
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
  have hbase : ∀ w, ‖energyCore w‖ ≤ ((‖embed‖ * ‖test‖) / c₀) * ‖sourceCore w‖ :=
    joinedCompatible_hbase_of_coercive hR hab α v c hv hden hP hb hq
      test embed sourceCore energyCore hc₀ hbaseCoerc hcoreBase
  have hcoerc : ∀ u : Compatible,
      (c₀ - Cpert) * ‖u‖ ^ 2 ≤
        (BaseForm + (joinedCompatibleInnerRhs hR hab test embed).comp K) u u :=
    joinedCompatible_coercive_of_base_coercive hR hab α v c hv hden hP hb hq
      ((joinedCompatibleInnerRhs hR hab test embed).comp K) hPertBound hbaseCoerc
  exact exists_seedJoinedFrozenInverse_of_denseTest_and_coercive
    hR hab α v c hv hden hP hb hq p hp hpMin hε
    test hdenseTest embed hembed toSource htoSource
    sourceCore energyCore hdenseCore hbase hcoreBase
    K hcompact (sub_pos.mpr hPert) hcoerc
    forget tests weight ref href source jet hdense hmem htest hcore
    order hC₀ hC₁ hrec A hOp

/-- Sections 5.6 and 6.1. Corollary of
`exists_seedJoinedFrozenInverse_of_denseTest_and_baseCoercive` using the operator-norm smallness
condition `‖embed‖ * ‖test‖ * ‖K‖ < c₀`. -/
theorem exists_seedJoinedFrozenInverse_of_denseTest_and_smallCompact
    (p : ℕ) (hp : Odd p) {pMin : ℕ} (hpMin : pMin ≤ p)
    {ε₀ : ℝ} (hε : ε ∈ Ioo 0 ε₀)
    (test : Compatible →L[ℝ] Hspace) (hdenseTest : DenseRange test)
    (embed : Src →L[ℝ] Hspace) (hembed : Function.Injective embed)
    (toSource : Q →L[ℝ] Src) (htoSource : Function.Injective toSource)
    (sourceCore : V₀ →ₗ[ℝ] Src) (energyCore : V₀ →ₗ[ℝ] Compatible)
    (hdenseCore : DenseRange sourceCore)
    (hcoreBase : ∀ w,
      BaseForm (energyCore w) =
        joinedCompatibleInnerRhs hR hab test embed (sourceCore w))
    (K : Compatible →L[ℝ] Src) (hcompact : IsCompactOperator K)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hKsmall : ‖embed‖ * ‖test‖ * ‖K‖ < c₀)
    (hbaseCoerc : ∀ u : Compatible, c₀ * ‖u‖ ^ 2 ≤ BaseForm u u)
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
    let C := (‖embed‖ * ‖test‖) / (c₀ - ‖embed‖ * ‖test‖ * ‖K‖)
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
        ‖forget u‖ ≤ (C * ‖toSource‖) * ‖A u‖) :=
  exists_seedJoinedFrozenInverse_of_denseTest_and_baseCoercive
    hR hab α v c hv hden hP hb hq p hp hpMin hε
    test hdenseTest embed hembed toSource htoSource
    sourceCore energyCore hdenseCore hcoreBase
    K hcompact hc₀ hKsmall
    (joinedCompatibleInnerRhs_comp_abs_le hR hab test embed K)
    hbaseCoerc forget tests weight ref href source jet hdense hmem htest hcore
    order hC₀ hC₁ hrec A hOp

end HigherInputsFurther

end BaseCoerciveInputs

end NLW
