module

public import NLW.Acoustic.GraphTrialSeedInverseInputsFurther

import all NLW.Acoustic.GraphTrialSeedInverseInputsFurther

/-! # Further discharged inputs for the joined seed frozen inverse

Sections 5.6 and 6.1. Continuing `NLW.Acoustic.GraphTrialSeedInverseInputsFurther`, this module
proves further hypotheses of `exists_seedJoinedFrozenInverse_of_denseTest_and_smallCompact`:

* reduction of the smallness condition `‖embed‖ * ‖test‖ * ‖K‖ < c₀` to an
  explicit operator-norm bound `‖K‖ < c₀ / (‖embed‖ * ‖test‖)` (and the
  degenerate case `‖embed‖ * ‖test‖ = 0`);
* elimination of the core operator identity `hcore` from the full-domain
  operator identity `hOp` together with the right-inverse relation
  `A (jet w) = source w`;
* elimination of the auxiliary core type `V₀`, `sourceCore`, `energyCore`,
  and `hdenseCore` from a linear right inverse `baseInv : Src →ₗ[ℝ] Compatible`
  of `BaseForm`, together with automatic norm control of `baseInv`;
* specialization to `Q := Src` and `toSource := ContinuousLinearMap.id ℝ Src`,
  tightening the energy bounds from `(C * ‖toSource‖) * ‖·‖` to `C * ‖·‖`.
-/

public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NLW

section FurtherNextInputs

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

/-- Section 5.6: operator-norm smallness `‖embed‖ * ‖test‖ * ‖K‖ < c₀` follows from `‖K‖ < c₀ /
(‖embed‖ * ‖test‖)` whenever `0 < ‖embed‖ * ‖test‖`. -/
theorem joinedCompatible_hKsmall_of_lt_div
    (test : Compatible →L[ℝ] Hspace) (embed : Src →L[ℝ] Hspace)
    (K : Compatible →L[ℝ] Src) {c₀ : ℝ}
    (hpos : 0 < ‖embed‖ * ‖test‖)
    (hKnorm : ‖K‖ < c₀ / (‖embed‖ * ‖test‖)) :
    ‖embed‖ * ‖test‖ * ‖K‖ < c₀ := by
  have h := (lt_div_iff₀ hpos).mp hKnorm
  rwa [mul_comm] at h

/-- Section 5.6: operator-norm smallness `‖embed‖ * ‖test‖ * ‖K‖ < c₀` holds automatically whenever
`‖embed‖ * ‖test‖ = 0` and `0 < c₀`. -/
theorem joinedCompatible_hKsmall_of_mul_eq_zero
    (test : Compatible →L[ℝ] Hspace) (embed : Src →L[ℝ] Hspace)
    (K : Compatible →L[ℝ] Src) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hzero : ‖embed‖ * ‖test‖ = 0) :
    ‖embed‖ * ‖test‖ * ‖K‖ < c₀ := by
  rw [hzero, zero_mul]
  exact hc₀

/-- Section 5.6: coercivity of `BaseForm` with constant `c₀` bounds any linear right inverse
`baseInv : Src →ₗ[ℝ] Compatible` of `BaseForm` with respect to `joinedCompatibleInnerRhs`.
-/
theorem joinedCompatible_baseRightInverse_bound
    (test : Compatible →L[ℝ] Hspace) (embed : Src →L[ℝ] Hspace)
    (baseInv : Src →ₗ[ℝ] Compatible)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hcoerc : ∀ u : Compatible, c₀ * ‖u‖ ^ 2 ≤ BaseForm u u)
    (hbaseInv : ∀ f,
      BaseForm (baseInv f) = joinedCompatibleInnerRhs hR hab test embed f) :
    ∀ f, ‖baseInv f‖ ≤ ((‖embed‖ * ‖test‖) / c₀) * ‖f‖ :=
  joinedCompatible_hbase_of_coercive hR hab α v c hv hden hP hb hq
    test embed (LinearMap.id : Src →ₗ[ℝ] Src) baseInv hc₀ hcoerc hbaseInv

/-- Section 5.6: surjectivity of `sourceCore` immediately discharges `hdenseCore`. -/
theorem joinedCompatible_denseCore_of_surjective
    {V₀ : Type*} [AddCommGroup V₀] [Module ℝ V₀]
    (sourceCore : V₀ →ₗ[ℝ] Src) (hsurj : Function.Surjective sourceCore) :
    DenseRange sourceCore :=
  hsurj.denseRange

section HigherInputsFurtherNext

variable {S I T Q V : Type*} [Fintype S]
variable {X E : S → Type*} [∀ j, MeasurableSpace (X j)]
variable [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
variable [∀ j, CompleteSpace (E j)]
variable {μ : (j : S) → Measure (X j)} {ν : I → (j : S) → Measure (X j)}
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable [AddCommGroup V] [Module ℝ V]

local notation "Slots" => SeedJoinedSlots E μ

/-- Section 5.6: the core operator identity `hcore` follows from the full-domain identity `hOp`,
membership `hmem`, test vanishing `htest`, and the right-inverse relation `A (jet w) = source w`. -/
theorem joinedCompatible_hcore_of_hOp
    (test : Compatible →L[ℝ] Hspace) (embed : Src →L[ℝ] Hspace)
    (toSource : Q →L[ℝ] Src) (K : Compatible →L[ℝ] Src)
    (forget : Slots →L[ℝ] Energy) (tests : T → Slots →L[ℝ] ℝ)
    (source : V →ₗ[ℝ] Q) (jet : V →ₗ[ℝ] Slots)
    (hmem : ∀ w, forget (jet w) ∈ Compatible)
    (htest : ∀ w k, tests k (jet w) = 0)
    (A : Slots →ₗ[ℝ] Q)
    (hOp : ∀ u (hu : forget u ∈ Compatible), (∀ k, tests k u = 0) →
      (BaseForm + (joinedCompatibleInnerRhs hR hab test embed).comp K)
        ⟨forget u, hu⟩ =
        joinedCompatibleInnerRhs hR hab test embed (toSource (A u)))
    (hAjet : ∀ w, A (jet w) = source w) :
    ∀ w,
      (BaseForm + (joinedCompatibleInnerRhs hR hab test embed).comp K)
        ⟨forget (jet w), hmem w⟩ =
        joinedCompatibleInnerRhs hR hab test embed (toSource (source w)) := by
  intro w
  have h := hOp (jet w) (hmem w) (htest w)
  rwa [hAjet w] at h

/-- Sections 5.6 and 6.1. Restates `exists_seedJoinedFrozenInverse_of_denseTest_and_smallCompact`
with `V₀`, `sourceCore`, `energyCore`, `hdenseCore`, and `hcore` discharged from a linear right
inverse `baseInv : Src →ₗ[ℝ] Compatible` of `BaseForm` and the right-inverse identity `hAjet : ∀ w,
A (jet w) = source w`. -/
theorem exists_seedJoinedFrozenInverse_of_baseRightInverse_and_Ajet
    (p : ℕ) (hp : Odd p) {pMin : ℕ} (hpMin : pMin ≤ p)
    {ε₀ : ℝ} (hε : ε ∈ Ioo 0 ε₀)
    (test : Compatible →L[ℝ] Hspace) (hdenseTest : DenseRange test)
    (embed : Src →L[ℝ] Hspace) (hembed : Function.Injective embed)
    (toSource : Q →L[ℝ] Src) (htoSource : Function.Injective toSource)
    (baseInv : Src →ₗ[ℝ] Compatible)
    (hbaseInv : ∀ f,
      BaseForm (baseInv f) = joinedCompatibleInnerRhs hR hab test embed f)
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
    (order : S → ℕ) {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hrec : ∀ i w j, ‖weight i j (jet w j)‖ ≤
      C₁ * ∑ k ∈ Finset.univ.filter (fun k ↦ order k < order j),
        ‖weight i k (jet w k)‖ + C₀ * ‖source w‖)
    (A : Slots →ₗ[ℝ] Q)
    (hOp : ∀ u (hu : forget u ∈ Compatible), (∀ k, tests k u = 0) →
      (BaseForm + (joinedCompatibleInnerRhs hR hab test embed).comp K)
        ⟨forget u, hu⟩ =
        joinedCompatibleInnerRhs hR hab test embed (toSource (A u)))
    (hAjet : ∀ w, A (jet w) = source w) :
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
        ‖forget u‖ ≤ (C * ‖toSource‖) * ‖A u‖) := by
  have hdenseCore : DenseRange (LinearMap.id : Src →ₗ[ℝ] Src) :=
    (Function.surjective_id : Function.Surjective (LinearMap.id : Src →ₗ[ℝ] Src)).denseRange
  have hcore :=
    joinedCompatible_hcore_of_hOp hR hab α v c hv hden hP hb hq
      test embed toSource K forget tests source jet hmem htest A hOp hAjet
  exact exists_seedJoinedFrozenInverse_of_denseTest_and_smallCompact
    hR hab α v c hv hden hP hb hq p hp hpMin hε
    test hdenseTest embed hembed toSource htoSource
    (LinearMap.id : Src →ₗ[ℝ] Src) baseInv hdenseCore hbaseInv
    K hcompact hc₀ hKsmall hbaseCoerc
    forget tests weight ref href source jet hdense hmem htest hcore
    order hC₀ hC₁ hrec A hOp

/-- Sections 5.6 and 6.1. Corollary of `exists_seedJoinedFrozenInverse_of_baseRightInverse_and_Ajet`
replacing `hKsmall` with `‖K‖ < c₀ / (‖embed‖ * ‖test‖)` under `0 < ‖embed‖ * ‖test‖`. -/
theorem exists_seedJoinedFrozenInverse_of_baseRightInverse_and_ltDiv
    (p : ℕ) (hp : Odd p) {pMin : ℕ} (hpMin : pMin ≤ p)
    {ε₀ : ℝ} (hε : ε ∈ Ioo 0 ε₀)
    (test : Compatible →L[ℝ] Hspace) (hdenseTest : DenseRange test)
    (embed : Src →L[ℝ] Hspace) (hembed : Function.Injective embed)
    (toSource : Q →L[ℝ] Src) (htoSource : Function.Injective toSource)
    (baseInv : Src →ₗ[ℝ] Compatible)
    (hbaseInv : ∀ f,
      BaseForm (baseInv f) = joinedCompatibleInnerRhs hR hab test embed f)
    (K : Compatible →L[ℝ] Src) (hcompact : IsCompactOperator K)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hpos : 0 < ‖embed‖ * ‖test‖)
    (hKnorm : ‖K‖ < c₀ / (‖embed‖ * ‖test‖))
    (hbaseCoerc : ∀ u : Compatible, c₀ * ‖u‖ ^ 2 ≤ BaseForm u u)
    (forget : Slots →L[ℝ] Energy) (tests : T → Slots →L[ℝ] ℝ)
    (weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j))
    (ref : I) (href : ∀ j (z : Lp (E j) 2 (μ j)), ‖weight ref j z‖ = ‖z‖)
    (source : V →ₗ[ℝ] Q) (jet : V →ₗ[ℝ] Slots)
    (hdense : DenseRange source)
    (hmem : ∀ w, forget (jet w) ∈ Compatible)
    (htest : ∀ w k, tests k (jet w) = 0)
    (order : S → ℕ) {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hrec : ∀ i w j, ‖weight i j (jet w j)‖ ≤
      C₁ * ∑ k ∈ Finset.univ.filter (fun k ↦ order k < order j),
        ‖weight i k (jet w k)‖ + C₀ * ‖source w‖)
    (A : Slots →ₗ[ℝ] Q)
    (hOp : ∀ u (hu : forget u ∈ Compatible), (∀ k, tests k u = 0) →
      (BaseForm + (joinedCompatibleInnerRhs hR hab test embed).comp K)
        ⟨forget u, hu⟩ =
        joinedCompatibleInnerRhs hR hab test embed (toSource (A u)))
    (hAjet : ∀ w, A (jet w) = source w) :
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
  exists_seedJoinedFrozenInverse_of_baseRightInverse_and_Ajet
    hR hab α v c hv hden hP hb hq p hp hpMin hε
    test hdenseTest embed hembed toSource htoSource baseInv hbaseInv
    K hcompact hc₀
    (joinedCompatible_hKsmall_of_lt_div hR hab test embed K hpos hKnorm)
    hbaseCoerc forget tests weight ref href source jet hdense hmem htest
    order hC₀ hC₁ hrec A hOp hAjet

/-- Sections 5.6 and 6.1. Specializes `exists_seedJoinedFrozenInverse_of_baseRightInverse_and_Ajet`
to `Q := Src` and `toSource := ContinuousLinearMap.id ℝ Src`, discharging `toSource` and `htoSource`
and tightening the energy estimates to `C * ‖y‖` and `C * ‖A u‖`. -/
theorem exists_seedJoinedFrozenInverse_of_baseRightInverse_selfSource
    (p : ℕ) (hp : Odd p) {pMin : ℕ} (hpMin : pMin ≤ p)
    {ε₀ : ℝ} (hε : ε ∈ Ioo 0 ε₀)
    (test : Compatible →L[ℝ] Hspace) (hdenseTest : DenseRange test)
    (embed : Src →L[ℝ] Hspace) (hembed : Function.Injective embed)
    (baseInv : Src →ₗ[ℝ] Compatible)
    (hbaseInv : ∀ f,
      BaseForm (baseInv f) = joinedCompatibleInnerRhs hR hab test embed f)
    (K : Compatible →L[ℝ] Src) (hcompact : IsCompactOperator K)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hKsmall : ‖embed‖ * ‖test‖ * ‖K‖ < c₀)
    (hbaseCoerc : ∀ u : Compatible, c₀ * ‖u‖ ^ 2 ≤ BaseForm u u)
    (forget : Slots →L[ℝ] Energy) (tests : T → Slots →L[ℝ] ℝ)
    (weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j))
    (ref : I) (href : ∀ j (z : Lp (E j) 2 (μ j)), ‖weight ref j z‖ = ‖z‖)
    (source : V →ₗ[ℝ] Src) (jet : V →ₗ[ℝ] Slots)
    (hdense : DenseRange source)
    (hmem : ∀ w, forget (jet w) ∈ Compatible)
    (htest : ∀ w k, tests k (jet w) = 0)
    (order : S → ℕ) {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hrec : ∀ i w j, ‖weight i j (jet w j)‖ ≤
      C₁ * ∑ k ∈ Finset.univ.filter (fun k ↦ order k < order j),
        ‖weight i k (jet w k)‖ + C₀ * ‖source w‖)
    (A : Slots →ₗ[ℝ] Src)
    (hOp : ∀ u (hu : forget u ∈ Compatible), (∀ k, tests k u = 0) →
      (BaseForm + (joinedCompatibleInnerRhs hR hab test embed).comp K)
        ⟨forget u, hu⟩ =
        joinedCompatibleInnerRhs hR hab test embed (A u))
    (hAjet : ∀ w, A (jet w) = source w) :
    let rhs := joinedCompatibleInnerRhs hR hab test embed
    let C := (‖embed‖ * ‖test‖) / (c₀ - ‖embed‖ * ‖test‖ * ‖K‖)
    ∃ (H : Src →L[ℝ] Compatible) (Gi : Src →L[ℝ] Slots),
      ‖H‖ ≤ C ∧
      (∀ f, (BaseForm + rhs.comp K) (H f) = rhs f) ∧
      (∀ f u, (BaseForm + rhs.comp K) u = rhs f → H f = u) ∧
      ‖Gi‖ ≤ seedJoinedRecoveryConstant order C₀ C₁ ∧
      (∀ y, A (Gi y) = y) ∧
      (∀ y, forget (Gi y) = (H y : Energy)) ∧
      (∀ y, forget (Gi y) ∈ Compatible) ∧
      (∀ y, joinedPhysicalModalTrace hab (forget (Gi y)) = 0) ∧
      (∀ y (w : ℝ → ℝ) (hw : ContDiff ℝ 1 w), w b = 0 →
        joinedCompatibleShellRadialTest w hw (forget (Gi y)) = 0) ∧
      (∀ y k, tests k (Gi y) = 0) ∧
      (∀ i y, seedJoinedCenterNorm weight i (Gi y) ≤
        seedJoinedRecoveryConstant order C₀ C₁ * ‖y‖) ∧
      (∀ y, ‖forget (Gi y)‖ ≤ C * ‖y‖) ∧
      (∀ u, forget u ∈ Compatible → (∀ k, tests k u = 0) →
        ‖forget u‖ ≤ C * ‖A u‖) := by
  intro rhs C
  obtain ⟨H, Gi, hHnorm, hHweak, hHuniq, hGinorm, hGA, hmatch, hGdir, htrace, hrad,
    hGtest, hGcenter, hGlow, hAlow⟩ :=
    exists_seedJoinedFrozenInverse_of_baseRightInverse_and_Ajet
      hR hab α v c hv hden hP hb hq p hp hpMin hε
      test hdenseTest embed hembed (ContinuousLinearMap.id ℝ Src) Function.injective_id
      baseInv hbaseInv K hcompact hc₀ hKsmall hbaseCoerc
      forget tests weight ref href source jet hdense hmem htest
      order hC₀ hC₁ hrec A hOp hAjet
  have hCnonneg : 0 ≤ C :=
    div_nonneg (mul_nonneg (norm_nonneg embed) (norm_nonneg test))
      (sub_pos.mpr hKsmall).le
  have hIdLe : ‖(ContinuousLinearMap.id ℝ Src)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hbound (x : ℝ) (hx : 0 ≤ x) :
      (C * ‖(ContinuousLinearMap.id ℝ Src)‖) * x ≤ C * x := by
    refine mul_le_mul_of_nonneg_right ?_ hx
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hIdLe hCnonneg
  refine ⟨H, Gi, hHnorm, hHweak, hHuniq, hGinorm, hGA, ?_, hGdir, htrace, hrad,
    hGtest, hGcenter, ?_, ?_⟩
  · intro y
    simpa only [ContinuousLinearMap.id_apply] using hmatch y
  · intro y
    exact (hGlow y).trans (hbound ‖y‖ (norm_nonneg y))
  · intro u hu ht
    exact (hAlow u hu ht).trans (hbound ‖A u‖ (norm_nonneg (A u)))

end HigherInputsFurtherNext

end FurtherNextInputs

end NLW
