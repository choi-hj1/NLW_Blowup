module

public import NLW.Scalar.JoinWeakMixed

import Mathlib.Tactic.Abel

/-! # Five-term scalar join commutator on physical tests

The spatial convolution is transposed by reflection. The weak expansion
puts all derivatives on compact smooth tests, including the derivative of
the entire first spatial bracket.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped ContDiff Pointwise SchwartzMap Topology

local notation "ST" => ℝ × Space
local notation "Tests" => spacetimeTests Space
local notation "Weak" => Tests →ₗ[ℂ] ℂ
local notation "D" => spacetimeTestDt (E := Space)
local notation "∂ₐ" => JoinDifferentialOperator.direction (1, 0)
local notation "J[" k "]" => CompactTimeKernel.convolveTest volume (CompactTimeKernel.reflectSpace k)
local notation "P[" k "]" => CompactTimeKernel.transposeConvolve volume (CompactTimeKernel.reflectSpace k)

/-- The scalar expression in normal form at fixed spatial coordinates.
The two spatial expressions include the spatially varying zeroth-order terms. -/
@[expose] noncomputable def joinScalarOperator (T₁ T₂ : JoinDifferentialOperator)
    {U : ℝ → ℂ} (hU : ContDiff ℝ ∞ U) : JoinDifferentialOperator :=
  .add (.add (.add (∂ₐ.comp ∂ₐ) (T₁.comp ∂ₐ)) T₂) (.mul (U ∘ Prod.fst) (hU.comp contDiff_fst))

private theorem onWeak_direction_time (u : Weak) : ∂ₐ.onWeak u = weakSpacetimeDt u := by
  ext f
  change u (joinTestMul (c := fun _ : ST => (-1 : ℂ)) contDiff_const
    (joinTestDeriv (1, 0) f)) = -u (D f)
  rw [← map_neg, joinTestDeriv_time]
  congr 1
  apply Subtype.ext
  funext z
  exact neg_one_mul (spacetimeDt f z)

private theorem weakBracket_add (A B : JoinDifferentialOperator) (k : CompactTimeKernel Space)
    (u : Weak) : (A.add B).weakBracket k u = A.weakBracket k u + B.weakBracket k u := by
  ext f
  simp only [JoinDifferentialOperator.weakBracket_apply, JoinDifferentialOperator.bracketOnTests,
    JoinDifferentialOperator.transpose, JoinDifferentialOperator.onTests, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.comp_apply, map_add, map_sub]
  abel

/-- Multiplication by a function of time commutes with each spatial slice convolution. -/
theorem joinTestMul_time_convolveTest (k : CompactTimeKernel Space)
    {U : ℝ → ℂ} (hU : ContDiff ℝ ∞ U) (f : Tests) :
    joinTestMul (hU.comp contDiff_fst) (k.convolveTest volume f) =
      k.convolveTest volume (joinTestMul (hU.comp contDiff_fst) f) := by
  apply Subtype.ext
  funext z
  change U z.1 * (∫ y, k.toFun (z.1, y) * f.val (z.1, z.2 - y)) =
    ∫ y, k.toFun (z.1, y) * (U z.1 * f.val (z.1, z.2 - y))
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_left_comm _ _ _)

/-- The purely temporal potential has zero weak commutator with the join. -/
theorem weakBracket_timePotential_eq_zero (k : CompactTimeKernel Space)
    {U : ℝ → ℂ} (hU : ContDiff ℝ ∞ U) (u : Weak) :
    (JoinDifferentialOperator.mul (U ∘ Prod.fst) (hU.comp contDiff_fst)).weakBracket k u = 0 := by
  ext f
  change u (J[k] (joinTestMul (hU.comp contDiff_fst) f)) -
    u (joinTestMul (hU.comp contDiff_fst) (J[k] f)) = 0
  rw [joinTestMul_time_convolveTest k.reflectSpace hU f, sub_self]

/-- The five weak terms in the order of (9.34). Kernel subscripts correspond to partial time
derivatives of the physical convolution kernel. -/
theorem joinScalarOperator_weakBracket (T₁ T₂ : JoinDifferentialOperator)
    {U : ℝ → ℂ} (hU : ContDiff ℝ ∞ U) (k : CompactTimeKernel Space) (u : Weak) :
    (joinScalarOperator T₁ T₂ hU).weakBracket k u =
      2 • P[k.dt] (weakSpacetimeDt u) + P[k.dt.dt] u +
      T₁.onWeak (P[k.dt] u) + T₁.weakBracket k (weakSpacetimeDt u) + T₂.weakBracket k u := by
  rw [joinScalarOperator, weakBracket_add, weakBracket_add, weakBracket_add,
    weakBracket_timePotential_eq_zero k hU u, add_zero, T₁.weakBracket_comp_time]
  have hs :
      (∂ₐ.comp ∂ₐ).weakBracket k u = 2 • P[k.dt] (weakSpacetimeDt u) + P[k.dt.dt] u := by
    simp only [JoinDifferentialOperator.weakBracket, JoinDifferentialOperator.onWeak_comp_time,
      onWeak_direction_time]
    rw [CompactTimeKernel.weakSpacetimeDt_weakSpacetimeDt_transposeConvolve,
      CompactTimeKernel.reflectSpace_dt, CompactTimeKernel.reflectSpace_dt]
    abel
  rw [hs]
  abel

/-- The five compact tests for the scalar commutator, paired with the original
field. The first test differentiates the reflected first kernel jet applied to
the test, and the fourth differentiates the whole first spatial bracket. -/
theorem joinScalarOperator_weakBracket_apply (T₁ T₂ : JoinDifferentialOperator)
    {U : ℝ → ℂ} (hU : ContDiff ℝ ∞ U) (k : CompactTimeKernel Space)
    (u : Weak) (f : Tests) :
    (joinScalarOperator T₁ T₂ hU).weakBracket k u f =
      -u (2 • D (J[k.dt] f)) + u (J[k.dt.dt] f) +
      u (J[k.dt] (T₁.transpose.onTests f)) -
      u (D (T₁.bracketOnTests k f)) + u (T₂.bracketOnTests k f) := by
  rw [joinScalarOperator_weakBracket]
  simp only [two_nsmul, LinearMap.add_apply, CompactTimeKernel.transposeConvolve_apply,
    weakSpacetimeDt_apply, JoinDifferentialOperator.onWeak_apply,
    JoinDifferentialOperator.weakBracket_apply, map_add]
  abel

/-- Equality of compact tests gives the same expansion before choosing any
field pairing. This form exposes the signs and the supports of the five tests. -/
theorem joinScalarOperator_bracketOnTests (T₁ T₂ : JoinDifferentialOperator)
    {U : ℝ → ℂ} (hU : ContDiff ℝ ∞ U) (k : CompactTimeKernel Space) (f : Tests) :
    (joinScalarOperator T₁ T₂ hU).bracketOnTests k f =
      -(2 • D (J[k.dt] f)) + J[k.dt.dt] f + J[k.dt] (T₁.transpose.onTests f) -
      D (T₁.bracketOnTests k f) + T₂.bracketOnTests k f := by
  apply Subtype.ext
  funext z
  let ev : Weak :=
    { toFun := fun g => g.val z
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h := joinScalarOperator_weakBracket_apply T₁ T₂ hU k ev f
  rw [JoinDifferentialOperator.weakBracket_apply] at h
  change ev ((joinScalarOperator T₁ T₂ hU).bracketOnTests k f) =
    ev (-(2 • D (J[k.dt] f)) + J[k.dt.dt] f + J[k.dt] (T₁.transpose.onTests f) -
      D (T₁.bracketOnTests k f) + T₂.bracketOnTests k f)

  simpa only [map_add, map_sub, map_neg] using h

/-- The same expansion as five integrals of the locally integrable original
field against compact smooth tests. -/
theorem joinScalarOperator_weakBracket_field (T₁ T₂ : JoinDifferentialOperator)
    {U : ℝ → ℂ} (hU : ContDiff ℝ ∞ U) (k : CompactTimeKernel Space)
    {w : ST → ℂ} (hw : LocallyIntegrable w volume) (f : Tests) :
    (joinScalarOperator T₁ T₂ hU).weakBracket k (spacetimeFieldPairing hw) f =
      -(∫ z, w z * (2 • D (J[k.dt] f) : Tests).val z) +
      (∫ z, w z * (J[k.dt.dt] f).val z) +
      (∫ z, w z * (J[k.dt] (T₁.transpose.onTests f)).val z) -
      (∫ z, w z * (D (T₁.bracketOnTests k f)).val z) +
      ∫ z, w z * (T₂.bracketOnTests k f).val z := by
  rw [joinScalarOperator_weakBracket_apply]
  simp only [spacetimeFieldPairing_apply]

/-- Taking a time derivative preserves each spatial support bound that
holds for the kernel at every time. -/
theorem CompactTimeKernel.tsupport_dt_slice_subset (k : CompactTimeKernel Space)
    {K : Set Space} (hK : IsClosed K)
    (hk : ∀ a, tsupport (fun x => k.toFun (a, x)) ⊆ K) (a : ℝ) :
    tsupport (fun x => k.dt.toFun (a, x)) ⊆ K := by
  apply closure_minimal _ hK
  intro x hx
  by_contra hxK
  have hz : (fun t => k.toFun (t, x)) = 0 := by
    funext t
    exact image_eq_zero_of_notMem_tsupport (f := fun y => k.toFun (t, y))
      (fun hm => hxK (hk t hm))
  apply hx
  change spacetimeDt k.toFun (a, x) = 0
  rw [spacetimeDt_eq_deriv (k.contDiff.differentiable (by simp)), hz]
  exact deriv_const a 0

private theorem tsupport_reflected_convolveTest_subset (k : CompactTimeKernel Space)
    (f : Tests) {r : ℝ} {T : Set ℝ} {S : Set Space}
    (hT : IsClosed T) (hS : IsCompact S)
    (hk : ∀ a, tsupport (fun x => k.toFun (a, x)) ⊆ Metric.closedBall 0 r)
    (hf : tsupport (f : ST → ℂ) ⊆ T ×ˢ S) :
    tsupport (J[k] f : ST → ℂ) ⊆ T ×ˢ (Metric.closedBall 0 r + S) :=
  by
    change tsupport (joinSpacetimeTest (fun a x => k.toFun (a, -x)) f) ⊆ _

    apply tsupport_joinSpacetimeTest_subset hT hS _ hf
    intro a
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    have hm := hk a (subset_closure (show -x ∈ Function.support (fun y => k.toFun (a, y)) from hx))
    simpa only [Metric.mem_closedBall, dist_zero_right, norm_neg] using hm

/-- Every test in the five-term expansion preserves the time support and
enlarges the spatial support by at most one kernel radius. -/
theorem joinScalarOperator_fiveTests_tsupport_subset (T₁ T₂ : JoinDifferentialOperator)
    (k : CompactTimeKernel Space) (f : Tests) {r : ℝ} {T : Set ℝ} {S : Set Space}
    (hT : IsClosed T) (hS : IsCompact S)
    (hk : ∀ a, tsupport (fun x => k.toFun (a, x)) ⊆ Metric.closedBall 0 r)
    (hf : tsupport (f : ST → ℂ) ⊆ T ×ˢ S) :
    let K := T ×ˢ (Metric.closedBall 0 r + S)
    tsupport (D (J[k.dt] f) : ST → ℂ) ⊆ K ∧
    tsupport (J[k.dt.dt] f : ST → ℂ) ⊆ K ∧
    tsupport (J[k.dt] (T₁.transpose.onTests f) : ST → ℂ) ⊆ K ∧
    tsupport (D (T₁.bracketOnTests k f) : ST → ℂ) ⊆ K ∧
    tsupport (T₂.bracketOnTests k f : ST → ℂ) ⊆ K := by
  have hdt := k.tsupport_dt_slice_subset Metric.isClosed_closedBall hk
  have hdtt := k.dt.tsupport_dt_slice_subset Metric.isClosed_closedBall hdt
  have h₁ : tsupport (T₁.transpose.onTests f : ST → ℂ) ⊆ T ×ˢ S := by
    rw [JoinDifferentialOperator.onTests_apply]
    exact (T₁.transpose.tsupport_apply_subset _).trans hf
  have hb (A : JoinDifferentialOperator) :
      tsupport (A.bracketOnTests k f : ST → ℂ) ⊆ T ×ˢ (Metric.closedBall 0 r + S) := by
    rw [JoinDifferentialOperator.bracketOnTests_eq_joinCommutatorTest]
    exact A.tsupport_joinCommutatorTest_subset hT hS hk hf
  exact ⟨(tsupport_spacetimeDt_subset _).trans
      (tsupport_reflected_convolveTest_subset k.dt f hT hS hdt hf),
    tsupport_reflected_convolveTest_subset k.dt.dt f hT hS hdtt hf,
    tsupport_reflected_convolveTest_subset k.dt _ hT hS hdt h₁,
    (tsupport_spacetimeDt_subset _).trans (hb T₁), hb T₂⟩

/-- Local integrability on a domain containing the one-radius enlargement
suffices for the full weak commutator integral. -/
theorem integrable_joinScalarOperator_bracketOnTests (T₁ T₂ : JoinDifferentialOperator)
    {U : ℝ → ℂ} (hU : ContDiff ℝ ∞ U) (k : CompactTimeKernel Space)
    (f : Tests) {r : ℝ} {T : Set ℝ} {S : Set Space} {Ω : Set ST} {w : ST → ℂ}
    (hT : IsCompact T) (hS : IsCompact S)
    (hk : ∀ a, tsupport (fun x => k.toFun (a, x)) ⊆ Metric.closedBall 0 r)
    (hf : tsupport (f : ST → ℂ) ⊆ T ×ˢ S)
    (hΩ : T ×ˢ (Metric.closedBall 0 r + S) ⊆ Ω) (hw : LocallyIntegrableOn w Ω volume) :
    Integrable (fun z => w z * ((joinScalarOperator T₁ T₂ hU).bracketOnTests k f : ST → ℂ) z) := by
  simp only [JoinDifferentialOperator.bracketOnTests_eq_joinCommutatorTest]
  exact (joinScalarOperator T₁ T₂ hU).integrable_weakJoinCommutator_of_locallyIntegrableOn
    hT hS hk k.contDiff f.property.1 hf hΩ hw

/-- Localize the input of the full scalar commutator for an outer spatial cutoff. The input cutoff
is one on the neighborhood of twice the kernel radius around the support of the outer cutoff. -/
theorem weakJoinScalarOperator_outerCutoff_eq (T₁ T₂ : JoinDifferentialOperator)
    {U : ℝ → ℂ} (hU : ContDiff ℝ ∞ U) {q : ℝ → Space → ℂ}
    {w φ : ST → ℂ} {χ χ₁ : Space → ℂ} {r : ℝ} {T : Set ℝ}
    (hr : 0 ≤ r) (hT : IsClosed T) (hχ : HasCompactSupport χ)
    (hk : ∀ a, tsupport (q a) ⊆ Metric.closedBall 0 r)
    (hφ : tsupport φ ⊆ T ×ˢ (univ : Set Space))
    (hχ₁ : ∀ x ∈ tsupport χ, ∀ y ∈ Metric.closedBall x (2 * r), χ₁ y = 1) :
    (joinScalarOperator T₁ T₂ hU).weakJoinCommutator q
        (fun z => χ₁ z.2 * w z) (fun z => χ z.2 * φ z) =
      (joinScalarOperator T₁ T₂ hU).weakJoinCommutator q
        w (fun z => χ z.2 * φ z) := by
  apply (joinScalarOperator T₁ T₂ hU).weakJoinCommutator_cutoff_eq hr hT hχ hk _ hχ₁
  apply closure_minimal _ (hT.prod (isClosed_tsupport χ))
  intro z hz
  exact ⟨(hφ (subset_closure (fun h => hz (mul_eq_zero_of_right _ h)))).1,
    subset_closure (fun h => hz (mul_eq_zero_of_left h _))⟩

private theorem reflected_convolveTest_eq_on_time_support (k : CompactTimeKernel Space)
    (f : Tests) {T : Set ℝ} (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ T)
    {q : ST → ℂ} (hq : ∀ a ∈ T, ∀ x, k.toFun (a, x) = q (a, x)) :
    (J[k] f : ST → ℂ) = joinSpacetimeTest (fun a x => q (a, -x)) f := by
  funext z
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    change k.toFun (z.1, -y) * f.val (z.1, z.2 - y) =
      q (z.1, -y) * f.val (z.1, z.2 - y)
    by_cases hz : z.1 ∈ T
    · rw [hq z.1 hz]
    · have hzero : f.val (z.1, z.2 - y) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hm => hz (hf ⟨_, hm, rfl⟩))
      rw [hzero, mul_zero, mul_zero]

/-- A temporal extension equal to the physical kernel on the time support of
the test yields exactly the physical commutator test. -/
theorem JoinDifferentialOperator.bracketOnTests_eq_of_time_support (A : JoinDifferentialOperator)
    (k : CompactTimeKernel Space) (f : Tests) {T : Set ℝ}
    (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ T)
    {q : ST → ℂ} (hq : ∀ a ∈ T, ∀ x, k.toFun (a, x) = q (a, x)) :
    (A.bracketOnTests k f : ST → ℂ) = A.joinCommutatorTest (fun a x => q (a, x)) f := by
  have hAf : Prod.fst '' tsupport (A.transpose.onTests f : ST → ℂ) ⊆ T := by
    rw [JoinDifferentialOperator.onTests_apply]
    exact (image_mono (A.transpose.tsupport_apply_subset _)).trans hf
  change (J[k] (A.transpose.onTests f) : ST → ℂ) -
    (A.transpose.onTests (J[k] f) : ST → ℂ) = _
  rw [JoinDifferentialOperator.onTests_apply,
    reflected_convolveTest_eq_on_time_support k _ hAf hq,
    reflected_convolveTest_eq_on_time_support k f hf hq,
    JoinDifferentialOperator.onTests_apply]
  rfl

/-- The actual physical join on admissible test times has the five-test
expansion using the smooth temporal localization of its kernel. -/
theorem joinScalarOperator_physical_bracketTest (T₁ T₂ : JoinDifferentialOperator)
    {U : ℝ → ℂ} (hU : ContDiff ℝ ∞ U) {h δ : ℝ}
    (ρ : 𝓢(Space, ℂ)) (hρ : HasCompactSupport (ρ : Space → ℂ)) (hh : 0 < h)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ joinAdmissibleTimes h δ)
    (f : Tests) {T : Set ℝ} (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ T)
    (hTχ : T ⊆ interior {a | χ a = 1}) :
    let k := localizedJoinKernel ρ hρ hh hχ hs
    (joinScalarOperator T₁ T₂ hU).joinCommutatorTest
      (fun a x => joinPhysicalKernelFamily ρ h δ (a, x)) f =
      ((-(2 • D (J[k.dt] f)) + J[k.dt.dt] f + J[k.dt] (T₁.transpose.onTests f) -
        D (T₁.bracketOnTests k f) + T₂.bracketOnTests k f : Tests) : ST → ℂ) := by
  let k := localizedJoinKernel ρ hρ hh hχ hs
  have hq (a : ℝ) (ha : a ∈ T) (x : Space) :
      k.toFun (a, x) = joinPhysicalKernelFamily ρ h δ (a, x) := by
    have hone : χ a = 1 := interior_subset (hTχ ha)
    rw [localizedJoinKernel_apply, hone, Complex.ofReal_one, one_mul]
  rw [← (joinScalarOperator T₁ T₂ hU).bracketOnTests_eq_of_time_support k f hf hq,
    joinScalarOperator_bracketOnTests]

/-- Represent a spatial monomial with a smooth coefficient as a differential
expression, with the coefficient on the left. -/
@[expose] noncomputable def JoinSpatialMonomial.coefficientOperator
    (d : JoinSpatialMonomial) {c : ST → ℂ} (hc : ContDiff ℝ ∞ c) :
    JoinDifferentialOperator :=
  match d with
  | .zero => .mul c hc
  | .first i => .comp (.mul c hc) (.direction (0, EuclideanSpace.single i 1))
  | .second i j =>
    .comp (.comp (.mul c hc) (.direction (0, EuclideanSpace.single i 1)))
      (.direction (0, EuclideanSpace.single j 1))

private theorem neg_one_onTests (f : Tests) :
    joinTestMul (c := fun _ : ST => (-1 : ℂ)) contDiff_const f = -f := by
  apply Subtype.ext
  funext z
  exact neg_one_mul (f.val z)

/-- Transposing a coefficient times a spatial monomial applies the reversed,
signed spatial derivatives to the product of its coefficient and the test. -/
theorem JoinSpatialMonomial.coefficientOperator_transpose_onTests (d : JoinSpatialMonomial)
    {c : ST → ℂ} (hc : ContDiff ℝ ∞ c) (f : Tests) :
    (d.coefficientOperator hc).transpose.onTests f = d.testTranspose (joinTestMul hc f) := by
  cases d <;> simp only [coefficientOperator, JoinDifferentialOperator.transpose,
    JoinDifferentialOperator.onTests, testTranspose, LinearMap.id_apply, LinearMap.comp_apply,
    LinearMap.neg_apply, neg_one_onTests, map_neg, neg_neg]

/-- The monomial bracket test is a difference of reflected convolutions and
coefficient products, followed by the signed spatial derivative. This is the
physical test for each bracket used in the rough spatial calculation. -/
theorem JoinSpatialMonomial.coefficientOperator_bracketOnTests (d : JoinSpatialMonomial)
    {c : ST → ℂ} (hc : ContDiff ℝ ∞ c) (k : CompactTimeKernel Space) (f : Tests) :
    (d.coefficientOperator hc).bracketOnTests k f =
      d.testTranspose (J[k] (joinTestMul hc f) - joinTestMul hc (J[k] f)) := by
  simp only [JoinDifferentialOperator.bracketOnTests, LinearMap.sub_apply, LinearMap.comp_apply,
    coefficientOperator_transpose_onTests, map_sub, testTranspose_convolveTest]

/-- Summing coefficient monomials represents the Cartesian spatial expressions
of the scalar operator. Use zero- and first-order monomials for `T₁` and
include ordered second derivatives for `T₂`. -/
@[expose] noncomputable def joinSpatialOperator :
    List (JoinSpatialMonomial × {c : ST → ℂ // ContDiff ℝ ∞ c}) → JoinDifferentialOperator
  | [] => .mul 0 contDiff_const
  | (d, c) :: terms => .add (d.coefficientOperator c.property) (joinSpatialOperator terms)

private theorem bracketOnTests_add (A B : JoinDifferentialOperator)
    (k : CompactTimeKernel Space) (f : Tests) :
    (A.add B).bracketOnTests k f = A.bracketOnTests k f + B.bracketOnTests k f := by
  simp only [JoinDifferentialOperator.bracketOnTests, JoinDifferentialOperator.transpose,
    JoinDifferentialOperator.onTests, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, map_add]
  abel

/-- Each coefficient of a spatial expression supplies its own concrete bracket
test. The first spatial bracket acts on the weak time derivative of the input,
so its whole summed test is differentiated in the five-term formula. -/
theorem joinSpatialOperator_bracketOnTests
    (terms : List (JoinSpatialMonomial × {c : ST → ℂ // ContDiff ℝ ∞ c}))
    (k : CompactTimeKernel Space) (f : Tests) :
    (joinSpatialOperator terms).bracketOnTests k f =
      (terms.map fun (d, c) =>
        d.testTranspose (J[k] (joinTestMul c.property f) - joinTestMul c.property (J[k] f))).sum := by
  induction terms with
  | nil =>
    have hz (g : Tests) : joinTestMul (c := (0 : ST → ℂ)) contDiff_const g = 0 := by
      apply Subtype.ext
      funext z
      exact zero_mul (g.val z)
    change J[k] (joinTestMul (c := (0 : ST → ℂ)) contDiff_const f) -
      joinTestMul (c := (0 : ST → ℂ)) contDiff_const (J[k] f) = 0
    rw [hz, hz, map_zero, sub_self]
  | cons term terms ih =>
    rcases term with ⟨d, c⟩
    simp only [joinSpatialOperator, bracketOnTests_add, ih, List.map_cons, List.sum_cons,
      JoinSpatialMonomial.coefficientOperator_bracketOnTests]

/-- A spatially constant part of a coefficient cancels at each time. The
constant part may itself vary in time. -/
theorem JoinSpatialMonomial.coefficientOperator_bracketOnTests_add_time
    (d : JoinSpatialMonomial) {c : ST → ℂ} (hc : ContDiff ℝ ∞ c)
    {b : ℝ → ℂ} (hb : ContDiff ℝ ∞ b) (k : CompactTimeKernel Space) (f : Tests) :
    (d.coefficientOperator ((hb.comp contDiff_fst).add hc)).bracketOnTests k f =
      (d.coefficientOperator hc).bracketOnTests k f := by
  have hm (g : Tests) :
      joinTestMul ((hb.comp contDiff_fst).add hc) g =
        joinTestMul (hb.comp contDiff_fst) g + joinTestMul hc g := by
    apply Subtype.ext
    funext z
    exact add_mul _ _ _
  simp only [coefficientOperator_bracketOnTests, hm, map_add,
    joinTestMul_time_convolveTest k.reflectSpace hb]
  rw [add_sub_add_left_eq_sub]

/-- The first two differentiated localized kernel convolutions use the
physical time jets on tests supported in the cutoff plateau. -/
theorem localizedJoinKernel_reflected_timeJets_onTests {h δ : ℝ}
    (ρ : 𝓢(Space, ℂ)) (hρ : HasCompactSupport (ρ : Space → ℂ)) (hh : 0 < h)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ joinAdmissibleTimes h δ)
    (f : Tests) {T : Set ℝ} (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ T)
    (hTχ : T ⊆ interior {a | χ a = 1}) :
    let k := localizedJoinKernel ρ hρ hh hχ hs
    (J[k.dt] f : ST → ℂ) =
      joinSpacetimeTest (fun a x => spacetimeDt (joinPhysicalKernelFamily ρ h δ) (a, -x)) f ∧
    (J[k.dt.dt] f : ST → ℂ) =
      joinSpacetimeTest (fun a x =>
        spacetimeDt (spacetimeDt (joinPhysicalKernelFamily ρ h δ)) (a, -x)) f := by
  let k := localizedJoinKernel ρ hρ hh hχ hs
  have he (a : ℝ) (ha : a ∈ T) (x : Space) :
      k.toFun =ᶠ[𝓝 (a, x)] joinPhysicalKernelFamily ρ h δ := by
    have hn : {a | χ a = 1} ∈ 𝓝 a := mem_interior_iff_mem_nhds.mp (hTχ ha)
    filter_upwards [continuous_fst.continuousAt.eventually hn] with z hz
    have hone : χ z.1 = 1 := hz
    rw [localizedJoinKernel_apply, hone, Complex.ofReal_one, one_mul]
  have he' (a : ℝ) (ha : a ∈ T) (x : Space) :
      spacetimeDt k.toFun =ᶠ[𝓝 (a, x)] spacetimeDt (joinPhysicalKernelFamily ρ h δ) :=
    ((he a ha x).fderiv (𝕜 := ℝ)).mono (fun z hz => congrArg (fun L => L (1, 0)) hz)
  exact ⟨reflected_convolveTest_eq_on_time_support k.dt f hf
      (fun a ha x => (he' a ha x).self_of_nhds),
    reflected_convolveTest_eq_on_time_support k.dt.dt f hf (fun a ha x =>
      congrArg (fun L : ST →L[ℝ] ℂ => L (1, 0)) ((he' a ha x).fderiv_eq (𝕜 := ℝ)))⟩

/-- The transpose of a finite Cartesian spatial expression reverses the
derivatives of each monomial and applies them to its coefficient times the test. -/
theorem joinSpatialOperator_transpose_onTests
    (terms : List (JoinSpatialMonomial × {c : ST → ℂ // ContDiff ℝ ∞ c})) (f : Tests) :
    (joinSpatialOperator terms).transpose.onTests f =
      (terms.map fun (d, c) => d.testTranspose (joinTestMul c.property f)).sum := by
  induction terms with
  | nil =>
    apply Subtype.ext
    funext z
    exact zero_mul (f.val z)
  | cons term terms ih =>
    rcases term with ⟨d, c⟩
    simp only [joinSpatialOperator, JoinDifferentialOperator.transpose,
      JoinDifferentialOperator.onTests, LinearMap.add_apply, List.map_cons, List.sum_cons, ih,
      JoinSpatialMonomial.coefficientOperator_transpose_onTests]

/-- For `A = T - bδ`, expanding `(∂ₐ + A)² + M + W₀ + U(a)` gives
`T₁ = 2A` and `T₂ = ∂ₐ A + A² + M + W₀`, where `∂ₐ A` differentiates
the coefficients of `A`. -/
theorem joinScalarOperator_onTests_factorized (A M W : JoinDifferentialOperator)
    {U : ℝ → ℂ} (hU : ContDiff ℝ ∞ U) (f : Tests) :
    (joinScalarOperator (A.add A) (((A.coefficientDt.add (A.comp A)).add M).add W) hU).onTests f =
      (∂ₐ.add A).onTests ((∂ₐ.add A).onTests f) + M.onTests f + W.onTests f +
        joinTestMul (hU.comp contDiff_fst) f := by
  simp only [joinScalarOperator, JoinDifferentialOperator.onTests, LinearMap.add_apply,
    LinearMap.comp_apply, joinTestDeriv_time, map_add]
  rw [JoinDifferentialOperator.spacetimeTestDt_onTests]
  abel

/-- The actual physical join kernel has spatial support inside its physical cutoff. -/
theorem tsupport_joinPhysicalKernelFamily_slice_subset
    (ρ : 𝓢(Space, ℂ)) (h δ a : ℝ) :
    tsupport (fun x => joinPhysicalKernelFamily ρ h δ (a, x)) ⊆
      tsupport (ρ : Space → ℂ) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hxρ
  apply hx
  change joinPhysicalKernelFamily ρ h δ (a, x) = 0
  rw [joinPhysicalKernelFamily, image_eq_zero_of_notMem_tsupport hxρ, zero_mul]

/-- The temporal extension of the physical join retains the support bound
of the physical cutoff, uniformly in time. -/
theorem tsupport_localizedJoinKernel_slice_subset {h δ : ℝ}
    (ρ : 𝓢(Space, ℂ)) (hρ : HasCompactSupport (ρ : Space → ℂ)) (hh : 0 < h)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ joinAdmissibleTimes h δ)
    (a : ℝ) :
    tsupport (fun x => (localizedJoinKernel ρ hρ hh hχ hs).toFun (a, x)) ⊆
      tsupport (ρ : Space → ℂ) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hxρ
  have hz : joinPhysicalKernelFamily ρ h δ (a, x) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun y => joinPhysicalKernelFamily ρ h δ (a, y))
      (fun hm => hxρ (tsupport_joinPhysicalKernelFamily_slice_subset ρ h δ a hm))
  apply hx
  change (localizedJoinKernel ρ hρ hh hχ hs).toFun (a, x) = 0
  rw [localizedJoinKernel_apply, hz, mul_zero]

/-- For the actual physical join, the input cutoff (`χ̃` in Section 9.3) leaves the weak commutator
integral unchanged after the outer spatial cutoff. -/
theorem weakJoinScalarOperator_physical_outerCutoff_eq (T₁ T₂ : JoinDifferentialOperator)
    {U : ℝ → ℂ} (hU : ContDiff ℝ ∞ U) (ρ : 𝓢(Space, ℂ)) (h δ : ℝ)
    {w φ : ST → ℂ} {χ χ₁ : Space → ℂ} {r : ℝ} {T : Set ℝ}
    (hr : 0 ≤ r) (hT : IsClosed T) (hχ : HasCompactSupport χ)
    (hρ : tsupport (ρ : Space → ℂ) ⊆ Metric.closedBall 0 r)
    (hφ : tsupport φ ⊆ T ×ˢ (univ : Set Space))
    (hχ₁ : ∀ x ∈ tsupport χ, ∀ y ∈ Metric.closedBall x (2 * r), χ₁ y = 1) :
    (joinScalarOperator T₁ T₂ hU).weakJoinCommutator
        (fun a x => joinPhysicalKernelFamily ρ h δ (a, x))
        (fun z => χ₁ z.2 * w z) (fun z => χ z.2 * φ z) =
      (joinScalarOperator T₁ T₂ hU).weakJoinCommutator
        (fun a x => joinPhysicalKernelFamily ρ h δ (a, x))
        w (fun z => χ z.2 * φ z) :=
  weakJoinScalarOperator_outerCutoff_eq T₁ T₂ hU hr hT hχ
    (fun a => (tsupport_joinPhysicalKernelFamily_slice_subset ρ h δ a).trans hρ) hφ hχ₁

end NLW
