module

public import NLW.Scalar.JoinTestLocality
public import NLW.Scalar.JoinWeakSpatial

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Abel

/-! # The mixed weak commutator of a spatial differential operator and convolution

The bilinear transpose uses spatial reflection. The time derivative of the
commutator test differentiates both the kernel and the differential coefficients.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped ContDiff Pointwise

local notation "ST" => ℝ × Space
local notation "Tests" => spacetimeTests Space
local notation "Weak" => Tests →ₗ[ℂ] ℂ
local notation "D" => spacetimeTestDt (E := Space)

namespace JoinDifferentialOperator

/-- A spacetime differential expression acting linearly on compact smooth tests. -/
@[expose] noncomputable def onTests : JoinDifferentialOperator → Tests →ₗ[ℂ] Tests
  | .mul _ hc => joinTestMul hc
  | .direction v => joinTestDeriv v
  | .add A B => A.onTests + B.onTests
  | .comp A B => A.onTests.comp B.onTests

/-- The action on tests evaluates to the original differential expression. -/
theorem onTests_apply (A : JoinDifferentialOperator) (f : Tests) :
    (A.onTests f : ST → ℂ) = A.apply f := by
  induction A generalizing f with
  | mul c hc => rfl
  | direction v => rfl
  | add A B hA hB =>
    change (A.onTests f : ST → ℂ) + (B.onTests f : ST → ℂ) = A.apply f + B.apply f
    rw [hA, hB]
  | comp A B hA hB =>
    change (A.onTests (B.onTests f) : ST → ℂ) = A.apply (B.apply f)
    rw [hA, hB]

/-- Distributional action by the formal bilinear transpose. -/
@[expose] noncomputable def onWeak (A : JoinDifferentialOperator) (u : Weak) : Weak :=
  u.comp A.transpose.onTests

/-- Weak action is additive in the distribution. -/
theorem onWeak_add (A : JoinDifferentialOperator) (u w : Weak) :
    A.onWeak (u + w) = A.onWeak u + A.onWeak w := by
  ext f
  rfl

/-- Weak action on a test is evaluation on its formal transpose. -/
@[simp] theorem onWeak_apply (A : JoinDifferentialOperator) (u : Weak) (f : Tests) :
    A.onWeak u f = u (A.transpose.onTests f) :=
  rfl

/-- The weak commutator with spatial convolution by the field-side kernel. -/
@[expose] noncomputable def weakBracket (A : JoinDifferentialOperator)
    (k : CompactTimeKernel Space) (u : Weak) : Weak :=
  A.onWeak (k.reflectSpace.transposeConvolve volume u) -
    k.reflectSpace.transposeConvolve volume (A.onWeak u)

/-- The test for the weak commutator with spatial convolution. -/
@[expose] noncomputable def bracketOnTests (A : JoinDifferentialOperator)
    (k : CompactTimeKernel Space) : Tests →ₗ[ℂ] Tests :=
  let J := k.reflectSpace.convolveTest volume
  J.comp A.transpose.onTests - A.transpose.onTests.comp J

/-- Evaluation of the weak commutator by its compact smooth adjoint test. -/
theorem weakBracket_apply (A : JoinDifferentialOperator) (k : CompactTimeKernel Space)
    (u : Weak) (f : Tests) : A.weakBracket k u f = u (A.bracketOnTests k f) := by
  change u _ - u _ = u (_ - _)
  rw [map_sub]
  rfl

/-- Spatial reflection commutes with differentiation in time. -/
theorem _root_.NLW.CompactTimeKernel.reflectSpace_dt (k : CompactTimeKernel Space) :
    k.reflectSpace.dt = k.dt.reflectSpace := by
  have hfun : k.reflectSpace.dt.toFun = k.dt.reflectSpace.toFun := by
    funext z
    rcases z with ⟨t, x⟩
    change spacetimeDt k.reflectSpace.toFun (t, x) = spacetimeDt k.toFun (t, -x)
    rw [spacetimeDt_eq_deriv (k.reflectSpace.contDiff.differentiable (by simp)),
      spacetimeDt_eq_deriv (k.contDiff.differentiable (by simp))]
    rfl
  have extKernel {a b : CompactTimeKernel Space} (h : a.toFun = b.toFun) : a = b := by
    cases a
    cases b
    cases h
    rfl
  exact extKernel hfun

/-- The mixed commutator is the action of the spatial expression on the time
derivative of the kernel, plus the spatial commutator on the weak time
derivative of the field. The coefficients may vary in time and space. -/
theorem weakBracket_time_comp (A : JoinDifferentialOperator) (k : CompactTimeKernel Space)
    (u : Weak) :
    A.onWeak (weakSpacetimeDt (k.reflectSpace.transposeConvolve volume u)) -
      k.reflectSpace.transposeConvolve volume (A.onWeak (weakSpacetimeDt u)) =
    A.onWeak (k.dt.reflectSpace.transposeConvolve volume u) +
      A.weakBracket k (weakSpacetimeDt u) := by
  rw [CompactTimeKernel.weakSpacetimeDt_transposeConvolve, CompactTimeKernel.reflectSpace_dt,
    onWeak_add, weakBracket, add_sub_assoc]

/-- Evaluation of the mixed commutator on the original weak distribution. The
time derivative acts on the entire spatial commutator test. -/
theorem weakBracket_time_comp_apply (A : JoinDifferentialOperator)
    (k : CompactTimeKernel Space) (u : Weak) (f : Tests) :
    (A.onWeak (weakSpacetimeDt (k.reflectSpace.transposeConvolve volume u)) -
      k.reflectSpace.transposeConvolve volume (A.onWeak (weakSpacetimeDt u))) f =
    u (k.dt.reflectSpace.convolveTest volume (A.transpose.onTests f)) -
      u (D (A.bracketOnTests k f)) := by
  rw [weakBracket_time_comp, LinearMap.add_apply, onWeak_apply,
    CompactTimeKernel.transposeConvolve_apply, weakBracket_apply, weakSpacetimeDt_apply]
  rfl

/-- The finite-radius commutator test agrees with the test supplied by the
distributional commutator. -/
theorem bracketOnTests_eq_joinCommutatorTest (A : JoinDifferentialOperator)
    (k : CompactTimeKernel Space) (f : Tests) :
    (A.bracketOnTests k f : ST → ℂ) =
      A.joinCommutatorTest (fun t x => k.toFun (t, x)) f := by
  funext z
  change k.reflectSpace.convolve volume (A.transpose.onTests f) z -
    (A.transpose.onTests (k.reflectSpace.convolveTest volume f) : ST → ℂ) z = _
  rw [onTests_apply, onTests_apply]
  rfl

/-- A time derivative in the right slot of the differential expression acts
first on the weak distribution. -/
theorem onWeak_comp_time (A : JoinDifferentialOperator) (u : Weak) :
    (A.comp (.direction (1, 0))).onWeak u = A.onWeak (weakSpacetimeDt u) := by
  ext f
  change u (joinTestMul (c := fun _ : ST => (-1 : ℂ)) contDiff_const
    (joinTestDeriv (1, 0) (A.transpose.onTests f))) =
    -u (D (A.transpose.onTests f))
  rw [joinTestDeriv_time, ← map_neg]
  congr 1
  apply Subtype.ext
  funext z
  change (-1 : ℂ) * spacetimeDt (A.transpose.onTests f) z =
    -spacetimeDt (A.transpose.onTests f) z
  rw [neg_one_mul]

/-- The distributional commutator of the composed differential expression
with spatial convolution. -/
theorem weakBracket_comp_time (A : JoinDifferentialOperator) (k : CompactTimeKernel Space)
    (u : Weak) :
    (A.comp (.direction (1, 0))).weakBracket k u =
      A.onWeak (k.dt.reflectSpace.transposeConvolve volume u) +
        A.weakBracket k (weakSpacetimeDt u) := by
  simpa only [weakBracket, onWeak_comp_time] using A.weakBracket_time_comp k u

/-- The mixed commutator test preserves the time support and enlarges the
spatial support by at most the kernel radius. -/
theorem tsupport_bracketOnTests_comp_time_subset (A : JoinDifferentialOperator)
    (k : CompactTimeKernel Space) (f : Tests) {r : ℝ} {T : Set ℝ} {S : Set Space}
    (hT : IsClosed T) (hS : IsCompact S)
    (hk : ∀ t, tsupport (fun x => k.toFun (t, x)) ⊆ Metric.closedBall 0 r)
    (hf : tsupport (f : ST → ℂ) ⊆ T ×ˢ S) :
    tsupport ((A.comp (.direction (1, 0))).bracketOnTests k f : ST → ℂ) ⊆
      T ×ˢ (Metric.closedBall 0 r + S) := by
  rw [bracketOnTests_eq_joinCommutatorTest]
  exact (A.comp (.direction (1, 0))).tsupport_joinCommutatorTest_subset hT hS hk hf

/-- For a locally integrable field the mixed weak commutator pairs with the
same finite-radius test as the differential expression composed with the time derivative. -/
theorem weakBracket_time_comp_field (A : JoinDifferentialOperator)
    (k : CompactTimeKernel Space) {w : ST → ℂ} (hw : LocallyIntegrable w volume) (f : Tests) :
    let u := spacetimeFieldPairing hw
    (A.onWeak (weakSpacetimeDt (k.reflectSpace.transposeConvolve volume u)) -
      k.reflectSpace.transposeConvolve volume (A.onWeak (weakSpacetimeDt u))) f =
    (A.comp (.direction (1, 0))).weakJoinCommutator (fun t x => k.toFun (t, x)) w f := by
  change (A.onWeak (weakSpacetimeDt (k.reflectSpace.transposeConvolve volume
      (spacetimeFieldPairing hw))) -
      k.reflectSpace.transposeConvolve volume (A.onWeak (weakSpacetimeDt
        (spacetimeFieldPairing hw)))) f = _
  rw [← onWeak_comp_time, ← onWeak_comp_time]
  change (A.comp (.direction (1, 0))).weakBracket k (spacetimeFieldPairing hw) f = _
  rw [weakBracket_apply, spacetimeFieldPairing_apply]
  simp only [bracketOnTests_eq_joinCommutatorTest, weakJoinCommutator]

/-- Differentiate only the coefficients of a differential expression. -/
@[expose] noncomputable def coefficientDt : JoinDifferentialOperator → JoinDifferentialOperator
  | .mul c hc => .mul (spacetimeDt c) (contDiff_spacetimeDt hc)
  | .direction _ => .mul 0 contDiff_const
  | .add A B => .add A.coefficientDt B.coefficientDt
  | .comp A B => .add (.comp A.coefficientDt B) (.comp A B.coefficientDt)

private theorem test_dt_direction (v : ST) (f : Tests) :
    D (joinTestDeriv v f) = joinTestDeriv v (D f) := by
  apply Subtype.ext
  funext z
  change fderiv ℝ (fun x => fderiv ℝ (f : ST → ℂ) x v) z (1, 0) =
    fderiv ℝ (fun x => fderiv ℝ (f : ST → ℂ) x (1, 0)) z v
  have h := (f.property.1.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  rw [fderiv_clm_apply h (differentiableAt_const v),
    fderiv_clm_apply h (differentiableAt_const ((1, 0) : ST)), fderiv_const_apply,
    fderiv_const_apply]
  change (fderiv ℝ (f : ST → ℂ) z) 0 + (fderiv ℝ (fderiv ℝ (f : ST → ℂ)) z) (1, 0) v =
    (fderiv ℝ (f : ST → ℂ) z) 0 + (fderiv ℝ (fderiv ℝ (f : ST → ℂ)) z) v (1, 0)
  rw [map_zero, zero_add, zero_add]
  exact f.property.1.contDiffAt.isSymmSndFDerivAt (by simp) (1, 0) v

private theorem test_dt_mul {c : ST → ℂ} (hc : ContDiff ℝ ∞ c) (f : Tests) :
    D (joinTestMul hc f) = joinTestMul (contDiff_spacetimeDt hc) f + joinTestMul hc (D f) := by
  apply Subtype.ext
  funext z
  change fderiv ℝ (c * (f : ST → ℂ)) z (1, 0) =
    fderiv ℝ c z (1, 0) * f.val z + c z * fderiv ℝ (f : ST → ℂ) z (1, 0)
  rw [fderiv_mul (hc.differentiable (by simp) z) (f.property.1.differentiable (by simp) z)]
  change c z * fderiv ℝ (f : ST → ℂ) z (1, 0) + f.val z * fderiv ℝ c z (1, 0) = _
  rw [mul_comm (f.val z), add_comm]

private theorem onTests_zero_mul (f : Tests) :
    (JoinDifferentialOperator.mul 0 contDiff_const).onTests f = 0 := by
  apply Subtype.ext
  funext z
  exact zero_mul (f.val z)

/-- The derivative of a differential expression applied to a test differentiates
each coefficient and the test itself. -/
theorem spacetimeTestDt_onTests (A : JoinDifferentialOperator) (f : Tests) :
    D (A.onTests f) = A.coefficientDt.onTests f + A.onTests (D f) := by
  induction A generalizing f with
  | mul c hc => exact test_dt_mul hc f
  | direction v =>
    change D (joinTestDeriv v f) =
      (JoinDifferentialOperator.mul 0 contDiff_const).onTests f + joinTestDeriv v (D f)
    rw [onTests_zero_mul, zero_add, test_dt_direction]
  | add A B hA hB =>
    simp only [coefficientDt, onTests, LinearMap.add_apply, map_add, hA, hB]
    abel
  | comp A B hA hB =>
    simp only [coefficientDt, onTests, LinearMap.add_apply, LinearMap.comp_apply,
      hA, hB, map_add]
    rw [add_assoc]

private theorem spacetimeDt_const (c : ℂ) : spacetimeDt (fun _ : ST => c) = 0 := by
  funext z
  unfold spacetimeDt
  rw [fderiv_const_apply]
  rfl

/-- Differentiating the coefficients commutes with taking the formal transpose,
as an equality of operators on compact tests. -/
theorem coefficientDt_transpose_onTests (A : JoinDifferentialOperator) (f : Tests) :
    A.transpose.coefficientDt.onTests f = A.coefficientDt.transpose.onTests f := by
  induction A generalizing f with
  | mul c hc => rfl
  | direction v =>
    simp only [transpose, coefficientDt, onTests, LinearMap.add_apply, LinearMap.comp_apply]
    apply Subtype.ext
    funext z
    change spacetimeDt (fun _ : ST => (-1 : ℂ)) z * _ + (-1 : ℂ) * (0 * _) = 0 * _
    simp only [spacetimeDt_const, Pi.zero_apply, zero_mul, mul_zero, add_zero]
  | add A B hA hB =>
    simp only [transpose, coefficientDt, onTests, LinearMap.add_apply, hA, hB]
  | comp A B hA hB =>
    simp only [transpose, coefficientDt, onTests, LinearMap.add_apply, LinearMap.comp_apply,
      hA, hB]
    rw [add_comm]

/-- Differentiating the adjoint commutator test differentiates the kernel,
the original coefficients (before transposing), and the test. -/
theorem spacetimeTestDt_bracketOnTests (A : JoinDifferentialOperator) (k : CompactTimeKernel Space)
    (f : Tests) :
    D (A.bracketOnTests k f) =
      A.bracketOnTests k.dt f + A.coefficientDt.bracketOnTests k f +
        A.bracketOnTests k (D f) := by
  simp only [bracketOnTests, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  rw [CompactTimeKernel.spacetimeTestDt_convolveTest, spacetimeTestDt_onTests,
    spacetimeTestDt_onTests, CompactTimeKernel.spacetimeTestDt_convolveTest,
    CompactTimeKernel.reflectSpace_dt, coefficientDt_transpose_onTests,
    coefficientDt_transpose_onTests, map_add, map_add]
  abel

/-- The expanded mixed commutator, tested against the original field. The
coefficient time derivatives appear in the commutator for the differentiated expression. -/
theorem weakBracket_time_comp_expanded (A : JoinDifferentialOperator)
    (k : CompactTimeKernel Space) (u : Weak) (f : Tests) :
    (A.onWeak (weakSpacetimeDt (k.reflectSpace.transposeConvolve volume u)) -
      k.reflectSpace.transposeConvolve volume (A.onWeak (weakSpacetimeDt u))) f =
    u (A.transpose.onTests (k.dt.reflectSpace.convolveTest volume f)) -
      u (A.coefficientDt.bracketOnTests k f) - u (A.bracketOnTests k (D f)) := by
  rw [weakBracket_time_comp_apply, spacetimeTestDt_bracketOnTests]
  simp only [bracketOnTests, LinearMap.sub_apply, LinearMap.comp_apply, map_add, map_sub]
  abel

/-- Exact input localization for the mixed commutator of a finite-range kernel. -/
theorem weakBracket_time_comp_field_cutoff (A : JoinDifferentialOperator)
    (k : CompactTimeKernel Space) {w : ST → ℂ} {χ : Space → ℂ}
    (hw : LocallyIntegrable w volume) (hχw : LocallyIntegrable (fun z : ST => χ z.2 * w z) volume)
    (f : Tests) {r : ℝ} {T : Set ℝ} {S : Set Space} (hr : 0 ≤ r)
    (hT : IsClosed T) (hS : IsCompact S)
    (hk : ∀ t, tsupport (fun x => k.toFun (t, x)) ⊆ Metric.closedBall 0 r)
    (hf : tsupport (f : ST → ℂ) ⊆ T ×ˢ S)
    (hχ : ∀ x ∈ S, ∀ y ∈ Metric.closedBall x (2 * r), χ y = 1) :
    (A.comp (.direction (1, 0))).weakBracket k (spacetimeFieldPairing hχw) f =
      (A.onWeak (weakSpacetimeDt (k.reflectSpace.transposeConvolve volume (spacetimeFieldPairing hw))) -
        k.reflectSpace.transposeConvolve volume (A.onWeak (weakSpacetimeDt
          (spacetimeFieldPairing hw)))) f := by
  rw [weakBracket_apply, spacetimeFieldPairing_apply, bracketOnTests_eq_joinCommutatorTest,
    weakBracket_time_comp_field]
  exact (A.comp (.direction (1, 0))).weakJoinCommutator_cutoff_eq hr hT hS hk hf hχ

/-- A multiplication term plus a finite sum of smooth coefficients times
constant spatial directional derivatives of the input. -/
@[expose] noncomputable def firstOrder {c : ST → ℂ} (hc : ContDiff ℝ ∞ c) :
    List (Space × {b : ST → ℂ // ContDiff ℝ ∞ b}) → JoinDifferentialOperator
  | [] => .mul c hc
  | (v, b) :: terms =>
    .add (.comp (.mul b.val b.property) (.direction (0, v))) (firstOrder hc terms)

private theorem neg_mul_onTests (f : Tests) :
    (JoinDifferentialOperator.mul (fun _ : ST => -1) contDiff_const).onTests f = -f := by
  apply Subtype.ext
  funext z
  exact neg_one_mul (f.val z)

/-- The first-order transpose places each spatial derivative on the product
of its coefficient and the test and gives that term a minus sign. -/
theorem firstOrder_transpose_onTests {c : ST → ℂ} (hc : ContDiff ℝ ∞ c)
    (terms : List (Space × {b : ST → ℂ // ContDiff ℝ ∞ b})) (f : Tests) :
    (firstOrder hc terms).transpose.onTests f =
      joinTestMul hc f - (terms.map fun (v, b) =>
        joinTestDeriv (0, v) (joinTestMul b.property f)).sum := by
  induction terms with
  | nil =>
    simp only [firstOrder, transpose, onTests, List.map_nil, List.sum_nil, sub_zero]
  | cons term terms ih =>
    rcases term with ⟨v, b⟩
    change (JoinDifferentialOperator.mul (fun _ : ST => -1) contDiff_const).onTests
      (joinTestDeriv (0, v) (joinTestMul b.property f)) +
      (firstOrder hc terms).transpose.onTests f = _
    rw [neg_mul_onTests, ih]
    simp only [List.map_cons, List.sum_cons]
    abel

/-- In the time-differentiated first-order expression, each multiplication
coefficient is replaced by its partial time derivative. -/
theorem firstOrder_coefficientDt_transpose_onTests {c : ST → ℂ} (hc : ContDiff ℝ ∞ c)
    (terms : List (Space × {b : ST → ℂ // ContDiff ℝ ∞ b})) (f : Tests) :
    (firstOrder hc terms).coefficientDt.transpose.onTests f =
      joinTestMul (contDiff_spacetimeDt hc) f - (terms.map fun (v, b) =>
        joinTestDeriv (0, v) (joinTestMul (contDiff_spacetimeDt b.property) f)).sum := by
  induction terms with
  | nil =>
    simp only [firstOrder, coefficientDt, transpose, onTests, List.map_nil, List.sum_nil,
      sub_zero]
  | cons term terms ih =>
    rcases term with ⟨v, b⟩
    change ((JoinDifferentialOperator.mul (fun _ : ST => -1) contDiff_const).onTests
      (joinTestDeriv (0, v) (joinTestMul (contDiff_spacetimeDt b.property) f)) +
      (JoinDifferentialOperator.mul 0 contDiff_const).onTests (joinTestMul b.property f)) +
      (firstOrder hc terms).coefficientDt.transpose.onTests f = _
    rw [neg_mul_onTests, onTests_zero_mul, add_zero, ih]
    simp only [List.map_cons, List.sum_cons]
    abel

end JoinDifferentialOperator

namespace CompactTimeKernel

/-- Embed a smooth real spatial kernel of fixed finite range into the complex
bilinear distributional calculus. -/
@[expose] noncomputable def ofRealFiniteRange {κ : ST → ℝ} (hκ : ContDiff ℝ ∞ κ) {r : ℝ}
    (hκr : ∀ t, tsupport (fun x => κ (t, x)) ⊆ Metric.closedBall 0 r) :
    CompactTimeKernel Space where
  toFun z := (κ z : ℂ)
  contDiff := Complex.ofRealCLM.contDiff.comp hκ
  compact_support _ _ := ⟨Metric.closedBall 0 r, isCompact_closedBall _ _, fun t _ y hy => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hκr t h)), Complex.ofReal_zero]⟩

/-- Evaluation of the embedded real-valued kernel. -/
@[simp] theorem ofRealFiniteRange_apply {κ : ST → ℝ} (hκ : ContDiff ℝ ∞ κ) {r : ℝ}
    (hκr : ∀ t, tsupport (fun x => κ (t, x)) ⊆ Metric.closedBall 0 r) (z : ST) :
    (ofRealFiniteRange hκ hκr).toFun z = (κ z : ℂ) :=
  rfl

end CompactTimeKernel

/-- The mixed weak commutator for multiplication plus a finite sum of first
spatial derivatives and a smooth real kernel of finite range. The test-side
operators differentiate the products with the coefficients and their time derivatives. -/
theorem weakBracket_time_comp_firstOrder_realKernel {c : ST → ℂ} (hc : ContDiff ℝ ∞ c)
    (terms : List (Space × {b : ST → ℂ // ContDiff ℝ ∞ b}))
    {κ : ST → ℝ} (hκ : ContDiff ℝ ∞ κ) {r : ℝ}
    (hκr : ∀ t, tsupport (fun x => κ (t, x)) ⊆ Metric.closedBall 0 r)
    (u : Weak) (f : Tests) :
    let A := JoinDifferentialOperator.firstOrder hc terms
    let k := CompactTimeKernel.ofRealFiniteRange hκ hκr
    let J := k.reflectSpace.convolveTest volume
    let Jdt := k.dt.reflectSpace.convolveTest volume
    let S := fun (g : Tests) => joinTestMul hc g - (terms.map fun (v, b) =>
      joinTestDeriv (0, v) (joinTestMul b.property g)).sum
    let Sdt := fun (g : Tests) => joinTestMul (contDiff_spacetimeDt hc) g -
      (terms.map fun (v, b) => joinTestDeriv (0, v)
        (joinTestMul (contDiff_spacetimeDt b.property) g)).sum
    (A.onWeak (weakSpacetimeDt (k.reflectSpace.transposeConvolve volume u)) -
      k.reflectSpace.transposeConvolve volume (A.onWeak (weakSpacetimeDt u))) f =
    u (S (Jdt f)) - u (J (Sdt f) - Sdt (J f)) - u (J (S (D f)) - S (J (D f))) := by
  dsimp only
  rw [JoinDifferentialOperator.weakBracket_time_comp_expanded]
  simp only [JoinDifferentialOperator.bracketOnTests, LinearMap.sub_apply, LinearMap.comp_apply,
    JoinDifferentialOperator.firstOrder_transpose_onTests,
    JoinDifferentialOperator.firstOrder_coefficientDt_transpose_onTests]

end NLW
