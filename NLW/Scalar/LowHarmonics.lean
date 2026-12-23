module

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.UrysohnsLemma

/-! # Slow weights and circle harmonics (Section 8.8, step 1 of the proof of Lemma 8.11)

On a compact Hausdorff slow space, weighted circle harmonics span a dense subspace of
the complex continuous tests. A bounded functional that kills the nonzero modes
therefore factors through normalized Haar averaging. The period can be any positive
real number, including twice pi.
-/

public section

noncomputable section

open ContinuousMap MeasureTheory
open scoped ComplexConjugate

namespace NLW

variable {X : Type*} [TopologicalSpace X] {T : ℝ}

/-- A continuous slow weight times a single Fourier character on the circle. -/
def circleModeTest (q : C(X, ℂ)) (n : ℤ) : C(X × AddCircle T, ℂ) :=
  q.comp ContinuousMap.fst * (AddCircle.fourier n).comp ContinuousMap.snd

/-- Evaluate a weighted circle character at a slow point and an angle. -/
@[simp] theorem circleModeTest_apply (q : C(X, ℂ)) (n : ℤ) (p : X × AddCircle T) :
    circleModeTest q n p = q p.1 * AddCircle.fourier n p.2 := by
  unfold circleModeTest
  rfl

/-- The zero mode is the pullback of the slow weight. -/
@[simp] theorem circleModeTest_zero (q : C(X, ℂ)) :
    circleModeTest (T := T) q 0 = q.comp ContinuousMap.fst := by
  ext p
  simp only [circleModeTest_apply, AddCircle.fourier_zero, mul_one,
    ContinuousMap.comp_apply, ContinuousMap.fst_apply]

private theorem circleModeTest_mul (q r : C(X, ℂ)) (m n : ℤ) :
    circleModeTest (T := T) (q * r) (m + n) =
      circleModeTest q m * circleModeTest r n := by
  ext p
  simp only [circleModeTest_apply, mul_apply, AddCircle.fourier_add]
  exact mul_mul_mul_comm _ _ _ _

private theorem circleModeTest_star (q : C(X, ℂ)) (n : ℤ) :
    circleModeTest (T := T) (star q) (-n) = star (circleModeTest q n) := by
  ext p
  simp only [circleModeTest_apply, ContinuousMap.star_apply, AddCircle.fourier_neg, star_mul',
    Complex.star_def]

private def circleModeSubalgebra (X : Type*) [TopologicalSpace X] (T : ℝ) :
    StarSubalgebra ℂ C(X × AddCircle T, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (Set.range (fun p : C(X, ℂ) × ℤ =>
    circleModeTest p.1 p.2))
  star_mem' := by
    change Algebra.adjoin ℂ _ ≤ star (Algebra.adjoin ℂ _)
    refine Algebra.adjoin_le ?_
    rintro _ ⟨⟨q, n⟩, rfl⟩
    exact Algebra.subset_adjoin ⟨(star q, -n), circleModeTest_star q n⟩

variable [Fact (0 < T)]

/-- Finite linear combinations of weighted circle characters are uniformly dense. -/
theorem span_circleModeTest_closure_eq_top [CompactSpace X] [T2Space X] :
    (Submodule.span ℂ (Set.range (fun p : C(X, ℂ) × ℤ =>
      circleModeTest (T := T) p.1 p.2))).topologicalClosure = ⊤ := by
  classical
  let A := circleModeSubalgebra X T
  have hspan : A.toSubalgebra.toSubmodule = Submodule.span ℂ
      (Set.range (fun p : C(X, ℂ) × ℤ => circleModeTest (T := T) p.1 p.2)) := by
    change (Algebra.adjoin ℂ _).toSubmodule = _
    apply Algebra.adjoin_eq_span_of_subset
    refine Set.Subset.trans ?_ Submodule.subset_span
    intro f hf
    refine Submonoid.closure_induction (fun _ h => h) ?_ ?_ hf
    · exact ⟨(1, 0), by
        change circleModeTest (1 : C(X, ℂ)) 0 = _
        rw [circleModeTest_zero, ContinuousMap.one_comp]⟩
    · rintro _ _ _ _ ⟨⟨q, m⟩, rfl⟩ ⟨⟨r, n⟩, rfl⟩
      exact ⟨(q * r, m + n), circleModeTest_mul q r m n⟩
  have hmem (q : C(X, ℂ)) (n : ℤ) : circleModeTest (T := T) q n ∈ A :=
    Algebra.subset_adjoin ⟨(q, n), rfl⟩
  have hsep : A.SeparatesPoints := by
    intro p r hpr
    by_cases h : p.1 = r.1
    · have hs : p.2 ≠ r.2 := fun he => hpr (Prod.ext h he)
      refine ⟨_, ⟨circleModeTest (1 : C(X, ℂ)) 1, hmem 1 1, rfl⟩, ?_⟩
      simp only [circleModeTest_apply, one_apply, one_mul, AddCircle.fourier_one]
      intro he
      apply hs
      exact AddCircle.injective_toCircle (Fact.out : 0 < T).ne' (Circle.coe_inj.mp he)
    · obtain ⟨g, hg₀, hg₁, _⟩ :=
        exists_continuous_zero_one_of_isClosed (X := X) (s := {p.1}) (t := {r.1})
          isClosed_singleton isClosed_singleton (Set.disjoint_singleton.mpr h)
      let q : C(X, ℂ) := (⟨Complex.ofReal, Complex.continuous_ofReal⟩ : C(ℝ, ℂ)).comp g
      refine ⟨_, ⟨circleModeTest q 0, hmem q 0, rfl⟩, ?_⟩
      have hp : g p.1 = 0 := hg₀ (Set.mem_singleton _)
      have hr : g r.1 = 1 := hg₁ (Set.mem_singleton _)
      simp [circleModeTest_zero, q, hp, hr]
  rw [← hspan]
  exact congrArg (fun S : StarSubalgebra ℂ C(X × AddCircle T, ℂ) =>
    S.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep)

/-- Finite linear combinations of products of continuous slow and circle tests are
uniformly dense on the product. -/
theorem span_circle_product_tests_closure_eq_top [CompactSpace X] [T2Space X] :
    (Submodule.span ℂ (Set.range (fun p : C(X, ℂ) × C(AddCircle T, ℂ) =>
      p.1.comp ContinuousMap.fst * p.2.comp ContinuousMap.snd))).topologicalClosure = ⊤ := by
  rw [← top_le_iff, ← span_circleModeTest_closure_eq_top (X := X) (T := T)]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro _ ⟨⟨q, n⟩, rfl⟩
  exact ⟨(q, AddCircle.fourier n), by unfold circleModeTest; rfl⟩

private def continuousIntegral {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] :
    C(Y, ℂ) →L[ℂ] ℂ :=
  (L1.integralCLM' ℂ).comp (ContinuousMap.toLp 1 μ ℂ)

private theorem continuousIntegral_apply {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (f : C(Y, ℂ)) : continuousIntegral μ f = ∫ y, f y ∂μ := by
  unfold continuousIntegral
  rw [ContinuousLinearMap.comp_apply, ← L1.integral_eq' ℂ, L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (μ := μ) (𝕜 := ℂ) f)

variable [CompactSpace X]

/-- Normalized Haar averaging in the circle variable, as a bounded complex-linear map. -/
def circleAverage : C(X × AddCircle T, ℂ) →L[ℂ] C(X, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        { toFun := fun x => continuousIntegral AddCircle.haarAddCircle (f.curry x)
          continuous_toFun := (continuousIntegral AddCircle.haarAddCircle).continuous.comp
            f.curry.continuous }
      map_add' := fun f g => by
        ext x
        change continuousIntegral _ ((f + g).curry x) =
          continuousIntegral _ (f.curry x) + continuousIntegral _ (g.curry x)
        rw [← map_add]
        rfl
      map_smul' := fun c f => by
        ext x
        change continuousIntegral _ ((c • f).curry x) =
          c • continuousIntegral _ (f.curry x)
        rw [← map_smul]
        rfl }
    1 (fun f => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x => ?_
      change ‖continuousIntegral AddCircle.haarAddCircle (f.curry x)‖ ≤ ‖f‖
      rw [continuousIntegral_apply]
      simpa only [ContinuousMap.curry_apply, probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const (μ := AddCircle.haarAddCircle)
          (Filter.Eventually.of_forall (fun t => norm_coe_le_norm f (x, t))))

/-- The average at a slow point is its fiber integral against probability Haar measure. -/
@[simp] theorem circleAverage_apply (f : C(X × AddCircle T, ℂ)) (x : X) :
    circleAverage f x = ∫ t, f (x, t) ∂AddCircle.haarAddCircle := by
  unfold circleAverage
  rw [LinearMap.mkContinuous_apply]
  change continuousIntegral AddCircle.haarAddCircle (f.curry x) = _
  simpa only [ContinuousMap.curry_apply] using
    continuousIntegral_apply AddCircle.haarAddCircle (f.curry x)

/-- The circle average of a nonconstant Fourier character is zero. -/
theorem integral_fourier_eq_zero (n : ℤ) (hn : n ≠ 0) :
    ∫ t, AddCircle.fourier (T := T) n t ∂AddCircle.haarAddCircle = 0 := by
  have h := congrFun (AddCircle.fourierCoeff_fourier (T := T) n) 0
  simpa only [AddCircle.fourierCoeff, neg_zero, AddCircle.fourier_zero, one_smul,
    Pi.single_eq_of_ne hn.symm] using h

/-- Averaging a weighted character retains the slow weight precisely at frequency zero. -/
theorem circleAverage_circleModeTest (q : C(X, ℂ)) (n : ℤ) :
    circleAverage (circleModeTest (T := T) q n) = if n = 0 then q else 0 := by
  ext x
  by_cases hn : n = 0
  · subst n
    simp [circleAverage_apply, circleModeTest_zero]
  · simp only [circleAverage_apply, circleModeTest_apply, ite_eq_right hn, zero_apply]
    rw [integral_const_mul, integral_fourier_eq_zero n hn, mul_zero]

variable [T2Space X]

/-- Two bounded complex functionals are equal if they agree on every weighted mode. -/
theorem circle_functional_ext
    (F G : C(X × AddCircle T, ℂ) →L[ℂ] ℂ)
    (h : ∀ (q : C(X, ℂ)) (n : ℤ), F (circleModeTest q n) = G (circleModeTest q n)) :
    F = G := by
  let D := F - G
  have hker : Submodule.span ℂ (Set.range (fun p : C(X, ℂ) × ℤ =>
      circleModeTest (T := T) p.1 p.2)) ≤ LinearMap.ker D.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨q, n⟩, rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h q n))
  have htop := Submodule.topologicalClosure_minimal _ hker D.isClosed_ker
  rw [span_circleModeTest_closure_eq_top] at htop
  ext f
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (htop (Submodule.mem_top : f ∈ _)))

/-- A bounded functional that kills all nonzero modes factors through the circle average.
The slow functional is its restriction to the tests pulled back from the slow space. -/
theorem circle_functional_eq_comp_average
    (F : C(X × AddCircle T, ℂ) →L[ℂ] ℂ)
    (h : ∀ (q : C(X, ℂ)) (n : ℤ), n ≠ 0 → F (circleModeTest q n) = 0) :
    F = (F.comp (ContinuousMap.compCLM ℂ ℂ ContinuousMap.fst)).comp circleAverage := by
  apply circle_functional_ext
  intro q n
  rw [ContinuousLinearMap.comp_apply, circleAverage_circleModeTest]
  by_cases hn : n = 0
  · subst n
    simp [circleModeTest_zero]
  · rw [ite_eq_right hn, map_zero, h q n hn]

/-- A bounded complex cross functional vanishes if its weighted modes all vanish,
including the zero mode. -/
theorem circle_functional_eq_zero
    (F : C(X × AddCircle T, ℂ) →L[ℂ] ℂ)
    (h : ∀ (q : C(X, ℂ)) (n : ℤ), F (circleModeTest q n) = 0) :
    F = 0 :=
  circle_functional_ext F 0 h

section Measure

variable [MeasurableSpace X] [BorelSpace X]

/-- For a finite measure whose weighted nonzero modes vanish, testing is equivalent
to integrating the circle average against the slow marginal. -/
theorem integral_eq_integral_circleAverage
    (μ : Measure (X × AddCircle T)) [IsFiniteMeasure μ]
    (h : ∀ (q : C(X, ℂ)) (n : ℤ), n ≠ 0 →
      (∫ p, circleModeTest q n p ∂μ) = 0)
    (f : C(X × AddCircle T, ℂ)) :
    (∫ p, f p ∂μ) = ∫ x, circleAverage f x ∂μ.map Prod.fst := by
  have hF : ∀ (q : C(X, ℂ)) (n : ℤ), n ≠ 0 →
      continuousIntegral μ (circleModeTest q n) = 0 := by
    intro q n hn
    rw [continuousIntegral_apply, h q n hn]
  have he := congrArg (fun F : C(X × AddCircle T, ℂ) →L[ℂ] ℂ => F f)
    (circle_functional_eq_comp_average (continuousIntegral μ) hF)
  change continuousIntegral μ f =
    continuousIntegral μ ((circleAverage f).comp ContinuousMap.fst) at he
  rw [continuousIntegral_apply, continuousIntegral_apply] at he
  rw [integral_map measurable_fst.aemeasurable (circleAverage f).continuous.aestronglyMeasurable]
  exact he

/-- A finite Borel measure on a compact metrizable slow space times the circle
with no nonzero weighted modes is its slow marginal times normalized Haar measure. -/
theorem measure_eq_marginal_prod_haar_of_circle_modes [TopologicalSpace.PseudoMetrizableSpace X]
    (μ : Measure (X × AddCircle T)) [IsFiniteMeasure μ]
    (h : ∀ (q : C(X, ℂ)) (n : ℤ), n ≠ 0 →
      (∫ p, circleModeTest q n p ∂μ) = 0) :
    μ = (μ.map Prod.fst).prod AddCircle.haarAddCircle := by
  let _ := μ.isFiniteMeasure_map Prod.fst
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let g : C(X × AddCircle T, ℂ) :=
    (⟨Complex.ofReal, Complex.continuous_ofReal⟩ : C(ℝ, ℂ)).comp f.toContinuousMap
  have hg : (∫ p, g p ∂μ) = ∫ p, g p ∂(μ.map Prod.fst).prod AddCircle.haarAddCircle := by
    rw [integral_eq_integral_circleAverage μ h g, integral_prod g
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g))]
    simp only [circleAverage_apply]
  have hg' : (∫ p, (f p : ℂ) ∂μ) =
      ∫ p, (f p : ℂ) ∂(μ.map Prod.fst).prod AddCircle.haarAddCircle := by
    simpa only [g, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      CompactlySupportedContinuousMap.coe_toContinuousMap] using hg
  rw [integral_complex_ofReal, integral_complex_ofReal] at hg'
  exact Complex.ofReal_injective hg'

omit [Fact (0 < T)] [CompactSpace X] [T2Space X] [BorelSpace X] in
/-- If every weighted Fourier mode of a finite measure integrates to zero,
then the measure is zero. -/
theorem measure_eq_zero_of_circle_modes
    (μ : Measure (X × AddCircle T)) [IsFiniteMeasure μ]
    (h : ∀ (q : C(X, ℂ)) (n : ℤ), (∫ p, circleModeTest q n p ∂μ) = 0) :
    μ = 0 := by
  have hm := h 1 0
  rw [circleModeTest_zero, ContinuousMap.one_comp] at hm
  simp only [one_apply, integral_const, Complex.real_smul, mul_one] at hm
  apply Measure.measure_univ_eq_zero.mp
  exact (measureReal_eq_zero_iff (measure_ne_top μ Set.univ)).mp
    (Complex.ofReal_injective (hm.trans Complex.ofReal_zero.symm))

end Measure

end NLW
