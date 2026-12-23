module

public import NLW.Scalar.LowHarmonics
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

import all NLW.Scalar.LowHarmonics
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.TietzeExtension

/-! # Harmonic orthogonality on an open set of slow states

Step 1 of the proof of Lemma 8.11. The pairings with symbols of order `-1` show that weighted
harmonics `Q e^{inθ}` have vanishing pairings, for smooth slow tests `Q` supported in the region `0
≤ k < k_-`. Here the tests stay in an open set `U`. The conclusion is needed for all periodic
coefficients which are continuous in the slow variables and the fast angle: it follows by Fourier
approximation in the fast variable.

* `integral_mul_eq_integral_circle_average_of_modes`: a diagonal pairing sees only the average of
  a coefficient over the fast angle.
* `sum_integral_mul_eq_zero_of_modes`: a cross pairing, given as a complex combination of finite
  measures by polarization, vanishes with each continuous periodic coefficient.
-/

public section

noncomputable section

open Function MeasureTheory Set
open scoped ContDiff

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {T : ℝ} [Fact (0 < T)]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Smooth complex functions are dense in the continuous ones, locally uniformly. -/
private theorem dense_lowCopy_smooth : Dense {f : C(E, ℂ) | ContDiff ℝ ∞ f} := by
  intro f
  have h (m : ℕ) := f.continuous.exists_contDiff_approx ⊤
    (continuous_const (y := 1 / ((m : ℝ) + 1))) fun _ ↦ Nat.one_div_pos_of_nat
  choose g hg hgf _ using h
  refine mem_closure_of_tendsto (f := fun m ↦ (⟨g m, (hg m).continuous⟩ : C(E, ℂ)))
    (b := Filter.atTop) ?_ (.of_forall fun m ↦ hg m)
  refine ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mpr
    (TendstoUniformly.tendstoLocallyUniformly (Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_))
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε]
    with m hm x
  rw [dist_comm]
  exact (hgf m x).trans hm

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A complex continuous function on a closed set extends continuously. -/
private theorem exists_lowCopy_extension {X : Set E} (hX : IsClosed X) (q : C(X, ℂ)) :
    ∃ q' : C(E, ℂ), ∀ x : X, q' x = q x := by
  obtain ⟨f, hf⟩ := ContinuousMap.exists_restrict_eq hX
    (⟨fun x ↦ (q x).re, by fun_prop⟩ : C(X, ℝ))
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hX
    (⟨fun x ↦ (q x).im, by fun_prop⟩ : C(X, ℝ))
  refine ⟨⟨fun x ↦ (f x : ℂ) + g x * Complex.I, by fun_prop⟩, fun x ↦ ?_⟩
  have h₁ : f x = (q x).re := DFunLike.congr_fun hf x
  have h₂ : g x = (q x).im := DFunLike.congr_fun hg x
  change (f x : ℂ) + g x * Complex.I = _
  rw [h₁, h₂, Complex.re_add_im]

/-- The pairing with a fixed compactly supported slow test is a bounded functional of the periodic
coefficient on the compact support, and it kills a harmonic if the smooth slow tests do. -/
private theorem exists_lowCopy_functional {ι : Type*} [Fintype ι] (a : ι → ℂ)
    (ν : ι → Measure (E × AddCircle T)) [∀ i, IsFiniteMeasure (ν i)] {U : Set E} {Q : E → ℝ}
    (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q) (hQU : tsupport Q ⊆ U) :
    ∃ F : C(tsupport Q × AddCircle T, ℂ) →L[ℂ] ℂ,
      (∀ G : C(E × AddCircle T, ℂ), F (G.comp ⟨Prod.map Subtype.val id, by fun_prop⟩) =
        ∑ i, a i * ∫ x, (Q x.1 : ℂ) * G x ∂ν i) ∧
      ∀ n : ℤ, (∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
          ∑ i, a i * ∫ x, (f x.1 : ℂ) * AddCircle.fourier n x.2 ∂ν i = 0) →
        ∀ q : C(tsupport Q, ℂ), F (circleModeTest q n) = 0 := by
  let X := tsupport Q
  have hX : IsClosed X := isClosed_tsupport Q
  let instVanishCloseLowCopyCompact : CompactSpace X := isCompact_iff_compactSpace.mp hQc
  let e : X × AddCircle T → E × AddCircle T := Prod.map Subtype.val id
  have he : MeasurableEmbedding e :=
    (MeasurableEmbedding.subtypeVal hX.measurableSet).prodMap MeasurableEmbedding.id
  have hrange : range e = X ×ˢ univ := by
    rw [range_prodMap, Subtype.range_coe, range_id]
  let ν' (i : ι) : Measure (X × AddCircle T) := (ν i).comap e
  have hfin (i : ι) : IsFiniteMeasure (ν' i) :=
    ⟨by rw [he.comap_apply]; exact measure_lt_top _ _⟩
  let R : C(X × AddCircle T, ℂ) :=
    ⟨fun x ↦ (Q x.1 : ℂ), by have := hQ.continuous; fun_prop⟩
  let F : C(X × AddCircle T, ℂ) →L[ℂ] ℂ :=
    ∑ i, a i • (continuousIntegral (ν' i)).comp (ContinuousLinearMap.mul ℂ _ R)
  have hF (g : C(X × AddCircle T, ℂ)) :
      F g = ∑ i, a i * ∫ x, (Q x.1 : ℂ) * g x ∂ν' i := by
    simp only [F, sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', continuousIntegral_apply,
      smul_eq_mul]
    rfl
  have hG (G : C(E × AddCircle T, ℂ)) : F (G.comp ⟨e, by fun_prop⟩) =
      ∑ i, a i * ∫ x, (Q x.1 : ℂ) * G x ∂ν i := by
    rw [hF]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (a i * ·) ?_
    have h := he.integral_map (μ := ν' i) (fun x ↦ (Q x.1 : ℂ) * G x)
    rw [he.map_comap, hrange] at h
    refine h.symm.trans (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_)
    have hx' : x.1 ∉ tsupport Q := fun h' ↦ hx ⟨h', mem_univ _⟩
    rw [image_eq_zero_of_notMem_tsupport hx', Complex.ofReal_zero, zero_mul]
  refine ⟨F, hG, fun n hn q ↦ ?_⟩
  obtain ⟨q', hq'⟩ := exists_lowCopy_extension hX q
  let Φ (r : C(E, ℂ)) : ℂ := F ((circleModeTest r n).comp ⟨e, by fun_prop⟩)
  have hΦ : Continuous Φ := by
    refine F.continuous.comp ((ContinuousMap.continuous_precomp _).comp ?_)
    unfold circleModeTest
    exact (ContinuousMap.continuous_precomp _).mul continuous_const
  have hzero : Φ q' = 0 := by
    refine dense_lowCopy_smooth.induction (P := fun r ↦ Φ r = 0)
      (fun r hr ↦ ?_) (isClosed_eq hΦ continuous_const) q'
    have hre : ContDiff ℝ ∞ fun x ↦ Q x * (r x).re := hQ.mul (Complex.reCLM.contDiff.comp hr)
    have him : ContDiff ℝ ∞ fun x ↦ Q x * (r x).im := hQ.mul (Complex.imCLM.contDiff.comp hr)
    have h₁ := hn _ hre hQc.mul_right ((tsupport_mul_subset_left).trans hQU)
    have h₂ := hn _ him hQc.mul_right ((tsupport_mul_subset_left).trans hQU)
    have hint {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (i : ι) :
        Integrable (fun x : E × AddCircle T ↦ (f x.1 : ℂ) * AddCircle.fourier n x.2) (ν i) := by
      obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf.continuous
      have hc := hf.continuous
      refine Integrable.of_bound (C := M) (Continuous.aestronglyMeasurable (by fun_prop))
        (.of_forall fun x ↦ ?_)
      rw [norm_mul, Complex.norm_real, AddCircle.fourier_apply, Circle.norm_coe, mul_one]
      exact hM _
    change F ((circleModeTest r n).comp ⟨e, by fun_prop⟩) = 0
    rw [hG]
    calc
      _ = ∑ i, (a i * ∫ x, ((Q x.1 * (r x.1).re : ℝ) : ℂ) * AddCircle.fourier n x.2 ∂ν i +
          Complex.I *
            (a i * ∫ x, ((Q x.1 * (r x.1).im : ℝ) : ℂ) * AddCircle.fourier n x.2 ∂ν i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_left_comm Complex.I, ← mul_add, ← integral_const_mul Complex.I,
          ← integral_add (hint hre hQc.mul_right i) ((hint him hQc.mul_right i).const_mul _)]
        refine congrArg (a i * ·) (integral_congr_ae (.of_forall fun x ↦ ?_))
        have h := Complex.re_add_im (r x.1)
        simp only [circleModeTest_apply]
        push_cast
        rw [← h]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
          Complex.mul_im, zero_add]
        ring
      _ = 0 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, h₁, h₂, mul_zero, add_zero]
  have hmode : circleModeTest q n = (circleModeTest (T := T) q' n).comp ⟨e, by fun_prop⟩ := by
    ext x
    simp only [circleModeTest_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, e,
      Prod.map_fst, Prod.map_snd, id_eq]
    rw [hq']
  rw [hmode]
  exact hzero

/-- Step 1 of the proof of Lemma 8.11, independence of the fast angle: if the nonzero harmonics with
smooth slow tests supported in `U` have vanishing pairings, then for such a test and every
continuous periodic coefficient only the average over the angle contributes. -/
theorem integral_mul_eq_integral_circle_average_of_modes
    (ν : Measure (E × AddCircle T)) [IsFiniteMeasure ν] {U : Set E}
    (hmodes : ∀ (n : ℤ), n ≠ 0 → ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ U → ∫ x, (f x.1 : ℂ) * AddCircle.fourier n x.2 ∂ν = 0)
    {Q : E → ℝ} (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q) (hQU : tsupport Q ⊆ U)
    (G : C(E × AddCircle T, ℂ)) (g : C(E, ℂ))
    (hg : ∀ x ∈ tsupport Q, ∫ t, G (x, t) ∂AddCircle.haarAddCircle = g x) :
    ∫ x, (Q x.1 : ℂ) * G x ∂ν = ∫ x, (Q x.1 : ℂ) * g x.1 ∂ν := by
  let instVanishCloseLowCopyCompact : CompactSpace (tsupport Q) :=
    isCompact_iff_compactSpace.mp hQc
  obtain ⟨F, hF, hFn⟩ := exists_lowCopy_functional (fun _ : Unit ↦ 1) (fun _ ↦ ν) hQ hQc hQU
  have he := circle_functional_eq_comp_average F fun q n hn ↦
    hFn n (fun f hf hfc hfU ↦ by simpa using hmodes n hn f hf hfc hfU) q
  have h₁ := hF G
  have h₂ := hF (g.comp ContinuousMap.fst)
  simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul, one_mul]
    at h₁ h₂
  rw [← h₁]
  refine Eq.trans ?_ h₂
  rw [he, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  refine congrArg F ?_
  ext x
  change circleAverage (T := T) (G.comp ⟨Prod.map Subtype.val id, by fun_prop⟩) x.1 =
    circleAverage (T := T) ((g.comp ContinuousMap.fst).comp ⟨Prod.map Subtype.val id, by fun_prop⟩)
      x.1
  rw [circleAverage_apply, circleAverage_apply]
  refine (hg x.1 x.1.2).trans ?_
  change g x.1 = ∫ _, g x.1 ∂AddCircle.haarAddCircle
  rw [integral_const, probReal_univ, one_smul]

/-- Step 1 of the proof of Lemma 8.11, the entries off the diagonal: a complex combination of finite
measures which kills all harmonics with smooth slow tests supported in `U`, including the zero
harmonic, kills the product of such a test with every continuous periodic coefficient. -/
theorem sum_integral_mul_eq_zero_of_modes {ι : Type*} [Fintype ι] (a : ι → ℂ)
    (ν : ι → Measure (E × AddCircle T)) [∀ i, IsFiniteMeasure (ν i)] {U : Set E}
    (hmodes : ∀ (n : ℤ) (f : E → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ U → ∑ i, a i * ∫ x, (f x.1 : ℂ) * AddCircle.fourier n x.2 ∂ν i = 0)
    {Q : E → ℝ} (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q) (hQU : tsupport Q ⊆ U)
    (G : C(E × AddCircle T, ℂ)) :
    ∑ i, a i * ∫ x, (Q x.1 : ℂ) * G x ∂ν i = 0 := by
  let instVanishCloseLowCopyCompact : CompactSpace (tsupport Q) :=
    isCompact_iff_compactSpace.mp hQc
  obtain ⟨F, hF, hFn⟩ := exists_lowCopy_functional a ν hQ hQc hQU
  rw [← hF, circle_functional_eq_zero F fun q n ↦ hFn n (hmodes n) q, zero_apply]

end NLW
