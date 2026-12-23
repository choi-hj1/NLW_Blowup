module

public import NLW.Scalar.ClassTwoExclusion
public import NLW.Scalar.BandRestriction
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Stationarity on the first magnitude band

The two copies use the same cutoff in the smooth resolved magnitude coordinate.
Its transition lies in the upper null gap. A second cutoff, equal to one near the
compact concentration set of the restricted measures, allows arbitrary ambient
smooth tests. Multiplication preserves the support condition of separated tests.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] in
/-- The first-band restriction preserves the entire zero-magnitude slice. -/
theorem restrict_firstBand_restrict_zero {μ : Measure E} {k : E → ℝ} {n₀ : ℝ}
    (hn₀ : 0 ≤ n₀) :
    (μ.restrict {x | k x ≤ n₀}).restrict {x | k x = 0} = μ.restrict {x | k x = 0} :=
  Measure.restrict_restrict_of_subset fun x (hx : k x = 0) ↦ show k x ≤ n₀ from hx ▸ hn₀

omit [MeasurableSpace E] [BorelSpace E] in
private theorem stationaryIntegrand_mul_eq_of_eventually_one
    {Z : E → E} {q χ f : E → ℝ} {x : E}
    (hχ : χ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ)) (hf : DifferentiableAt ℝ f x) :
    stationaryIntegrand Z q (χ * f) x = stationaryIntegrand Z q f x := by
  have hd : fderiv ℝ χ x = 0 := hχ.fderiv_eq.trans (fderiv_const_apply 1)
  have hv : χ x = 1 := hχ.eq_of_nhds
  have hχd : DifferentiableAt ℝ χ x :=
    (differentiableAt_const (c := (1 : ℝ))).congr_of_eventuallyEq hχ
  simp only [stationaryIntegrand, fderiv_mul hχd hf, hd, hv, smul_zero, one_smul,
    add_zero, Pi.mul_apply, one_mul]

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem exists_abs_le_on_tsupport_of_hasCompactSupport {k g : E → ℝ}
    (hk : Continuous k) (hg : HasCompactSupport g) :
    ∃ R : ℝ, ∀ x ∈ tsupport g, |k x| ≤ R := by
  obtain ⟨R, hR⟩ := bddAbove_def.mp (hg.image hk.abs).bddAbove
  exact ⟨R, fun x hx ↦ hR _ (mem_image_of_mem _ hx)⟩

/-- A single upper null gap transfers global and separated stationarity to both
lower restrictions. The input tests can be compactly supported and bounded in
magnitude. Only the restricted measures need to concentrate on the compact set.
The separated region is given by the closed-support condition in `U`. -/
theorem stationaryIntegrand_restrict_le_of_compact_concentration [FiniteDimensional ℝ E]
    {μ : Bool → Measure E} {Z : Bool → E → E} {q : Bool → E → ℝ}
    {k : E → ℝ} {n₀ w₀ : ℝ} {K U : Set E}
    (hk : ContDiff ℝ ∞ k) (hw₀ : 0 < w₀)
    (hgap : ∀ s, μ s {x | |k x - n₀| < w₀} = 0)
    (hK : IsCompact K)
    (hμK : ∀ s, ∀ᵐ x ∂(μ s).restrict {y | k y ≤ n₀}, x ∈ K)
    (hglobal : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∃ R : ℝ, ∀ x ∈ tsupport g, |k x| ≤ R) →
      (∫ x, stationaryIntegrand (Z true) (q true) g x ∂μ true) +
      (∫ x, stationaryIntegrand (Z false) (q false) g x ∂μ false) = 0)
    (hsep : ∀ (s : Bool) (g : E → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ U → (∫ x, stationaryIntegrand (Z s) (q s) g x ∂μ s) = 0) :
    (∀ f : E → ℝ, ContDiff ℝ ∞ f →
      (∫ x in {y | k y ≤ n₀}, stationaryIntegrand (Z true) (q true) f x ∂μ true) +
      (∫ x in {y | k y ≤ n₀}, stationaryIntegrand (Z false) (q false) f x ∂μ false) = 0) ∧
    (∀ (s : Bool) (f : E → ℝ), ContDiff ℝ ∞ f → tsupport f ⊆ U →
      (∫ x in {y | k y ≤ n₀}, stationaryIntegrand (Z s) (q s) f x ∂μ s) = 0) := by
  obtain ⟨r, hr, hKr⟩ := hK.isBounded.subset_ball_lt 0 (0 : E)
  let χ : ContDiffBump (0 : E) := ⟨r, r + 1, hr, lt_add_of_pos_right _ zero_lt_one⟩
  have hχ (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (s : Bool) :
      (∫ x in {y | k y ≤ n₀}, stationaryIntegrand (Z s) (q s) ((χ : E → ℝ) * f) x ∂μ s) =
      ∫ x in {y | k y ≤ n₀}, stationaryIntegrand (Z s) (q s) f x ∂μ s := by
    apply integral_congr_ae
    filter_upwards [hμK s] with x hx
    exact stationaryIntegrand_mul_eq_of_eventually_one
      (χ.eventuallyEq_one_of_mem_ball (hKr hx)) (hf.differentiable (by simp) x)
  constructor
  · intro f hf
    rw [← hχ f hf true, ← hχ f hf false]
    exact integral_stationaryIntegrand_restrict_le_add_eq_zero hk hw₀ hgap
      (fun g hg hgc ↦ hglobal g hg hgc
        (exists_abs_le_on_tsupport_of_hasCompactSupport hk.continuous hgc))
      (χ.contDiff.mul hf) χ.hasCompactSupport.mul_right
  · intro s f hf hfU
    rw [← hχ f hf s,
      ← integral_stationaryIntegrand_mul_lowerBandCutoff hk.continuous hw₀ (hgap s)]
    exact hsep s _ (((contDiff_lowerBandCutoff n₀ w₀).comp hk).mul (χ.contDiff.mul hf))
      (χ.hasCompactSupport.mul_right.mul_left)
      (tsupport_mul_subset_right.trans (tsupport_mul_subset_right.trans hfU))

/-- The restricted joined class (ii) pair satisfies the global and separated
stationarity hypotheses of `measures_eq_zero_of_classTwo_sign_stationarity`,
with its original affine field and controls. The test region for the separated
identity still contains the zero-magnitude slice. -/
theorem classTwo_stationarity_restrict_firstBand [FiniteDimensional ℝ E]
    {μ : Bool → Measure E} {A : E → ℝ →ᵃ[ℝ] (E × ℝ)} {u : Bool → E → ℝ}
    {k : E → ℝ} {n₀ w₀ : ℝ} {K : Set E}
    (hk : ContDiff ℝ ∞ k) (hw₀ : 0 < w₀)
    (hgap : ∀ s, μ s {x | |k x - n₀| < w₀} = 0)
    (hK : IsCompact K)
    (hμK : ∀ s, ∀ᵐ x ∂(μ s).restrict {y | k y ≤ n₀}, x ∈ K)
    (hglobal : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∃ R : ℝ, ∀ x ∈ tsupport f, |k x| ≤ R) →
      (∫ x, fderiv ℝ f x (A x (u true x)).1 + (A x (u true x)).2 * f x ∂μ true) +
      (∫ x, fderiv ℝ f x (A x (u false x)).1 + (A x (u false x)).2 * f x ∂μ false) = 0)
    (hsep : ∀ (s : Bool) (f : E → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ {x | k x < classTwoThreshold} →
      (∫ x, fderiv ℝ f x (A x (u s x)).1 + (A x (u s x)).2 * f x ∂μ s) = 0) :
    (∀ f : E → ℝ, ContDiff ℝ ∞ f →
      (∫ x in {y | k y ≤ n₀},
        fderiv ℝ f x (A x (u true x)).1 + (A x (u true x)).2 * f x ∂μ true) +
      (∫ x in {y | k y ≤ n₀},
        fderiv ℝ f x (A x (u false x)).1 + (A x (u false x)).2 * f x ∂μ false) = 0) ∧
    (∀ (s : Bool) (f : E → ℝ), ContDiff ℝ ∞ f → tsupport f ⊆ {x | k x < classTwoThreshold} →
      (∫ x in {y | k y ≤ n₀},
        fderiv ℝ f x (A x (u s x)).1 + (A x (u s x)).2 * f x ∂μ s) = 0) := by
  exact stationaryIntegrand_restrict_le_of_compact_concentration
    (Z := fun s x ↦ (A x (u s x)).1) (q := fun s x ↦ (A x (u s x)).2)
    hk hw₀ hgap hK hμK hglobal hsep

end NLW
