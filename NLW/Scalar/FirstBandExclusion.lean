module

public import NLW.Scalar.FirstBandRestriction
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Exclusion on the first magnitude band

Finite mass and bounded controls make the original compactly supported pairings
and the compactly concentrated restricted pairings integrable. The first-band
cutoff transfers both stationarity identities to the class (ii) exclusion theorem.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section Integrability

variable {μ : Measure E} [IsFiniteMeasure μ] {K : Set E}
  {A : E → ℝ →ᵃ[ℝ] (E × ℝ)} {u f : E → ℝ} {a b : ℝ}

private theorem integrable_controlled_pairing
    (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K ∨ x ∉ tsupport f)
    (hu : AEMeasurable u μ) (hub : ∀ᵐ x ∂μ, u x ∈ Icc a b)
    (hA : Continuous (fun p : E × ℝ ↦ A p.1 p.2)) (hf : ContDiff ℝ 1 f) :
    Integrable (fun x ↦ fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x) μ := by
  let F (p : E × ℝ) := fderiv ℝ f p.1 (A p.1 p.2).1 + (A p.1 p.2).2 * f p.1
  have hF : Continuous F :=
    (((hf.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply hA.fst).add
      (hA.snd.mul (hf.continuous.comp continuous_fst))
  obtain ⟨R, hR⟩ := (hK.prod (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn
    hF.continuousOn
  change Integrable (fun x ↦ F (x, u x)) μ
  refine Integrable.of_bound
    (hF.measurable.comp_aemeasurable (measurable_id.aemeasurable.prodMk hu)).aestronglyMeasurable
    (max R 0) ?_
  filter_upwards [hμ, hub] with x hx hv
  rcases hx with hx | hx
  · exact (hR (x, u x) ⟨hx, hv⟩).trans (le_max_left _ _)
  · have hzero : F (x, u x) = 0 := by
      simp only [F, fderiv_of_notMem_tsupport ℝ hx, image_eq_zero_of_notMem_tsupport hx,
        mul_zero, add_zero]
      rfl
    rw [hzero, norm_zero]
    exact le_max_right _ _

/-- A finite measure concentrated on a compact set has integrable controlled
pairings for every ambient `C¹` test when the control is essentially bounded. -/
theorem integrable_controlled_pairing_of_compact_concentration
    (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    (hu : AEMeasurable u μ) (hub : ∀ᵐ x ∂μ, u x ∈ Icc a b)
    (hA : Continuous (fun p : E × ℝ ↦ A p.1 p.2)) (hf : ContDiff ℝ 1 f) :
    Integrable (fun x ↦ fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x) μ :=
  integrable_controlled_pairing hK (hμ.mono fun _ hx ↦ Or.inl hx) hu hub hA hf

/-- Compact support of a `C¹` test suffices for integrability of its controlled
pairing against a finite measure with an essentially bounded control. -/
theorem integrable_controlled_pairing_of_hasCompactSupport
    (hu : AEMeasurable u μ) (hub : ∀ᵐ x ∂μ, u x ∈ Icc a b)
    (hA : Continuous (fun p : E × ℝ ↦ A p.1 p.2))
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    Integrable (fun x ↦ fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x) μ :=
  integrable_controlled_pairing hfc (ae_of_all _ fun _ ↦ em _) hu hub hA hf

end Integrability

section FirstBand

variable [FiniteDimensional ℝ E] {μ : Bool → Measure E} [∀ s, IsFiniteMeasure (μ s)]
  {A : E → ℝ →ᵃ[ℝ] (E × ℝ)} {u : Bool → E → ℝ}
  {k : E → ℝ} {n₀ w₀ C : ℝ} {K : Set E}

variable (hk : ContDiff ℝ ∞ k) (hw₀ : 0 < w₀)
  (hgap : ∀ s, μ s {x | |k x - n₀| < w₀} = 0)
  (hK : IsCompact K)
  (hμK : ∀ s, ∀ᵐ x ∂(μ s).restrict {y | k y ≤ n₀}, x ∈ K)
  (hu : ∀ s, AEMeasurable (u s) (μ s))
  (hub : ∀ s, ∀ᵐ x ∂μ s, u s x ∈ Icc (-C) C)
  (hA : Continuous (fun p : E × ℝ ↦ A p.1 p.2))
  (hglobal : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    (∃ R : ℝ, ∀ x ∈ tsupport f, |k x| ≤ R) →
    (∫ x, fderiv ℝ f x (A x (u true x)).1 + (A x (u true x)).2 * f x ∂μ true) +
    (∫ x, fderiv ℝ f x (A x (u false x)).1 + (A x (u false x)).2 * f x ∂μ false) = 0)
  (hsep : ∀ (s : Bool) (f : E → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
    tsupport f ⊆ {x | k x < classTwoThreshold} →
    (∫ x, fderiv ℝ f x (A x (u s x)).1 + (A x (u s x)).2 * f x ∂μ s) = 0)

include hk hw₀ hgap hK hμK hu hub hA hglobal hsep

/-- The first-band stationarity identities hold with integrable pairings for
every smooth restricted test. Original pairings are integrable for all
compactly supported smooth tests, including the products with both cutoffs
used in the transfer. -/
theorem classTwo_integrable_stationarity_restrict_firstBand :
    (∀ (s : Bool) (f : E → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      Integrable (fun x ↦ fderiv ℝ f x (A x (u s x)).1 + (A x (u s x)).2 * f x) (μ s)) ∧
    (∀ (s : Bool) (f : E → ℝ), ContDiff ℝ ∞ f →
      Integrable (fun x ↦ fderiv ℝ f x (A x (u s x)).1 + (A x (u s x)).2 * f x)
        ((μ s).restrict {y | k y ≤ n₀})) ∧
    (∀ f : E → ℝ, ContDiff ℝ ∞ f →
      (∫ x in {y | k y ≤ n₀},
        fderiv ℝ f x (A x (u true x)).1 + (A x (u true x)).2 * f x ∂μ true) +
      (∫ x in {y | k y ≤ n₀},
        fderiv ℝ f x (A x (u false x)).1 + (A x (u false x)).2 * f x ∂μ false) = 0) ∧
    (∀ (s : Bool) (f : E → ℝ), ContDiff ℝ ∞ f → tsupport f ⊆ {x | k x < classTwoThreshold} →
      (∫ x in {y | k y ≤ n₀}, fderiv ℝ f x (A x (u s x)).1 + (A x (u s x)).2 * f x ∂μ s) = 0) :=
  ⟨fun s _ hf hfc ↦
    integrable_controlled_pairing_of_hasCompactSupport (hu s) (hub s) hA (hf.of_le (by simp)) hfc,
    fun s _ hf ↦ integrable_controlled_pairing_of_compact_concentration hK (hμK s)
      (hu s).restrict (ae_restrict_of_ae (hub s)) hA (hf.of_le (by simp)),
    classTwo_stationarity_restrict_firstBand hk hw₀ hgap hK hμK hglobal hsep⟩

/-- Class (ii) action growth excludes both first-band restrictions of the finite
original copies. The original weak identities are tested on compact support,
and a common cutoff in the upper null gap gives the required restricted identities. -/
theorem measures_restrict_firstBand_eq_zero_of_classTwo_sign_stationarity
    {M w b Ω c δ : ℝ} {phase velocity : E → ℝ × ℝ} {e : E → ℝ}
    (hmag : ∀ x ∈ K, k x ∈ Icc 0 M) (hw : 0 < w)
    (hdev : ∀ s, ∀ᵐ x ∂μ s, k x < classTwoThreshold →
      |u s x - (if s then w else -w)| ≤ b)
    (hzero : ∀ s, ∀ᵐ x ∂μ s, k x = 0 → u s x = if s then w else -w)
    (hsmall : ∀ ε > 0, ∃ η > 0, ∀ s, ∀ᵐ x ∂μ s,
      k x ∈ Ioo 0 (min η classTwoThreshold) → |u s x - (if s then w else -w)| ≤ ε)
    (he : Continuous e)
    (hq : ∀ x ∈ K, ∀ v ∈ Icc (-C) C, (A x v).2 = (2 * c + e x) * v)
    (hklaw : ∀ x ∈ K, ∀ v ∈ Icc (-C) C,
      fderiv ℝ k x (A x v).1 = ((δ + e x) * v) * k x)
    (hΩ : Ω ≠ 0) (hphase : Continuous phase) (hvelocity : Continuous velocity)
    (hcircle : ∀ x ∈ K, (phase x).1 ^ 2 + (phase x).2 ^ 2 = 1)
    (hcomponent : ∀ x ∈ K, ∀ v ∈ Icc (-C) C,
      velocity (A x v).1 = (-Ω * v * (phase x).2, Ω * v * (phase x).1))
    (hgrowth : ∀ (x : ℝ → E) (v : ℝ → ℝ), is_classTwoPath K k M C w b A x v →
      0 < limsup (fun t ↦ (∫ s in 0..t, (2 * c + e (x s)) * v s) / t) atTop ∨
      0 < limsup (fun t ↦ (∫ s in 0..(-t), (2 * c + e (x s)) * v s) / t) atTop) :
    (μ true).restrict {y | k y ≤ n₀} = 0 ∧ (μ false).restrict {y | k y ≤ n₀} = 0 := by
  obtain ⟨_, _, hglobal', hsep'⟩ :=
    classTwo_integrable_stationarity_restrict_firstBand hk hw₀ hgap hK hμK hu hub hA hglobal hsep
  exact measures_eq_zero_of_classTwo_sign_stationarity
    (μ := fun s ↦ (μ s).restrict {y | k y ≤ n₀})
    hK hμK (fun s ↦ (hu s).restrict) (fun s ↦ ae_restrict_of_ae (hub s))
    hk hmag hw (fun s ↦ ae_restrict_of_ae (hdev s)) (fun s ↦ ae_restrict_of_ae (hzero s))
    (fun ε hε ↦ by
      obtain ⟨η, hη, hnear⟩ := hsmall ε hε
      exact ⟨η, hη, fun s ↦ ae_restrict_of_ae (hnear s)⟩)
    hA he hq hklaw hglobal' hsep' hΩ hphase hvelocity hcircle hcomponent hgrowth

end FirstBand

end NLW
