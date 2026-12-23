module

public import NLW.Scalar.BandRestriction
public import NLW.Scalar.BandRescale
import NLW.Scalar.NormalizeRate

/-! # Two-copy stationarity on a rescaled finite band

Null neighborhoods of the two endpoints allow the same cutoffs on both
copies. A linear coordinate change then transports the summed pairing.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Restrict both copies to the closed band between two null neighborhoods and
push them forward by the same linear equivalence. The images are finite and
concentrated on the image of the compact part of the band. Every ambient `C¹`
test is integrable on the original and restricted copies, and the transported
pairings are integrable and sum to zero for every ambient `C¹` test. -/
theorem stationaryIntegrand_map_restrict_between_add_eq_zero_of_contDiff_one
    {μ : Bool → Measure E} [∀ s, IsFiniteMeasure (μ s)]
    {Z : Bool → E → E} {q : Bool → E → ℝ} {K : Set E} {R : ℝ}
    {k : E → ℝ} {a b wa wb : ℝ}
    (T : E ≃L[ℝ] E) (hk : ContDiff ℝ ∞ k) (hwa : 0 < wa) (hwb : 0 < wb)
    (hnulla : ∀ s, μ s {x | |k x - a| < wa} = 0)
    (hnullb : ∀ s, μ s {x | |k x - b| < wb} = 0)
    (hK : IsCompact K) (hμK : ∀ s, ∀ᵐ x ∂μ s, x ∈ K)
    (hZ : ∀ s, Measurable (Z s)) (hq : ∀ s, Measurable (q s))
    (hR : ∀ s, ∀ᵐ x ∂μ s, ‖(Z s x, q s x)‖ ≤ R)
    (hstationary : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, stationaryIntegrand (Z true) (q true) g x ∂μ true) +
      (∫ x, stationaryIntegrand (Z false) (q false) g x ∂μ false) = 0) :
    let B : Set E := {x | a ≤ k x ∧ k x ≤ b}
    let ν (s : Bool) := ((μ s).restrict B).map T
    let W (s : Bool) := T ∘ Z s ∘ T.symm
    let r (s : Bool) := q s ∘ T.symm
    IsCompact (T '' (K ∩ B)) ∧
    (∀ s, IsFiniteMeasure (ν s) ∧ ν s (T '' (K ∩ B))ᶜ = 0) ∧
    (∀ g : E → ℝ, ContDiff ℝ 1 g → ∀ s,
      Integrable (stationaryIntegrand (Z s) (q s) g) (μ s) ∧
      Integrable (stationaryIntegrand (Z s) (q s) g) ((μ s).restrict B)) ∧
    (∀ f : E → ℝ, ContDiff ℝ 1 f →
      (∀ s, Integrable (stationaryIntegrand (W s) (r s) f) (ν s)) ∧
      (∫ y, stationaryIntegrand (W true) (r true) f y ∂ν true) +
      (∫ y, stationaryIntegrand (W false) (r false) f y ∂ν false) = 0) := by
  intro B ν W r
  have hB : IsClosed B :=
    (isClosed_le continuous_const hk.continuous).inter (isClosed_le hk.continuous continuous_const)
  have hKB : IsCompact (K ∩ B) := hK.inter_right hB
  have hconcentrated (s : Bool) : ∀ᵐ x ∂(μ s).restrict B, x ∈ K ∩ B :=
    (ae_restrict_of_ae (hμK s)).and (ae_restrict_mem hB.measurableSet)
  have hintegrable (g : E → ℝ) (hg : ContDiff ℝ 1 g) (s : Bool) :
      Integrable (stationaryIntegrand (Z s) (q s) g) (μ s) ∧
      Integrable (stationaryIntegrand (Z s) (q s) g) ((μ s).restrict B) := by
    have hi := integrable_stationaryIntegrand_of_compact_concentration
      hK (hμK s) (hZ s) (hq s) (hR s) hg
    exact ⟨hi, hi.mono_measure Measure.restrict_le_self⟩
  refine ⟨hKB.image T.continuous, ?_, hintegrable, ?_⟩
  · intro s
    exact ⟨((μ s).restrict B).isFiniteMeasure_map T,
      (isCompact_image_and_map_compl_eq_zero T hKB (hconcentrated s)).2⟩
  · intro f hf
    have hpullback : ContDiff ℝ 1 (f ∘ T) := hf.comp T.contDiff
    have hdiff := hf.differentiable one_ne_zero
    refine ⟨fun s ↦ (integrable_stationaryIntegrand_map_continuousLinearEquiv_iff
      T (Z s) (q s) hdiff).2 (hintegrable _ hpullback s).2, ?_⟩
    have hpair (s : Bool) :
        (∫ y, stationaryIntegrand (W s) (r s) f y ∂ν s) =
          ∫ x, stationaryIntegrand (Z s) (q s) (f ∘ T) x ∂(μ s).restrict B :=
      integral_stationaryIntegrand_map_continuousLinearEquiv T (Z s) (q s) hdiff
    rw [hpair true, hpair false]
    exact (stationaryIntegrand_restrict_between_add_eq_zero_of_contDiff_one
      hk hwa hwb hnulla hnullb hK hμK hZ hq hR hstationary hpullback).2

end NLW
