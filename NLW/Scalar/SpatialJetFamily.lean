module

public import NLW.Scalar.BoxSpatialFourier
public import NLW.Scalar.BoxCoordinates

import Mathlib.MeasureTheory.Integral.Prod

/-! # Spatial jets from locally integrable Fourier moments

The spatial equations required by the spacetime smooth representative theorem follow
from the polynomial moments of the jointly measurable Fourier profile.
-/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped ContDiff FourierTransform

/-- The real spatial jet indexed by a word of coordinate directions is the real
part of the inverse Fourier integral with the corresponding product of symbols. -/
@[expose] noncomputable def realSpatialJet (u : ℝ → Space → ℂ) (w : List (Fin 3))
    (z : ℝ × Space) : ℝ :=
  (𝓕⁻ (spatialFourierWord w (u z.1)) z.2).re

/-- The empty word gives the real inverse Fourier slice at every spacetime point. -/
@[simp] theorem realSpatialJet_nil (u : ℝ → Space → ℂ) (z : ℝ × Space) :
    realSpatialJet u [] z = (𝓕⁻ (u z.1) z.2).re := rfl

/-- A field that agrees with the real inverse Fourier integral at every spatial point
for almost every time agrees with the zeroth jet almost everywhere on the domain. -/
theorem realSpatialJet_nil_ae_eq {u : ℝ → Space → ℂ} {q : ℝ × Space → ℝ}
    {I : Set ℝ} {D : Set (ℝ × Space)} (hD : D ⊆ I ×ˢ univ)
    (hq : ∀ᵐ t ∂volume.restrict I, ∀ x, (𝓕⁻ (u t) x).re = q (t, x)) :
    realSpatialJet u [] =ᵐ[volume.restrict D] q := by
  apply ae_mono (Measure.restrict_mono hD le_rfl)
  rw [Measure.volume_eq_prod ℝ Space, ← Measure.restrict_prod_eq_prod_univ]
  have h := (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Space))).ae hq
  filter_upwards [h] with z hz
  exact (realSpatialJet_nil u z).trans (hz z.2)

/-- A Fourier word of length `n` is bounded by the polynomial moment of order `n`,
times a constant depending only on the Fourier normalization and the length. -/
theorem norm_spatialFourierWord_le (w : List (Fin 3)) (f : Space → ℂ) (ξ : Space) :
    ‖spatialFourierWord w f ξ‖ ≤
      ‖2 * (Real.pi : ℂ) * Complex.I‖ ^ w.length * ((1 + ‖ξ‖) ^ w.length * ‖f ξ‖) := by
  induction w with
  | nil => simp [spatialFourierWord]
  | cons i w ih =>
    have hi : ‖(ξ i : ℂ)‖ ≤ 1 + ‖ξ‖ :=
      (Complex.norm_real (ξ i)).trans_le
        ((PiLp.norm_apply_le ξ i).trans (le_add_of_nonneg_left zero_le_one))
    change ‖spatialFourierFactor i ξ * spatialFourierWord w f ξ‖ ≤ _
    unfold spatialFourierFactor
    rw [norm_mul, norm_mul]
    calc
      (‖2 * (Real.pi : ℂ) * Complex.I‖ * ‖(ξ i : ℂ)‖) * ‖spatialFourierWord w f ξ‖
          ≤ (‖2 * (Real.pi : ℂ) * Complex.I‖ * (1 + ‖ξ‖)) *
              (‖2 * (Real.pi : ℂ) * Complex.I‖ ^ w.length *
                ((1 + ‖ξ‖) ^ w.length * ‖f ξ‖)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hi (norm_nonneg _)) ih
              (norm_nonneg _) (mul_nonneg (norm_nonneg _) (add_nonneg zero_le_one (norm_nonneg _)))
      _ = _ := by rw [List.length_cons, pow_succ, pow_succ]; ac_rfl

private theorem fourierSliceBounds_of_integrable_compacts
    {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → Space → E} {I : Set ℝ} (hI : IsOpen I)
    (h : ∀ K ⊆ I, IsCompact K →
      Integrable (uncurry f) ((volume.restrict K).prod volume)) :
    (∀ᵐ t ∂volume.restrict I, Integrable (f t)) ∧
      LocallyIntegrableOn (fun t ↦ ∫ ξ, ‖f t ξ‖) I volume := by
  constructor
  · let inst : LocallyCompactSpace I := hI.locallyCompactSpace
    obtain ⟨S, hS, hcover⟩ := SigmaCompactSpace.exists_compact_covering (X := I)
    have hUnion : (⋃ n, (Subtype.val '' S n : Set ℝ)) = I := by
      rw [← image_iUnion, hcover, image_univ, Subtype.range_coe_subtype]
      rfl
    rw [← hUnion, ae_restrict_iUnion_iff]
    intro n
    exact (h _ (Subtype.coe_image_subset _ _) ((hS n).image continuous_subtypeVal)).prod_right_ae
  · apply (locallyIntegrableOn_iff hI.isLocallyClosed).mpr
    intro K hKI hK
    exact (h K hKI hK).integral_norm_prod_left

/-- On an open time set, weighted integrability on compact time slabs is equivalent
to almost-everywhere weighted slice integrability and a locally integrable time
function of the weighted spatial norms. -/
theorem integrable_spatialFourier_moments_on_compacts_iff
    {u : ℝ → Space → ℂ} {I : Set ℝ} (hI : IsOpen I)
    (hu : Measurable (uncurry u)) (n : ℕ) :
    (∀ K ⊆ I, IsCompact K →
      Integrable (fun z : ℝ × Space ↦ (1 + ‖z.2‖) ^ n * ‖u z.1 z.2‖)
        ((volume.restrict K).prod volume)) ↔
    (∀ᵐ t ∂volume.restrict I, Integrable (fun ξ ↦ (1 + ‖ξ‖) ^ n * ‖u t ξ‖)) ∧
      LocallyIntegrableOn (fun t ↦ ∫ ξ, (1 + ‖ξ‖) ^ n * ‖u t ξ‖) I volume := by
  let g (t : ℝ) (ξ : Space) := (1 + ‖ξ‖) ^ n * ‖u t ξ‖
  have hg : Measurable (uncurry g) :=
    ((measurable_const.add measurable_snd.norm).pow_const n).mul hu.norm
  have hnorm (t : ℝ) (ξ : Space) : ‖g t ξ‖ = g t ξ :=
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _) (norm_nonneg _))
  constructor
  · intro h
    obtain ⟨hs, ht⟩ := fourierSliceBounds_of_integrable_compacts (f := g) hI h
    exact ⟨hs, by simpa only [hnorm] using ht⟩
  · rintro ⟨hs, ht⟩ K hKI hK
    apply (integrable_prod_iff hg.aestronglyMeasurable).mpr
    refine ⟨ae_mono (Measure.restrict_mono hKI le_rfl) hs, ?_⟩
    simpa only [IntegrableOn, uncurry_apply_pair, hnorm, g] using ht.integrableOn_compact_subset hKI hK

/-- Polynomially weighted Fourier integrability on compact time slabs gives all
spatial weak partials and local integrability of all real spatial jets. The
domain may be any subset of the time strip, in particular the open domain of
the spacetime smooth representative theorem. -/
theorem realSpatialJet_weak_partials_and_locallyIntegrableOn
    {u : ℝ → Space → ℂ} {I : Set ℝ} {D : Set (ℝ × Space)}
    (hI : IsOpen I) (hD : D ⊆ I ×ˢ univ) (hu : Measurable (uncurry u))
    (hm : ∀ (n : ℕ) (K : Set ℝ), K ⊆ I → IsCompact K →
      Integrable (fun z : ℝ × Space ↦ (1 + ‖z.2‖) ^ n * ‖u z.1 z.2‖)
        ((volume.restrict K).prod volume)) :
    (∀ (i : Fin 3) w, HasWeakSpacetimePartialOn D i.succ
      (realSpatialJet u w) (realSpatialJet u (i :: w))) ∧
    (∀ w, LocallyIntegrableOn (realSpatialJet u w) D volume) := by
  have hword (w : List (Fin 3)) :=
    fourierSliceBounds_of_integrable_compacts (f := fun t ↦ spatialFourierWord w (u t)) hI
      (fun K hKI hK ↦ by
        refine ((hm w.length K hKI hK).const_mul
          (‖2 * (Real.pi : ℂ) * Complex.I‖ ^ w.length)).mono
          (measurable_spatialFourierWord hu w).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
        exact (norm_spatialFourierWord_le w (u z.1) z.2).trans (Real.le_norm_self _))
  have hloc (w : List (Fin 3)) : LocallyIntegrableOn (realSpatialJet u w) D volume :=
    (locallyIntegrableOn_re_fourierInv_slices hI (measurable_spatialFourierWord hu w)
      (hword w).2).mono_set hD
  refine ⟨fun i w ↦ ⟨hloc w, hloc (i :: w), ?_⟩, hloc⟩
  intro φ hφ hc hs
  have he : spacetimeBasisDirection i.succ = (0, EuclideanSpace.basisFun (Fin 3) ℝ i) := by
    rw [spacetimeBasisDirection_succ, EuclideanSpace.basisFun_apply]
    rfl
  simpa only [realSpatialJet, spacetimeBasisPartial, he] using
    integral_re_fourierInv_word_mul_spacetime_fderiv hI hu w i
      (hword w).1 (hword (i :: w)).1 (hword w).2 (hword (i :: w)).2
      (hφ.of_le (by simp)) hc (hs.trans hD)

/-- Almost-everywhere finiteness of each weighted spatial norm and local time
integrability of those norms give the real spatial jet equations on the domain. -/
theorem realSpatialJet_weak_partials_and_locallyIntegrableOn_of_slice_bounds
    {u : ℝ → Space → ℂ} {I : Set ℝ} {D : Set (ℝ × Space)}
    (hI : IsOpen I) (hD : D ⊆ I ×ˢ univ) (hu : Measurable (uncurry u))
    (hs : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict I,
      Integrable (fun ξ ↦ (1 + ‖ξ‖) ^ n * ‖u t ξ‖))
    (ht : ∀ n : ℕ,
      LocallyIntegrableOn (fun t ↦ ∫ ξ, (1 + ‖ξ‖) ^ n * ‖u t ξ‖) I volume) :
    (∀ (i : Fin 3) w, HasWeakSpacetimePartialOn D i.succ
      (realSpatialJet u w) (realSpatialJet u (i :: w))) ∧
    (∀ w, LocallyIntegrableOn (realSpatialJet u w) D volume) :=
  realSpatialJet_weak_partials_and_locallyIntegrableOn hI hD hu
    (fun n ↦ (integrable_spatialFourier_moments_on_compacts_iff hI hu n).mpr ⟨hs n, ht n⟩)

end NLW
