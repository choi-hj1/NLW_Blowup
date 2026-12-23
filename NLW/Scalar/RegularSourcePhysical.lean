module

public import NLW.Scalar.RegularSourceMoments
public import NLW.Scalar.EncodedResidual

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Unweighted Fourier bounds for regular sources

A common compact spatial support gives uniform volume factors in Plancherel.
The residual has a small zeroth moment, and the polynomial coefficients have
uniform zeroth and second moments in addition to the scale-dependent moments.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform

/-- Uniform physical bounds on a real function and its second derivative give
uniform Fourier L² bounds at orders zero and two on the source time tail. -/
theorem ae_fourier_bounds_of_regular_coefficient
    {t₀ B₀ B₂ : ℝ} {K : Set Space} {f : ℝ → Space → ℝ} {q : ℝ → Space → ℂ}
    (hK : IsCompact K) (hB₀ : 0 ≤ B₀) (hB₂ : 0 ≤ B₂)
    (hspatial : ∀ᵐ a ∂volume.restrict (Ioi t₀),
      ContDiff ℝ ∞ (f a) ∧ tsupport (f a) ⊆ K)
    (hzero : ∀ᵐ a ∂volume.restrict (Ioi t₀), ∀ x, ‖f a x‖ ≤ B₀)
    (hsecond : ∀ᵐ a ∂volume.restrict (Ioi t₀), ∀ x,
      ‖iteratedFDeriv ℝ 2 (f a) x‖ ≤ B₂)
    (hq : Function.uncurry q =ᵐ[sourceTailMeasure t₀]
      fun z ↦ 𝓕 (fun x ↦ (f z.1 x : ℂ)) z.2) :
    (∀ᵐ a ∂volume.restrict (Ioi t₀),
      MemLp (q a) 2 volume ∧ lpNorm (q a) 2 volume ≤ B₀ * Real.sqrt (volume.real K)) ∧
    (∀ᵐ a ∂volume.restrict (Ioi t₀),
      MemLp (fun ξ : Space ↦ (1 + ‖ξ‖ ^ 2) • q a ξ) 2 volume ∧
      lpNorm (fun ξ : Space ↦ (1 + ‖ξ‖ ^ 2) • q a ξ) 2 volume ≤
        4 * (B₀ + 9 * B₂) * Real.sqrt (volume.real K)) := by
  have hqa : ∀ᵐ a ∂volume.restrict (Ioi t₀), q a =ᵐ[volume]
      𝓕 (fun x ↦ (f a x : ℂ)) :=
    Measure.ae_ae_of_ae_prod hq
  rw [← Filter.eventually_and]
  filter_upwards [hspatial, hzero, hsecond, hqa] with a ha hz hd hEq
  let F := fun x ↦ (f a x : ℂ)
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp ha.1
  have hs : tsupport F ⊆ K :=
    (tsupport_comp_subset (g := Complex.ofRealCLM) rfl (f a)).trans ha.2
  have h₀ (x : Space) : ‖F x‖ ≤ B₀ := by
    simpa only [F, Complex.norm_real] using hz x
  have h₂ (x : Space) : ‖iteratedFDeriv ℝ 2 F x‖ ≤ B₂ := by
    change ‖iteratedFDeriv ℝ 2 (Complex.ofRealLI ∘ f a) x‖ ≤ _
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left ha.1.contDiffAt (by simp)]
    exact hd x
  have hEq₀ : q a =ᵐ[volume] 𝓕 F := hEq
  obtain ⟨hm₀, hn₀⟩ := memLp_two_fourier_of_tsupport_subset hF hK hs hB₀ h₀
  obtain ⟨hm₂, hn₂⟩ := memLp_two_japaneseBracket_pow_fourier_of_tsupport_subset
    2 hF hK hs hB₀ hB₂ h₀ h₂
  have hEq₂ : (fun ξ : Space ↦ (1 + ‖ξ‖ ^ 2) • q a ξ) =ᵐ[volume]
      (fun ξ : Space ↦ japaneseBracket ξ ^ 2 • 𝓕 F ξ) := by
    filter_upwards [hEq₀] with ξ hξ
    rw [hξ, japaneseBracket, Real.sq_sqrt (by positivity)]
  refine ⟨⟨hm₀.ae_eq hEq₀.symm, ?_⟩, hm₂.ae_eq hEq₂.symm, ?_⟩
  · rw [← toReal_eLpNorm, eLpNorm_congr_ae hEq₀, toReal_eLpNorm]
    exact hn₀
  · rw [← toReal_eLpNorm, eLpNorm_congr_ae hEq₂, toReal_eLpNorm]
    exact hn₂.trans_eq (by norm_num)

/-- The physical spatial bounds in Section 9.4 imply the unweighted Fourier inputs for regular
source selection. The same compact set and low derivative constants work for the entire finite
coefficient family, and each member has its own all-order derivative constants. The representatives
may agree with the spatial Fourier transforms almost everywhere for the actual source measure. -/
theorem exists_regular_source_fourier_bounds
    {ι : Type*} {s : Finset ι} {t₀ B B₀ B₂ : ℝ} {K : Set Space}
    {H : ℝ → ℝ} {r : ℝ → Space → ℝ} {u : ι → ℝ → Space → ℝ}
    {R : ℝ × Space → ℂ} {c : ι → ℝ → Space → ℂ}
    {A : ℕ → ℝ} {U : ι → ℕ → ℝ}
    (hK : IsCompact K) (hB : 0 ≤ B) (hB₀ : 0 ≤ B₀) (hB₂ : 0 ≤ B₂)
    (hA : ∀ j, 0 ≤ A j) (hU : ∀ l ∈ s, ∀ j, 0 ≤ U l j)
    (hH : ∀ᵐ a ∂volume.restrict (Ioi t₀), 0 < H a ∧ H a ≤ 1)
    (hr : ∀ᵐ a ∂volume.restrict (Ioi t₀), ContDiff ℝ ∞ (r a) ∧ tsupport (r a) ⊆ K)
    (hu : ∀ l ∈ s, ∀ᵐ a ∂volume.restrict (Ioi t₀),
      ContDiff ℝ ∞ (u l a) ∧ tsupport (u l a) ⊆ K)
    (hrsmall : ∀ᵐ a ∂volume.restrict (Ioi t₀), ∀ x, ‖r a x‖ ≤ B * H a ^ (199 : ℕ))
    (huzero : ∀ l ∈ s, ∀ᵐ a ∂volume.restrict (Ioi t₀), ∀ x, ‖u l a x‖ ≤ B₀)
    (husecond : ∀ l ∈ s, ∀ᵐ a ∂volume.restrict (Ioi t₀), ∀ x,
      ‖iteratedFDeriv ℝ 2 (u l a) x‖ ≤ B₂)
    (hrderiv : ∀ j : ℕ, ∀ᵐ a ∂volume.restrict (Ioi t₀), ∀ x,
      ‖iteratedFDeriv ℝ j (r a) x‖ ≤ A j * H a ^ (-2 - (j : ℝ) / 2))
    (huderiv : ∀ l ∈ s, ∀ j : ℕ, ∀ᵐ a ∂volume.restrict (Ioi t₀), ∀ x,
      ‖iteratedFDeriv ℝ j (u l a) x‖ ≤ U l j * H a ^ (-2 - (j : ℝ) / 2))
    (hR : R =ᵐ[sourceTailMeasure t₀] fun z ↦ 𝓕 (fun x ↦ (r z.1 x : ℂ)) z.2)
    (hc : ∀ l ∈ s, Function.uncurry (c l) =ᵐ[sourceTailMeasure t₀]
      fun z ↦ 𝓕 (fun x ↦ (u l z.1 x : ℂ)) z.2) :
    ∃ (B_R B_C B_second : ℝ) (CR : ℕ → ℝ) (Cc : ι → ℕ → ℝ),
      0 ≤ B_R ∧ 0 ≤ B_C ∧ 0 ≤ B_second ∧
      (∀ j, 0 ≤ CR j) ∧ (∀ l ∈ s, ∀ j, 0 ≤ Cc l j) ∧
      (∀ᵐ a ∂volume.restrict (Ioi t₀), MemLp (fun ξ ↦ R (a, ξ)) 2 volume ∧
        lpNorm (fun ξ ↦ R (a, ξ)) 2 volume ≤ B_R * H a ^ (199 : ℝ)) ∧
      (∀ l ∈ s, ∀ᵐ a ∂volume.restrict (Ioi t₀),
        MemLp (c l a) 2 volume ∧ lpNorm (c l a) 2 volume ≤ B_C) ∧
      (∀ l ∈ s, ∀ᵐ a ∂volume.restrict (Ioi t₀),
        MemLp (fun ξ : Space ↦ (1 + ‖ξ‖ ^ 2) • c l a ξ) 2 volume ∧
        lpNorm (fun ξ : Space ↦ (1 + ‖ξ‖ ^ 2) • c l a ξ) 2 volume ≤ B_second) ∧
      (∀ j : ℕ, ∀ᵐ a ∂volume.restrict (Ioi t₀),
        MemLp (fun ξ ↦ japaneseBracket ξ ^ j • R (a, ξ)) 2 volume ∧
        lpNorm (fun ξ ↦ japaneseBracket ξ ^ j • R (a, ξ)) 2 volume ≤
          CR j * H a ^ (-2 - (j : ℝ) / 2)) ∧
      (∀ l ∈ s, ∀ j : ℕ, ∀ᵐ a ∂volume.restrict (Ioi t₀),
        MemLp (fun ξ ↦ japaneseBracket ξ ^ j • c l a ξ) 2 volume ∧
        lpNorm (fun ξ ↦ japaneseBracket ξ ^ j • c l a ξ) 2 volume ≤
          Cc l j * H a ^ (-2 - (j : ℝ) / 2)) := by
  classical
  obtain ⟨CR, hCR, hRm⟩ :=
    ae_memLp_two_regular_source_moments hK hA hH hr hrderiv hR
  have hCm (l : ι) (hl : l ∈ s) :=
    ae_memLp_two_regular_source_moments hK (hU l hl) hH (hu l hl) (huderiv l hl) (hc l hl)
  choose coeffMoment hCoeffMoment hcm using hCm
  let Cc (l : ι) : ℕ → ℝ := if hl : l ∈ s then coeffMoment l hl else fun _ ↦ 0
  have hClow (l : ι) (hl : l ∈ s) :=
    ae_fourier_bounds_of_regular_coefficient hK hB₀ hB₂
      (hu l hl) (huzero l hl) (husecond l hl) (hc l hl)
  have hRlow := ae_memLp_two_regular_source_fourier_small hK hB
    (hH.mono fun _ ha ↦ ha.1.le) hr hrsmall hR
  refine ⟨B * Real.sqrt (volume.real K), B₀ * Real.sqrt (volume.real K),
    4 * (B₀ + 9 * B₂) * Real.sqrt (volume.real K), CR, Cc, by positivity, by positivity,
    by positivity, hCR, ?_, ?_, fun l hl ↦ (hClow l hl).1,
    fun l hl ↦ (hClow l hl).2, hRm, ?_⟩
  · intro l hl j
    simpa only [Cc, dite_eq_left hl] using hCoeffMoment l hl j
  · simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using hRlow
  · intro l hl j
    simpa only [Cc, dite_eq_left hl, Function.uncurry] using hcm l hl j

end NLW
