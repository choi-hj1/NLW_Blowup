module

public import NLW.Statement
public import Mathlib.Analysis.Fourier.Convolution

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dyadic Fourier blocks and coefficient localization -/

public section

open MeasureTheory
open scoped ContDiff Convolution FourierTransform SchwartzMap

namespace NLW

/-- The inhomogeneous dyadic shells with the upper boundary excluded. -/
@[expose] def dyadicShell : ℕ → Set Space
  | 0 => {ξ | ‖ξ‖ < 1}
  | m + 1 => {ξ | (2 : ℝ) ^ m ≤ ‖ξ‖ ∧ ‖ξ‖ < 2 ^ (m + 1)}

/-- Membership in the low-frequency shell. -/
@[simp] theorem mem_dyadicShell_zero {ξ : Space} :
    ξ ∈ dyadicShell 0 ↔ ‖ξ‖ < 1 := Iff.rfl

/-- Membership in a positive-index shell. -/
@[simp] theorem mem_dyadicShell_succ {m : ℕ} {ξ : Space} :
    ξ ∈ dyadicShell (m + 1) ↔ (2 : ℝ) ^ m ≤ ‖ξ‖ ∧ ‖ξ‖ < 2 ^ (m + 1) := Iff.rfl

/-- The sharp dyadic shells are measurable. -/
theorem measurableSet_dyadicShell (m : ℕ) : MeasurableSet (dyadicShell m) := by
  cases m with
  | zero => exact measurableSet_lt continuous_norm.measurable measurable_const
  | succ m =>
    exact (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_lt continuous_norm.measurable measurable_const)

/-- The norm of a frequency is strictly below the upper radius of its shell. -/
theorem norm_lt_dyadicShell {m : ℕ} {ξ : Space} (hξ : ξ ∈ dyadicShell m) :
    ‖ξ‖ < (2 : ℝ) ^ m := by
  cases m with
  | zero => simpa only [pow_zero] using mem_dyadicShell_zero.mp hξ
  | succ m => exact (mem_dyadicShell_succ.mp hξ).2

/-- A nonzero shell index gives the lower radial bound. -/
theorem le_norm_of_mem_dyadicShell {m : ℕ} {ξ : Space} (hm : 0 < m)
    (hξ : ξ ∈ dyadicShell m) : (2 : ℝ) ^ (m - 1) ≤ ‖ξ‖ := by
  cases m with
  | zero => exact (Nat.lt_irrefl 0 hm).elim
  | succ m => exact (mem_dyadicShell_succ.mp hξ).1

private theorem two_pow_mono {k m : ℕ} (h : k ≤ m) : (2 : ℝ) ^ k ≤ 2 ^ m :=
  pow_le_pow_right₀ (by norm_num) h

private theorem norm_sub_bounds_of_add_two_le {m l : ℕ} {ξ η : Space}
    (hml : l + 2 ≤ m) (hξ : ξ ∈ dyadicShell m) (hη : η ∈ dyadicShell l) :
    (2 : ℝ) ^ (m - 2) < ‖ξ - η‖ ∧ ‖ξ - η‖ < 2 ^ (m + 1) := by
  have hsmall := (norm_lt_dyadicShell hη).trans_le
    (two_pow_mono (show l ≤ m - 2 by omega))
  have hlarge := le_norm_of_mem_dyadicShell (show 0 < m by omega) hξ
  have hpow : (2 : ℝ) ^ (m - 1) = 2 ^ (m - 2) * 2 := by
    conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
  constructor
  · have hrev := norm_sub_norm_le ξ η
    linarith only [hsmall, hlarge, hpow, hrev]
  · have hη' := (norm_lt_dyadicShell hη).trans_le
      (two_pow_mono (show l ≤ m by omega))
    rw [pow_succ]
    have htri := norm_sub_le ξ η
    linarith only [htri, norm_lt_dyadicShell hξ, hη']

/-- Frequencies separated by at least two shell indices have differences strictly between
two to the power of the larger index minus two and two to that index plus one. -/
theorem norm_sub_bounds_of_mem_dyadicShell_far {m l : ℕ} {ξ η : Space}
    (hfar : l + 2 ≤ m ∨ m + 2 ≤ l) (hξ : ξ ∈ dyadicShell m) (hη : η ∈ dyadicShell l) :
    (2 : ℝ) ^ (max m l - 2) < ‖ξ - η‖ ∧ ‖ξ - η‖ < 2 ^ (max m l + 1) := by
  rcases hfar with hml | hlm
  · rw [max_eq_left (show l ≤ m by omega)]
    exact norm_sub_bounds_of_add_two_le hml hξ hη
  · rw [max_eq_right (show m ≤ l by omega), norm_sub_rev]
    exact norm_sub_bounds_of_add_two_le hlm hη hξ

private theorem two_le_max_of_far {m l : ℕ} (hfar : l + 2 ≤ m ∨ m + 2 ≤ l) :
    2 ≤ max m l := by
  rcases hfar with h | h
  · exact (show 2 ≤ m by omega).trans (le_max_left _ _)
  · exact (show 2 ≤ l by omega).trans (le_max_right _ _)

private theorem norm_scaled_annulus {m : ℕ} {ζ : Space} (hm : 2 ≤ m)
    (hlo : (2 : ℝ) ^ (m - 2) ≤ ‖ζ‖) (hhi : ‖ζ‖ < (2 : ℝ) ^ (m + 1)) :
    (1 : ℝ) / 4 ≤ ‖((2 : ℝ) ^ m)⁻¹ • ζ‖ ∧ ‖((2 : ℝ) ^ m)⁻¹ • ζ‖ < 2 := by
  have hpos : 0 < (2 : ℝ) ^ m := pow_pos (by norm_num) _
  have hpow : (2 : ℝ) ^ m = 2 ^ (m - 2) * 4 := by
    conv_lhs => rw [show m = (m - 2) + 2 by omega, pow_add]
    norm_num
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_eq_div]
  constructor
  · apply (le_div_iff₀ hpos).2
    linarith only [hpow, hlo]
  · apply (div_lt_iff₀ hpos).2
    rwa [pow_succ, mul_comm] at hhi

/-- The difference frequency divided by the larger shell's upper radius lies in
the fixed annulus with radii one quarter and two. -/
theorem norm_scaled_sub_bounds_of_mem_dyadicShell_far {m l : ℕ} {ξ η : Space}
    (hfar : l + 2 ≤ m ∨ m + 2 ≤ l) (hξ : ξ ∈ dyadicShell m) (hη : η ∈ dyadicShell l) :
    (1 : ℝ) / 4 ≤ ‖((2 : ℝ) ^ max m l)⁻¹ • (ξ - η)‖ ∧
      ‖((2 : ℝ) ^ max m l)⁻¹ • (ξ - η)‖ < 2 := by
  obtain ⟨hlo, hhi⟩ := norm_sub_bounds_of_mem_dyadicShell_far hfar hξ hη
  exact norm_scaled_annulus (two_le_max_of_far hfar) hlo.le hhi

/-- Sharp projection acting on a complex-valued frequency amplitude. -/
@[expose] noncomputable def dyadicProject (m : ℕ) (f : Space → ℂ) : Space → ℂ :=
  (dyadicShell m).indicator f

/-- Sharp projection preserves integrability of a frequency amplitude. -/
theorem integrable_dyadicProject {f : Space → ℂ} (hf : Integrable f) (m : ℕ) :
    Integrable (dyadicProject m f) :=
  hf.indicator (measurableSet_dyadicShell m)

local notation:67 a " ⋆ₘ " b:66 => a ⋆[ContinuousLinearMap.mul ℂ ℂ] b

/-- On a far block the coefficient in the convolution can be replaced by any coefficient
agreeing with it on the annulus of possible difference frequencies. -/
theorem dyadicProject_convolution_eq_of_far {m l : ℕ} {a b v : Space → ℂ}
    (hfar : l + 2 ≤ m ∨ m + 2 ≤ l)
    (hab : ∀ ζ : Space, (2 : ℝ) ^ (max m l - 2) < ‖ζ‖ →
      ‖ζ‖ < 2 ^ (max m l + 1) → a ζ = b ζ) :
    dyadicProject m (a ⋆ₘ dyadicProject l v) = dyadicProject m (b ⋆ₘ dyadicProject l v) := by
  funext ξ
  by_cases hξ : ξ ∈ dyadicShell m
  · simp only [dyadicProject, Set.indicator_of_mem hξ, convolution_mul_swap]
    apply integral_congr_ae
    filter_upwards [] with η
    by_cases hη : η ∈ dyadicShell l
    · obtain ⟨hlo, hhi⟩ := norm_sub_bounds_of_mem_dyadicShell_far hfar hξ hη
      rw [hab (ξ - η) hlo hhi]
    · simp only [Set.indicator_of_notMem hη, mul_zero]
  · simp only [dyadicProject, Set.indicator_of_notMem hξ]

/-- A fixed cutoff equal to one on the annulus with radii one quarter and two gives exactly
the same projected convolution after dilation to the larger of the two far shell scales. -/
theorem dyadicProject_convolution_eq_cutoff_of_far {m l : ℕ} (a v Θ : Space → ℂ)
    (hfar : l + 2 ≤ m ∨ m + 2 ≤ l)
    (hΘ : ∀ ζ : Space, (1 : ℝ) / 4 ≤ ‖ζ‖ → ‖ζ‖ ≤ 2 → Θ ζ = 1) :
    dyadicProject m (a ⋆ₘ dyadicProject l v) =
      dyadicProject m
        ((fun ζ ↦ Θ (((2 : ℝ) ^ max m l)⁻¹ • ζ) * a ζ) ⋆ₘ dyadicProject l v) := by
  apply dyadicProject_convolution_eq_of_far hfar
  intro ζ hlo hhi
  obtain ⟨hlo', hhi'⟩ := norm_scaled_annulus (two_le_max_of_far hfar) hlo.le hhi
  rw [hΘ _ hlo' hhi'.le, one_mul]

/-- Multiplying the inverse Fourier transform of an integrable spectrum by a Schwartz
coefficient gives a Fourier transform equal pointwise to the convolution of the spectra. -/
theorem fourier_mul_fourierInv_eq_convolution (a : 𝓢(Space, ℂ)) {v : Space → ℂ}
    (hv : Integrable v) :
    𝓕 ((a : Space → ℂ) * 𝓕⁻ v) = 𝓕 (a : Space → ℂ) ⋆ₘ v := by
  let A := (𝓕 (a : Space → ℂ))
  have hA : A = ((𝓕 a : 𝓢(Space, ℂ)) : Space → ℂ) := (SchwartzMap.fourier_coe a).symm
  have hAint : Integrable A := hA ▸ (𝓕 a : 𝓢(Space, ℂ)).integrable
  have hAcont : Continuous A := hA ▸ (𝓕 a : 𝓢(Space, ℂ)).continuous
  have hAbdd : BddAbove (Set.range fun ξ ↦ ‖A ξ‖) := by
    refine ⟨SchwartzMap.seminorm ℝ 0 0 (𝓕 a), ?_⟩
    rintro _ ⟨ξ, rfl⟩
    rw [hA]
    exact (𝓕 a : 𝓢(Space, ℂ)).norm_le_seminorm ℝ ξ
  have hinv : 𝓕⁻ A = (a : Space → ℂ) := by
    rw [hA, ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
  have hprod : 𝓕⁻ (A ⋆ₘ v) = (a : Space → ℂ) * 𝓕⁻ v := by
    funext x
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_mul_convolution_eq hAint hv,
      ← Real.fourierInv_eq_fourier_neg, ← Real.fourierInv_eq_fourier_neg, hinv, Pi.mul_apply]
  have hvcont : Continuous (𝓕 v) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hv
  have hvinvcont : Continuous (𝓕⁻ v) := by
    simp_rw [show (𝓕⁻ v) = (fun x ↦ 𝓕 v (-x)) from
      funext (Real.fourierInv_eq_fourier_neg v)]
    exact hvcont.comp continuous_neg
  have hprodint : Integrable (𝓕⁻ (A ⋆ₘ v)) := by
    rw [hprod]
    exact a.integrable.mul_bdd hvinvcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.fourierInv_eq_fourier_neg]
        exact Real.norm_fourier_le_integral_norm v (-x))
  have hconvint : Integrable (𝓕 (A ⋆ₘ v)) := by
    have heq : 𝓕 (A ⋆ₘ v) = fun x ↦ 𝓕⁻ (A ⋆ₘ v) (-x) := by
      funext x
      rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [heq]
    exact hprodint.comp_neg
  rw [← hprod]
  exact (hAbdd.continuous_convolution_left_of_integrable
    (ContinuousLinearMap.mul ℂ ℂ) hAcont hv).fourier_fourierInv_eq
      (hAint.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hv) hconvint

/-- On a far block, multiplication by a Schwartz coefficient has the same projected Fourier
transform as multiplication by its smoothly frequency-localized version. The input may have
any integrable spectrum before sharp projection. -/
theorem dyadicProject_fourier_mul_eq_cutoff_of_far {m l : ℕ} (a : 𝓢(Space, ℂ))
    {v : Space → ℂ} (hv : Integrable v) (Θ : Space → ℂ)
    (hΘsmooth : ContDiff ℝ ∞ Θ) (hΘcompact : HasCompactSupport Θ)
    (hfar : l + 2 ≤ m ∨ m + 2 ≤ l)
    (hΘ : ∀ ζ : Space, (1 : ℝ) / 4 ≤ ‖ζ‖ → ‖ζ‖ ≤ 2 → Θ ζ = 1) :
    let aM : Space → ℂ := 𝓕⁻ (fun ζ ↦ Θ (((2 : ℝ) ^ max m l)⁻¹ • ζ) * 𝓕 a ζ)
    dyadicProject m (𝓕 ((a : Space → ℂ) * 𝓕⁻ (dyadicProject l v))) =
      dyadicProject m (𝓕 (aM * 𝓕⁻ (dyadicProject l v))) := by
  let c := ((2 : ℝ) ^ max m l)⁻¹
  let b : Space → ℂ := fun ζ ↦ Θ (c • ζ) * 𝓕 a ζ
  have hc : c ≠ 0 := inv_ne_zero (pow_ne_zero _ (by norm_num))
  have hbcompact : HasCompactSupport b := by
    change HasCompactSupport ((fun ζ : Space ↦ Θ (c • ζ)) *
      ((𝓕 a : 𝓢(Space, ℂ)) : Space → ℂ))
    exact (hΘcompact.comp_smul hc).mul_right
  have hbsmooth : ContDiff ℝ ∞ b :=
    (hΘsmooth.comp (contDiff_const_smul c)).mul ((𝓕 a : 𝓢(Space, ℂ)).smooth ⊤)
  let bS := hbcompact.toSchwartzMap hbsmooth
  have hb : (bS : Space → ℂ) = b := rfl
  have hphys : ((𝓕⁻ bS : 𝓢(Space, ℂ)) : Space → ℂ) = 𝓕⁻ b := by
    rw [SchwartzMap.fourierInv_coe, hb]
  have hfreq : 𝓕 (𝓕⁻ b) = b := by
    rw [← hb, ← SchwartzMap.fourierInv_coe, ← SchwartzMap.fourier_coe,
      FourierTransform.fourier_fourierInv_eq]
  change dyadicProject m (𝓕 ((a : Space → ℂ) * 𝓕⁻ (dyadicProject l v))) =
    dyadicProject m (𝓕 (𝓕⁻ b * 𝓕⁻ (dyadicProject l v)))
  have hv' := integrable_dyadicProject hv l
  rw [fourier_mul_fourierInv_eq_convolution a hv', ← hphys,
    fourier_mul_fourierInv_eq_convolution (𝓕⁻ bS) hv', hphys, hfreq]
  rw [← SchwartzMap.fourier_coe]
  exact dyadicProject_convolution_eq_cutoff_of_far _ v Θ hfar hΘ

/-- Frequencies in a shell neighboring a shell of index at least two
fit inside the common cutoff annulus after rescaling by the reference shell's upper radius. -/
theorem norm_scaled_bounds_of_mem_dyadicShell_near {m k : ℕ} {ξ : Space}
    (hm : 2 ≤ m) (hmk : m ≤ k + 1) (hkm : k ≤ m + 1) (hξ : ξ ∈ dyadicShell k) :
    (1 : ℝ) / 4 ≤ ‖((2 : ℝ) ^ m)⁻¹ • ξ‖ ∧ ‖((2 : ℝ) ^ m)⁻¹ • ξ‖ < 2 :=
  norm_scaled_annulus hm
    ((two_pow_mono (show m - 2 ≤ k - 1 by omega)).trans
      (le_norm_of_mem_dyadicShell (show 0 < k by omega) hξ))
    ((norm_lt_dyadicShell hξ).trans_le (two_pow_mono hkm))

/-- The lowest output indices and every neighboring input shell fit inside the ball
of radius four. -/
theorem norm_lt_four_of_mem_dyadicShell_near_low {m k : ℕ} {ξ : Space}
    (hm : m ≤ 1) (hkm : k ≤ m + 1) (hξ : ξ ∈ dyadicShell k) : ‖ξ‖ < 4 := by
  calc
    ‖ξ‖ < (2 : ℝ) ^ k := norm_lt_dyadicShell hξ
    _ ≤ 2 ^ (2 : ℕ) := two_pow_mono (by omega)
    _ = 4 := by norm_num

/-- Sharp Fourier projection commutes with pointwise multiplication by a symbol. -/
theorem dyadicProject_mul_eq_mul_dyadicProject (k : ℕ) (A f : Space → ℂ) :
    dyadicProject k (A * f) = A * dyadicProject k f := by
  funext ξ
  by_cases hξ : ξ ∈ dyadicShell k
  · simp only [dyadicProject, Pi.mul_apply, Set.indicator_of_mem hξ]
  · simp only [dyadicProject, Pi.mul_apply, Set.indicator_of_notMem hξ, mul_zero]

/-- Both terms of a far-block Fourier commutator localize to the same cutoff
coefficient, with arbitrary pointwise Fourier symbol. -/
theorem dyadicProject_commutator_eq_cutoff_of_far {m l : ℕ} (A a v Θ : Space → ℂ)
    (hfar : l + 2 ≤ m ∨ m + 2 ≤ l)
    (hΘ : ∀ ζ : Space, (1 : ℝ) / 4 ≤ ‖ζ‖ → ‖ζ‖ ≤ 2 → Θ ζ = 1) :
    let aM : Space → ℂ := fun ζ ↦ Θ (((2 : ℝ) ^ max m l)⁻¹ • ζ) * a ζ
    dyadicProject m (A * (a ⋆ₘ dyadicProject l v) - a ⋆ₘ dyadicProject l (A * v)) =
      dyadicProject m (A * (aM ⋆ₘ dyadicProject l v) - aM ⋆ₘ dyadicProject l (A * v)) := by
  dsimp only
  have hleft := dyadicProject_convolution_eq_cutoff_of_far a v Θ hfar hΘ
  have hright := dyadicProject_convolution_eq_cutoff_of_far a (A * v) Θ hfar hΘ
  funext ξ
  by_cases hξ : ξ ∈ dyadicShell m
  · have hl := congrFun hleft ξ
    have hr := congrFun hright ξ
    simp only [dyadicProject, Set.indicator_of_mem hξ] at hl hr
    simp only [dyadicProject, Set.indicator_of_mem hξ, Pi.sub_apply, Pi.mul_apply, hl, hr]
  · simp only [dyadicProject, Set.indicator_of_notMem hξ]

/-- For a near block the same cutoff symbol can replace the original symbol in both
multiplier products. The low shells use the ball cutoff and the higher shells use the
dilated annular cutoff. Multiplication here is pointwise in frequency. -/
theorem dyadicProject_mul_eq_common_cutoff_of_near {m l : ℕ} (A χ₀ χ f g : Space → ℂ)
    (hml : m ≤ l + 1) (hlm : l ≤ m + 1)
    (hχ₀ : ∀ ζ : Space, ‖ζ‖ ≤ 4 → χ₀ ζ = 1)
    (hχ : ∀ ζ : Space, (1 : ℝ) / 4 ≤ ‖ζ‖ → ‖ζ‖ ≤ 2 → χ ζ = 1) :
    let B : Space → ℂ := fun ξ ↦ A ξ *
      (if m ≤ 1 then χ₀ ξ else χ (((2 : ℝ) ^ m)⁻¹ • ξ))
    dyadicProject m (A * f) = dyadicProject m (B * f) ∧
      A * dyadicProject l g = B * dyadicProject l g := by
  dsimp only
  have hcut (k : ℕ) (hmk : m ≤ k + 1) (hkm : k ≤ m + 1) {ξ : Space}
      (hξ : ξ ∈ dyadicShell k) :
      (if m ≤ 1 then χ₀ ξ else χ (((2 : ℝ) ^ m)⁻¹ • ξ)) = 1 := by
    split_ifs with hm
    · exact hχ₀ _ (norm_lt_four_of_mem_dyadicShell_near_low hm hkm hξ).le
    · obtain ⟨hlo, hhi⟩ :=
        norm_scaled_bounds_of_mem_dyadicShell_near (by omega) hmk hkm hξ
      exact hχ _ hlo hhi.le
  have hproj (f : Space → ℂ) (k : ℕ) (hmk : m ≤ k + 1) (hkm : k ≤ m + 1) :
      dyadicProject k (A * f) = dyadicProject k
        ((fun ξ ↦ A ξ * (if m ≤ 1 then χ₀ ξ else χ (((2 : ℝ) ^ m)⁻¹ • ξ))) * f) := by
    funext ξ
    by_cases hξ : ξ ∈ dyadicShell k
    · simp only [dyadicProject, Set.indicator_of_mem hξ, Pi.mul_apply, hcut k hmk hkm hξ,
        mul_one]
    · simp only [dyadicProject, Set.indicator_of_notMem hξ]
  refine ⟨hproj f m (by omega) (by omega), ?_⟩
  simpa only [dyadicProject_mul_eq_mul_dyadicProject] using hproj g l hml hlm

end NLW

end
