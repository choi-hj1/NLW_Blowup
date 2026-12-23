module

public import NLW.Acoustic.VanishCloseLowActualJetRoot
public import NLW.Acoustic.VanishCloseLowActualResidual

import all NLW.Acoustic.VanishCloseLowActualResidual
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The derivatives of the cutoff of the scaled frequency

Lemma 8.7. The cutoff `χ₀(H⟨ξ⟩)` of the low rows has first derivatives in the classes of symbols.
The cutoff is one for `H⟨ξ⟩ ≤ Λ₁`. Where `H⟨ξ⟩ < Λ₁` its rate and all Poisson brackets with it
vanish.

* `exists_lowActual_band_jet`: the jet of the cutoff and the symbol of its rate.
* `VanishCloseLowActualCutoffProfile.flat`: the rate and the brackets where `H⟨ξ⟩ < Λ₁`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)

variable {Λ₁ Λ₀ δ : ℝ} {χ H : ℝ → ℝ}

private theorem fieldJet_id (K : Set Space) (y₀ : Space) :
    VanishCloseLowActualFieldJet K y₀ 1 fun _ _ ↦ ContinuousLinearMap.id ℝ Space := by
  have hconst (M : Mat) (hM : ‖M‖ ≤ 1) : VanishCloseLowActualField K y₀ 1 fun (_ : ℝ) (_ : Space) ↦ M := by
    refine ⟨fun _ ↦ contDiff_const, measurable_const, fun _ _ _ ↦ rfl, fun t n _ y ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rwa [norm_iteratedFDeriv_zero]
    · rw [iteratedFDeriv_const_of_ne hn.ne', Pi.zero_apply, norm_zero]
      exact zero_le_one
  refine ⟨hconst _ ContinuousLinearMap.norm_id_le, fun i ↦ ?_⟩
  simp only [fderiv_const_apply]
  have h₀ : (0 : Space →L[ℝ] Mat) (EuclideanSpace.basisFun (Fin 3) ℝ i) = 0 := rfl
  rw [h₀]
  exact hconst _ (by rw [norm_zero]; exact zero_le_one)

/-- The jets of a smooth function with compact support are bounded. -/
private theorem exists_compact_jets_le {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n ≤ 14, ∀ a, ‖iteratedFDeriv ℝ n f a‖ ≤ B := by
  have h (n : ℕ) : ∃ B : ℝ, ∀ a, ‖iteratedFDeriv ℝ n f a‖ ≤ B :=
    (hc.iteratedFDeriv n).exists_bound_of_continuous
      (hf.continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top))
  choose B hB using h
  have hB₀ (n : ℕ) : 0 ≤ B n := (norm_nonneg _).trans (hB n 0)
  exact ⟨∑ n ∈ Finset.range 15, B n, Finset.sum_nonneg fun n _ ↦ hB₀ n, fun n hn a ↦
    (hB n a).trans (Finset.single_le_sum (f := B) (fun n _ ↦ hB₀ n)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))⟩

namespace VanishCloseLowActualCutoffProfile

private theorem deriv_eq_zero (h : VanishCloseLowActualCutoffProfile Λ₁ Λ₀ χ) {a : ℝ}
    (ha : a < Λ₁ ∨ Λ₀ < a) : deriv χ a = 0 := by
  rcases ha with ha | ha
  · have he : χ =ᶠ[𝓝 a] fun _ ↦ 1 := by
      filter_upwards [Iio_mem_nhds ha] with b hb using h.one b (le_of_lt hb)
    rw [he.deriv_eq, deriv_const]
  · have he : χ =ᶠ[𝓝 a] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds ha] with b hb using h.zero b (le_of_lt hb)
    rw [he.deriv_eq, deriv_const]

/-- Where `H⟨ξ⟩ < Λ₁`, the rate of the cutoff and its Poisson brackets vanish. -/
theorem flat (h : VanishCloseLowActualCutoffProfile Λ₁ Λ₀ χ) {t : ℝ} {ξ : Space}
    (hξ : H t * J ξ < Λ₁) :
    vanishCloseLowActualBandRate δ χ H t ξ = 0 ∧ ∀ (s : Sym) (y : Space),
      vanishCloseLowActualPoisson s (fun t _ ξ ↦ vanishCloseLowActualBand χ H t ξ) t y ξ = 0 := by
  refine ⟨?_, fun s y ↦ ?_⟩
  · rw [vanishCloseLowActualBandRate, h.deriv_eq_zero (.inl hξ), mul_zero, mul_zero,
      Complex.ofReal_zero]
  · have hc : Continuous fun x : Space × Space ↦ H t * J x.2 :=
      continuous_const.mul (lipschitzWith_japaneseBracket.continuous.comp continuous_snd)
    have he : (uncurry fun (_ : Space) ξ ↦ vanishCloseLowActualBand χ H t ξ) =ᶠ[𝓝 (y, ξ)]
        fun _ ↦ (1 : ℂ) := by
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hξ)] with x hx
      change ((χ (H t * J x.2) : ℝ) : ℂ) = 1
      rw [h.one _ (le_of_lt hx), Complex.ofReal_one]
    have hd (v : Space × Space) :
        fderiv ℝ (uncurry fun (_ : Space) ξ ↦ vanishCloseLowActualBand χ H t ξ) (y, ξ) v = 0 := by
      rw [he.fderiv_eq, fderiv_const_apply]
      rfl
    simp only [vanishCloseLowActualPoisson_eq, vanishCloseLowActualSpace,
      vanishCloseLowActualFrequency, hd, mul_zero, sub_zero, Finset.sum_const_zero]

end VanishCloseLowActualCutoffProfile

/-- The cutoff of the scaled frequency has first derivatives in the classes of symbols, uniformly in
the scale, and its rate is a symbol of order zero. -/
theorem exists_lowActual_band_jet (K : Set Space) (y₀ : Space) (δ : ℝ)
    (h : VanishCloseLowActualCutoffProfile Λ₁ Λ₀ χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : ℝ → ℝ}, (∀ t, 0 < H t) → Measurable H →
      VanishCloseLowActualJet K y₀ 0 C (fun t _ ξ ↦ vanishCloseLowActualBand χ H t ξ) ∧
        VanishCloseLowActualSymbol K y₀ 0 C fun t _ ξ ↦ vanishCloseLowActualBandRate δ χ H t ξ := by
  let φ (a : ℝ) : ℂ := χ a
  let φ₁ (a : ℝ) : ℂ := ((a * deriv χ a : ℝ) : ℂ)
  have hφ : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp h.smooth
  have hd : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.1 h.smooth).2
  have hφ₁ : ContDiff ℝ ∞ φ₁ := Complex.ofRealCLM.contDiff.comp (contDiff_id.mul hd)
  have hc₁ : HasCompactSupport φ₁ := HasCompactSupport.intro (isCompact_Icc (a := Λ₁) (b := Λ₀))
    fun a ha ↦ by
      have h₁ : deriv χ a = 0 := h.deriv_eq_zero (by
        by_contra hcon
        rw [not_or, not_lt, not_lt] at hcon
        exact ha hcon)
      simp only [φ₁, h₁, mul_zero, Complex.ofReal_zero]
  obtain ⟨B₁, hB₁, hb₁⟩ := exists_compact_jets_le hφ₁ hc₁
  obtain ⟨B₀, hB₀, hb₀⟩ := exists_jets_le h
  have hfield := fieldJet_id K y₀
  have hell : ∀ (_ : ℝ) (_ : Space) (v : Space), 1 * ‖v‖ ^ 2 ≤
      ⟪v, ContinuousLinearMap.id ℝ Space v⟫_ℝ := fun _ _ v ↦ by
    rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, one_mul]
  obtain ⟨C₀, hC₀, h₀⟩ := exists_lowActual_profile_jet K y₀ 1 Λ₀ (B₀ + B₁) one_pos (by positivity)
  obtain ⟨C₁, hC₁, h₁⟩ := exists_lowActual_profile_symbol K y₀ 1 Λ₀ (B₀ + B₁) one_pos (by positivity)
  have hp₀ : VanishCloseLowActualProfile Λ₀ (B₀ + B₁) fun _ a ↦ φ a :=
    ⟨fun _ ↦ hφ, hφ.continuous.measurable.comp measurable_snd, fun _ n hn a ↦
      (hb₀ n hn a).trans (by linarith only [hB₁]), fun _ a ha ↦ by
        simp only [φ, h.zero a ha.le, Complex.ofReal_zero]⟩
  have hp₁ : VanishCloseLowActualProfile Λ₀ (B₀ + B₁) fun _ a ↦ φ₁ a :=
    ⟨fun _ ↦ hφ₁, hφ₁.continuous.measurable.comp measurable_snd, fun _ n hn a ↦
      (hb₁ n hn a).trans (by linarith only [hB₀]), fun _ a ha ↦ by
        simp only [φ₁, h.deriv_eq_zero (.inr ha), mul_zero, Complex.ofReal_zero]⟩
  have hdφ (x : ℝ) : φ₁ x = x * deriv φ x := by
    have h₂ : HasDerivAt φ ((deriv χ x : ℝ) : ℂ) x :=
      ((h.smooth.differentiable (by simp)) x).hasDerivAt.ofReal_comp
    rw [h₂.deriv]
    exact Complex.ofReal_mul _ _
  refine ⟨C₀ + ‖((-δ : ℝ) : ℂ)‖ * C₁, by positivity, fun {H} hH hHm ↦ ⟨?_, ?_⟩⟩
  · have h₂ := h₀ hfield hell hp₀ hp₁ (fun _ x ↦ hdφ x) hH hHm
    simp only [root_id] at h₂
    exact h₂.mono (by linarith only [show 0 ≤ ‖((-δ : ℝ) : ℂ)‖ * C₁ by positivity])
  · have h₂ := (h₁ hfield.field hell hp₁ hH hHm).const_mul (c := fun _ ↦ ((-δ : ℝ) : ℂ))
      measurable_const fun _ ↦ le_rfl
    simp only [root_id] at h₂
    refine (congrArg (VanishCloseLowActualSymbol K y₀ 0 _) (funext fun t ↦ funext fun y ↦
      funext fun ξ ↦ ?_)).mp (h₂.mono (by linarith only [hC₀]))
    exact (Complex.ofReal_mul _ _).symm

end NLW
