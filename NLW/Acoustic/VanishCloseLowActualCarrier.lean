module

public import NLW.Acoustic.VanishCloseLowActualResidual
public import NLW.Acoustic.VanishCloseLowActualTransform

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cut transform of a physical field

Lemma 8.7: the field `P₀u` on the Fourier side and its time derivative, which contains the rate of
the cutoff.

* `vanishCloseLowActualCarrier`, `vanishCloseLowActualCarrierRate`: the field and its derivative.
* `vanishCloseLowActualEvolving_carrier`: it evolves with locally uniform compact frequency support.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "J" => japaneseBracket
local notation "𝓟" => physicalCarrierAngularProfile

/-- The transform of a physical field after the cutoff `χ(H⟨ξ⟩)`. -/
@[expose] def vanishCloseLowActualCarrier (χ H : ℝ → ℝ) (u : CT → ℂ) (x : FT) : ℂ :=
  vanishCloseLowActualBand χ H x.1 x.2 * 𝓟 u x

/-- The time derivative of the cut transform when `H' = -δH`. -/
@[expose] def vanishCloseLowActualCarrierRate (δ : ℝ) (χ H : ℝ → ℝ) (u : CT → ℂ) (x : FT) : ℂ :=
  vanishCloseLowActualBandRate δ χ H x.1 x.2 * 𝓟 u x +
    vanishCloseLowActualBand χ H x.1 x.2 * 𝓟 (scalarTimeDeriv u) x

variable {Λ₁ Λ₀ δ : ℝ} {χ H : ℝ → ℝ} {u : CT → ℂ}

/-- The cut transform of a smooth compactly supported field evolves with its rate, and near every
time its frequencies are in a fixed ball. -/
theorem vanishCloseLowActualEvolving_carrier (h : VanishCloseLowActualCutoffProfile Λ₁ Λ₀ χ)
    (hH₀ : ∀ t, 0 < H t) (hH : ∀ t, HasDerivAt H (-δ * H t) t) (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) :
    VanishCloseLowActualEvolving (vanishCloseLowActualCarrier χ H u)
      (vanishCloseLowActualCarrierRate δ χ H u) := by
  have hHc : Continuous H := continuous_iff_continuousAt.2 fun t ↦ (hH t).continuousAt
  obtain ⟨M, hM₀, hM⟩ := exists_lowActual_cutoff_le δ h
  obtain ⟨⟨hm, hm'⟩, hb⟩ := hM H hHc.measurable hH₀
  have hu' : ContDiff ℝ ∞ (scalarTimeDeriv u) :=
    (hu.fderiv_right (by simp)).clm_apply contDiff_const
  have hc' : HasCompactSupport (scalarTimeDeriv u) := hc.fderiv_apply ℝ (1, 0)
  have hp := (physicalCarrierAngularProfile_decay hu hc).measurable
  have hp' := (physicalCarrierAngularProfile_decay hu' hc').measurable
  obtain ⟨A, hA₀, hA⟩ := exists_physicalCarrierAngularProfile_le hu hc
  obtain ⟨A', hA₀', hA'⟩ := exists_physicalCarrierAngularProfile_le hu' hc'
  refine ⟨hm.mul hp, (hm'.mul hp).add (hm.mul hp'), fun t ξ ↦ ?_, fun a ↦ ?_⟩
  · exact (hasDerivAt_vanishCloseLowActualBand h hH t ξ).mul
      (hasDerivAt_physicalCarrierAngularProfile hu hc t ξ)
  · have hs : {t | H a / 2 < H t} ∈ 𝓝 a :=
      hHc.continuousAt.eventually_const_lt (half_lt_self (hH₀ a))
    refine ⟨_, hs, 2 * Λ₀ / H a, M * A + M * (A + A'), fun t ht ξ ↦ ⟨?_, ?_, fun hξ ↦ ?_⟩⟩
    · refine (norm_mul_le _ _).trans ((mul_le_mul (hb t ξ).1 (hA _) (norm_nonneg _) hM₀).trans ?_)
      exact le_add_of_nonneg_right (by positivity)
    · refine (norm_add_le _ _).trans ?_
      have h₁ : ‖vanishCloseLowActualBandRate δ χ H t ξ * 𝓟 u (t, ξ)‖ ≤ M * A :=
        (norm_mul_le _ _).trans (mul_le_mul (hb t ξ).2.1 (hA _) (norm_nonneg _) hM₀)
      have h₂ : ‖vanishCloseLowActualBand χ H t ξ * 𝓟 (scalarTimeDeriv u) (t, ξ)‖ ≤ M * A' :=
        (norm_mul_le _ _).trans (mul_le_mul (hb t ξ).1 (hA' _) (norm_nonneg _) hM₀)
      have h₃ : M * A' ≤ M * (A + A') :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA₀) hM₀
      exact add_le_add h₁ (h₂.trans h₃)
    · have h₁ : Λ₀ < H t * J ξ := by
        rw [div_lt_iff₀ (hH₀ a)] at hξ
        have h₂ := norm_le_japaneseBracket ξ
        have h₃ := japaneseBracket_pos ξ
        have ht' : H a / 2 < H t := ht
        nlinarith only [hξ, mul_le_mul_of_nonneg_right h₂ (hH₀ a).le, mul_lt_mul_of_pos_right ht' h₃]
      obtain ⟨h₂, h₃⟩ := (hb t ξ).2.2 h₁
      exact ⟨by rw [vanishCloseLowActualCarrier, h₂, zero_mul],
        by rw [vanishCloseLowActualCarrierRate, h₂, h₃, zero_mul, zero_mul, add_zero]⟩

/-- The cut transform vanishes at the times at which the field vanishes. -/
theorem vanishCloseLowActualCarrier_eq_zero {t : ℝ} (h : ∀ y, u (t, y) = 0) (ξ : Space) :
    vanishCloseLowActualCarrier χ H u (t, ξ) = 0 := by
  rw [vanishCloseLowActualCarrier, physicalCarrierAngularProfile_eq_zero h, mul_zero]

end NLW
